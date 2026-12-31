module
public import Proofs.Implicit.Inverse
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-! An implicit chart with a locally unique analytic solution on a Banach
space and the compact-perturbation criterion used for graph coordinates. -/
@[expose] public noncomputable section
namespace Tangential
open Filter Switching.Low
open scoped Topology
variable {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma compact_from_finite [FiniteDimensional ℝ P] (l : P →L[ℝ] E) : IsCompactOperator l :=
  (isCompactOperator_id_iff_finiteDimensional (𝕜:=ℝ) (E:=P)).mpr inferInstance |>.clm_comp l
lemma compact_to_finite [FiniteDimensional ℝ P] (l : E →L[ℝ] P) : IsCompactOperator l :=
  (isCompactOperator_id_iff_finiteDimensional (𝕜:=ℝ) (E:=P)).mpr inferInstance |>.comp_clm l

lemma compact_pair {a : E →L[ℝ] P} {b : E →L[ℝ] F}
    (ha : IsCompactOperator a) (hb : IsCompactOperator b) : IsCompactOperator (a.prod b) := by
  have he : (a.prod b : E → P × F) =
      (ContinuousLinearMap.inl ℝ P F ∘ a) + (ContinuousLinearMap.inr ℝ P F ∘ b) := by
    ext <;> simp
  rw [he]
  exact (ha.clm_comp _).add (hb.clm_comp _)

variable [CompleteSpace E]

theorem unit_of_compact_difference (L : E →L[ℝ] E)
    (hk : IsCompactOperator (fun x => x-L x)) (hi : ∀ x, L x = 0 → x = 0) : IsUnit L := by
  let K := (1:E →L[ℝ] E) - L
  have hK : IsCompactOperator K := hk
  rcases hK.hasEigenvalue_or_mem_resolventSet (one_ne_zero (α:=ℝ)) with h|h
  · obtain ⟨x,hx⟩ := h.exists_hasEigenvector
    have he : x - L x = (1:ℝ) • x := hx.apply_eq_smul
    rw [one_smul,sub_eq_self] at he
    exact (hx.2 (hi x he)).elim
  change IsUnit (algebraMap ℝ (E →L[ℝ] E) 1 - K) at h
  simpa [K] using h

structure LocalRoot (f : P × E → E) (p : P) (x : E) (g : P → E) : Prop where
  analytic : AnalyticAt ℝ g p
  value : g p = x
  root : ∀ᶠ q in 𝓝 p, f (q,g q) = 0
  unique : ∀ᶠ q in 𝓝 (p,x), f q = 0 → g q.1 = q.2

variable [CompleteSpace P]
theorem implicit_chart {f : P × E → E} {p : P} {x : E} {D : E →L[ℝ] E}
    (hf : AnalyticAt ℝ f (p,x)) (he : f (p,x) = 0)
    (hd : HasFDerivAt (fun y => f (p,y)) D x) (hu : IsUnit D) :
    ∃ g, LocalRoot f p x g := by
  let e := ContinuousLinearEquiv.ofUnit hu.unit
  let F : P × E → E := fun q => e.symm (f q)
  have hF : AnalyticAt ℝ F (p,x) := (e.symm.toContinuousLinearMap.analyticAt _).comp hf
  let L := fderiv ℝ F (p,x)
  have hl : HasFDerivAt F L (p,x) := hF.differentiableAt.hasFDerivAt
  have hv : ∀ y, L (0,y) = y := by
    have ha := hl.comp x ((hasFDerivAt_const p x (𝕜:=ℝ)).prodMk (hasFDerivAt_id x))
    have hb := (e.symm.toContinuousLinearMap.hasFDerivAt).comp x hd
    have eq := ha.unique hb
    intro y
    have hy := DFunLike.congr_fun eq y
    change L ((0:E →L[ℝ] P) y, y) = e.symm (e y) at hy
    simpa using hy
  let G := fun q : P × E => (q.1,F q)
  have hG : AnalyticAt ℝ G (p,x) := (analytic_fst _).prod hF
  have hD : HasFDerivAt G (triangular L hv).toContinuousLinearMap (p,x) :=
    hasFDerivAt_fst.prodMk hl
  have h0 : G (p,x) = (p,0) := Prod.ext rfl (by simp [G,F,he])
  obtain ⟨u,ha,hv',hr,hl'⟩ := analytic_inverse hG hD
  rw [h0] at ha hv' hr
  refine ⟨fun t => (u (t,0)).2,⟨(analytic_snd _).comp
    (ha.comp (f:=fun t : P => (t,(0:E))) (x:=p) (analyticAt_id.prod analyticAt_const)),by simp [hv'],?_,?_⟩⟩
  · have ht : Tendsto (fun q : P => (q,(0:E))) (𝓝 p) (𝓝 (p,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hr] with q hq
    have heq : (u (q,0)).1 = q := congrArg Prod.fst hq
    have hz : e.symm (f (u (q,0))) = 0 := congrArg Prod.snd hq
    have hz' := hz.trans e.symm.map_zero.symm
    change f (q,(u (q,0)).2) = 0
    rw [show (q,(u (q,0)).2) = u (q,0) from Prod.ext heq.symm rfl]
    exact e.symm.injective hz'
  · filter_upwards [hl'] with q hq
    intro hh
    simpa [G,F,hh] using congrArg Prod.snd hq

end Tangential

