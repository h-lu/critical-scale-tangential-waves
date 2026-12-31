module
public import Proofs.PhasePath.Lead

/-! Joint smoothness, positivity and the negative action derivative of the leading speed. -/
@[expose] public noncomputable section
namespace Tangential.PhasePath
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseDecay PhaseDisk PhaseGraph Galerkin

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {I I₀ ρ y s α a : ℝ}
  {Z : Pt} {p : Point} {x : WPoint} {q : KPoint} {u v : Point → Line} {K : Speed}

variable (b : Frame c c.LStar) (h : ActionData c F P) (hg : g.Admissible)
  (hi : I₀ < g.Imax c)

def freqDer (K : Speed) (q : KPoint) :=
  deriv (fun t => K (q.1,q.2.1,t)) q.2.2

lemma freqDer_apply (hk : DifferentiableAt ℝ K q) :
    freqDer K q = fderiv ℝ K q (0,0,1) := by
  have hd : HasDerivAt (fun t => (q.1,q.2.1,t)) (0,0,(1:ℝ)) q.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  exact (hk.hasFDerivAt.comp_hasDerivAt _ hd).deriv

lemma freqDer_cont {S : Set KPoint} (hk : ∀ p ∈ S, ContDiffAt ℝ ∞ K p) :
    ContinuousOn (freqDer K) S := by
  refine ((show ContinuousOn (fderiv ℝ K) S from fun p hp =>
    ((hk p hp).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt).clm_apply
      (continuousOn_const (c:=((0,0,1):KPoint)))).congr ?_
  exact fun p hp => freqDer_apply ((hk p hp).differentiableAt (by simp))

include hg in
lemma speed_period (c : Cells) : Function.Periodic (g.Kpath c) (kShift g) := by
  rintro ⟨ρ,y,I⟩
  simp only [Geometry.Kpath,kShift,Prod.mk_add_mk,add_zero,slope_period hg]

include hg h hi

lemma speed_regular (hq : q ∈ kRange I₀) : ContDiffAt ℝ ∞ (g.Kpath c) q := by
  let z := (q.1,q.2.1)
  let A := fun p : KPoint => (p.1,p.2.1)
  have ha : ContDiffAt ℝ ∞ A q := by unfold A; fun_prop
  have hz : 0 < slope g z := hg.slope_pos hq.1 _
  have hp : ContDiffAt ℝ ∞ (fun p : KPoint => power g (A p)) q :=
    (power_smooth hg hz).comp q (f:=A) ha
  have hd : ContDiffAt ℝ ∞ (fun p : KPoint => p.2.2 / power g (A p)) q :=
    (contDiffAt_snd.comp q contDiffAt_snd).div
      hp (fourThirds_pos hz).ne'
  have hk := h.k_analytic _ (hg.path_action h hq.1 q.2.1 ⟨hq.2.1,hq.2.2.trans_lt hi⟩)
  exact ((scale_smooth hg hz).comp q ha).mul (hk.contDiffAt.comp q hd)

lemma positive (hq : q ∈ kRange I₀) : 0 < g.Kpath c q := by
  have hj := hg.path_action h hq.1 q.2.1 ⟨hq.2.1,hq.2.2.trans_lt hi⟩
  apply mul_pos (third_pos (hg.slope_pos hq.1 q.2.1))
  rcases hj.1.eq_or_lt with he|hp
  · rw [← he,h.localLaw.value]
    exact h.lines.kStar_pos
  exact h.k_pos ⟨hp,hj.2⟩

lemma negative (hq : q ∈ kRange I₀) : freqDer (g.Kpath c) q < 0 := by
  let d := g.slopePath q.1 q.2.1
  have hd : 0 < d := hg.slope_pos hq.1 _
  have hj := hg.path_action h hq.1 q.2.1 ⟨hq.2.1,hq.2.2.trans_lt hi⟩
  have hi' := (hasDerivAt_id' q.2.2).div_const (fourThirds d)
  have hk := (((h.k_analytic _ hj).differentiableAt.hasDerivAt.comp q.2.2 hi').const_mul
    (third d)).deriv
  change deriv (fun y => third d * (c.k ∘ fun x => x / fourThirds d) y) q.2.2 < 0
  rw [hk]
  exact mul_neg_of_pos_of_neg (third_pos hd)
    (mul_neg_of_neg_of_pos (h.k_slope hj) (div_pos one_pos (fourThirds_pos hd)))

lemma speed_bound (m : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ q ∈ kRange I₀,
    ‖iteratedFDeriv ℝ m (g.Kpath c) q‖ ≤ B :=
  boundK hg (speed_period hg c) (fun _ hq => speed_regular h hg hi hq) m

end Tangential.PhasePath
