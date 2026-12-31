module
public import Proofs.Orbits.Small

/-! Slide one whole period of a scalar comparison function along a
half-line. At first contact the two derivatives coincide. -/
public noncomputable section
namespace Tangential.Orbit
open Filter Set
open scoped Topology
variable {A T m σ : ℝ} {f g : Line}

lemma interior_contact {F D : ℝ → ℝ → ℝ} (ht : 0 < T)
    (hc : Continuous (Function.uncurry F)) (hd : ∀ a z, HasDerivAt (F a) (D a z) z)
    (h0 : ∀ z ∈ Icc 0 T, F A z < 0) (h1 : ∃ a ≥ A, ∃ z ∈ Icc 0 T, 0 < F a z)
    (hs : ∀ a ≥ A, F a 0 < 0 ∧ F a T < 0) :
    ∃ a z, F a z = 0 ∧ D a z = 0 := by
  let M := fun a => sSup (F a '' Icc 0 T)
  have hM : Continuous M := isCompact_Icc.continuous_sSup hc
  have hK (a) : ContinuousOn (F a) (Icc 0 T) :=
    (continuous_iff_continuousAt.mpr fun z => (hd a z).continuousAt).continuousOn
  obtain ⟨x,hx,he⟩ := isCompact_Icc.exists_sSup_image_eq (nonempty_Icc.mpr ht.le) (hK A)
  have ha : M A < 0 := he.trans_lt (h0 x hx)
  obtain ⟨b,hb,y,hy,hp⟩ := h1
  have hle (a z) (hz : z ∈ Icc 0 T) : F a z ≤ M a :=
    le_csSup (isCompact_Icc.bddAbove_image (hK a)) (mem_image_of_mem _ hz)
  obtain ⟨a,hA,he'⟩ := intermediate_value_Icc hb hM.continuousOn
    (show (0:ℝ) ∈ Icc (M A) (M b) from ⟨ha.le,hp.le.trans (hle _ _ hy)⟩)
  obtain ⟨z,hz,hz'⟩ := isCompact_Icc.exists_sSup_image_eq (nonempty_Icc.mpr ht.le) (hK a)
  have hv := hz'.symm.trans he'
  have hi : z ∈ Ioo 0 T := ⟨lt_of_le_of_ne hz.1
      (fun eq => (hs a hA.1).1.ne (eq.symm ▸ hv)),
    lt_of_le_of_ne hz.2 (fun eq => (hs a hA.1).2.ne (eq ▸ hv))⟩
  have hmax : IsLocalMax (F a) z :=
    (show IsMaxOn (F a) (Icc 0 T) z from fun u hu => (hle _ _ hu).trans_eq hz').isLocalMax
      (Icc_mem_nhds hi.1 hi.2)
  exact ⟨a,z,hv,hmax.hasDerivAt_eq_zero (hd a z)⟩

lemma slide (ht : 0 < T) (hn : σ ≠ 0) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hl : Tendsto f atTop (𝓝 m)) (hp : Function.Periodic g T)
    (hside : ∀ a ≥ A, 0 < σ*(f a-m))
    (hstart : ∀ z ∈ Icc 0 T, σ*(g z-m) < σ*(f (z+A)-m))
    (hedge : σ*(g 0-m) < 0) (hmid : 0 < σ*(g (T/2)-m)) :
    ∃ a b, f a = g b ∧ deriv f a = deriv g b := by
  let F := fun a z => σ*(g z-f (z+a))
  let D := fun a z => σ*(deriv g z-deriv f (z+a))
  have hc : Continuous (Function.uncurry F) := continuous_const.mul
    ((hg.continuous.comp continuous_snd).sub (hf.continuous.comp (continuous_snd.add continuous_fst)))
  have hd (a z) : HasDerivAt (F a) (D a z) z := by
    simpa only [F,D,mul_one,Function.comp_def] using!
      ((hg z).hasDerivAt.sub ((hf (z+a)).hasDerivAt.comp z
        ((hasDerivAt_id' z).add_const a))).const_mul σ
  have h1 : ∃ a ≥ A, ∃ z ∈ Icc 0 T, 0 < F a z := by
    have hx := (tendsto_const_nhds (x:=g (T/2))).sub
      (hl.comp (tendsto_atTop_add_const_left atTop (T/2) tendsto_id))
    obtain ⟨a,ha,hz⟩ := ((eventually_ge_atTop A).and
      ((hx.const_mul σ).eventually (lt_mem_nhds hmid))).exists
    exact ⟨a,ha,T/2,⟨(half_pos ht).le,(half_lt_self ht).le⟩,hz⟩
  have hs (a) (ha : A ≤ a) : F a 0 < 0 ∧ F a T < 0 := by
    have hp' := hp 0
    rw [zero_add] at hp'
    unfold F
    rw [zero_add,hp']
    constructor
    · linarith only [hside a ha,hedge]
    linarith only [hside (T+a) (by linarith),hedge]
  obtain ⟨a,z,he,he'⟩ := interior_contact ht hc hd (A:=A)
    (fun z hz => by unfold F; linarith only [hstart z hz]) h1 hs
  exact ⟨z+a,z,(sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)).symm,
    (sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hn)).symm⟩

end Tangential.Orbit
