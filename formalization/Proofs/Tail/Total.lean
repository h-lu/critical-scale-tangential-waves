module
public import Proofs.Tail.Normal

/-! Completeness of the real line spectrum identifies all
subsequential limits of rescaled sections. -/
@[expose] public noncomputable section
namespace Tangential.Tail
open Filter Set MeasureTheory Real
open scoped Topology
variable {c : Cells} {C D a : ℝ} {f : Line}

def Regular (C D : ℝ) (f : Line) : Prop :=
  Continuous f ∧ (∀ s, |f s| ≤ C*exp (-1*|s|)) ∧
    ∀ s t, |f s - f t| ≤ D*|s-t|

lemma unweight (hC : 0 < C) (s : ℝ) : C*exp (-1*|s|) ≤ C :=
  mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr (by simp))

lemma mem (hf : Continuous f) (hC : 0 < C)
    (hb : ∀ s, |f s| ≤ C*exp (-1*|s|)) : MemLp f 2 := by
  have hi : Integrable f := ((exp_abs_int one_pos).const_mul C).mono'
    hf.aestronglyMeasurable (Eventually.of_forall fun s => hb s)
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  simp only [sq]
  exact hi.bdd_mul hf.aestronglyMeasurable (c:=C)
    (Eventually.of_forall fun s => (hb s).trans (unweight hC _))

lemma total (hc : c.Lines) (hf : Continuous f) (hi : MemLp f 2)
    (ha : (∫ s, f s*c.φplus s) = a)
    (he : ∀ ν φ, c.μ < ν → LineMode c.upper (ν^2) φ → (∫ s, f s*φ s) = 0) :
    f = a • c.φplus := by
  obtain ⟨r,e,hr,_,h₁,_,h₂,_,hm,_,ht⟩ := hc.upper_spectrum
  have hg := hc.upper_mode.1
  have hz := ht (f - a • c.φplus) (hi.sub (hg.2.1.const_smul a))
  apply sub_eq_zero.mp
  apply (Continuous.ae_eq_iff_eq volume (hf.sub (hg.1.continuous.const_smul a))
    continuous_zero).mp
  apply hz
  intro i hi'
  have hk := (hm i hi').1
  have hu : Integrable (fun s => f s * e i s) := hi.integrable_mul hk.2.1
  have hv : Integrable (fun s => (a • c.φplus) s * e i s) := (hg.2.1.const_smul a).integrable_mul hk.2.1
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub hu hv]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
  rcases hi'.eq_or_lt with h|h
  · rw [← h,h₂,ha]
    simp_rw [← sq,hc.upper_mode.2.1,mul_one,sub_self]
  have hb : c.μ^2 < r i := h₁.symm.trans_lt (hr self_mem_Ici hi' h)
  have hn : 0 < r i := (sq_nonneg _).trans_lt hb
  have hl : c.μ < sqrt (r i) := by
    nlinarith [sq_sqrt hn.le,sqrt_nonneg (r i),hc.mu_pos]
  rw [he _ _ hl (by rwa [sq_sqrt hn.le]),hg.orthogonal hk hc.isUpper.confines hb.ne,
    mul_zero,sub_zero]

variable {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {F : α → Line}
lemma by_modes (hc : c.Lines) (hC : 0 < C) (hD : 0 < D) (hb : ∀ᶠ i in l, Regular C D (F i))
    (ha : Tendsto (fun i => ∫ s, F i s*c.φplus s) l (𝓝 a))
    (he : ∀ ν φ, c.μ < ν → LineMode c.upper (ν^2) φ →
      Tendsto (fun i => ∫ s, F i s*φ s) l (𝓝 0)) (s : ℝ) :
    Tendsto (fun i => F i s) l (𝓝 (a*c.φplus s)) := by
  by_contra hn
  obtain ⟨S,hS,hs⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨b,hb',hh⟩ := frequently_iff_seq_forall.mp (hs.and_eventually hb)
  have hk (n : ℕ) := (hh n).2
  have h₁ (n : ℕ) (p : Pt) : |liftLine (F (b n)) p| ≤ C :=
    ((hk n).2.1 p.1).trans (unweight hC _)
  obtain ⟨r,g,hr,hg,ht⟩ := field_extract h₁ hD (fun n x y => by
    rw [Real.dist_eq,Prod.dist_eq,Real.dist_eq]
    exact ((hk n).2.2 _ _).trans (mul_le_mul_of_nonneg_left (le_max_left ..) hD.le))
  let f := fun t => g (t,0)
  have hf : Continuous f := hg.comp (continuous_id.prodMk continuous_const)
  have hl (t : ℝ) : Tendsto (fun n => F (b (r n)) t) atTop (𝓝 (f t)) := ht (t,0)
  have hm := mem hf hC (fun t => le_of_tendsto' (hl t).abs (fun n => (hk (r n)).2.1 t))
  have hu (φ : Line) (hi : Integrable φ) :
      Tendsto (fun n => ∫ t, F (b (r n)) t*φ t) atTop (𝓝 (∫ t, f t*φ t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun n => ((hk (r n)).1.aestronglyMeasurable.mul
        hi.aestronglyMeasurable)) ?_ (hi.abs.const_mul C)
      (Eventually.of_forall fun t => (hl t).mul_const _)
    filter_upwards with n
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (h₁ (r n) (t,0)) (abs_nonneg _)
  have ha' := hb'.comp hr.tendsto_atTop
  have heq := total hc hf hm
    (tendsto_nhds_unique (hu _ (mode_int hc hc.upper_mode.1)) (ha.comp ha'))
    (fun ν φ hν hφ => tendsto_nhds_unique (hu φ (mode_int hc hφ)) ((he ν φ hν hφ).comp ha'))
  have hts := hl s
  rw [heq,Pi.smul_apply,smul_eq_mul] at hts
  obtain ⟨n,hn⟩ := (hts.eventually hS).exists
  exact (hh (r n)).1 hn

end Tangential.Tail
