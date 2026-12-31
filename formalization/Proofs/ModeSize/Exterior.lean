module
public import Proofs.ForcedLimit.Criterion

/-! Exterior comparison for the ordinary Neumann equation, including differences of solutions. -/
@[expose] public noncomputable section
namespace Tangential.ModeSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall ModeDecay ModePeak TubeMeasure ForcedPeak

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a B C d D M L K k r δ : ℝ}
  {u v f V R : Field} {p q x : Pt} {H J : Steps} {U F : Solutions}


structure Homogeneous (g : Geometry) (h : ℝ) (V f : Field) : Prop where
  smooth : ContDiffOn ℝ ∞ f g.closed
  neumann : Neumann g.Ω f
  eq : ∀ x ∈ g.Ω, TubeLap.op h V f x = 0

lemma barrier (hg : g.Admissible) (hp : 0 < h) (b : Decay.Weight g)
    (m : Homogeneous g h V f)
    (hk : 0 < k) (hh : h ≤ k) (hD : 0 < D) (hB : 0 < B)
    (hl : ∀ x ∈ g.closed, |f x| ≤ B)
    (ht : ∀ x ∈ g.Ω, δ < |g.q x| → 2 * √h < g.distCurve x ∧ 1 + k^2 * b.K ≤ V x)
    (he : D = B * exp (δ / (h/k) + 1)) :
    ∀ x ∈ g.closed, |f x| ≤ b.shield (h/k) D x := by
  have hs := div_pos hp hk
  have hr (σ : ℝ) (hσ : ∀ z : ℝ, σ * z ≤ |z|) :
      ∀ x ∈ g.closed, (σ • f) x ≤ b.shield (h/k) D x := by
    apply (domain hg).compare (classical_of_smooth (m.smooth.const_smul σ))
      (classical_of_smooth (b.smooth_shield _ _))
      ((domain hg).neumann_mul _ (classical_of_smooth m.smooth) m.neumann)
      (b.neumann hg _ _) (div_pos one_pos (sq_pos_of_pos hp))
    intro x hx hx'
    have hd : δ < |g.q x| := by
      by_contra! hv
      apply hx'.not_ge
      rw [he]
      exact (hσ _).trans ((hl x (subset_closure hx)).trans
        (b.near hs hB x (subset_closure hx) (div_le_div_of_nonneg_right hv hs.le)))
    obtain ⟨_,hv⟩ := ht x hx hd
    have hz := m.eq x hx
    have hz' : V x * (σ • f) x = h^2 * lap (σ • f) x := by
      rw [lap_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      unfold TubeLap.op at hz
      linarith only [congrArg (σ * ·) hz]
    have hm := mul_le_mul_of_nonneg_left
      (b.lap_le hg hs ((div_le_one hk).mpr hh) hD x hx) (sq_nonneg k)
    rw [← mul_assoc,← mul_pow,mul_div_cancel₀ _ hk.ne'] at hm
    have hnn := b.nonnegative (h/k) hD x
    have hk' := mul_nonneg (sq_nonneg k) (zero_le_one.trans b.large)
    rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hp)]
    change V x * (σ • f x) = h^2 * lap (fun y => σ • f y) x at hz'
    linarith only [hz',hm,hnn,mul_le_mul_of_nonneg_left hx'.le hk',
      mul_le_mul_of_nonneg_right hv (hnn.trans hx'.le)]
  intro x hx
  exact abs_le.mpr ⟨by simpa using neg_le.mp (show -f x ≤ _ by
    simpa using hr (-1) (by intro z; simpa using neg_le_abs z) x hx),
    by simpa using hr 1 (by intro z; simpa using le_abs_self z) x hx⟩

theorem outside (hg : g.Admissible) (hc : 0 < d) (C : ℝ) (hr : 0 < r) (hM : 0 < M) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ {V f}, Homogeneous g h V f → Walls g h V d C →
      ∀ B > 0, (∀ x ∈ g.closed, |f x| ≤ B) → ∀ x ∈ g.closed, r ≤ g.distCurve x →
        |f x| ≤ B * exp (-M/h) := by
  obtain ⟨b⟩ := Decay.weight hg
  let δ := b.a*r/2
  have hδ : 0 < δ := half_pos (mul_pos b.pos hr)
  let k := (M+1)/δ
  have hk : 0 < k := by unfold k; positivity
  have hδk : δ * k = M+1 := mul_div_cancel₀ _ hδ.ne'
  filter_upwards [threshold hg hc hδ C (1+k^2*b.K),Wall.Jet.small_one,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hk)]
    with h ht hh he V f m hw B hB hl x hx hd
  have hD := mul_pos hB (exp_pos (δ / (h/k) + 1))
  apply (barrier hg hh.1 b m hk he hD hB hl (ht V hw) rfl x hx).trans
  apply (b.tail (div_pos hh.1 hk) hD x hx).trans
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hB.le
  apply exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd b.pos.le) hk.le
  have hp := hh.1
  field_simp
  unfold δ at *
  linarith only [hm,hh.2,hδk]

lemma outer (hg : g.Admissible) (hd : 0 < d) (C : ℝ) (hM : 0 < M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ {V f}, Homogeneous g h V f → Walls g h V d C →
      Outer g h f M :=
  outside hg hd C (by linarith [hg.tubular.1] : 0 < g.r₀/4) hM

end Tangential.ModeSize
