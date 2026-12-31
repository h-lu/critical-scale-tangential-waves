module
public import Proofs.WaveResidual.Source

/-! Lower mass survives the actual inner cutoff and passage to the curved physical tube. -/
@[expose] public noncomputable section
namespace Tangential.WaveQuasi
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial CylColumns CylSize WaveResidual

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

open scoped RealInnerProductSpace

lemma tail (hx : 1/3 ≤ |√h*x.1|) : envelope x.1 ≤ 3*√h := by
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hx
  rw [envelope,neg_one_mul,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  have he : |x.1| ≤ exp |x.1| := by linarith only [add_one_le_exp |x.1|]
  linarith only [hx,mul_le_mul_of_nonneg_left he (sqrt_nonneg h)]

def weight (d : Built g c A I₀) (h I δ : ℝ) : Field :=
  fun x => met d h 1 x * column d h I δ x ^ 2

lemma point (hb : Bounds d h 1 I C) (δ : ℝ) (x : Pt) :
    E d h 1 I δ et x ^ 2 ≤ 2 * weight d h I δ x + (C^2*(3*√h)) * envelope x.1 := by
  have hm := (hb.metric x).1
  have he := (env_pos x.1).le
  rw [weight]
  rcases le_total |√h*x.1| (1/3) with hh|hh
  · rw [WaveTrial.column,Pi.mul_apply,WaveTrial.mask,d.inner.2.1 _ hh,one_mul]
    apply le_add_of_le_of_nonneg _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (E d h 1 I δ et x))]
  apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num)
    (mul_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hm) (sq_nonneg _)))
  calc
    _ ≤ (C * envelope x.1)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hb.fields δ et (.inr rfl)).1 x) 2
    _ ≤ _ := by
      rw [mul_pow,mul_assoc (C^2),sq (envelope x.1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (tail hh) he) (sq_nonneg _)

lemma weight_int (z : Circuit d h 1 I n) (hb : Bounds d h 1 I C) (δ : ℝ) :
    IntegrableOn (weight d h I δ) (region (some (g.ell/h))) := by
  obtain ⟨B,hB⟩ := (PhaseSeries.compact_support d.inner).exists_bound_of_continuous d.inner.1.continuous
  have hc : Bound (B*C) (column d h I δ) :=
    ((hb.fields δ et (.inr rfl)).1).left (fun x => hB _)
  have hm := hc.sq.left (k:=met d h 1) (mul_bound hb.metric)
  exact hm.integrable ((met_smooth d z.pos 1).reg.continuous.mul
    ((phase_compact z δ).smooth.reg.continuous.pow 2)) _

lemma identity (z : Circuit d h 1 I n) (δ : ℝ) :
    sqMass g.Ω (psi d h I δ) = h^2 * ∫ x in slab (g.ell/h), weight d h I δ x := by
  apply integral_eq (f:=fun x => psi d h I δ x ^ 2) ⟨d.geo,z.pos⟩
  · intro x hx; rw [psi,off ⟨d.geo,z.pos⟩ hx.2]; norm_num
  · intro x hx
    have hc : 1 ≤ |√h*x.1| := by
      by_contra! he
      exact hx.2 (tile_iff.mpr ⟨hx.1,near z.valid (he.le.trans (by norm_num))⟩)
    rw [weight,(phase_compact z δ).zero _ hc]; ring
  intro x hx
  rw [weight,phase_value z δ hx]
  rcases le_total |√h*x.1| 1 with hc|hc
  · rw [exact_metric d hc]
  rw [(phase_compact z δ).zero _ hc]; ring

lemma comparison (z : Circuit d h 1 I n) (hb : Bounds d h 1 I C) (δ : ℝ) :
    sqMass (slab (g.ell/h)) (E d h 1 I δ et) ≤
    2 * (∫ x in slab (g.ell/h), weight d h I δ x) +
      C^2*(3*√h)*volumeFactor*(g.ell/h) := by
  have hi := ((hb.fields δ et (.inr rfl)).1.l2 (E_reg z.toPath δ et).continuous
    (g.ell/h)).integrable_sq
  have hj := (weight_int z hb δ).const_mul (2:ℝ)
  have he := env_slab (C^2*(3*√h)) (g.ell/h)
  have hc := integral_mono hi (hj.add he) (fun x => point hb δ x)
  simp only [Pi.add_apply] at hc
  rw [integral_add hj he,integral_const_mul] at hc
  exact hc.trans (add_le_add_right (env_mass z.length (by positivity)) _)

theorem mass (d : Built g c A I₀) :
    ∃ a > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → ∀ δ,
      a*h ≤ sqMass g.Ω (psi d h I δ) := by
  obtain ⟨a,ha,hb⟩ := CylSize.lower d
  obtain ⟨C,hC,hc⟩ := CylSize.uniform d
  have hl := d.geo.length
  have ht : Tendsto (fun h : ℝ => C^2 * (3*√h) * volumeFactor) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((CylFlat.sqrt_lim.const_mul 3).const_mul (C^2)).mul_const volumeFactor)
  refine ⟨a/4*g.ell,by positivity,?_⟩
  filter_upwards [hb,hc,ht.eventually (gt_mem_nhds (half_pos ha))] with h hm hu hs I n z δ
  have hw := comparison z (hu _ _ z.toPath) δ
  have hm' := hm 1 I n z δ
  have hh := z.pos
  have he := mul_le_mul_of_nonneg_right (show C^2*(3*√h)*volumeFactor ≤ a/2 from le_of_lt hs)
    z.length.le
  rw [identity z,show a/4*g.ell*h = h^2*(a/4*(g.ell/h)) by field_simp]
  exact mul_le_mul_of_nonneg_left (by linarith only [hw,hm',he]) (sq_nonneg h)

end Tangential.WaveQuasi
