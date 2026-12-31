module
public import Proofs.PowerWindow.Estimate

/-! A cutoff on a scaled interval with uniform first and second derivative bounds. -/
@[expose] public noncomputable section
namespace Tangential.PowerWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm TubeMeasure ModeScale
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

structure Guard (ρ T M : ℝ) (q : Line) : Prop where
  reg : compactLine q
  bound : ∀ z, |q z| ≤ 1
  first : ∀ z, |deriv q z| ≤ M/T
  second : ∀ z, |deriv (deriv q) z| ≤ M/T
  one : ∀ z, |z| ≤ ρ*T/4 → q z = 1
  off : ∀ z ∉ span ρ T, q =ᶠ[𝓝 z] 0

def mask (ρ T : ℝ) : Line := fun z => patch 1 ((ρ*T)⁻¹*z)

lemma patch_bound (z : ℝ) : |patch 1 z| ≤ 1 := by
  have h (t : ℝ) : ramp 1 t ∈ Icc (0:ℝ) 1 :=
    ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  rw [patch,abs_le]
  constructor <;> linarith [(h z).1,(h z).2,(h (z+1)).1,(h (z+1)).2]

lemma mask_der (ρ T z : ℝ) :
    deriv (mask ρ T) z = deriv (patch 1) ((ρ*T)⁻¹*z) * (ρ*T)⁻¹ := by
  unfold mask
  rw [deriv_comp_mul_left,smul_eq_mul,mul_comm]

lemma mask_second (ρ T z : ℝ) :
    deriv (deriv (mask ρ T)) z = deriv (deriv (patch 1)) ((ρ*T)⁻¹*z) * (ρ*T)⁻¹ * (ρ*T)⁻¹ := by
  rw [funext (mask_der ρ T)]
  have ht : ContDiff ℝ ∞ (deriv (patch 1)) := (patch_reg _).deriv'
  have h := ((((ht.differentiable (by simp)) ((ρ*T)⁻¹*z)).hasDerivAt.comp z
    ((hasDerivAt_id' _).const_mul (ρ*T)⁻¹)).mul_const (ρ*T)⁻¹).deriv
  rw [mul_one] at h
  exact h

lemma mask_off (hρ : 0 < ρ) (hT : 0 < T) (z : ℝ) (hz : z ∉ span ρ T) :
    mask ρ T =ᶠ[𝓝 z] 0 := by
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hz] with t ht
  have he : (ρ*T)⁻¹*t ∉ Ioc (-1) 1 := by
    intro he
    have ha := abs_le.mpr (Ioc_subset_Icc_self he)
    rw [abs_mul,abs_of_pos (by positivity : 0 < (ρ*T)⁻¹),inv_mul_le_iff₀
      (mul_pos hρ hT),mul_one] at ha
    exact ht (abs_le.mp ha)
  exact (patch_zero one_pos he).self_of_nhds

lemma guards (hρ : 0 < ρ) : ∃ M > 0, ∀ T ≥ 1, Guard ρ T M (mask ρ T) := by
  have hp : compactLine (patch 1) := ⟨patch_reg _,patch_compact one_pos⟩
  obtain ⟨B,hb⟩ := hp.der.2.exists_bound_of_continuous hp.der.1.continuous
  obtain ⟨C,hc⟩ := hp.der.der.2.exists_bound_of_continuous hp.der.der.1.continuous
  simp only [Real.norm_eq_abs] at hb hc
  let M := |B|/ρ+|C|/ρ^2+1
  refine ⟨M,by unfold M; positivity,fun T hT => ?_⟩
  have ht := zero_lt_one.trans_le hT
  refine ⟨⟨(patch_reg _).comp (contDiff_const.mul contDiff_id),
    HasCompactSupport.intro isCompact_Icc (fun _ h => (mask_off hρ ht _ h).self_of_nhds)⟩,
    fun _ => patch_bound _,fun z => ?_,fun z => ?_,fun z hz => ?_,mask_off hρ ht⟩
  · rw [mask_der,abs_mul,abs_of_pos (by positivity : 0 < (ρ*T)⁻¹)]
    refine (mul_le_mul_of_nonneg_right ((hb _).trans (le_abs_self _)) (by positivity)).trans ?_
    rw [← div_eq_mul_inv,← div_div]
    exact div_le_div_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right one_pos.le)) ht.le
  · rw [mask_second,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (ρ*T)⁻¹)]
    calc
      _ ≤ |C| * (ρ*T)⁻¹ * (ρ*T)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((hc _).trans (le_abs_self _)) (by positivity)) (by positivity)
      _ = |C| / ρ^2 / T / T := by field_simp
      _ ≤ M / T := div_le_div_of_nonneg_right ((div_le_self (by positivity) hT).trans
        ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right zero_le_one))) ht.le
  apply SectionCut.patch_full one_pos
  rw [abs_mul,abs_of_pos (by positivity : 0 < (ρ*T)⁻¹),inv_mul_le_iff₀ (mul_pos hρ ht)]
  exact hz.trans_eq (by ring)

end Tangential.PowerWindow
