module
public import Proofs.Spectral.Endpoint

/-! Normal comparisons for the genuine upper potential. We use an
auxiliary angular frequency 5, so all retained modes are constant
in angle. No angular assumption is made on the even tests here. -/
@[expose] public noncomputable section
namespace Tangential.Spectral
open Certificate PeriodLaw Rect Galerkin Set Real

def base := tau/5
lemma base_pos : 0 < base := by unfold base tau; positivity

variable {V : Line} {d : ℝ}

lemma outside (hv : IsUpper V) (hd : d ≤ 4) :
    Exterior V (liftLine X₀) d base base := by
  intro p hp h
  have hx : 9 < |p.1| := lt_of_not_ge fun hn => h ((central_mem _).mpr ⟨hn,hp⟩)
  rw [← normal_phys 1,physical_zero _ _ _ hx]
  linarith only [hx,hd,hv.above p.1]

lemma profile_le (hv : IsUpper V) {z : ℝ} (hd : d + 1/100000 ≤ z)
    (x : Pt) (hx : x ∈ sqr) :
    profile (center ng nl) x - z ≤ potential V (liftLine X₀) 5 x - d := by
  rw [profile,potential,← normal_phys 5,pull_phys (by norm_num) hx]
  linarith only [hd,(abs_le.mp (Upper.approx hv hx.1)).2]

lemma second_bound (hv : IsUpper V) : Second V base (liftLine X₀) (34/10) := by
  have h := normal_dom hv base_pos
  exact upper_test.second (by norm_num : (0:ℝ)<5) base_pos le_rfl hv.continuous hv.even
    h.smooth.continuous ⟨_,normal_bound⟩ h.period h.normal h.axial (outside hv (by norm_num))
    le_rfl (profile_le hv (by norm_num))

lemma first_bound (hv : IsUpper V) {f : Field} (hf : Domain V base f) :
    (-28/10)*N base f^2 ≤ pair (some base) f (linearized V (liftLine X₀) f) := by
  have h := normal_dom hv base_pos
  have hk : (0:ℝ) < 5 := by norm_num
  have hu := h.smooth.continuous
  have hm := lower_test.compare (smooth_pull hf.smooth 5) (lower_zero _)
    (cont_potential hv.continuous hu 5) le_rfl (profile_le hv (d:=-28/10) (by norm_num))
  have hr := exterior_bound hf base_pos (show tau/5 ≤ base from le_rfl) hv.continuous hu
    ⟨_,normal_bound⟩ h.period (outside hv (by norm_num : (-28:ℝ)/10 ≤ 4))
  rw [central_integral (cont_dens hv.continuous hu hf.smooth _) (dens_even hv.even h.normal hf _)
    (dens_evenZ _ h.axial hf _) hk,pull_Q hf.smooth hv.continuous hu hk] at hr
  exact sub_nonneg.mp ((mul_nonneg (by positivity) hm).trans hr)

lemma confines (hv : IsUpper V) : Confines (V-X₀) := by
  have h := normal_dom hv base_pos
  exact ⟨hv.continuous.sub (show Continuous X₀ from
    h.smooth.continuous.comp (continuous_id.prodMk (continuous_const (y:=(0:ℝ))))),
    fun x => by rw [Pi.sub_apply,Pi.sub_apply,hv.even,show X₀ (-x) = X₀ x from h.normal x 0],
    7,fun x => by
      rw [Pi.sub_apply]
      have hh : |X₀ x| ≤ 34/10 := normal_bound (x,0) trivial
      linarith [(abs_le.mp hh).2,hv.above x,abs_nonneg x]⟩

end Tangential.Spectral
