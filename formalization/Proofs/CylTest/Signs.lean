module
public import Proofs.CylTest.Matrix

/-! Uniform invertibility of the tested columns from the orientation and the sign of the twist. -/
@[expose] public noncomputable section
namespace Tangential.CylTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize CylReturn CylNear Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e ε : ℝ} {v k : Pt} {φ ψ : Line}
    {q : ℕ → Section d B R} {α : ℝ}

variable (w : Section d B R)


lemma entry_tt : entry w et et = 0 := by
  unfold entry flux col dual F
  rw [← phase_flux w.z.toPath w.δ]
  ring

lemma oriented : entry w er et = -CylSize.W d w.h w.ρ w.I w.δ := by
  unfold entry flux col dual F CylSize.W
  rw [← phase_flux w.z.toPath w.δ]
  ring

lemma negative (x : Pt) : entry w et er x ≤ CylSize.W d w.h w.ρ w.I w.δ x := by
  let M := met d w.h w.ρ x
  have hm : 0 < M := w.b.close.1 x
  have he : entry w et er x = CylSize.W d w.h w.ρ w.I w.δ x +
      twist d w.h w.ρ w.I x.2 * M⁻¹ * (col w et x)^2 := by
    simp only [entry,Pi.sub_apply,Pi.mul_apply,dual,F,Pi.inv_apply,flux,col,
      value_d w.z.toPath w.δ er,CylSize.W,show er.1 = 1 from rfl,mul_one]
    change _ = _ + _ * (met d w.h w.ρ x)⁻¹ * _
    have hn : met d w.h w.ρ x ≠ 0 := hm.ne'
    field_simp
    ring
  rw [he]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (w.twist_sign _) (inv_pos.mpr hm).le) (sq_nonneg _))

lemma phase_zero : obs w et (col w et) = 0 := by
  rw [matrix w (.inr rfl) (.inr rfl),entry_tt,mul_zero]
  exact integral_zero _ _

lemma radial_negative : obs w et (col w er) ≤ -(1/2:ℝ) := by
  refine entry_le w (.inr rfl) (.inl rfl) fun y => ?_
  have hw : Integrable (fun s => CylSize.W d w.h w.ρ w.I w.δ (s,y)) := by
    have hi := (entry_bound w (.inl rfl) (.inr rfl)).slice (entry_cont w er et) y
    rw [oriented] at hi
    exact integrable_neg_iff.mp hi
  exact (integral_mono
    ((entry_bound w (.inr rfl) (.inl rfl)).slice (entry_cont w et er) y) hw
    (fun s => negative w (s,y))).trans (w.area y)

lemma phase_positive : (1/2:ℝ) ≤ obs w er (col w et) := by
  have hc := (entry_cont w er et).neg
  have hb : Bound (B*B+2*B*B) (-entry w er et) := fun x => by
    rw [Pi.neg_apply,abs_neg]
    exact entry_bound w (.inl rfl) (.inr rfl) x
  have hs (t : ℝ) : cut (-entry w er et) t ≤ -(1/2:ℝ) := by
    rw [oriented,neg_neg]
    exact w.area t
  have hu := average_le (period_pos w) hc hb hs w.t
  rw [mul_neg] at hu
  simp only [Pi.neg_apply,integral_neg] at hu
  rw [matrix w (.inl rfl) (.inr rfl)]
  exact neg_le_neg_iff.mp hu

end Tangential.CylTest
