module
public import Proofs.ThreeModes.Combination

/-! Control of polynomial losses by an arbitrarily small increase of the exponential rate. -/
@[expose] public noncomputable section
namespace Tangential.ThreeModes
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall ModeSize ForcedPeak Reflection MomentSize
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a B C d D M L K k r δ : ℝ}
  {u v f V R : Field} {p q x : Pt} {H : Steps} {U F : Solutions}

variable {S : Wall.System g h u} {r : S.Resolution}
  {i : Fin 3 → ℕ} {w : Fin 3 → Field} {z : Fin 3 → ℝ} {ξ : Line} {y : ℝ}


def weight (g : Geometry) (D : ℝ) := D*(√(volume.real g.Ω)+1)

def Cheap (D δ h : ℝ) := 3*(D/h)*exp (-δ/h) ≤ h

lemma cheap (hD : 0 < D) (hδ : 0 < δ) : ∀ᶠ h in 𝓝[>] (0:ℝ), Cheap D δ h := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hδ)
  filter_upwards [Wall.Jet.small_one,ht.eventually (ge_mem_nhds
    (show 0 < δ^2/(3*D) by positivity))] with h hh he
  have hp := hh.1
  change (δ*h⁻¹)^2 * exp (-(δ*h⁻¹)) ≤ δ^2/(3*D) at he
  rw [← div_eq_mul_inv,← neg_div] at he
  unfold Cheap
  field_simp at he ⊢
  linarith only [he]

lemma absorb (hc : Cheap D δ h)
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) {w : Fin 3 → ℝ}
    (hb : ∀ j, |w j| ≤ s*(D/h)*exp (-δ/h)*r) :
    |∑ j, w j| ≤ s * (h*r) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hb j).trans ?_)
  rw [Fin.sum_univ_three]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hs) hr]

namespace Packet
variable {l : Fin 3 → ℝ} (e : Packet g h u l w)
include e

lemma amplitude (hg : g.Admissible) (hh : 0 < h)
    (hs : ∀ j, h*g.supNorm (w j) ≤ D) (z : Fin 3 → ℝ) (j : Fin 3) :
    |z j| * g.supNorm (w j) ≤ g.supNorm (lin w z) * (weight g D/h) := by
  have hp := sup_pos hg (e.regular j) (nonzero_of_pos (e.modes j).2.2.2.1)
  have hb := (e.coeff z j).trans (mass_upper hg (reg e.regular z))
  rw [← mul_div_assoc,le_div_iff₀ hh,mul_assoc,mul_comm _ h,weight]
  exact (mul_le_mul (le_refl |z j|) (hs j) (by positivity) (abs_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right hb ((by positivity : 0 ≤ h*g.supNorm (w j)).trans
      (hs j))).trans_eq (by ring))

lemma control (hg : g.Admissible) (hh : 0 < h)
    (hs : ∀ j, h*g.supNorm (w j) ≤ D) (hδ : Cheap (weight g D) δ h)
    (z : Fin 3 → ℝ) (hz : z ≠ 0) {v : Fin 3 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ j, |v j| ≤ g.supNorm (w j)*exp (-δ/h)*r) :
    |∑ j, z j * v j| ≤ g.supNorm (lin w z)*(h*r) := by
  have hp := sup_pos hg (reg e.regular z) (e.nonzero _ hz)
  apply absorb hδ hp.le hr
  intro j
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (e.amplitude hg hh hs z j) (exp_pos _).le) hr

end Packet

end Tangential.ThreeModes
