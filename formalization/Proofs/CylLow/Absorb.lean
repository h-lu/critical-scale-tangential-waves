module
public import Proofs.CylLow.Span

/-! Absorption outside a fixed normal strip bounds the total mass of low modes. -/
@[expose] public noncomputable section
namespace Tangential.CylLow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Galerkin CylForm CylStrip CylPath CylColumns CylSize CylReturn

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {M V f u : Field} {B C D T L l e : ℝ} {S : System c T M V} {X Y : H T}


def factor (a L : ℝ) := (2*L+3)*4*exp ((2*L+3)/a)

lemma factor_pos (_ha : 0 < a) (hl : 0 < L) : 0 < factor a L := by unfold factor; positivity

lemma density_bound (S : System c T M V) (v : Jet) (p : Pt) :
    S.Z p * v.1 p^2 ≤ S.density v v p := by
  have hm := S.pos p
  rw [System.density]
  linarith only [mul_nonneg hm.le (sq_nonneg (v.2.1 p)),
    mul_nonneg (inv_pos.mpr hm).le (sq_nonneg (v.2.2 p))]

namespace Control
variable (ctl : Control S a L C)
include ctl

lemma absorb (ha : 0 < a) (hl : 0 < L) (v : Jet) (hv : ∀ p, |v.1 p| ≤ 2) (p : Pt) :
    (1+L)*(M p*v.1 p^2)+v.1 p^2 ≤ S.density v v p + factor a L*envelope p.1 := by
  have hm := mul_le_mul_of_nonneg_right (ctl.met p).2 (sq_nonneg (v.1 p))
  have hn := mul_le_mul_of_nonneg_left hm (show 0 ≤ 1+L by positivity)
  have ht : (1+L)*(M p*v.1 p^2)+v.1 p^2 ≤ (2*L+3)*v.1 p^2 := by linarith only [hn]
  by_cases hs : 2*L+3 ≤ a*|p.1|
  · refine ht.trans ((mul_le_mul_of_nonneg_right (by linarith only [hs,ctl.conf p] :
      2*L+3 ≤ S.Z p) (sq_nonneg _)).trans ((density_bound ..).trans
        (le_add_of_nonneg_right (mul_pos (factor_pos ha hl) (env_pos _)).le)))
  have hp := (not_le.mp hs)
  have he : 1 ≤ exp ((2*L+3)/a) * envelope p.1 := by
    rw [envelope,← exp_add,Real.one_le_exp_iff]
    linarith only [(lt_div_iff₀' ha).mpr hp]
  have hz : 0 ≤ S.density v v p := (mul_nonneg (zero_le_one.trans (S.positive p))
    (sq_nonneg _)).trans (density_bound S v p)
  refine ht.trans ((mul_le_mul_of_nonneg_left
    (show v.1 p^2 ≤ 4 from (sq_le_sq.mpr ((hv p).trans (le_abs_self _))).trans (by norm_num))
      (by positivity)).trans ((le_mul_of_one_le_right (by positivity) he).trans ?_))
  rw [factor,mul_assoc ((2*L+3)*4)]
  exact le_add_of_nonneg_left hz

lemma total (ha : 0 < a) (hl : 0 < L) {v : Jet} (hv : CellForm (some T) v)
    (hb : ∀ p, |v.1 p| ≤ 2) (hq : CylForm.form T M V v ≤ CylForm.mass T M v) :
    sqMass (slab T) v.1 ≤ factor a L * volumeFactor * T := by
  have hi : IntegrableOn (fun p => M p * v.1 p^2) (region (some T)) := by
    exact ((S.den_l2 hv.l2).integrable_mul hv.l2).congr (Eventually.of_forall fun p => by
      simp only [Pi.mul_apply,mul_assoc,← sq])
  have he := integral_mono ((hi.const_mul (1+L)).add hv.l2.integrable_sq)
    ((S.integrable hv hv).add (env_slab (factor a L) T)) (ctl.absorb ha hl v hb)
  rw [integral_add' (hi.const_mul _) hv.l2.integrable_sq,integral_const_mul,
    integral_add' (S.integrable hv hv) (env_slab ..)] at he
  change (1+L)*CylForm.mass T M v + sqMass (slab T) v.1 ≤ S.B v v + _ at he
  rw [S.self hv,ctl.shift] at he
  linarith only [hq,he,env_mass S.frame.pos (factor_pos ha hl).le]

lemma comparison (hf : L2Cell (some T) f) : ‖S.J f‖^2 ≤ 2*sqMass (slab T) f := by
  rw [CylQuasi.norm S hf,pair,sqMass,← integral_const_mul]
  refine integral_mono ((S.den_l2 hf).integrable_mul hf) (hf.integrable_sq.const_mul _) ?_
  intro p
  simp only [Pi.mul_apply,mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (ctl.met p).2 (sq_nonneg _)

end Control

end Tangential.CylLow
