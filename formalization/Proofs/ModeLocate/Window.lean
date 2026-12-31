module
public import Proofs.ModeReverse.Growth

/-! Weighted bounds along frequently occurring positions of the marked point. -/
@[expose] public noncomputable section
namespace Tangential.ModeLocate
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModePeak ModeWindow ModeWeight ModeCompact ModeScale
open Wall.Blowup

variable {g : Geometry} {c : Cells} {h a b₀ ρ y s t L η : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {T : ℕ → Line} {σ : Line}
  {H M D : Steps} {Q : ℕ → Pt} {U V F : Solutions} {f W R : Field} {p : Pt}

def displacement (H M : Steps) (Q : ℕ → Pt) : Steps := fun n => (M n-base Q n)/H n

def increment (H : Steps) (Q : ℕ → Pt) (T : ℕ → Line) (t : ℝ) : Steps :=
  fun n => (T n (base Q n + H n*t) - T n (base Q n))/H n

def change (H M : Steps) (Q : ℕ → Pt) (T : ℕ → Line) (t : ℝ) : Steps :=
  fun n => (cost (T n) (M n) (base Q n + H n*t) - cost (T n) (M n) (base Q n))/H n

structure Window (P : Wall.Layer.Patch g) (H : Steps) (U V : Solutions)
    {L : ℝ} (b : ModePeak.Bounds L) (T : ℕ → Line) (M : Steps) (Q : ℕ → Pt)
    (ρ a : ℝ) (f : Field) : Prop where
  peaks : Peaks g H U V b T M Q
  pos : ∀ n, 0 < H n
  small : Tendsto H atTop (𝓝[>] 0)
  unit : 0 < ρ
  rate : 0 < a
  first : First (ModeWindow.normalized P H U Q) f
  inc : ∀ t, Tendsto (increment H Q T t) atTop (𝓝 (ρ*a*t))

namespace Window
variable (e : Window P H U V b T M Q ρ a f)
include e

lemma bound (p : Pt) (hd : Tendsto D atTop (𝓝 t))
    (hc : ∃ᶠ n in atTop, change H M Q T (ρ⁻¹*p.2) n ≤ D n) :
    |dilate f ρ⁻¹ p| ≤ exp (t + (b.a*b.B - b.a*ρ⁻¹*|p.1|)) := by
  let x := contract ρ p
  have hh : Tendsto H atTop (𝓝 0) := e.small.mono_right nhdsWithin_le_nhds
  have ht : Tendsto (fun n => |H n*x.1|) atTop (𝓝 0) := by simpa using (hh.mul_const x.1).abs
  have he := ht.eventually (ge_mem_nhds (half_pos P.geo.tubular.1))
  have eq : b.a*b.B - b.a*ρ⁻¹*|p.1| = b.a*(b.B-|x.1|) := by
    simp only [x,contract,abs_mul,abs_of_pos (inv_pos.mpr e.unit)]
    ring
  rw [eq]
  exact le_of_tendsto_of_tendsto_of_frequently (e.first.value.point x).abs
    ((hd.add_const _).rexp) ((hc.and_eventually he).mono fun n hn =>
      (e.peaks.transfer P n (x:=x) hn.2).trans (exp_le_exp.mpr (add_le_add hn.1 le_rfl)))

lemma scaled (t : ℝ) : Tendsto (increment H Q T (ρ⁻¹*t)) atTop (𝓝 (a*t)) := by
  have h := e.inc (ρ⁻¹*t)
  rwa [show ρ*a*(ρ⁻¹*t) = a*t by field_simp [e.unit.ne']] at h

lemma absolute (p : Pt) :
    |dilate f ρ⁻¹ p| ≤ exp (a*|p.2| + (b.a*b.B - b.a*ρ⁻¹*|p.1|)) := by
  have h := (e.scaled p.2).abs
  rw [abs_mul,abs_of_pos e.rate] at h
  refine e.bound p h (Eventually.frequently (Eventually.of_forall fun n => ?_))
  unfold change cost increment
  rw [abs_div,abs_of_pos (e.pos n)]
  exact div_le_div_of_nonneg_right ((abs_sub_abs_le_abs_sub ..).trans_eq
    (by rw [sub_sub_sub_cancel_right])) (e.pos n).le

end Window

end Tangential.ModeLocate
