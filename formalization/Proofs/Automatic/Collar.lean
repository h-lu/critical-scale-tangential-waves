module
public import Proofs.Automatic.Maximum

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Barrier
variable {S : Set Pt} {f : Field}

/-- The fixed defining function permits a collar argument without
assuming any extra compatibility for p or q at the boundary. -/
structure Collar (S : Set Pt) where
  dom : Domain S
  f : Field
  sign : Sign S f
  inside : ∀ z, z ∈ S ↔ f z < 0
  defines : ∀ x ∈ frontier S, Defines S x f
  c : ℝ
  pos : 0 < c
  gap : ∀ x ∈ closure S, c ≤ -f x + gradSq f x
  B : ℝ
  large : 1 ≤ B
  lap_bound : ∀ x ∈ S, |Tangential.lap f x| ≤ B
  lip : ∀ x ∈ closure S, ∀ y, dist y x ≤ 1 → f y - f x ≤ B * dist y x

lemma collar_exists (d : Domain S) : Nonempty (Collar S) := by
  obtain ⟨f,hs,hi,hd⟩ := d.definer
  obtain ⟨c,hc,hg⟩ := d.wall_separation hs hd hs.smooth.continuous.neg.continuousOn
    (fun _ hx => neg_pos.mpr ((hi _).mp hx))
  obtain ⟨B,hB⟩ := bound_lap d hs.smooth.contDiffOn
  obtain ⟨R,hR⟩ := d.compact.isBounded.subset_closedBall (0:Pt)
  obtain ⟨K,hK⟩ := hs.smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0:Pt) (R+1)) (isCompact_closedBall _ _)
  refine ⟨d,f,hs,hi,hd,c,hc,hg,max 1 (max B K),le_max_left ..,
    fun x hx => (hB x hx).trans ((le_max_left ..).trans (le_max_right ..)),?_⟩
  intro x hx y hy
  have h₁ := Metric.mem_closedBall.mp (hR hx)
  have h₂ : dist y 0 ≤ R+1 := by linarith only [h₁,hy,dist_triangle y x 0]
  have he := hK.dist_le_mul y (Metric.mem_closedBall.mpr h₂) x
    (Metric.mem_closedBall.mpr (h₁.trans (le_add_of_nonneg_right zero_le_one)))
  rw [Real.dist_eq] at he
  exact ((le_abs_self _).trans he).trans (mul_le_mul_of_nonneg_right
    ((le_max_right ..).trans (le_max_right ..)) dist_nonneg)

namespace Collar
variable (b : Collar S)

def k := 2/b.c
def width := min 1 (1/(4*b.k))
def small := min 1 (b.c/(5*b.B))

lemma kp : 0 < b.k := div_pos (by norm_num) b.pos
lemma wp : 0 < b.width := lt_min one_pos (div_pos one_pos (mul_pos (by norm_num) b.kp))
lemma bp : 0 < b.B := one_pos.trans_le b.large
lemma sp : 0 < b.small := lt_min one_pos (div_pos b.pos (mul_pos (by norm_num) b.bp))

def curve (r u : ℝ) := b.k*(r*u-u^2)
def tilt (r : ℝ) : Field := (r^2)⁻¹ • (b.curve r ∘ b.f)

lemma curve_der (r t : ℝ) : HasDerivAt (b.curve r) (b.k*(r-2*t)) t := by
  simpa [curve] using! ((((hasDerivAt_id' t).const_mul r).sub (hasDerivAt_pow 2 t)).const_mul b.k)

lemma tilt_reg (r : ℝ) : ContDiff ℝ ∞ (b.tilt r) := by
  have hh : ContDiff ℝ ∞ (b.curve r) := by unfold curve; fun_prop
  exact (hh.comp b.sign.smooth).const_smul (r^2)⁻¹

lemma tilt_lap (r : ℝ) (x : Pt) :
    lap (b.tilt r) x = (r^2)⁻¹ * (b.k*(-2) * gradSq b.f x +
      b.k*(r - 2*b.f x)*lap b.f x) := by
  have hd (t : ℝ) : HasDerivAt (fun y => b.k*(r-2*y)) (b.k*(-2)) t := by
    simpa using! ((((hasDerivAt_id' t).const_mul 2).const_sub r).const_mul b.k)
  rw [tilt,lap_smul,Pi.smul_apply,smul_eq_mul,lap_comp (c2 b.sign.smooth).contDiffAt
    (b.curve_der r) hd]

end Collar

end Tangential.Wall.Automatic
