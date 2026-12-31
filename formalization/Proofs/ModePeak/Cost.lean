module
public import Proofs.ModePeak.Confinement

/-! Distance from a marked lift in a monotone tangential coordinate. -/
@[expose] public noncomputable section
namespace Tangential.ModePeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource ReflectLift ModeDecay ModeBounds
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a b K y s M L N d : ℝ} {f r R V : Field} {p z : Pt}
  {w : Deformation.Double}

variable {T : Line} {m t : ℝ}

structure Scale (T : Line) (L : ℝ) : Prop where
  cont : Continuous T
  mono : Monotone T
  lip : ∀ y z, |T y - T z| ≤ L * |y-z|

def cost (T : Line) (m y : ℝ) := |T y-T m|
def arc (g : Geometry) (m : ℝ) := Icc (m-g.ell) (m+g.ell)
def core (g : Geometry) (h : ℝ) := {s : ℝ | |h*s| ≤ g.r₀/2}

lemma Scale.bound (u : Scale T L) (hL : 0 < L) (hy : y ∈ arc g m) :
    cost T m y ≤ L*g.ell :=
  (u.lip y m).trans (mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩) hL.le)

lemma Scale.change (u : Scale T L) (m y z : ℝ) :
    cost T m y - cost T m z ≤ L*|y-z| := by
  apply (abs_sub_abs_le_abs_sub (T y - T m) (T z - T m)).trans
  rw [sub_sub_sub_cancel_right]
  exact u.lip _ _

lemma Scale.reduce (u : Scale T L) (hg : g.Admissible) (m y : ℝ) :
    ∃ z ∈ arc g m, SameAngle g.ell y z ∧ cost T m z ≤ cost T m y := by
  by_cases hy : y ∈ arc g m
  · exact ⟨y,hy,⟨0,by simp⟩,le_rfl⟩
  have h₀ := hg.length
  rcases not_and_or.mp hy with h|h
  · obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ioc h₀ y (m-g.ell)
    rw [sub_add_cancel,zsmul_eq_mul] at hk
    let z := y-k*g.ell
    have hz : z ≤ m := hk.2
    have he : y ≤ z := (not_le.mp h).le.trans hk.1.le
    refine ⟨z,⟨hk.1.le,hz.trans (le_add_of_nonneg_right h₀.le)⟩,⟨k,by unfold z; ring⟩,?_⟩
    rw [cost,cost,abs_of_nonpos (sub_nonpos.mpr (u.mono hz)),
      abs_of_nonpos (sub_nonpos.mpr (u.mono (he.trans hz)))]
    exact neg_le_neg (sub_le_sub (u.mono he) le_rfl)
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico h₀ y m
  rw [zsmul_eq_mul] at hk
  let z := y-k*g.ell
  have hz : m ≤ z := hk.1
  have he : z ≤ y := hk.2.le.trans (not_le.mp h).le
  refine ⟨z,⟨(sub_le_self _ h₀.le).trans hz,hk.2.le⟩,⟨k,by unfold z; ring⟩,?_⟩
  rw [cost,cost,abs_of_nonneg (sub_nonneg.mpr (u.mono hz)),
    abs_of_nonneg (sub_nonneg.mpr (u.mono (hz.trans he)))]
  exact sub_le_sub (u.mono he) le_rfl

lemma compact_core (g : Geometry) (hh : 0 < h) : IsCompact (core g h) := by
  have he : core g h = Icc (-(g.r₀/2/h)) (g.r₀/2/h) := by
    ext s
    change |h*s| ≤ g.r₀/2 ↔ _
    rw [mem_Icc,← abs_le,le_div_iff₀ hh,abs_mul,abs_of_pos hh,mul_comm h]
  rw [he]; exact isCompact_Icc

lemma core_mem (hg : g.Admissible) (hs : s ∈ core g h) (y : ℝ) : (y,s) ∈ cover g h :=
  lt_of_le_of_lt (show |h*s| ≤ g.r₀/2 from hs) (half_lt_self hg.tubular.1)

end Tangential.ModePeak
