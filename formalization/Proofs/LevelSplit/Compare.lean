module
public import Proofs.LevelSplit.Block

/-! Two one-sided variational comparisons with no restriction on the level number. -/
@[expose] public noncomputable section
namespace Tangential.LevelSplit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h η a : ℝ} {u R : Field} {w : Double} {v t : Jet} {n : ℕ}

def Trials (g : Geometry) (h : ℝ) (u R : Field) (a : ℝ) (i : ℕ) :=
  Directions ℝ (fun v => Pure g h R v ∧ g.BelowLevel h u a v) i

def duplicate : Jet →ₗ[ℝ] Double := LinearMap.id.prod LinearMap.id

lemma promote (hD : Pure g h R v) (hv : g.BelowLevel h u a v) (η : ℝ) :
    Pass g h u R η a (duplicate v) := by
  change Pass g h u R η a (v,v)
  have he (x : ℝ) : mean η x x = x := by unfold mean; ring
  refine ⟨hD,?_,?_⟩
  · simpa only [Geometry.reflectedMass,he] using hv.2.1
  · simpa only [Geometry.reflectedMass,Geometry.reflectedForm,he] using hv.2.2

lemma raise (hd : Trials g h u R a (n+1)) (η : ℝ) : a ∈ cuts g h u R n η := by
  obtain ⟨f,hf⟩ := hd
  refine ⟨fun i => duplicate (f i),fun z hz => ?_⟩
  obtain ⟨hp,hv⟩ := hf z hz
  simpa only [map_sum,map_smul] using promote hp hv η

variable (b : Family g h u R)
include b

lemma upper (hd : Trials g h u R a (n+1)) (hη : η ∈ Icc (0:ℝ) 1) :
    g.reflectedLevel h u R η (n+1) ≤ a :=
  csInf_le (b.bounded hη) (raise hd η)

lemma transfer (hp : AntiNonneg g h u R) (hη : η ∈ Icc (0:ℝ) 1)
    (ha : a ≤ 0) (hf : g.reflectedLevel h u R η (n+1) < a) :
    g.eigenvalue h u (n+1) < a := by
  obtain ⟨f,hf⟩ := b.enters (n:=n) hη hf
  rw [b.r.level]
  apply (b.r.below_iff n).mp
  refine ⟨fun i => DeformGap.averageMap η (f i),fun z hz => ?_⟩
  simpa only [map_sum,map_smul] using average_pass b hp hη ha (hf z hz)

lemma lower (hp : AntiNonneg g h u R) (hη : η ∈ Icc (0:ℝ) 1) :
    min (g.eigenvalue h u (n+1)) 0 ≤ g.reflectedLevel h u R η (n+1) :=
  le_of_not_gt fun hn => not_lt.mpr (min_le_left _ _) (transfer b hp hη (min_le_right _ _) hn)

lemma sandwich (hp : AntiNonneg g h u R) (hi : 1 ≤ n)
    (he : 0 < a) (hl : -a < g.reflectedLevel h u R 1 n)
    (hd : Trials g h u R (a/2) n) (hη : η ∈ Icc (0:ℝ) 1) :
    |g.reflectedLevel h u R η n| < a := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hi).elim
  | succ n =>
    rw [b.endpoint n] at hl
    exact abs_lt.mpr ⟨(lt_min hl (neg_neg_of_pos he)).trans_le (lower b hp hη),
      (upper b hd hη).trans_lt (half_lt_self he)⟩

end Tangential.LevelSplit
