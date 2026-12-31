module
public import Proofs.PairLimit.Mass

/-! Pass both bilinear forms to the common subsequence by weak testing. -/
@[expose] public noncomputable section
namespace Tangential.PairLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PairSpace PairMode Deformation TubeMeasure Reflection ReflectLevel Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R u : Field} {v w : Double}
  {b : Setup g h R} {n : ℕ}

variable {x y : space b}

variable {S : Wall.System g h u}

variable {d : Family g h u R} {f : Field}

variable {θ A : ℕ → ℝ} {z : graph g.Ω} {X : ℕ → space b}

variable {V : ℕ → space d.tube} {p : space d.tube}


abbrev Form (g : Geometry) := graph g.Ω →L[ℝ] graph g.Ω →L[ℝ] ℝ

def M (g : Geometry) : Form g :=
  ((((innerSL ℝ (E:=H g.Ω)).comp (J g.Ω)).flip).comp (J g.Ω)).flip

def eval (L : Form g) (η : ℝ) (z : graph g.Ω) (x y : space b) :=
  ReflectLevel.left η * L z (front b y) + L (back b x) (back b y)

def combination (L : Form g) (η : ℝ) (x y : space b) :=
  ReflectLevel.left η * L (front b x) (front b y) +
  ReflectLevel.right η * L (back b x) (back b y)

lemma Limits.limit (hl : Limits θ X z x) (ht : Tendsto θ atTop (𝓝 η))
    (L : Form g) (y : space b) :
    Tendsto (fun i => combination L (θ i) (X i) y) atTop (𝓝 (eval L η z x y)) := by
  have hf := (left_limit ht).mul (hl.weak (L.flip (front b y)))
  have hb := hl.weighted ((L.flip (back b y)).comp (back b))
  have hr : Tendsto (fun i => ReflectLevel.right (θ i) * L (back b (X i)) (back b y))
      atTop (𝓝 (L (back b x) (back b y))) := by
    simpa only [scaled,ContinuousLinearMap.comp_apply,map_smul,smul_eq_mul,
      ContinuousLinearMap.flip_apply] using hb
  exact hf.add hr

lemma Limits.equation (hl : Limits θ X z x) (ht : Tendsto θ atTop (𝓝 η))
    (hθ : ∀ i, θ i ∈ Icc (0:ℝ) 1) (ha : Tendsto A atTop (𝓝 a))
    (hm : ∀ i, UnitMode b S (θ i) (A i) (X i)) (y : space b) :
    eval S.B η z x y = (a+S.offset) * eval (M g) η z x y := by
  have he := hl.limit ht S.B y
  have hj := (ha.add_const S.offset).mul (hl.limit ht (M g) y)
  exact tendsto_nhds_unique he (hj.congr' (Eventually.of_forall fun i =>
    ((hm i).eigen y |>.trans (congrArg ((A i+S.offset) * ·) (dot (hθ i) (X i) y))).symm))

end Tangential.PairLimit
