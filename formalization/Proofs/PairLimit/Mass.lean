module
public import Proofs.PairLimit.Select

/-! The first mass stays positive and determines the weighted limit at parameter one. -/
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


lemma left_limit (ht : Tendsto θ atTop (𝓝 η)) :
    Tendsto (fun i => ReflectLevel.left (θ i)) atTop (𝓝 (ReflectLevel.left η)) :=
  ((tendsto_const_nhds (x:=(1:ℝ))).add ht).div_const 2

lemma right_limit (ht : Tendsto θ atTop (𝓝 η)) :
    Tendsto (fun i => ReflectLevel.right (θ i)) atTop (𝓝 (ReflectLevel.right η)) :=
  ((tendsto_const_nhds (x:=(1:ℝ))).sub ht).div_const 2

lemma Limits.head (hl : Limits θ X z x) (ht : Tendsto θ atTop (𝓝 η)) :
    front b x = ReflectLevel.right η • z := by
  apply ext_inner_left ℝ
  intro v
  change (innerSL ℝ v) (front b x) = (innerSL ℝ v) (ReflectLevel.right η • z)
  rw [map_smul]
  have hw := hl.weighted ((innerSL ℝ v).comp (front b))
  have hh := (right_limit ht).mul (hl.weak (innerSL ℝ v))
  simp only [ContinuousLinearMap.comp_apply,innerSL_apply_apply,scaled,map_smul,
    smul_eq_mul] at hw hh
  exact tendsto_nhds_unique hw hh

lemma control (d : Family g h u R) (x : space d.tube) :
    ‖second d.tube x‖^2 ≤ d.ratio * ‖first d.tube x‖^2 := by
  have hx := chosen x
  exact hx.second.mass.le.trans ((d.control hx.domain).trans_eq
    (congrArg (d.ratio * ·) hx.first.mass.symm))

lemma retained (hl : Limits θ V z p) (ht : Tendsto θ atTop (𝓝 η))
    (hθ : ∀ i, θ i ∈ Icc (0:ℝ) 1)
    (hm : ∀ i, UnitMode d.tube d.S (θ i) (A i) (V i)) : 0 < ‖J g.Ω z‖^2 := by
  have h := ((left_limit ht).add ((right_limit ht).const_mul d.ratio)).mul (hl.mass.norm.pow 2)
  have hc : 1 ≤ (ReflectLevel.left η + d.ratio * ReflectLevel.right η) * ‖J g.Ω z‖^2 := by
    apply ge_of_tendsto' h
    intro i
    have he := (PairSpace.square (hθ i) (V i)).symm.trans (hm i).unit
    linarith only [he,mul_le_mul_of_nonneg_left (control d (V i)) (weights (hθ i)).2]
  exact lt_of_le_of_ne (sq_nonneg _) (fun he => by rw [← he,mul_zero] at hc; norm_num at hc)

lemma erase (hl : Limits θ V z p) (ht : Tendsto θ atTop (𝓝 1)) :
    back d.tube p = 0 := by
  have he := hl.head ht
  norm_num [ReflectLevel.right] at he
  have hc := control d p
  change ‖J g.Ω (back d.tube p)‖^2 ≤ d.ratio * ‖J g.Ω (front d.tube p)‖^2 at hc
  rw [he,map_zero,norm_zero] at hc
  apply J_injective d.S.dom.opened
  rw [map_zero,← norm_eq_zero]
  nlinarith

end Tangential.PairLimit
