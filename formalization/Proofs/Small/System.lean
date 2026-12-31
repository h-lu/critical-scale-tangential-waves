module
public import Proofs.Small.Sector

/-! Bordered system for the simultaneous correction of X, Y and
the frequency square. The norm is the maximum on the three entries. -/
@[expose] public noncomputable section
namespace Tangential.Small
open Galerkin Certificate.Chart
open scoped RealInnerProductSpace
abbrev Triple := Space × Space × ℝ

variable {c : Cells} {b : Frame c tau} {t u : ℝ} {x y : Triple}

def good (b : Frame c tau) : Submodule ℝ Triple :=
  (sector b 1).prod ((sector b (-1)).prod ⊤)

lemma mem_good : x ∈ good b ↔ x.1 ∈ sector b 1 ∧ x.2.1 ∈ sector b (-1) :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,Submodule.mem_top⟩⟩

lemma closed_good (b : Frame c tau) : IsClosed (good b : Set Triple) := by
  rw [show (good b : Set Triple) = (sector b 1 : Set Space) ×ˢ
      ((sector b (-1) : Set Space) ×ˢ (Set.univ : Set ℝ)) from rfl]
  exact (closed_sector b _).prod ((closed_sector b _).prod isClosed_univ)

lemma tri_le {m : ℝ} : ‖x‖ ≤ m ↔ ‖x.1‖ ≤ m ∧ ‖x.2.1‖ ≤ m ∧ |x.2.2| ≤ m := by
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,max_le_iff,max_le_iff]

lemma tri_norm (x : Triple) : ‖x.1‖ ≤ ‖x‖ ∧ ‖x.2.1‖ ≤ ‖x‖ ∧ |x.2.2| ≤ ‖x‖ :=
  tri_le.mp le_rfl

variable (b) (t)

def lin₁ (x : Triple) := curP b t x.1 - (2*t) • b.prod (Y b t) x.2.1 +
  x.2.2 • b.angularOp (X b t)
def lin₂ (x : Triple) := curP b t x.2.1 - (2:ℝ) • b.prod (Y b t) x.1 +
  x.2.2 • b.angularOp (Y b t)
def linear (x : Triple) : Triple :=
  (lin₁ b t x,lin₂ b t x,⟪b.R x.2.1,b.R (G b)⟫)

def diag (x : Triple) : Triple :=
  (mainOp b (chart.freq t) x.1,mainOp b (chart.freq t) x.2.1,x.2.2)

def baseErr : Triple := (error b false t,error b true t,0)

def nonlin (x : Triple) : Triple :=
  (-b.prod x.1 x.1 - t • b.prod x.2.1 x.2.1 + x.2.2 • b.angularOp x.1,
   (-2:ℝ) • b.prod x.1 x.2.1 + x.2.2 • b.angularOp x.2.1,0)

def rhs (x : Triple) := -(baseErr b t + nonlin b t x)

lemma linear_mem (hx : x ∈ good b) : linear b t x ∈ good b := by
  obtain ⟨h₁,h₂⟩ := mem_good.mp hx
  have hh := mulY (u:=t) h₂
  rw [neg_neg] at hh
  exact mem_good.mpr ⟨(sector b 1).add_mem ((sector b 1).sub_mem (curP_mem h₁)
    ((sector b 1).smul_mem _ hh)) ((sector b 1).smul_mem _ (K_mem (X_mem b t))),
    (sector b (-1)).add_mem ((sector b (-1)).sub_mem (curP_mem h₂)
      ((sector b (-1)).smul_mem _ (mulY h₁))) ((sector b (-1)).smul_mem _ (K_mem (Y_mem b t)))⟩

lemma base_mem : baseErr b t ∈ good b := by
  apply mem_good.mpr
  change error b false t ∈ _ ∧ error b true t ∈ _
  rw [errorX,errorY]
  have hh := mulY (u:=t) (Y_mem b t)
  rw [neg_neg] at hh
  exact ⟨(sector b 1).sub_mem ((sector b 1).sub_mem (main_mem _ (X_mem b t))
    (mulX (X_mem b t))) ((sector b 1).smul_mem _ hh),curP_mem (Y_mem b t)⟩

lemma nonlin_mem (hx : x ∈ good b) : nonlin b t x ∈ good b := by
  obtain ⟨h₁,h₂⟩ := mem_good.mp hx
  have hu := mul_mem h₁ h₁
  have hv := mul_mem h₂ h₂
  have hw := mul_mem h₁ h₂
  rw [one_mul] at hu hw
  rw [neg_mul_neg,one_mul] at hv
  exact mem_good.mpr ⟨(sector b 1).add_mem ((sector b 1).sub_mem
    ((sector b 1).neg_mem hu) ((sector b 1).smul_mem _ hv)) ((sector b 1).smul_mem _ (K_mem h₁)),
    (sector b (-1)).add_mem ((sector b (-1)).smul_mem _ hw)
      ((sector b (-1)).smul_mem _ (K_mem h₂))⟩

lemma rhs_mem (hx : x ∈ good b) : rhs b t x ∈ good b :=
  (good b).neg_mem ((good b).add_mem (base_mem b t) (nonlin_mem b t hx))

lemma rhs_zero (x : Triple) : (rhs b t x).2.2 = 0 := by simp [rhs,baseErr,nonlin]

lemma linear_sub (x y : Triple) : linear b t (x-y) = linear b t x - linear b t y := by
  simp only [linear,lin₁,lin₂,Prod.fst_sub,Prod.snd_sub,map_sub,inner_sub_left,smul_sub,sub_smul,
    Prod.mk_sub_mk]
  congr 2 <;> abel

lemma base_le (h : t ∈ seg) : ‖baseErr b t‖ ≤ 3/10^6 :=
  tri_le.mpr ⟨error_bound b false h,error_bound b true h,by simp [baseErr]; norm_num⟩

lemma base_lip {u : ℝ} (ht : t ∈ seg) (hu : u ∈ seg) :
    ‖baseErr b t-baseErr b u‖ ≤ 1/10^4*|t-u| :=
  tri_le.mpr ⟨error_lip b false ht hu,error_lip b true ht hu,
    by simp only [baseErr,Prod.snd_sub,sub_zero,abs_zero]; positivity⟩

end Tangential.Small
