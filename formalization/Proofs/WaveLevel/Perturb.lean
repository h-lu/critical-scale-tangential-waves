module
public import Proofs.SeparatedFull

/-! Uniform perturbation of all one-based physical levels by the corrected potential. -/
@[expose] public noncomputable section
namespace Tangential.WaveLevel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall WaveQuasi GapForm

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {u v f : Field} {U : Wall.System g h u} {V : Wall.System g h v}
  {i j : ℕ} {X Y : graph g.Ω} {F D R : H g.Ω} {e γ ε α β C B K : ℝ}

def Close (g : Geometry) (h : ℝ) (u v : Field) (e : ℝ) :=
  ∀ p ∈ g.Ω, |g.potential h u p - g.potential h v p| ≤ e

lemma Close.symm (he : Close g h u v e) : Close g h v u e := by
  intro p hp
  rw [abs_sub_comm]
  exact he p hp

lemma form_bound (U : Wall.System g h u) (V : Wall.System g h v)
    (he : Close g h u v e) {w : Jet} (hw : HOne g.Ω w) :
    g.Q h u w - g.Q h v w ≤ e * g.mass w := by
  obtain ⟨X,hx⟩ := Wall.encode hw
  rw [← diagonal U hx,← diagonal V hx,expanded,expanded,add_sub_add_left_eq_sub,
    ← inner_sub_left,WaveQuasi.mass_eq hx, sq, ← mul_assoc]
  apply (real_inner_le_norm ..).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hi := (Lp.coeFn_sub ..).trans ((U.coeff (v:=J g.Ω X) EventuallyEq.rfl).sub
    (V.coeff (v:=J g.Ω X) EventuallyEq.rfl))
  filter_upwards [hi,ae_restrict_mem U.dom.opened.measurableSet] with p hp hm
  rw [hp,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (he p hm) (norm_nonneg _)

lemma level_le (U : Wall.System g h u) (V : Wall.System g h v)
    (he : Close g h u v e) (hi : 1 ≤ i) :
    g.eigenvalue h u i ≤ g.eigenvalue h v i + e := by
  obtain ⟨W⟩ := U.resolution
  obtain ⟨Z⟩ := V.resolution
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [W.level,Z.level]
  by_contra! ha
  obtain ⟨b,hb⟩ := (Z.below_iff (a:=W.l i - e) i).mpr (by linarith)
  apply (lt_irrefl (W.l i))
  apply (W.below_iff i).mp
  refine ⟨b,fun z hz => ?_⟩
  obtain ⟨hf,hm,hq⟩ := hb z hz
  exact ⟨hf,hm,by linarith only [hq,form_bound U V he hf]⟩

lemma level_bound (U : Wall.System g h u) (V : Wall.System g h v)
    (he : Close g h u v e) (hi : 1 ≤ i) :
    |g.eigenvalue h u i - g.eigenvalue h v i| ≤ e := by
  rw [abs_le]
  constructor <;> linarith only [level_le U V he hi,level_le V U he.symm hi]

lemma perturb (U : Wall.System g h u) (V : Wall.System g h v)
    (he : Close g h u v e) (hb : Band (g.eigenvalue h v) n γ ε)
    (hγ : 2*α ≤ γ) (hs : 4*(ε+e) < α) :
    Band (g.eigenvalue h u) n α (ε+e) := by
  have hn := hb.index
  have hp := hb.nonneg
  have hi (i) (hi : 1 ≤ i) := abs_le.mp (level_bound U V he hi)
  refine ⟨hn,hs,fun i hi' h => ?_,?_,fun i h => ?_⟩
  · linarith only [(hi i hi').2,hb.left i hi' h,hs,hp,hγ,hb.pos]
  · rw [abs_le]
    constructor <;> linarith only [(hi (2*n) (by omega)).1,(hi (2*n) (by omega)).2,
      (abs_le.mp hb.center).1,(abs_le.mp hb.center).2]
  linarith only [(hi i (by omega)).1,hb.right i h,hs,hp,hγ,hb.pos]

end Tangential.WaveLevel
