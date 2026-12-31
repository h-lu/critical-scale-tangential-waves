module
public import Proofs.Graph.Jacobi

/-! Isometries of the physical cylinder on the rapid core. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin MeasureTheory Filter Set
open scoped RealInnerProductSpace
variable {T : ℝ} {f g : Field}

lemma Core.rotate (hf : Core T f) (a : ℝ) : Core T (shift f a) := by
  refine ⟨hf.period.shift a,fun n => ?_⟩
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => smooth_shift hf.smooth _,fun b hb => ?_⟩
    obtain ⟨C,hC,h⟩ := (hf.high 0).base.2 b hb
    exact ⟨C,hC,fun i p => h i (p.1,p.2+a)⟩
  | succ n ih =>
    refine ⟨ih hf,ih hf.first,?_⟩
    simp only [dy_shift hf.diff]
    exact ih hf.second

lemma Core.reverse (hf : Core T f) : Core T (Tangential.stretch (-1) f) := by
  have he : (-1:ℝ)*(-T) = T := by ring
  have hh := hf.stretch he
  exact ⟨by simpa using hh.period.smul_int (-1),hh.high⟩

lemma pair_reverse (hp : Period f T) (hq : Period g T) :
    pair (some T) (stretch (-1) f) (stretch (-1) g) = pair (some T) f g := by
  let e : Pt ≃ᵐ Pt := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.subLeft T)
  have he : MeasurePreserving e volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_sub_left volume T)
  have hs : e ⁻¹' region (some T) = region (some T) := by
    ext p
    change (0 < T-p.2 ∧ T-p.2 < T) ↔ (0 < p.2 ∧ p.2 < T)
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  have h := he.setIntegral_preimage_emb e.measurableEmbedding (f*g) (region (some T))
  rw [hs] at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_)) h
  change (f*g) (p.1,-1*p.2) = (f*g) (p.1,T-p.2)
  rw [show T-p.2 = -1*p.2 + T by ring]
  exact (congrFun (hp.mul hq) (p.1,-1*p.2)).symm

inductive Turn
| rotate (a : ℝ)
| reverse

namespace Turn
def field : Turn → Field →ₗ[ℝ] Field
  | rotate a => { toFun := fun f => shift f a, map_add' := fun _ _ => rfl,
                  map_smul' := fun _ _ => rfl }
  | reverse => stretch (-1)
variable (u : Turn)

lemma core (h : Core T f) : Core T (u.field f) := by
  cases u with
  | rotate a => exact h.rotate a
  | reverse => exact h.reverse

def act : D T →ₗ[ℝ] D T where
  toFun f := ⟨_,u.core f.good⟩
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_smul' a x := Subtype.ext (map_smul _ a x.val)

lemma pair_eq (ht : 0 < T) (hf : Core T f) (hg : Core T g) :
    pair (some T) (u.field f) (u.field g) = pair (some T) f g := by
  cases u
  · exact pair_rotate ⟨ht,hf.period⟩ hg.period hf.l2 hg.l2 _
  · exact pair_reverse hf.period hg.period

lemma product (f g : Field) : u.field (f*g) = u.field f*u.field g := by cases u <;> rfl

lemma ang (x : D T) : K (u.field x.val) = u.field (K x.val) := by
  cases u with
  | rotate a =>
    change K (shift x.val a) = shift (K x.val) a
    rw [K,dy_shift x.good.diff,dy_shift x.good.second.diff]
    rfl
  | reverse =>
    change K (stretch (-1) _) = stretch _ _
    simp [K,ddy_stretch]

lemma operator (V : Line) (x : D T) : A V (u.field x.val) = u.field (A V x.val) := by
  cases u with
  | rotate a =>
    change A V (shift x.val a) = shift (A V x.val) a
    rw [A,lap_shift (c2 x.good.smooth)]
    rfl
  | reverse =>
    change A V (stretch (-1) _) = stretch _ _
    simp [A_stretch]

lemma line (V : Line) : u.field (liftLine V) = liftLine V := by cases u <;> rfl

end Turn
end Tangential

