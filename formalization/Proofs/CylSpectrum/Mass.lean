module
public import Proofs.CylForm.Linear

/-! Square-root mass conjugation for the long cylinder. -/
@[expose] public noncomputable section
namespace Tangential.CylForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a l r : ℝ} {f u v w M V : Field} {x y z : H T}
  {i j : ℕ} {p : Pt} {F G : Jet}

namespace System
variable (d : System c T M V)

def root : SupField :=
  BoundedContinuousFunction.mkOfBound ⟨fun p => √(M p),d.smooth.reg.continuous.sqrt⟩
    (√‖d.den‖+√‖d.den‖) fun p q => by
      have he (x : Pt) : ‖√(M x)‖ ≤ √‖d.den‖ := by
        rw [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt <| (le_abs_self _).trans <| by
          rw [← congrFun d.den_eq x]
          exact d.den.norm_coe_le_norm x
      rw [dist_eq_norm]
      exact (norm_sub_le ..).trans (add_le_add (he p) (he q))

def W : H T →L[ℝ] H T := Wall.mult d.root

lemma W_ae (hx : ⇑x =ᵐ[volume.restrict (region (some T))] f) :
    ⇑(d.W x) =ᵐ[volume.restrict (region (some T))] (fun p => √(M p) * f p) :=
  Wall.mult_rep d.root hx

lemma W_inj : Function.Injective d.W := by
  intro x y h
  have he := d.W_ae (x:=x) EventuallyEq.rfl
  rw [h] at he
  apply Lp.ext
  filter_upwards [he.symm.trans (d.W_ae (x:=y) EventuallyEq.rfl)] with p hp
  exact mul_left_cancel₀ (sqrt_pos_of_pos (d.pos p)).ne' hp

lemma W_symm (x y : H T) : ⟪d.W x,y⟫ = ⟪x,d.W y⟫ := Wall.mult_pair d.root x y

lemma WW (x : H T) : d.W (d.W x) = Wall.mult d.den x := by
  have he : d.root * d.root = d.den := by
    ext p
    exact (Real.mul_self_sqrt (d.pos p).le).trans (congrFun d.den_eq p).symm
  exact (Wall.mult_mul d.root d.root x).trans (by rw [he])

lemma den_ae (hx : ⇑x =ᵐ[volume.restrict (region (some T))] f) :
    ⇑(Wall.mult d.den x) =ᵐ[volume.restrict (region (some T))] M*f :=
  (Wall.mult_rep d.den hx).trans (EventuallyEq.of_eq (by rw [d.den_eq]))

lemma inner (hx : ⇑x =ᵐ[volume.restrict (region (some T))] f)
    (hy : ⇑y =ᵐ[volume.restrict (region (some T))] u) :
    ⟪d.W x,d.W y⟫ = ∫ p in slab T, M p * f p * u p := by
  rw [← d.W_symm,d.WW,pair_of_ae (d.den_ae hx) hy]
  rfl

lemma norm_sq (hx : ⇑x =ᵐ[volume.restrict (region (some T))] F.1) :
    ‖d.W x‖^2 = mass T M F := by
  rw [← real_inner_self_eq_norm_sq,d.inner hx hx]
  simp only [mass,mul_assoc,← sq]

open Classical in
def J (f : Field) : H T := if h : L2Cell (some T) f then d.W (h.toLp f) else 0

lemma J_ae (hx : ⇑x =ᵐ[volume.restrict (region (some T))] f) : d.J f = d.W x := by
  have hi : L2Cell (some T) f := (Lp.memLp x).ae_eq hx
  rw [J,dite_eq_left hi,Lp.ext (hi.coeFn_toLp.trans hx.symm)]

lemma J_mass (hF : CellForm (some T) F) : ‖d.J F.1‖ ^ 2 = mass T M F := by
  rw [d.J_ae hF.l2.coeFn_toLp]
  exact d.norm_sq hF.l2.coeFn_toLp

lemma J_add (hf : L2Cell (some T) f) (hu : L2Cell (some T) u) :
    d.J (f+u) = d.J f + d.J u := by
  rw [d.J_ae hf.coeFn_toLp,d.J_ae hu.coeFn_toLp,← map_add]
  exact d.J_ae ((Lp.coeFn_add ..).trans (hf.coeFn_toLp.add hu.coeFn_toLp))

lemma J_scale (hf : L2Cell (some T) f) (a : ℝ) : d.J (a • f) = a • d.J f := by
  rw [d.J_ae hf.coeFn_toLp,← map_smul]
  exact d.J_ae ((Lp.coeFn_smul ..).trans (hf.coeFn_toLp.const_smul a))

lemma J_sub (hf : L2Cell (some T) f) (hu : L2Cell (some T) u) :
    d.J (f-u) = d.J f - d.J u := by
  rw [d.J_ae hf.coeFn_toLp,d.J_ae hu.coeFn_toLp,← map_sub]
  exact d.J_ae ((Lp.coeFn_sub ..).trans (hf.coeFn_toLp.sub hu.coeFn_toLp))

lemma J_sum {ι : Type*} {b : ι → Field} (s : Finset ι)
    (h : ∀ i ∈ s, L2Cell (some T) (b i)) :
    d.J (∑ i ∈ s, b i) = ∑ i ∈ s, d.J (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (d.J_ae (Lp.coeFn_zero ..)).trans (map_zero _)
  | @insert i s hi ih =>
    have he : ∀ j ∈ s, L2Cell (some T) (b j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      d.J_add (h i (Finset.mem_insert_self ..)) (memLp_finsetSum' s he),ih he]

lemma J_ne (hf : Continuous f) (hp : Period f T) (hi : L2Cell (some T) f) (hne : f ≠ 0) :
    d.J f ≠ 0 := by
  rw [d.J_ae hi.coeFn_toLp]
  intro hz
  have he := d.W_inj (hz.trans (map_zero _).symm)
  have ha : Allowed (some T) f := ⟨d.frame.pos,hp⟩
  apply hne
  apply ha.eq_zero hf
  have hm := hi.coeFn_toLp
  rw [he] at hm
  exact hm.symm.trans (Lp.coeFn_zero ..)

end System

end Tangential.CylForm
