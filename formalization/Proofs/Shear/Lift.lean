module
public import Proofs.Shear.Pair

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {u v w : Field} {b : Jet}

def coord (b : Jet) (e : Pt) : Field := fun z => dot2 (b.2.1 z,b.2.2 z) e

lemma coord_L (h : SquareJet S b) (e : Pt) : L S (coord b e) :=
  (h.2.1.mul_const e.1).add (h.2.2.mul_const e.2)

lemma weak_coord (hs : IsOpen S) (h : WeakJet S b) (e : Pt) :
    W hs e b.1 (coord b e) := by
  obtain ⟨hx,hy⟩ := (weak_iff hs).mp h
  have he := (hx.smul_direction e.1).add_direction (hy.smul_direction e.2)
  rw [show e.1 • ((1,0):Pt) + e.2 • ((0,1):Pt) = e by ext <;> simp] at he
  exact he.congr_ae_deriv (Eventually.of_forall fun z => by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coord,dot2,mul_comm])

lemma Axes.recover (a : Axes) {hs : IsOpen S} (hu : L S u) (hv : L S v) (hw : L S w)
    (hx : W hs a.e u v) (hy : W hs a.d u w) :
    ∃ b : Jet, HOne S b ∧ b.1 = u ∧ coord b a.e = v ∧ coord b a.d = w := by
  let b : Jet := (u,fun z => (a.rot (v z,w z)).1,fun z => (a.rot (v z,w z)).2)
  have he (e : Pt) : W hs e u (coord b e) ∧ L S (coord b e) := by
    let r := a.rot.symm e
    have hh := (hx.smul_direction r.1).add_direction (hy.smul_direction r.2)
    rw [← a.split r,show a.rot r = e from a.rot.apply_symm_apply _] at hh
    have hi : coord b e = r.1 • v + r.2 • w := by
      ext z
      change dot2 (a.rot (v z,w z)) e = r.1*v z + r.2*w z
      have hi := a.dot (v z,w z) r
      rw [show a.rot r = e from a.rot.apply_symm_apply _] at hi
      rw [hi]; simp only [dot2,mul_comm]
    rw [hi]
    exact ⟨hh,(hv.const_smul _).add (hw.const_smul _)⟩
  have hx' := he (1,0)
  have hy' := he (0,1)
  rw [show coord b (1,0) = b.2.1 by ext; simp [coord,dot2]] at hx'
  rw [show coord b (0,1) = b.2.2 by ext; simp [coord,dot2]] at hy'
  refine ⟨b,⟨(weak_iff hs).mpr ⟨hx'.1,hy'.1⟩,hu,hx'.2,hy'.2⟩,rfl,?_,?_⟩
  · funext z
    change dot2 (a.rot (v z,w z)) (a.rot (1,0)) = _
    rw [a.dot];simp [dot2]
  funext z
  change dot2 (a.rot (v z,w z)) (a.rot (0,1)) = _
  rw [a.dot];simp [dot2]

namespace Shear
variable (c : Shear)
def lift (b : Jet) := c.lifted b.1 (coord b c.axes.e) (coord b c.axes.d)
lemma lift_form (hs : IsOpen S) (h : HOne S b) : HOne (c.dom S) (c.lift b) :=
  (c.lift_iff hs h.2.1 (coord_L h.2 _) (coord_L h.2 _)).mp
    ⟨weak_coord hs h.1 _,weak_coord hs h.1 _⟩

def tan (a : SupField) (b : Jet) : Field := b.2.1 - (a : Field)*b.2.2
lemma tan_lift (b : Jet) : tan c.a (c.lift b) = coord b c.axes.e ∘ c.φ := by
  exact add_sub_cancel_right .. 

lemma onto (hs : IsOpen S) (h : HOne (c.dom S) b) :
    ∃ t : Jet, HOne S t ∧ c.lift t = b := by
  let U := b.1 ∘ c.φ.symm
  let V := tan c.a b ∘ c.φ.symm
  let W := b.2.2 ∘ c.φ.symm
  have hu : L S U := h.2.1.comp_measurePreserving (c.inverse_map hs)
  have hv : L S V := (h.2.2.1.sub (prodL c.a h.2.2.2)).comp_measurePreserving (c.inverse_map hs)
  have hw : L S W := h.2.2.2.comp_measurePreserving (c.inverse_map hs)
  have he : c.lifted U V W = b := by
    have hi (f : Field) : (f ∘ c.φ.symm) ∘ c.φ = f :=
      funext fun p => congrArg f (c.φ.symm_apply_apply p)
    simp only [lifted,U,V,W,hi,tan,sub_add_cancel]
  have hh := (c.lift_iff hs hu hv hw).mpr (he.symm ▸ h)
  obtain ⟨t,ht,h₁,h₂,h₃⟩ := c.axes.recover (hs:=hs) hu hv hw hh.1 hh.2
  exact ⟨t,ht,by rw [lift,h₁,h₂,h₃,he]⟩

end Shear

end Tangential.Wall
