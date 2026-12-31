module
public import Proofs.Shear.Lift

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Shear
variable (c : Shear) {S : Set Pt} {u v : Jet} {F : Field}

lemma tan_L (a : SupField) (hu : SquareJet S u) : L S (tan a u) :=
  hu.2.1.sub (prodL a hu.2.2)

lemma gradient (u v : Jet) (p : Pt) :
    tan c.a (c.lift u) p * tan c.a (c.lift v) p + (c.lift u).2.2 p * (c.lift v).2.2 p =
    u.2.1 (c.φ p)*v.2.1 (c.φ p) + u.2.2 (c.φ p)*v.2.2 (c.φ p) := by
  rw [tan_lift,tan_lift]
  have h := c.axes.isometry (u.2.1 (c.φ p),u.2.2 (c.φ p)) (v.2.1 (c.φ p),v.2.2 (c.φ p))
  unfold dot2 at h
  rw [c.axes.coord₁,c.axes.coord₁,c.axes.coord₂,c.axes.coord₂] at h
  exact h

lemma int_two {a b d e : Field} (ha : L S a) (hb : L S b) (hd : L S d) (he : L S e) :
    (∫ p in S, a p*b p) + (∫ p in S, d p*e p) = (∫ p in S, a p*b p+d p*e p) :=
  (integral_add (ha.integrable_mul hb) (hd.integrable_mul he)).symm

lemma energy (hs : IsOpen S) (hu : HOne S u) (hv : HOne S v) :
    (∫ p in c.dom S, tan c.a (c.lift u) p * tan c.a (c.lift v) p) +
      (∫ p in c.dom S, (c.lift u).2.2 p * (c.lift v).2.2 p) =
    (∫ z in S, u.2.1 z * v.2.1 z) + (∫ z in S, u.2.2 z * v.2.2 z) := by
  have h₁ := (c.lift_form hs hu).2
  have h₂ := (c.lift_form hs hv).2
  rw [int_two (tan_L c.a h₁) (tan_L c.a h₂) h₁.2.2 h₂.2.2,
    int_two hu.2.2.1 hv.2.2.1 hu.2.2.2 hv.2.2.2,
    ← c.integral hs]
  simp only [gradient]

def Eqn (S : Set Pt) (a : SupField) (u : Jet) (F : Field) :=
  ∀ v : Jet, HOne S v → (∫ p in S, tan a u p * tan a v p) +
    (∫ p in S, u.2.2 p * v.2.2 p) = ∫ p in S, F p * v.1 p

lemma eqn_iff (hs : IsOpen S) (hu : HOne S u) :
    equation S u F ↔ Eqn (c.dom S) c.a (c.lift u) (F ∘ c.φ) := by
  have hi (v : Jet) : (∫ p in c.dom S, (F ∘ c.φ) p * (c.lift v).1 p) =
      ∫ z in S, F z*v.1 z := c.integral hs (fun z => F z*v.1 z)
  constructor
  · intro h b hb
    obtain ⟨v,hv,rfl⟩ := c.onto hs hb
    rw [c.energy hs hu hv,h v hv,hi]
  intro h v hv
  have he := h _ (c.lift_form hs hv)
  rwa [c.energy hs hu hv,hi] at he

end Shear

end Tangential.Wall
