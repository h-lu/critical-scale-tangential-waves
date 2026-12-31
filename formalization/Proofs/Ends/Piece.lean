module
public import Proofs.Ends.Trim

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

def piece (v : Jet) (a : Line) : Jet :=
  (mult v.1 a, mult v.2.1 a, mult v.2.2 a + mult v.1 (deriv a))

variable {l : ℝ} {v : Jet} {a : Line}
lemma piece_strip (ha : Trim l a) (hv : StripTest (slab l) v) :
    StripTest H (piece v a) := by
  have hu : SquareJet H (piece v a) :=
    ⟨ha.sq hv.2.1.1,ha.sq hv.2.1.2.1,(ha.sq hv.2.1.2.2).add (ha.diff.sq hv.2.1.1)⟩
  refine ⟨⟨Wall.loc hu.1,Wall.loc hu.2.1,Wall.loc hu.2.2,?_⟩,hu,ha.weight hv.2.2⟩
  intro φ ht
  have hs : Smooth φ := ⟨ht.1,ht.2.1⟩
  obtain ⟨hx,hy⟩ := hv.1.2.2.2 _ (ha.test ht)
  obtain ⟨h1,h2⟩ := mult_der ht.1 ha.reg
  constructor
  · rw [int_trim (l:=l) (f:=fun x => (piece v a).2.1 x * φ x) (by
      intro p hp hu; simp [piece,mult_val,ha.offH hp hu]),
      int_trim (l:=l) (f:=fun x => (piece v a).1 x * dx φ x) (by
      intro p hp hu; simp [piece,mult_val,ha.offH hp hu])]
    rw [h1] at hx
    simpa only [piece,mult_val,mul_right_comm _ (a _) _,mul_assoc,mul_comm (a _) _] using hx
  rw [int_trim (l:=l) (f:=fun x => (piece v a).2.2 x * φ x) (by
      intro p hp hu; simp [piece,mult_val,ha.offH hp hu,ha.diff.offH hp hu]),
    int_trim (l:=l) (f:=fun x => (piece v a).1 x * dy φ x) (by
      intro p hp hu; simp [piece,mult_val,ha.offH hp hu])]
  simp only [h2,Pi.add_apply,mul_add] at hy
  rw [integral_add ((hs.dy.mul ha.reg).int hv.2.1.1) ((hs.mul ha.diff.reg).int hv.2.1.1)] at hy
  rw [show (fun p => (piece v a).2.2 p * φ p) =
      fun p => v.2.2 p * mult φ a p + v.1 p * mult φ (deriv a) p by
      ext; simp only [piece,Pi.add_apply,mult_val]; ring,
    show (fun p => (piece v a).1 p * dy φ p) = fun p => v.1 p * mult (dy φ) a p by
      ext; simp only [piece,mult_val]; ring,
    integral_add ((hs.mul ha.reg).int hv.2.1.2.2) ((hs.mul ha.diff.reg).int hv.2.1.1)]
  linarith only [hy]

lemma piece_compact (ha : Trim l a) (v : Jet) : Wrap.compact (3*l/4) (even (piece v a)) := by
  have h0 (b : Line) (hb : Trim l b) (f : Field) (s : ℝ) :
      Wrap.supported (3*l/4) (side s (mult f b)) := by
    intro p hp
    by_cases h : 0 < p.2
    · rw [side_pos s _ h,mult_val,hb.off _ (by rwa [abs_of_pos h] at hp),mul_zero]
    rw [abs_of_nonpos (le_of_not_gt h)] at hp
    simp [side,h,mult_val,R,hb.off _ hp]
  refine ⟨h0 a ha _ _,h0 a ha _ _,?_⟩
  intro p hp
  have h1 := h0 a ha v.2.2 (-1) p hp
  have h2 := h0 _ ha.diff v.1 (-1) p hp
  by_cases h : 0 < p.2 <;> simp [even,piece,side,h] at h1 h2 ⊢ <;> rw [h1,h2] <;> simp

def tile (hl : 0 < l) (v : Jet) (a : Line) :=
  Wrap.fold (show 0 < 2*l by positivity) (even (piece v a))

lemma tile_form (ha : Trim l a) (hv : StripTest (slab l) v) :
    CellForm (some (2*l)) (tile ha.pos v a) :=
  Wrap.form _ (by linarith [ha.pos]) (by linarith [ha.pos]) (piece_compact ha v)
    (even_form (piece_strip ha hv))

end Tangential.Ends
