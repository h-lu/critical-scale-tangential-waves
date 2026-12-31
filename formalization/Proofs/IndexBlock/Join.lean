module
public import Proofs.IndexBlock.Base

/-! Juxtaposition adds the numbers of constraints and the dimensions of the disjoint test spaces, including empty end intervals. -/
@[expose] public noncomputable section
namespace Tangential.IndexBlock
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexDir IndexCut

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y V : Field} {i j m : ℕ} {C B T M K R l ε e z : ℝ} {χ ζ : Line}

def stack (L : Field →ₗ[ℝ] Coef i) (M : Field →ₗ[ℝ] Coef j) : Field →ₗ[ℝ] Coef (i+j) where
  toFun f := Fin.append (L f) (M f)
  map_add' f g := by
    refine funext (Fin.addCases (fun k => ?_) (fun k => ?_)) <;> simp [Fin.append_left,Fin.append_right]
  map_smul' r f := by
    refine funext (Fin.addCases (fun k => ?_) (fun k => ?_)) <;> simp [Fin.append_left,Fin.append_right]

def left (i j : ℕ) : Coef (i+j) →ₗ[ℝ] Coef i where
  toFun a k := a (Fin.castAdd j k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def right (i j : ℕ) : Coef (i+j) →ₗ[ℝ] Coef j where
  toFun a k := a (Fin.natAdd i k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma test_sum {S : Set Pt} (hu : testOn S u) (hv : testOn S v) : testOn S (u+v) := by
  refine ⟨hu.1.add hv.1,hu.2.1.add hv.2.1,fun x hx => ?_⟩
  by_contra he
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  have h₁ := notMem_tsupport_iff_eventuallyEq.mp (mt (@hu.2.2 x) he)
  have h₂ := notMem_tsupport_iff_eventuallyEq.mp (mt (@hv.2.2 x) he)
  filter_upwards [h₁,h₂] with y hy hy' using by rw [Pi.add_apply,hy,hy']; simp

namespace Data

variable {p : Data}

lemma Upper.add (h : p.Upper a b i) (h' : p.Upper b z j) (hab : a ≤ b) (hbz : b ≤ z) :
    p.Upper a z (i+j) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := h'
  refine ⟨stack L M,fun f hf hi he => ?_⟩
  change Fin.append (L f) (M f) = 0 at he
  rw [rect_add hab hbz hi]
  exact add_nonneg (hL _ hf (hi.mono_set (rect_sub le_rfl hbz)) (funext fun k =>
    (Fin.append_left (L f) (M f) k).symm.trans (congrFun he _)))
    (hM _ hf (hi.mono_set (rect_sub hab le_rfl)) (funext fun k =>
    (Fin.append_right (L f) (M f) k).symm.trans (congrFun he _)))

lemma separate (p : Data) (V : Field) (hu : testOn (rect R a b) u) (hv : testOn (rect R b z) v) :
    p.E V (u+v) = p.E V u + p.E V v := by
  have hd (x : Pt) : x ∉ tsupport u ∨ x ∉ tsupport v := by
    by_cases hx : x ∈ tsupport u
    · exact .inr fun hy => (hu.2.2 hx).2.2.not_ge (hv.2.2 hy).2.1.le
    exact .inl hx
  ext x
  simp only [E,dx_add (hu.1.differentiable (by simp)) (hv.1.differentiable (by simp)),
    dy_add (hu.1.differentiable (by simp)) (hv.1.differentiable (by simp)),Pi.add_apply]
  rcases hd x with hx|hx <;>
    obtain ⟨h₁,h₂,h₃⟩ := WaveTube.zero_jet (notMem_tsupport_iff_eventuallyEq.mp hx) <;>
    simp [h₁,h₂,h₃]

lemma Lower.add (h : p.Lower a b i) (h' : p.Lower b z j) (hab : a ≤ b) (hbz : b ≤ z) :
    p.Lower a z (i+j) := by
  obtain ⟨F,hF,hn⟩ := h
  obtain ⟨G,hG,hm⟩ := h'
  refine ⟨F.comp (left i j) + G.comp (right i j),fun q => test_sum
    ⟨(hF _).1,(hF _).2.1,(hF _).2.2.trans (rect_sub le_rfl hbz)⟩
    ⟨(hG _).1,(hG _).2.1,(hG _).2.2.trans (rect_sub hab le_rfl)⟩,fun q hq => ?_⟩
  change (∫ x, p.E p.hi (F (left i j q) + G (right i j q)) x) < 0
  by_cases hl : left i j q = 0
  · have hr : right i j q ≠ 0 := fun he =>
      hq (funext (Fin.addCases (fun k => congrFun hl k) (fun k => congrFun he k)))
    rw [hl,map_zero,zero_add]
    exact hm _ hr
  by_cases hr : right i j q = 0
  · rw [hr,map_zero,add_zero]
    exact hn _ hl
  have h₁ := hn _ hl
  have h₂ := hm _ hr
  have hi (F : Field) (hF : (∫ x, F x) < 0) : Integrable F :=
    by_contra fun he => hF.ne (integral_undef he)
  rw [separate p p.hi (hF _) (hG _),Pi.add_def,integral_add (hi _ h₁)
    (hi _ h₂)]
  exact add_neg h₁ h₂

end Data

end Tangential.IndexBlock
