module
public import Proofs.IndexCut.Dirichlet
public import Proofs.WaveCut.Span

/-! Upper constraints and compact lower trials on a normal tube with open tangential intervals. -/
@[expose] public noncomputable section
namespace Tangential.IndexBlock
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexDir IndexCut

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y V : Field} {i j m : ℕ} {C B T M K R l ε e z : ℝ} {χ ζ : Line}

structure Data where
  outer : ℝ
  inner : ℝ
  mx : Field
  my : Field
  lo : Field
  hi : Field

def band (R : ℝ) := {x : Pt | |x.1| < R}
def rect (R a b : ℝ) := {x ∈ band R | x.2 ∈ Ioo a b}

lemma band_open (R : ℝ) : IsOpen (band R) := isOpen_lt continuous_fst.abs continuous_const

lemma rect_open (R a b : ℝ) : IsOpen (rect R a b) :=
  (band_open R).inter (isOpen_Ioo.preimage continuous_snd)

lemma rect_sub (h : a ≤ b) (h' : e ≤ z) : rect R b e ⊆ rect R a z :=
  fun _ hx => ⟨hx.1,Ioo_subset_Ioo h h' hx.2⟩

lemma rect_empty (h : b ≤ a) : rect R a b = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hx => (hx.2.1.trans hx.2.2).not_ge h

lemma rect_add (hab : a ≤ b) (hbz : b ≤ z) (hf : IntegrableOn f (rect R a z)) :
    (∫ x in rect R a z, f x) = (∫ x in rect R a b, f x) + ∫ x in rect R b z, f x := by
  have h : rect R a z =ᵐ[volume] rect R a b ∪ rect R b z := by
    filter_upwards [Ends.ae_snd_ne b] with x hx
    simp only [rect,mem_ofPred_eq,mem_union,mem_Ioo]
    grind
  have hd : Disjoint (rect R a b) (rect R b z) :=
    disjoint_left.mpr fun _ h₁ h₂ => h₁.2.2.not_ge h₂.2.1.le
  rw [Measure.restrict_congr_set h,setIntegral_union hd (rect_open ..).measurableSet
    (hf.mono_set (rect_sub le_rfl hbz)) (hf.mono_set (rect_sub hab le_rfl))]

namespace Data

def E (p : Data) (V : Field) (f : Field) : Field :=
  fun x => p.mx x * dx f x ^ 2 + p.my x * dy f x ^ 2 + V x * f x ^ 2

def Upper (p : Data) (a b : ℝ) (n : ℕ) :=
  ∃ L : Field →ₗ[ℝ] Coef n, ∀ f, ContDiffOn ℝ ∞ f (band p.outer) →
    IntegrableOn (p.E p.lo f) (rect p.outer a b) → L f = 0 →
    0 ≤ ∫ x in rect p.outer a b, p.E p.lo f x

def Lower (p : Data) (a b : ℝ) (n : ℕ) :=
  ∃ F : Coef n →ₗ[ℝ] Field, (∀ q, testOn (rect p.inner a b) (F q)) ∧
    ∀ q, q ≠ 0 → (∫ x, p.E p.hi (F q) x) < 0

variable {p : Data}

lemma off (p : Data) (V : Field) (hx : x ∉ tsupport f) : p.E V f x = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := WaveTube.zero_jet (notMem_tsupport_iff_eventuallyEq.mp hx)
  simp [E,h₁,h₂,h₃]

lemma E_zero (p : Data) (V : Field) : p.E V 0 = 0 := by
  ext x
  simp [E]

lemma Upper.empty (p : Data) (h : b ≤ a) : p.Upper a b 0 := by
  exact ⟨0,fun f _ _ _ => by simp [rect_empty h]⟩

lemma Lower.zero (p : Data) (a b : ℝ) : p.Lower a b 0 := by
  refine ⟨0,fun q => ?_,fun q h => (h (Subsingleton.elim _ _)).elim⟩
  exact ⟨contDiff_const,HasCompactSupport.zero,by simp⟩

lemma Upper.nonneg (h : ∀ x ∈ rect p.outer a b, 0 ≤ p.mx x ∧ 0 ≤ p.my x ∧ 0 ≤ p.lo x) :
    p.Upper a b 0 := by
  refine ⟨0,fun f _ _ _ => setIntegral_nonneg (rect_open ..).measurableSet ?_⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := h _ hx
  unfold E
  positivity

end Data

end Tangential.IndexBlock
