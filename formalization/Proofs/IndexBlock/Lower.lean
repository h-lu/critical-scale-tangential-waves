module
public import Proofs.IndexBlock.Margin

/-! Strict negative trial spaces persist under small local changes of all three coefficients. -/
@[expose] public noncomputable section
namespace Tangential.IndexBlock
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexDir IndexCut

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y V : Field} {i j m : ℕ} {C B T M K R l ε e z : ℝ} {χ ζ : Line}

variable {p : Data} {α : ℝ}

def Data.ContinuousCore (p : Data) :=
  ContinuousOn p.mx (band p.inner) ∧ ContinuousOn p.my (band p.inner) ∧
    ContinuousOn p.hi (band p.inner)

lemma Data.local_int (hc : p.ContinuousCore) (h : testOn (rect p.inner a b) f) :
    Integrable (p.E p.hi f) := by
  have hs : tsupport f ⊆ band p.inner := fun _ hx => (h.2.2 hx).1
  have h₁ := (hc.1.mono hs).mul ((dx_smooth h.1).continuous.pow 2).continuousOn
  have h₂ := (hc.2.1.mono hs).mul ((dy_smooth h.1).continuous.pow 2).continuousOn
  have h₃ := (hc.2.2.mono hs).mul (h.1.continuous.pow 2).continuousOn
  have hi : IntegrableOn (p.E p.hi f) (tsupport f) :=
    ((h₁.add h₂).add h₃).integrableOn_compact h.2.1
  exact (integrable_indicator_iff (isClosed_tsupport _).measurableSet).mpr hi |>.congr
    (Eventually.of_forall fun x => by
      by_cases hx : x ∈ tsupport f
      · exact indicator_of_mem hx _
      rw [indicator_of_notMem hx,p.off _ hx])

lemma lower_point (hh : p.mx x ≤ α ∧ p.my x ≤ α ∧ p.hi x ≤ α*(2*U x+δ))
    (f : Field) :
    p.E p.hi f x ≤ α * (density U (jet f) x + δ * f x ^ 2) := by
  simp only [Data.E,density,jet,one_mul]
  linarith only [mul_le_mul_of_nonneg_right hh.1 (sq_nonneg (dx f x)),
    mul_le_mul_of_nonneg_right hh.2.1 (sq_nonneg (dy f x)),
    mul_le_mul_of_nonneg_right hh.2.2 (sq_nonneg (f x))]

lemma lower_integral (hc : p.ContinuousCore) (hu : Matched U)
    (hR : R ≤ p.inner) (hf : testOn (rect R 0 T) f)
    (hh : ∀ x ∈ rect R 0 T, p.mx x ≤ α ∧ p.my x ≤ α ∧ p.hi x ≤ α*(2*U x+δ)) :
    (∫ x, p.E p.hi f x) ≤ α * reserve T U f δ := by
  have hs : tsupport f ⊆ slab T := fun _ hx => (hf.2.2 hx).2
  have hs' : tsupport f ⊆ rect p.inner 0 T := fun _ hx =>
    ⟨lt_of_lt_of_le (hf.2.2 hx).1 hR,(hf.2.2 hx).2⟩
  have hi := Data.local_int hc ⟨hf.1,hf.2.1,hs'⟩
  have hd := PowerForm.form (PowerForm.compact hf.1 hf.2.1)
  have hm : IntegrableOn (fun x => f x^2) (slab T) := hd.int_mass.mono_set (subset_univ _)
  have hk : IntegrableOn (density U (jet f)) (slab T) :=
    (hd.int_density hu).mono_set (subset_univ _)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=slab T)
    (fun x hx => p.off p.hi (mt (@hs x) hx)),reserve,q_eq,region,sqMass,← integral_const_mul,
    ← integral_add hk (hm.const_mul _),← integral_const_mul]
  refine setIntegral_mono_on hi.integrableOn ((hk.add (hm.const_mul δ)).const_mul α)
    (Ends.slab_o T).measurableSet (fun x hx => ?_)
  by_cases he : x ∈ tsupport f
  · exact lower_point (hh _ (hf.2.2 he)) f
  obtain ⟨h₁,h₂,h₃⟩ := WaveTube.zero_jet (notMem_tsupport_iff_eventuallyEq.mp he)
  simp [Data.E,density,jet,h₁,h₂,h₃]

lemma lower (hc : p.ContinuousCore) (hu : Matched U) (hα : 0 < α)
    (hR : R ≤ p.inner) {F : Coef n →ₗ[ℝ] Field}
    (hf : ∀ q, testOn (rect R 0 T) (F q)) (hn : ∀ q, q ≠ 0 → reserve T U (F q) δ < 0)
    (hh : ∀ x ∈ rect R 0 T, p.mx x ≤ α ∧ p.my x ≤ α ∧ p.hi x ≤ α*(2*U x+δ)) :
    p.Lower 0 T n := by
  refine ⟨F,fun q => ⟨(hf q).1,(hf q).2.1,fun x hx =>
    ⟨lt_of_lt_of_le ((hf q).2.2 hx).1 hR,((hf q).2.2 hx).2⟩⟩,fun q hq => ?_⟩
  exact (lower_integral hc hu hR (hf q) hh).trans_lt (mul_neg_of_pos_of_neg hα (hn q hq))

end Tangential.IndexBlock
