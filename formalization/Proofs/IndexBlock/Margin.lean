module
public import Proofs.IndexBlock.Upper

/-! Uniform support and a surviving strictly positive mass margin after the two cutoffs. -/
@[expose] public noncomputable section
namespace Tangential.IndexBlock
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexDir IndexCut

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y V : Field} {i j m : ℕ} {C B T M K R l ε e z : ℝ} {χ ζ : Line}

lemma controlled_test (hn : Window (-(2*R)) (2*R) R δ χ) (ht : Window 0 T l C ζ)
    (hf : ContDiff ℝ ∞ f) : testOn (rect (2*R) 0 T) (tensor χ ζ*f) := by
  have hs := IndexCut.test hn ht hf
  refine ⟨hs.1,hs.2.1,fun x hx => ⟨?_,hs.2.2 hx⟩⟩
  by_contra he
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  have hh := hn.off x.1 (mt abs_lt.mpr he)
  filter_upwards [hh.comp_tendsto (continuous_fst.continuousAt (x:=x))] with y hy
  simp [tensor,show χ y.1 = 0 from hy]

def reserve (T : ℝ) (U : Field) (f : Field) (δ : ℝ) :=
  cellQ (some T) U (jet f) + δ * sqMass (slab T) f

lemma stay_negative (hn : Window (-(2*R)) (2*R) R (δ/2) χ) (ht : Window 0 T l C ζ)
    (hf : ContDiff ℝ ∞ f) (hv : CellForm (some T) (jet f)) (hu : Matched U)
    (hM : 0 ≤ M) (hU : ∀ p, -M ≤ U p) (hV : ∀ p, R ≤ |p.1| → 0 ≤ U p)
    (hδ : 0 < δ) (hscore : score T l (C+2*M) δ U f < 0) :
    reserve T U (tensor χ ζ*f) (δ/2) < 0 := by
  have hh := IndexCut.cut_estimate hn ht hf hv hu hM hU hV
  have hs := IndexCut.test hn ht hf
  have hj : IntegrableOn (fun x => (tensor χ ζ*f) x^2) (slab T) :=
    (PowerForm.form (PowerForm.compact hs.1 hs.2.1)).int_mass.mono_set (subset_univ _)
  have hi : sqMass (slab T) (tensor χ ζ*f) ≤ sqMass (slab T) f :=
    integral_mono hj hv.int_mass (fun x => shrink hn ht f x)
  rw [score,pair_self,region] at hh hscore
  unfold reserve
  linarith only [hh,hscore,mul_le_mul_of_nonneg_left hi hδ.le]

def Buffered (T : ℝ) (U : Field) (n : ℕ) :=
  ∃ R > 0, ∃ δ > 0, ∃ F : Coef n →ₗ[ℝ] Field, (∀ q, testOn (rect R 0 T) (F q)) ∧
    ∀ q, q ≠ 0 → reserve T U (F q) δ < 0

lemma buffer (G : Grid c W Y T l n) : Buffered T (c.U W) n := by
  have hT : 2*l ≤ T := by
    rw [G.length]
    apply mul_le_mul_of_nonneg_right _ G.pos.le
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨C,_,ζ,ht⟩ := tangent G.pos hT
  obtain ⟨M,hM⟩ := G.hu.2.2
  have hM' : 0 ≤ M := (abs_nonneg _).trans (hM 0 trivial)
  have hb (p : Pt) : |p.1|-M ≤ c.U W p := by linarith [(abs_le.mp (hM p trivial)).1]
  obtain ⟨δ,hδ,F,hF,hq⟩ := G.smooth (C+2*M)
  obtain ⟨R,hR,hr,χ,hn⟩ := normal (half_pos hδ) M
  let L : Coef n →ₗ[ℝ] Field := (LinearMap.mul ℝ Field (tensor χ ζ)).comp F
  refine ⟨2*R,by positivity,δ/2,half_pos hδ,L,
    fun a => controlled_test hn ht (hF a).smooth,fun a ha => ?_⟩
  exact stay_negative hn ht (hF a).smooth (hF a).base.form G.hu hM'
    (fun p => by linarith [hb p,abs_nonneg p.1])
    (fun p hp => by linarith [hb p]) hδ (hq a ha)

end Tangential.IndexBlock
