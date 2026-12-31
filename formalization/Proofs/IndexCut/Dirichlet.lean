module
public import Proofs.IndexCut.Product

/-! Compactly supported Dirichlet trials on a long block. At most two half-periods are lost. -/
@[expose] public noncomputable section
namespace Tangential.IndexCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Ends IndexDir

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y : Field} {i j m : ℕ} {C B T M K R l ε : ℝ} {χ ζ : Line}

lemma cut_estimate (hn : Window (-(2*R)) (2*R) R δ χ) (ht : Window 0 T l C ζ)
    (hf : ContDiff ℝ ∞ f) (hv : CellForm (some T) (jet f)) (hu : Matched U)
    (hM : 0 ≤ M) (hU : ∀ p, -M ≤ U p) (hV : ∀ p, R ≤ |p.1| → 0 ≤ U p) :
    cellQ (some T) U (jet (tensor χ ζ*f)) ≤ score T l (C+2*M) δ U f := by
  have hs := test hn ht hf
  have hh := (PowerForm.form (PowerForm.compact hs.1 hs.2.1)).int_density hu
  have hi : IntegrableOn (density U (jet (tensor χ ζ*f))) (slab T) := hh.mono_set (subset_univ _)
  have hk : IntegrableOn (fun x => (C+2*M) * (f x * (ends T l).indicator f x)) (slab T) :=
    (hv.l2.integrable_mul (hv.l2.indicator ends_meas.nullMeasurableSet)).const_mul _
  have hj : IntegrableOn (fun x => δ * (f x * f x)) (slab T) :=
    (hv.l2.integrable_mul hv.l2).const_mul _
  erw [score,bil,energy_self,q_eq,q_eq,pair,pair,show (jet f).1 = f from rfl,← integral_const_mul,← integral_const_mul,
    ← integral_add (hv.int_density hu) hk,← integral_add ((hv.int_density hu).add hk) hj]
  refine setIntegral_mono_on hi (((hv.int_density hu).add hk).add hj)
    (slab_o _).measurableSet fun x hx => ?_
  change density U (jet (tensor χ ζ*f)) x ≤ density U (jet f) x +
    (C+2*M)*(f x * (ends T l).indicator f x) + δ*(f x*f x)
  by_cases he : x ∈ ends T l
  · rw [indicator_of_mem he,← sq]
    exact edge hn ht hf (hU _) hM
  rw [indicator_of_notMem he,mul_zero,mul_zero,add_zero,← sq]
  exact bulk hn ht hf hV ⟨le_of_not_gt fun h => he ⟨hx,.inl h⟩,
    le_of_not_gt fun h => he ⟨hx,.inr h⟩⟩

def Trials (T : ℝ) (U : Field) (n : ℕ) :=
  ∃ F : Coef n →ₗ[ℝ] Field, (∀ a, testOn (slab T) (F a)) ∧
    ∀ a, a ≠ 0 → cellQ (some T) U (jet (F a)) < 0

lemma trials (G : Grid c W Y T l n) : Trials T (c.U W) n := by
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
  obtain ⟨R,hR,_,χ,hn⟩ := normal hδ M
  let L : Coef n →ₗ[ℝ] Field := (LinearMap.mul ℝ Field (tensor χ ζ)).comp F
  refine ⟨L,fun a => test hn ht (hF a).smooth,fun a ha => ?_⟩
  exact (cut_estimate hn ht (hF a).smooth (hF a).base.form G.hu hM'
    (fun p => by linarith [hb p,abs_nonneg p.1])
    (fun p hp => by linarith [hb p])).trans_lt (hq a ha)

lemma wave (hc : c.Lines) (hw : Wave c.upper W P) (hm : 1 ≤ m) :
    Trials (m*P) (c.U W) (2*m-2) :=
  trials (wave_grid hc hw (m:=m) rfl (by omega))

lemma flat (hc : c.Lines) (hm : 1 ≤ m) :
    Trials (m*c.LStar) (liftLine c.lower) (2*m-2) := by
  obtain ⟨Y,hY⟩ := flat_grid hc (m:=m) (n:=2*m-2) rfl (by omega)
  simpa only [Cells.U_w₀] using trials hY

end Tangential.IndexCut
