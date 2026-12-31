module
public import Proofs.GrowthWeight.Vanish
public import Proofs.GrowingLine.Observe

/-! Strip estimates and the transverse growth test on the smooth representative. -/
@[expose] public noncomputable section
namespace Tangential.GrowthWeight
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak GrowingODE GrowingFlux Transverse LiftGap
open MovingTest GrowingSmooth

variable {c : Cells} {V W R f F U : Field} {η d ν : ℝ} {u : Jet} {p r : Line}

lemma size_cont (h : Regular f) : Continuous (size f) :=
  (section_product h.smooth h.smooth h.val h.y h.val h.y).1.sqrt

lemma size_zero (h : Regular f) (hz : size f = 0) : f = 0 := by
  ext ⟨s,z⟩
  have ht := size_sq f z
  rw [hz,Pi.zero_apply,zero_pow (by decide)] at ht
  have hh := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f (x,z)))
    (h.slice z).integrable_sq).mp ht.symm
  have he : (fun x => f (x,z)) =ᵐ[volume] (0 : Line) :=
    hh.mono fun _ he => sq_eq_zero_iff.mp he
  exact congrFun (((h.smooth.continuous.comp
    (continuous_id'.prodMk continuous_const)).ae_eq_iff_eq volume continuous_const).mp he) s

lemma growth (h : Reduced V R η u) (k : Realizes V R η u F)
    (hw : Controlled u.1 (fun t => ν*|t|)) : Growth ν (size (off R F)) := by
  obtain ⟨C,hC,hb⟩ := hw
  refine ⟨C,hC,fun t => le_trans (b:=cost (size F) t) ?_ ?_⟩
  · refine setIntegral_mono_on (((size_cont (regular_off h k)).pow 2).integrableOn_Icc)
      (((size_cont (regular_realized h k)).pow 2).integrableOn_Icc)
      measurableSet_Icc fun z _ => ?_
    exact pow_le_pow_left₀ (size_nonneg _ _) (norm_le ((k.sections h).2 z) h.axis h.unit) 2
  rw [size_window (k.strips h).1,← GrowingLine.local_congr k.val]
  exact pow_le_pow_left₀ (sqrt_nonneg _) (hb t) 2

lemma cut_mass (h : Regular f) (hp : compactLine p) :
    sqMass univ (transverse p*f) = ∫ z, (p z*size f z)^2 := by
  rw [sqMass,Measure.restrict_univ]
  erw [integral_prod_symm _ (cut_mem h.val hp).integrable_sq]
  simp only [Pi.mul_apply,transverse,mul_pow,integral_const_mul,size_sq]

lemma ortho_cut (h : ∀ z, proj R f z = 0) (p : Line) :
    ∀ᵐ z, proj R (transverse p*f) z = 0 := by
  rw [proj_cut]
  exact Eventually.of_forall fun z => by rw [Pi.mul_apply,h,mul_zero]

lemma moment_cut (h : ContDiff ℝ ∞ (proj (dy R) f)) (hp : compactLine p) :
    compactLine (proj (dy R) (transverse p*f)) := by
  rw [proj_cut]
  exact ⟨hp.1.mul h,hp.2.mul_right⟩

def GapTest (c : Cells) (W R : Field) (d : ℝ) (r : Line) :=
  ∀ f, Regular f → (∀ z, proj R f z = 0) → ContDiff ℝ ∞ (proj (dy R) f) →
    ∀ q, compactLine q →
    d * sqMass univ (transverse q*f) + (∫ z, (r z*q z*size f z)^2) +
      4*penalty R (transverse q*f) ≤ frozenQ c W (jet (transverse q*f))

lemma GapTest.poincare (h : GapTest c W R d r) (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hs : Solves (potential c W) R η f) (hη : η ∈ Icc 0 1) : Poincare d r (size f) := by
  intro q hq
  have hh := h f hs.reg hs.orth hs.moment q hq
  rw [hs.energy hc hw hq,cut_mass hs.reg hq,cut_mass hs.reg hq.der] at hh
  have hi : 0 ≤ penalty R (transverse q*f) := integral_nonneg fun _ => sq_nonneg _
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη.1 hη.2 2) hi
  linarith only [hh,ht]

end Tangential.GrowthWeight

