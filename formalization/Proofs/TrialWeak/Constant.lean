module
public import Proofs.TrialWeak.Minmax

/-! Lifting half-line tests to the strip by the constant angular mode. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rect

abbrev ray := Ioi (0:ℝ)
abbrev half := Ioo (0:ℝ) π
def lift : LineJet →ₗ[ℝ] Jet where
  toFun u := (liftLine u.1,liftLine u.2,0)
  map_add' u v := by
    change (liftLine (u.1+v.1),liftLine (u.2+v.2),0) =
      (liftLine u.1 + liftLine v.1,liftLine u.2 + liftLine v.2,0 + (0:Field))
    rw [zero_add]
    rfl
  map_smul' c u := by
    change (liftLine (c • u.1),liftLine (c • u.2),0) =
      (c • liftLine u.1,c • liftLine u.2,c • (0:Field))
    rw [smul_zero]
    rfl

lemma strip_prod : volume.restrict Trials.strip =
    (volume.restrict ray).prod (volume.restrict half) :=
  (Measure.prod_restrict ray half).symm

lemma integral_lift (f : Line) : (∫ p in Trials.strip, f p.1) = π * ∫ x in ray, f x := by
  rw [strip_prod,integral_fun_fst,Measure.real,Measure.restrict_apply_univ,half,
    Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal pi_pos.le,smul_eq_mul]

lemma lift_sq (u : LineJet) : sqMass Trials.strip (lift u).1 = π * lineMass ray u :=
  integral_lift (fun x => u.1 x^2)

lemma lift_q (u : LineJet) (k : ℝ) (V : Line) :
    q k (liftLine V) (lift u) = π * lineQ ray (fun x => 2*V x) u := by
  change (∫ p in Trials.strip, u.2 p.1 ^ 2 + k^2*(0:ℝ)^2 + 2*V p.1*u.1 p.1^2) = _
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
  exact integral_lift (fun x => u.2 x^2 + 2*V x*u.1 x^2)

variable {u : LineJet} {φ : Field}

lemma lift_confined (h : LineDomain ray u) : Confined Trials.strip (lift u) := by
  unfold Confined SquareJet IntegrableOn
  rw [strip_prod]
  exact ⟨⟨h.1.comp_fst _,h.2.1.comp_fst _,MemLp.zero⟩,h.2.2.1.comp_fst _⟩

lemma normal_slice (hφ : testOn Trials.strip φ) (y : ℝ) :
    ContDiff ℝ ∞ (fun x => φ (x,y)) ∧ HasCompactSupport (fun x => φ (x,y)) ∧
    tsupport (fun x => φ (x,y)) ⊆ ray := by
  have hs : tsupport (fun x => φ (x,y)) ⊆ Prod.fst '' tsupport φ := fun x hx =>
    ⟨(x,y),tsupport_comp_subset_preimage φ
      (continuous_id'.prodMk (continuous_const (y:=y))) hx,rfl⟩
  exact ⟨hφ.1.comp (contDiff_id.prodMk contDiff_const),
    (hφ.2.1.isCompact.image continuous_fst).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (image_subset_iff.mpr (fun _ hx => (hφ.2.2 hx).1))⟩

lemma angular_slice (hφ : testOn Trials.strip φ) (x : ℝ) :
    (∫ y in half, dy φ (x,y)) = 0 := by
  have hd := (contDiff_dy (m:=0) hφ.1 (by simp)).continuous
  have hi := (hd.comp ((continuous_const (y:=x)).prodMk continuous_id')).intervalIntegrable
    (μ:=volume) 0 π
  rw [Certificate.open_interval _ pi_pos.le]
  have hx : φ (x,0) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl (0:ℝ)) (hφ.2.2 h).2.1)
  have hy : φ (x,π) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl π) (hφ.2.2 h).2.2)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun y => φ (x,y))
    (fun y _ => slice_y (hφ.1.differentiable (by simp)) (x,y)) hi).trans
    (by rw [hx,hy,sub_zero])

end Tangential.TrialWeak
