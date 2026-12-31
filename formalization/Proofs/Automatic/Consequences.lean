module
public import Proofs.Automatic.Mass

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Barrier
variable {S : Set Pt} {w P φ : Field} {r R D ε c : ℝ} {x : Pt}

namespace State
variable (s : State S r P w)
include s

lemma negative (h : TestAt x r R D ε φ) (hk : Core S r w x c) :
    form S (r^2) (fun y => P y-2*w y) (jet (φ*w)) < (ε-c)*r^2 := by
  have hi := grad_integrable h.smooth h.compact
  have hu : IntegrableOn (fun y => w y^2 * gradSq φ y) S :=
    s.dom.integrable_cont ((s.continuous.pow 2).mul (grad_cont h.smooth).continuousOn)
  have he : (∫ y in S, w y^2 * gradSq φ y) < ε := by
    apply lt_of_le_of_lt _ h.cost
    refine le_trans (setIntegral_mono_on hu hi.integrableOn s.dom.opened.measurableSet
      (fun y hy => ?_)) (setIntegral_le_integral hi (Eventually.of_forall (grad_nonneg φ)))
    have hh := subset_closure hy
    exact mul_le_of_le_one_left (grad_nonneg _ _) (pow_le_one₀ (s.pos _ hh).le (s.unit _ hh))
  rw [s.variation h.smooth,sub_mul,mul_comm ε]
  linarith only [mul_lt_mul_of_pos_left he (sq_pos_of_pos s.radius),s.test_cubic h hk]

lemma small_potential (h : TestAt x r R D ε φ)
    (hε : 0 < ε) (hD : 0 < D) (hp : ∀ y ∈ S, dist y x ≤ R*r → P y ≤ ε/D) :
    (∫ y in S, w y^3 * φ y^2) < 2*ε*r^2 := by
  have hφ : ContinuousOn φ (closure S) := h.smooth.continuous.continuousOn
  have hk : IntegrableOn (fun y => (w y-P y)*φ y^2) S :=
    s.dom.integrable_cont ((s.continuous.sub s.potential).mul (hφ.pow 2))
  have hq : IntegrableOn (fun y => (ε/D)*φ y^2) S := h.sq_int.integrableOn.const_mul _
  have hi := grad_integrable h.smooth h.compact
  have hm : (∫ y in S, (w y-P y)*φ y^2) < r^2*ε := (s.picone h.smooth).trans_lt
    (mul_lt_mul_of_pos_left ((setIntegral_le_integral hi (Eventually.of_forall
      (grad_nonneg φ))).trans_lt h.cost) (sq_pos_of_pos s.radius))
  have hl : ε/D * (∫ y in S, φ y^2) ≤ ε*r^2 := by
    refine (mul_le_mul_of_nonneg_left (h.mass_domain S) (div_pos hε hD).le).trans_eq ?_
    field_simp
  refine lt_of_le_of_lt (setIntegral_mono_on (s.term_int h 3) (hk.add hq)
    s.dom.opened.measurableSet (fun y hy => ?_)) ?_
  · change w y^3 * φ y^2 ≤ (w y-P y)*φ y^2 + ε/D*φ y^2
    rcases le_or_gt (dist y x) (R*r) with ht|ht
    · have hw := s.pos y (subset_closure hy)
      have he : w y^3 ≤ w y :=
        pow_le_of_le_one hw.le (s.unit y (subset_closure hy)) (by decide)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [hp y hy ht]) (sq_nonneg _)
    simp [h.outside y ht]
  erw [integral_add hk hq,integral_const_mul]
  linarith only [hm,hl]

end State

lemma core_tests (hc : 0 < c) :
    ∃ R d : ℝ, 1 ≤ R ∧ 0 < d ∧
    ∀ {S r P w x}, State S r P w → Core S r w x c →
      (∃ y ∈ S, dist y x ≤ R*r ∧ d < P y) ∧
      ∃ f : Field, HOne S (jet f) ∧ 0 < sqMass S f ∧
        form S (r^2) (fun y => P y-2*w y) (jet f) < -d * sqMass S f := by
  obtain ⟨R,D,hR,hD,he⟩ := tests (half_pos hc)
  refine ⟨R,(c/2)/D,hR,div_pos (half_pos hc) hD,?_⟩
  intro S r P w x s hk
  obtain ⟨φ,hφ⟩ := he x r s.radius
  constructor
  · by_contra! h
    have hi := (s.test_cubic hφ hk).trans_lt (s.small_potential hφ (half_pos hc) hD h)
    linarith only [hi]
  have hm := s.test_mass hφ hk
  refine ⟨φ*w,smooth_form s.dom (hφ.smooth.contDiffOn.mul s.smooth),
    (mul_pos hc (sq_pos_of_pos s.radius)).trans_le hm.1,(s.negative hφ hk).trans_le ?_⟩
  have hi := mul_le_mul_of_nonneg_left hm.2 (div_pos (half_pos hc) hD).le
  rw [← mul_assoc,div_mul_cancel₀ _ hD.ne'] at hi
  linarith only [hi]

end Tangential.Wall.Automatic
