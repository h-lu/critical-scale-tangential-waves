module
public import Proofs.PeriodicWeak.Primitive

/-! Recovery of the integration constant without placing a condition on the mean of the moment. -/
@[expose] public noncomputable section
namespace Tangential.PeriodicWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeWeak

variable {T h x : ℝ} {p q f m d l : Line}

variable {a : ℝ}

def remove (q p : Line) (a : ℝ) : Line := fun y => q y - a * p y

lemma remove_compact (hq : compactLine q) (hp : compactLine p) (a : ℝ) :
    compactLine (remove q p a) :=
  ⟨hq.1.sub (contDiff_const.mul hp.1),hq.2.sub hp.2.mul_left⟩

lemma remove_deriv (hq : compactLine q) (hp : compactLine p) (a : ℝ) :
    deriv (remove q p a) = remove (deriv q) (deriv p) a := by
  funext x
  exact (((hq.1.differentiable (by simp) x).hasDerivAt).sub
    (((hp.1.differentiable (by simp) x).hasDerivAt).const_mul a)).deriv

lemma remove_zero (hq : compactLine q) (hp : compactLine p) (hm : ∫ y, p y = 1) :
    ∫ y, remove q p (∫ t, q t) y = 0 := by
  unfold remove
  rw [integral_sub (hq.1.continuous.integrable_of_hasCompactSupport hq.2)
    ((hp.1.continuous.integrable_of_hasCompactSupport hp.2).const_mul _),
    integral_const_mul,hm,mul_one,sub_self]

lemma remove_pair (hf : LocallyIntegrable f volume) (hq : compactLine q) (hp : compactLine p)
    (a : ℝ) : J f (remove q p a) = J f q - a * J f p := by
  unfold J remove
  rw [← integral_const_mul,← integral_sub (int hf hq) ((int hf hp).const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

def value (h : ℝ) (m l d q : Line) :=
  -(h^2)*J m (deriv q) + h*J l q - J (prim d) q

lemma zero_value (hd : LocallyIntegrable d volume) (he : WeakEquation h m l d)
    (hq : compactLine q) (hz : ∫ y, q y = 0) : value h m l d q = 0 := by
  obtain ⟨p,hp,rfl⟩ := antiderivative hq hz
  rw [value,by_parts hd hp,sub_neg_eq_add]
  exact he p hp

lemma affine (hm : LocallyIntegrable m volume) (hl : LocallyIntegrable l volume)
    (hd : LocallyIntegrable d volume) (he : WeakEquation h m l d) :
    ∃ C : ℝ, ∀ q, compactLine q → value h m l d q = C * ∫ y, q y := by
  obtain ⟨p,hp,hp'⟩ := normalize
  refine ⟨value h m l d p,fun q hq => ?_⟩
  have ht := zero_value hd he (remove_compact hq hp _) (remove_zero hq hp hp')
  rw [value,remove_deriv hq hp,remove_pair hm hq.der hp.der,
    remove_pair hl hq hp,remove_pair (continuous_prim hd).locallyIntegrable hq hp] at ht
  unfold value
  linarith only [ht]

end Tangential.PeriodicWeak
