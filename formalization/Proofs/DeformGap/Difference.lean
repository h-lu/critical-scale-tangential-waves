module
public import Proofs.DeformGap.Rank

/-! The difference of the two weak representatives is orthogonal on almost every section. -/
@[expose] public noncomputable section
namespace Tangential.DeformGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open HalfGap Ends EvenGap WholeGap Deformation

variable {Z f g : Field} {u v : Jet} {η : ℝ}

lemma section_eq (he : f =ᵐ[volume] g) :
    ∀ᵐ z : ℝ, (fun s => f (s,z)) =ᵐ[volume] fun s => g (s,z) := by
  have h : ∀ᵐ p : Pt ∂volume.prod volume, f p.swap = g p.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae he
  exact Measure.ae_ae_of_ae_prod h

lemma unit_int (hu : ∀ z, proj Z Z z = 1) (z : ℝ) :
    Integrable (fun s => Z (s,z)*Z (s,z)) := by
  by_contra hn
  exact one_ne_zero ((hu z).symm.trans (integral_undef hn))

lemma orth_diff (hu : ∀ z, proj Z Z z = 1) (he : g =ᵐ[volume] reflect Z f) :
    Orth univ Z (f-g) := by
  filter_upwards [section_eq he] with z hz _
  have ht : (∫ s, Z (s,z) * (f-g) (s,z)) =
      ∫ s, 2 * (f (s,z) * Z (s,z)) - (2 * proj Z f z) * (Z (s,z) * Z (s,z)) := by
    apply integral_congr_ae
    filter_upwards [hz] with s hs
    change g (s,z) = 2 * proj Z f z * Z (s,z) - f (s,z) at hs
    rw [Pi.sub_apply,hs]
    ring
  rw [ht]
  by_cases hi : Integrable (fun s => f (s,z)*Z (s,z))
  · rw [integral_sub (hi.const_mul _) ((unit_int hu z).const_mul _),integral_const_mul,
      integral_const_mul,show (∫ s, Z (s,z) * Z (s,z)) = 1 from hu z,mul_one]
    exact sub_self _
  · have hp : proj Z f z = 0 := integral_undef hi
    simp only [hp,mul_zero,zero_mul,sub_zero,integral_const_mul,integral_undef hi]

def delta (u v : Jet) : Jet := (2:ℝ)⁻¹ • (u-v)
def mix (η : ℝ) (u v : Jet) : Jet := ((1+η)/2) • u + ((1-η)/2) • v

lemma delta_orth (hu : ∀ z, proj Z Z z = 1) (he : v.1 =ᵐ[volume] reflect Z u.1) :
    Orth univ Z (delta u v).1 := by
  filter_upwards [orth_diff hu he] with z hz _
  specialize hz trivial
  change (∫ s, Z (s,z) * (2⁻¹ * (u.1 - v.1) (s,z))) = 0
  simp only [mul_left_comm _ (2:ℝ)⁻¹,integral_const_mul,hz,mul_zero]

lemma delta_strip {S : Set Pt} (hu : StripTest S u) (hv : StripTest S v) :
    StripTest S (delta u v) := by
  have hh := Conormal.strip_scale (Conormal.strip_add hu (Conormal.strip_scale hv (-1))) (2:ℝ)⁻¹
  simpa only [delta,neg_one_smul,sub_eq_add_neg] using hh

lemma mix_strip {S : Set Pt} (hu : StripTest S u) (hv : StripTest S v) :
    StripTest S (mix η u v) :=
  Conormal.strip_add (Conormal.strip_scale hu _) (Conormal.strip_scale hv _)

lemma del_conf {S : Set Pt} (hu : Confined S u) (hv : Confined S v) :
    Confined S (delta u v) := by
  simpa only [delta,neg_one_smul,sub_eq_add_neg] using (hu.add (hv.smul (-1))).smul (2:ℝ)⁻¹

lemma mix_conf {S : Set Pt} (hu : Confined S u) (hv : Confined S v) :
    Confined S (mix η u v) := (hu.smul _).add (hv.smul _)

end Tangential.DeformGap

