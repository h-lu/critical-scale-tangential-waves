module
public import Proofs.DeformGap.Difference

/-! The block identity for a shifted form on the weak domain, valid also at the endpoints of the homotopy. -/
@[expose] public noncomputable section
namespace Tangential.DeformGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open HalfGap Ends EvenGap WholeGap Deformation

variable {Z U : Field} {u v : Jet} {η a d : ℝ} {S : Set Pt}

def residual (S : Set Pt) (a : ℝ) (U : Field) (v : Jet) :=
  Q S U v - a * sqMass S v.1

lemma res_int (h : Matched U) (hv : Confined S v) :
    residual S a U v = ∫ p in S, cost a U v p :=
  (integral_cost (hv.int_density h) hv.1.integrable_mass).symm

lemma int_res (h : Matched U) (hv : Confined S v) :
    IntegrableOn (cost a U v) S := (hv.int_density h).sub (hv.1.integrable_mass.const_mul _)

lemma at_point (a η : ℝ) (U : Field) (u v : Jet) (p : Pt) :
    mean η (cost a U u p) (cost a U v p) =
      cost a U (mix η u v) p + (1-η^2)*cost a U (delta u v) p := by
  simp only [mean,cost,density,mix,delta,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

lemma blocks (h : Matched U) (hu : Confined S u) (hv : Confined S v) :
    mean η (residual S a U u) (residual S a U v) =
      residual S a U (mix η u v) + (1-η^2) * residual S a U (delta u v) := by
  rw [res_int h hu,res_int h hv,res_int h (mix_conf hu hv),res_int h (del_conf hu hv),mean,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((int_res h hu).const_mul _) ((int_res h hv).const_mul _),
    ← integral_add (int_res h (mix_conf hu hv)) ((int_res h (del_conf hu hv)).const_mul _)]
  exact integral_congr_ae (Eventually.of_forall (at_point _ _ _ _ _))

lemma bound_of_blocks (h : Matched U) (hu : Confined S u) (hv : Confined S v)
    (hη : η ∈ Icc (0:ℝ) 1) (ha : 0 < a)
    (hm : a * sqMass S (mix η u v).1 ≤ Q S U (mix η u v))
    (hd : a * sqMass S (delta u v).1 ≤ Q S U (delta u v)) :
    a/2 * sqMass S u.1 ≤ mean η (Q S U u) (Q S U v) := by
  have he := blocks (a:=a) (η:=η) h hu hv
  have ht : 0 ≤ mean η (residual S a U u) (residual S a U v) := by
    rw [he]
    exact add_nonneg (sub_nonneg.mpr hm)
      (mul_nonneg (by nlinarith [hη.1,hη.2]) (sub_nonneg.mpr hd))
  have hl (f : Field) : 0 ≤ sqMass S f := integral_nonneg fun _ => sq_nonneg _
  unfold residual mean at ht
  unfold mean
  linarith only [ht,mul_nonneg (mul_nonneg ha.le hη.1) (hl u.1),
    mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hη.2)) (hl v.1)]

def OrthBound (S : Set Pt) (Z U : Field) (d : ℝ) := ∀ v, StripTest S v →
  Orth univ Z v.1 → d * sqMass S v.1 ≤ Q S U v

def RealDoubleRank (S : Set Pt) (Z U : Field) (η a : ℝ) :=
  ∃ L : Double →ₗ[ℝ] (Fin 2 → ℝ), ∀ u v, StripTest S u → StripTest S v →
    v.1 =ᵐ[volume] reflect Z u.1 → L (u,v) = 0 →
    a * sqMass S u.1 ≤ mean η (Q S U u) (Q S U v)

def averageMap (η : ℝ) : Double →ₗ[ℝ] Jet :=
  ((1+η)/2) • LinearMap.fst ℝ Jet Jet + ((1-η)/2) • LinearMap.snd ℝ Jet Jet

lemma double_rank (h : Matched U) (hz : ∀ z, proj Z Z z = 1)
    (hr : RealRank S U d) (he : OrthBound S Z U d) (hd : 0 < d) (hη : η ∈ Icc (0:ℝ) 1) :
    RealDoubleRank S Z U η (d/2) := by
  obtain ⟨L,hL⟩ := hr
  refine ⟨L.comp (averageMap η),fun u v hu hv hq hl => bound_of_blocks h hu.2 hv.2 hη hd
    (hL _ (mix_strip hu hv) hl) (he _ (delta_strip hu hv) (delta_orth hz hq))⟩

end Tangential.DeformGap

