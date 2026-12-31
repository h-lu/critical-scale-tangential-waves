module
public import Proofs.CylReturn.Scale

/-! Error estimates using the global square-integrability of the forcing. -/
@[expose] public noncomputable section
namespace Tangential.CylReturn
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {p q k : Line} {B C D T l e : ℝ} {v : Pt}


lemma moment_linear (z : Circuit d h ρ I n) (b : Bounds d h ρ I C)
    (hf : L2Cell (some (g.ell/h)) f) (δ : ℝ) (hv : v = er ∨ v = et) :
    Linear (g.ell/h) (moment d h ρ I δ f v) := by
  intro p q hp hq a
  have he : read d h ρ I δ v (p-a • q) =
      read d h ρ I δ v p - a • read d h ρ I δ v q := by
    funext x
    simp only [read,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,transverse,
      deriv_sub (hp.diff _) ((hq.scale a).diff _),deriv_const_smul _ (hq.diff _),smul_eq_mul]
    ring
  rw [moment,he,pair_sub (read_l2 z b δ hv hp) ((read_l2 z b δ hv hq).const_smul a) hf,
    pair_smul]
  rfl

lemma weighted_pair (ht : 0 < T) (hf : Bound C f) (hF : L2Cell (some T) f)
    (hu : L2Cell (some T) u) (hm : sqMass (slab T) u ≤ D^2*T) (hd : 0 ≤ D)
    (hq : Cycle T q) (hb : ∀ t, |q t| ≤ B) :
    |pair (some T) (transverse q*f) u| ≤ B*C*√volumeFactor*D*T := by
  have hb' := (abs_nonneg _).trans (hb 0)
  have hc := hf.pos
  have hv := factor_pos
  refine (pair_abs_le (hq.weighted ht hF) hu).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,massNorm_sq,massNorm_sq,pair_self,pair_self]
  refine (mul_le_mul ((hf.left (k:=transverse q) (fun x => hb x.2)).square ht) hm
    (integral_nonneg fun x => sq_nonneg _) (by positivity)).trans_eq ?_
  simp only [mul_pow,sq_sqrt hv.le]
  ring

lemma rhs_le (z : Circuit d h ρ I n) (b : Bounds d h ρ I C)
    (hv : v = er ∨ v = et) (hd : 0 ≤ D) (he : 0 ≤ e)
    (hf : L2Cell (some (g.ell/h)) f) (hm : sqMass (slab (g.ell/h)) f ≤ D^2*(g.ell/h))
    (hu : L2Cell (some (g.ell/h)) u) (hl : sqMass (slab (g.ell/h)) u ≤ (D*e)^2*(g.ell/h))
    (hr : Bound e (error d h ρ I δ v)) (hi : L2Cell (some (g.ell/h)) (error d h ρ I δ v))
    (hq : Cycle (g.ell/h) q) (hb : ∀ t, |q t| ≤ B) :
    |rhs d h ρ I δ f u v q| ≤ ((1+C)*√volumeFactor*D*(g.ell/h)*e)*B := by
  have ht := (b.fields δ v hv).1
  refine (abs_sub ..).trans ((add_le_add (weighted_pair z.length hr hi hf hm hd hq hb)
    (weighted_pair z.length ht (ht.l2 (E_reg z.toPath δ v).continuous _) hu hl
      (mul_nonneg hd he) hq hb)).trans_eq ?_)
  ring

lemma twist_sign (z : CylPath.Path d h ρ I) (ha : 0 < a)
    (hk : ∀ t, twist d h ρ I t ∈ Icc (-(B*I)) (-(a*I))) :
    size (g.ell/h) (twist d h ρ I) = |avg (g.ell/h) (twist d h ρ I)| ∧
    size (g.ell/h) (twist d h ρ I) ∈ Icc (a*I*(g.ell/h)) (B*I*(g.ell/h)) := by
  have ht := z.length
  have hp (t) : twist d h ρ I t ≤ 0 := (hk t).2.trans (neg_nonpos.mpr (mul_nonneg ha.le z.act.1))
  constructor
  · rw [avg,abs_of_nonpos (integral_nonpos hp),← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun t => abs_of_nonpos (hp t))
  constructor
  · have hl : (∫ _x in Ico 0 (g.ell/h), a*I) = a*I*(g.ell/h) := by
      simp [Measure.real,Real.volume_Ico,ht.le,mul_comm]
    rw [← hl]
    refine integral_mono (integrableOn_const (by simp)) (twist_cycle z).int.abs ?_
    intro t
    exact (le_neg.mpr (hk t).2).trans (neg_le_abs _)
  rw [mul_comm (B*I)]
  exact size_le ht (fun t => by rw [abs_of_nonpos (hp t)];exact neg_le.mp (hk t).1)

end Tangential.CylReturn
