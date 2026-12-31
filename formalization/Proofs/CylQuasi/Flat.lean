module
public import Proofs.CylQuasi.Diagonal

/-! A quasimode with relative error smaller than every positive power of the parameter. -/
@[expose] public noncomputable section
namespace Tangential.CylQuasi
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylForm CylStrip CylPath CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {M V f u w : Field} {C D T l : ℝ} {S : System c T M V}


def SmallSource (S : System c T M V) (f u : Field) (e : ℝ) :=
  (∀ x, 1/2 ≤ M x) ∧ Smooth T f ∧ Source S f u ∧ 0 < e ∧
    4 * sqMass (slab T) u < e^2 * sqMass (slab T) f

lemma SmallSource.mono {e e' : ℝ} (H : SmallSource S f u e) (hle : e ≤ e') :
    SmallSource S f u e' :=
  ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1.trans_le hle,
    H.2.2.2.2.trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ H.2.2.2.1.le hle _) (integral_nonneg fun _ => sq_nonneg _))⟩

lemma SmallSource.near {e : ℝ} (H : SmallSource S f u e) (r : S.Resolution) :
    ∃ i, |r.l i| < e ∧ r.coef f i ≠ 0 :=
  H.2.2.1.exists_near r H.2.2.2.1 H.1 H.2.2.2.2

lemma SmallSource.relative {e : ℝ} (H : SmallSource S f u e) :
    ‖S.J (M⁻¹*u)‖^2 < e^2 * ‖S.J f‖^2 := by
  obtain ⟨hm,_,hs,_,hh⟩ := H
  linarith only [upper S hm hs.force,hh,mul_le_mul_of_nonneg_left (lower S hm hs.m) (sq_nonneg e)]

lemma error_cont (d : Built g c A I₀) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I, CylPath.Path d h ρ I → ∀ δ v,
      Continuous (error d h ρ I δ v) := by
  filter_upwards [(PhaseDefect.force d 0).reg] with h hh ρ I z δ v
  have hs := col_smooth z (F:=PhaseDefect.physical d h) (fun _ hp => hh _ hp) v
  exact hs.continuous.comp (f:=fun x : Pt => (δ,x)) (by fun_prop)

lemma rel_est (hD : 4*C^2*volumeFactor < D^2*a)
    (ht : 0 < T) (hx : 0 < h) (hf : a*T ≤ sqMass (slab T) f) (hu : Bound (C*h) u) :
    4 * sqMass (slab T) u < (D*h)^2 * sqMass (slab T) f := by
  have hi := mul_lt_mul_of_pos_right hD (show 0 < h^2*T by positivity)
  refine (mul_le_mul_of_nonneg_left (hu.square ht) (by norm_num : (0:ℝ) ≤ 4)).trans_lt ?_
  exact lt_of_lt_of_le (by convert hi using 1 <;> ring)
    (mul_le_mul_of_nonneg_left hf (sq_nonneg (D*h)))

theorem flat (d : Built g c A I₀) :
    Flat fun e h => ∀ ρ I n, Circuit d h ρ I n → ∀ δ
      (S : System c (g.ell/h) (met d h ρ) (pot d h ρ I δ)),
      SmallSource S (E d h ρ I δ et) (error d h ρ I δ et) e := by
  apply PhaseBound.real_orders (fun {_ _ _} hab H ρ I n z δ S => (H ρ I n z δ S).mono hab)
  intro m
  obtain ⟨a,ha,hl⟩ := CylSize.lower d
  obtain ⟨C,hC,he⟩ := error_estimate d m
  obtain ⟨B,_,hb⟩ := col_estimate d
  have hv := factor_pos
  let D := √((4*C^2*volumeFactor+1)/a)
  have hD : 0 < D := by unfold D; positivity
  have hh : 4*C^2*volumeFactor < D^2*a := by
    unfold D
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ ha.ne']
    linarith
  refine ⟨D,hD,Wall.small_iff.mpr ?_⟩
  filter_upwards [hl,he,hb,nice d,error_cont d,regular d] with h hi hj hk hm hu hr ρ I n z δ S
  have hs := E_period z δ et
  have hw := hj ρ I z.toPath δ et (.inr rfl)
  have hp := pow_pos z.pos m
  exact ⟨fun p => (hm ρ z.slope p).1,hs,⟨hs.reg.of_le (by simp),hs.per,
    (hk ρ I z.toPath δ et (.inr rfl)).1.l2 hs.reg.continuous _,
    hw.l2 (hu ρ I z.toPath δ et) _,phase_operator z.toPath hr S⟩,mul_pos hD hp,
    rel_est hh z.length hp (hi ρ I n z δ) hw⟩

end Tangential.CylQuasi
