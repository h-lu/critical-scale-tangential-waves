module
public import Proofs.CylReturn.Adjoint

/-! Exact transport for integrated Wronskians using Green's identity on the full cylinder. -/
@[expose] public noncomputable section
namespace Tangential.CylReturn
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {p q k : Line} {B C D T l e : ℝ} {v : Pt}


open CylQuasi

variable {S : CylForm.System c T M V} {w k₀ : Field}

lemma green (hf : Source S f u) (hs : Smooth T f) (hw : Source S w k₀) :
    pair (some T) w u = pair (some T) k₀ f := by
  have he := S.green hw.regular hf.regular ⟨S.frame.pos,hw.per⟩ ⟨S.frame.pos,hf.per⟩
    hw.m (hf.strong hs).form hw.applied hf.applied
  have hj : pair (some T) (M*f) w = pair (some T) (M*w) f := by
    simp only [pair,Pi.mul_apply,mul_assoc,mul_comm (f _) (w _)]
  rw [hf.eq,hw.eq,pair_comm _ w,pair_add hf.force ((S.den_l2 hf.m).const_smul _) hw.m,
    pair_add hw.force ((S.den_l2 hw.m).const_smul _) hf.m,pair_smul,pair_smul,hj,
    pair_comm _ u] at he
  exact add_right_cancel he

def moment (d : Built g c A I₀) (h ρ I δ : ℝ) (f : Field) (v : Pt) (q : Line) :=
  pair (some (g.ell/h)) (read d h ρ I δ v q) f

def rhs (d : Built g c A I₀) (h ρ I δ : ℝ) (f u : Field) (v : Pt) (q : Line) :=
  pair (some (g.ell/h)) (transverse q * error d h ρ I δ v) f -
  pair (some (g.ell/h)) (transverse q * E d h ρ I δ v) u

lemma F_bound (b : Bounds d h ρ I C) (δ : ℝ) (hv : v = er ∨ v = et) :
    Bound (2*C) (F d h ρ I δ v) := (b.fields δ v hv).1.left (inv_bound b.close)

lemma read_l2 (z : Circuit d h ρ I n) (b : Bounds d h ρ I C) (δ : ℝ)
    (hv : v = er ∨ v = et) (hq : Cycle (g.ell/h) q) :
    L2Cell (some (g.ell/h)) (read d h ρ I δ v q) :=
  (hq.weighted z.length ((b.probe_bound δ hv).l2 (b.probe_cont z δ v) _)).add
    (hq.der.weighted z.length ((F_bound b δ hv).l2
      ((b.inv z.toPath).mul (E_period z δ v)).reg.continuous _))

lemma projection (z : Circuit d h ρ I n) (b : Bounds d h ρ I C) (hd : Regular d h)
    {S : CylForm.System c (g.ell/h) (met d h ρ) (pot d h ρ I δ)}
    (hf : Source S f u) (hs : Smooth (g.ell/h) f)
    (hv : v = er ∨ v = et) (hu : L2Cell (some (g.ell/h)) (error d h ρ I δ v))
    (hq : Cycle (g.ell/h) q) :
    moment d h ρ I δ f v (deriv q) =
      rhs d h ρ I δ f u v q + moment d h ρ I δ f et (q*K d h ρ I v) := by
  have hl := hq.weighted z.length hu
  have hr := read_l2 z b δ hv hq.der
  have ht := read_l2 z b δ (v:=et) (.inr rfl) (hq.mul (K_cycle z.toPath v))
  have hw := hq.smooth.mul (E_period z δ v)
  have he := hq.weighted z.length ((b.fields δ v hv).1.l2 (E_reg z.toPath δ v).continuous _)
  have H := green hf hs ⟨hw.reg.of_le (by simp),hw.per,he,(hl.sub hr).add ht,operator z hd S hq v⟩
  rw [pair_add (hl.sub hr) ht hf.m,pair_sub hl hr hf.m] at H
  unfold moment rhs
  linarith only [H]

lemma phase_projection (z : Circuit d h ρ I n) (b : Bounds d h ρ I C) (hd : Regular d h)
    {S : CylForm.System c (g.ell/h) (met d h ρ) (pot d h ρ I δ)}
    (hf : Source S f u) (hs : Smooth (g.ell/h) f)
    (hu : L2Cell (some (g.ell/h)) (error d h ρ I δ et)) (hq : Cycle (g.ell/h) q) :
    moment d h ρ I δ f et (deriv q) = rhs d h ρ I δ f u et q := by
  rw [projection z b hd hf hs (Or.inr rfl) hu hq,K_t,mul_zero,
    show moment d h ρ I δ f et 0 = 0 by rw [moment,read_zero,pair_zero],add_zero]

end Tangential.CylReturn
