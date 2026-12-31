module
public import Proofs.Local.Bands

/-! The forced linearized equation on the physical cylinder. Its input
and the forcing norm remain in the fixed graph coordinates. -/
public noncomputable section
namespace Tangential
open MeasureTheory Galerkin Filter
open scoped ContDiff RealInnerProductSpace
variable {c : Cells} {T L r δ : ℝ} {W v f : Field}

lemma Cells.Lines.forced_pair (hc : c.Lines) (hw : PositiveCell c.upper W)
    (ht : 0 < T) (hv : Core T v) (hf : L2Cell (some T) f)
    (he : A c.upper v = (2:ℝ) • (W*v) + f)
    {u : Jet} (hu : CellForm (some T) u) :
    energy (some T) (c.U W) (jet v) u = pair (some T) u.1 f := by
  have hh := (hv.strong ht hc.isUpper).weak hu
  have hi := (hw.2.1.l2_mul hw.1.1.continuous hv.l2).const_smul (2:ℝ)
  rw [energy_comm,hc.shift_pairing hw (hv.form ht) hu,he,pair_comm _ u.1,pair_add hi hf hu.l2,
    pair_comm _ f] at hh
  exact add_right_cancel (hh.trans (add_comm ..))

namespace Galerkin.Frame
variable (b : Frame c T) {x y z : H T}

lemma angular_ae (hx : Core T (b.B x)) :
    (b.angularOp x : Field) =ᵐ[volume.restrict (region (some T))] K (b.B x) := by
  have h := b.angularOp_input ⟨_,hx⟩
  rw [b.represented hx] at h
  rw [h]
  exact D.ae _

lemma physical_forced (hr : 0 < r) (he : r*L = T) (hx : Core T (b.B x))
    (hf : Core T f) (hz : (z : Field) =ᵐ[volume.restrict (region (some T))] f)
    (h : b.principal r y = (2:ℝ) • b.prod x y + z) :
    Core L (stretch r (b.B y)) ∧ A c.upper (stretch r (b.B y)) =
      (2:ℝ) • (stretch r (b.B x) * stretch r (b.B y)) + stretch r f := by
  let G : ℂ × ℝ → ℝ := fun p =>
    2*(c.upper (coord p.1).1 - stretch r (b.B x) (coord p.1))*p.2 - stretch r f (coord p.1)
  have hG : ContDiff ℝ 1 G := by
    have hu := coord.contDiff.comp (contDiff_fst (E:=ℂ) (F:=ℝ) (n:=(1:ℕ∞ω)))
    have hV := b.lines.isUpper.smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    have hw := (hx.stretch he).smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    have ha := (hf.stretch he).smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    exact ((contDiff_const.mul ((hV.comp (contDiff_fst.comp hu)).sub (hw.comp hu))).mul
      contDiff_snd).sub (ha.comp hu)
  let g := (2:ℝ) • ((b.B x : Field)*(b.B y : Field)) + f
  have hg : (b.principal r y : Field) =ᵐ[volume.restrict (region (some T))] g := by
    rw [h]
    exact (Lp.coeFn_add ..).trans (((Lp.coeFn_smul ..).trans
      ((b.prod_ae x y).const_smul 2)).add hz)
  have hgc : Continuous g := (((b.B x).continuous.mul (b.B y).continuous).const_smul _).add
    hf.smooth.continuous
  have hgp : Period g T := by
    have hw : Allowed (some T) ((b.B x : Field)*(b.B y : Field)) :=
      ⟨b.pos,(b.period _).mul (b.period _)⟩
    exact ((hw.smul 2).add ⟨b.pos,hf.period⟩).2
  obtain ⟨hd,hq⟩ := b.physical_regular hr he y hg hgc hgp hG (fun u => by
    simp only [G,g,stretch_apply,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]; ring)
  refine ⟨forced_core b.lines.isUpper (hx.stretch he) (hf.stretch he) hd
    ((b.period y).stretch he) ⟨‖b.B y‖,fun p _ => (b.B y).norm_coe_le_norm (stretchPt r p)⟩ ?_,hq⟩
  intro p
  have hh := congrFun hq p
  simp only [A,g,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,liftLine,
    stretch_apply] at hh ⊢
  linarith only [hh]

theorem soft_direction (hr : 0 < r) (he : r*L = T) (hx : Core T (b.B x))
    (hw : PositiveCell c.upper (stretch r (b.B x))) (hf : Core T f)
    (hz : (z : Field) =ᵐ[volume.restrict (region (some T))] f)
    (h : b.principal r y = (2:ℝ) • b.prod x y + z)
    (hp : 0 < ⟪b.R y,z⟫) (hs : ⟪z,z⟫ < δ * ⟪b.R y,z⟫) :
    SoftDirection (some L) (c.U (stretch r (b.B x))) δ (jet (stretch r (b.B y))) := by
  obtain ⟨hv,hq⟩ := b.physical_forced hr he hx hf hz h
  have ht := pos_of_mul_pos_right (he.symm ▸ b.pos : 0 < r*L) hr.le
  have hu := hv.form ht
  have hpair := fun u hu => b.lines.forced_pair hw ht hv (hf.l2.stretch hr he) hq (u:=u) hu
  have hj := hpair _ hu
  rw [energy_self,show (jet (stretch r (b.B y))).1 = stretch r (b.B y) from rfl,
    pair_stretch (b.B_l2 _) hf.l2 hr he,← pair_of_ae (b.R_ae _) hz] at hj
  refine ⟨hu,hj.symm ▸ mul_pos (inv_pos.mpr hr) hp,stretch r f,hf.l2.stretch hr he,?_,hpair⟩
  rw [pair_stretch hf.l2 hf.l2 hr he,← pair_of_ae hz hz,hj,mul_left_comm δ]
  exact mul_lt_mul_of_pos_left hs (inv_pos.mpr hr)

end Galerkin.Frame
end Tangential
