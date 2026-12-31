module
public import Proofs.Graph.Stretch

/-! Pullback of the equation under a change of speed. Elliptic regularity
is used on the plane, with the actual lifted functions and test fields. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin MeasureTheory Filter
open scoped Topology ContDiff
variable {T L r : ℝ} {c : Cells} {f g : Field}

lemma D.embed_injective (ht : 0 < T) : Function.Injective (D.embed (T:=T)) := by
  intro f g h
  have he : D.embed (f-g) = 0 := by rw [map_sub,h,sub_self]
  have hh := D.ae (f-g)
  rw [he] at hh
  have ha : Allowed (some T) (f-g).val := ⟨ht,(f-g).good.period⟩
  apply sub_eq_zero.mp
  exact Subtype.ext <| ha.eq_zero (f-g).good.smooth.continuous (hh.symm.trans (Lp.coeFn_zero ..))

namespace Galerkin.Frame
variable (b : Frame c T)

def principal (r : ℝ) : H T →L[ℝ] H T :=
  ContinuousLinearMap.id ℝ _ + (r^2-1) • b.angularOp

def equationMap (r : ℝ) (x : H T) := b.principal r x - b.prod x x

lemma principal_apply (r : ℝ) (x : H T) :
    b.principal r x = x + (r^2-1) • b.angularOp x := rfl
@[simp] lemma principal_one (x : H T) : b.principal 1 x = x := by simp [principal_apply]

def speedCore (r : ℝ) (x : D T) : D T :=
  b.opCore x + (r^2-1) • (⟨_,x.good.angular⟩ : D T)

lemma principal_input (r : ℝ) (x : D T) :
    b.principal r (b.input x) = D.embed (b.speedCore r x) := by
  rw [principal_apply,b.angularOp_input,speedCore,map_add,map_smul]
  rfl

lemma core_equationMap (r : ℝ) (x : D T) : b.equationMap r (b.input x) = 0 ↔
    A c.upper x.val + (r^2-1) • K x.val = x.val*x.val := by
  rw [equationMap,sub_eq_zero,b.principal_input,b.prod_input,(D.embed_injective b.pos).eq_iff]
  exact Subtype.ext_iff

lemma physical_regular (hr : 0 < r) (he : r*L = T) (x : H T)
    (hg : (b.principal r x : Field) =ᵐ[volume.restrict (region (some T))] g)
    (hgc : Continuous g) (hgp : Period g T)
    {G : ℂ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (h : ∀ z, 2*c.upper (coord z).1*stretch r (b.B x) (coord z) - stretch r g (coord z) =
        G (z,stretch r (b.B x) (coord z))) :
    ContDiff ℝ 2 (stretch r (b.B x)) ∧ A c.upper (stretch r (b.B x)) = stretch r g := by
  obtain ⟨u,hu⟩ := b.approximate x
  have hl : 0 < L := pos_of_mul_pos_right (he.symm ▸ b.pos : 0 < r*L) hr.le
  have hc : Continuous (stretchPt r) := continuous_fst.prodMk (continuous_const.mul continuous_snd)
  refine poisson_limit b.lines.isUpper.smooth
    (fun n => ((u n).good.stretch he).regular hl b.lines.isUpper)
    ((b.in_mass hu).stretch hr he) ?_ ((b.B x).continuous.comp hc)
    ((b.period x).stretch he) (hgc.comp hc) (hgp.stretch he) hG h
  simp_rw [A_stretch]
  apply InMass.stretch _ hr he
  have hl₂ := (Lp.memLp _).ae_eq hg
  refine ⟨fun n => (b.speedCore r (u n)).good.l2,hl₂,?_⟩
  rw [show hl₂.toLp g = b.principal r x from Lp.ext (hl₂.coeFn_toLp.trans hg.symm)]
  have ht := ((b.principal r).continuous.tendsto x).comp hu
  simp only [Function.comp_def,b.principal_input] at ht
  exact ht

lemma physical_equation (hr : 0 < r) (he : r*L = T) {x : H T} (hx : b.equationMap r x = 0) :
    DeficitPDE c.upper (stretch r (b.B x)) := by
  let G : ℂ × ℝ → ℝ := fun p => 2*c.upper (coord p.1).1*p.2 - p.2*p.2
  have hG : ContDiff ℝ 1 G := by
    have hz := coord.contDiff.comp (contDiff_fst (E:=ℂ) (F:=ℝ) (n:=(1:ℕ∞ω)))
    have hu := b.lines.isUpper.smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    exact ((contDiff_const.mul (hu.comp (contDiff_fst.comp hz))).mul contDiff_snd).sub
      (contDiff_snd.mul contDiff_snd)
  have ha := (b.B x).continuous
  obtain ⟨hd,hh⟩ := b.physical_regular hr he x
    ((EventuallyEq.of_eq (congrArg (fun y : H T => (y : Field)) (sub_eq_zero.mp hx))).trans
      (b.prod_ae x x)) (ha.mul ha) ((b.period x).mul (b.period x)) hG (fun _ => rfl)
  refine ⟨hd,fun p => ?_⟩
  have h := congrFun hh p
  simp only [A,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,liftLine,
    stretch_apply] at h ⊢
  linarith only [h]

lemma physical_positive (hr : 0 < r) (he : r*L = T) {x : H T} (hx : b.equationMap r x = 0)
    (hn : (b.B x : Field) ≠ 0) :
    PositiveCell c.upper (stretch r (b.B x)) := by
  have hb : BoundedField (stretch r (b.B x)) :=
    ⟨‖b.B x‖,fun p _ => (b.B x).norm_coe_le_norm (stretchPt r p)⟩
  refine ((b.physical_equation hr he hx).alternative hb b.lines.1.1.continuous
    (fun s => (abs_nonneg _).trans (b.lines.isUpper.above s).le)).resolve_left (fun hz => hn ?_)
  rw [← stretch_inv hr (b.B x),hz,map_zero]

end Galerkin.Frame
end Tangential

