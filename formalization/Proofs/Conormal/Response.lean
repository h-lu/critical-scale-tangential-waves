module
public import Proofs.EndsFull

@[expose] public noncomputable section
namespace Tangential.Conormal
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Galerkin Ends
variable {c : Cells} {W f : Field} {T a : ℝ}

structure Change (c : Cells) (W : Field) (T : ℝ) (f : Field) (a : ℝ) : Prop where
  base : Facts c W T
  core : Core T f
  even : EvenZ f
  eqn : A c.upper f = (2:ℝ) • (W*f) + (-2*a) • K W
  signal : c.signal f 0 = 1

lemma orbit (h : Facts c W T) : AxisOrbit c W T := ⟨h.wave.1,h.wave.least,h.wave.2.2.2.1⟩

lemma response (h : Facts c W T) : ∃ f a, Change c W T f a := by
  obtain ⟨b⟩ := frame h.lines h.wave.2.1
  obtain ⟨g,hg⟩ := b.axis_root (orbit h)
  obtain ⟨a,y,_,hy⟩ := hg.velocity
  let w := (orbit h).core b.lines
  let r := (-2*a) • (⟨_,w.good.angular⟩ : D T)
  have he : b.J (b.input w) y = D.embed r := by
    rw [hy.linear,b.angularOp_input]
    exact (map_smul D.embed _ _).symm
  exact ⟨_,a,h,b.jacobi_core w r he,hy.even,(b.J_classical w y r he).2,hy.signal⟩

lemma multiple_odd (h : Facts c W T) (he : EvenZ f) {r : ℝ} (hr : f = r • dy W) : f = 0 := by
  ext p
  have hh := he p.1 p.2
  rw [hr,Pi.smul_apply,Pi.smul_apply,h.odd,smul_neg] at hh
  rw [hr,Pi.smul_apply,Pi.zero_apply]
  exact neg_eq_self.mp hh

namespace Change
variable (h : Change c W T f a)
include h
lemma nz : a ≠ 0 := by
  intro ha
  obtain ⟨b⟩ := frame h.base.lines h.base.wave.2.1
  let w := (orbit h.base).core b.lines
  have hh : b.J (b.input w) (b.input ⟨_,h.core⟩) = 0 := by
    rw [b.J_input,← map_zero D.embed,(D.embed_injective b.pos).eq_iff,sub_eq_zero]
    apply Subtype.ext
    change A c.upper f = (2:ℝ) • (W*f)
    simpa [ha] using h.eqn
  have hk : CellKernel (some T) (c.U W) f := by
    have hh' := b.J_kernel w hh
    rw [b.B_val] at hh'
    exact hh'
  obtain ⟨r,hr⟩ := (h.base.kernel _).mp hk
  have hs := h.signal
  rw [multiple_odd h.base h.even hr,h.base.lines.signal_eq] at hs
  simp at hs

lemma pair :
    2*Tangential.pair (some T) (dy f) (dy W) +
      a*Tangential.pair (some T) (dy W) (dy W) ≠ 0 :=
  (orbit h.base).pair_ne h.base.lines h.core h.even h.eqn (h.signal.trans_ne one_ne_zero)

lemma jacobi : SlowJacobi (c.U W) (physicalVariation W f a) :=
  h.base.wave.1.variation h.base.lines h.base.wave.2.2.1 h.core h.eqn

lemma lap_f (p : Pt) : lap f p = 2*c.U W p*f p - 2*a*dy (dy W) p := by
  have he := congrFun h.eqn p
  simp only [A,K,Cells.U,liftLine,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,
    Pi.smul_apply,smul_eq_mul] at he ⊢
  linarith only [he]
end Change

end Tangential.Conormal
