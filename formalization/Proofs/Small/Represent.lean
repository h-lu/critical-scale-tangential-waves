module
public import Proofs.Small.Spectrum

/-! Passing angular derivatives through the graph coordinates.
The comparison fields are only C² at the edge of their support. -/
@[expose] public noncomputable section
namespace Tangential.Small
open MeasureTheory Galerkin Filter Set
open scoped RealInnerProductSpace

abbrev Space := H tau
def Rep (x : Space) (f : Field) :=
  (x : Field) =ᵐ[volume.restrict (region (some tau))] f

variable {x y z : Space} {f g : Field} {c : Cells} {b : Frame c tau}

namespace Rep
lemma eq (h : Rep x f) (k : Rep y f) : x = y := Lp.ext (h.trans k.symm)
lemma add (h : Rep x f) (k : Rep y g) : Rep (x+y) (f+g) :=
  (Lp.coeFn_add x y).trans (EventuallyEq.add h k)
lemma sub (h : Rep x f) (k : Rep y g) : Rep (x-y) (f-g) :=
  (Lp.coeFn_sub x y).trans (EventuallyEq.sub h k)
lemma smul (h : Rep x f) (a : ℝ) : Rep (a • x) (a • f) :=
  (Lp.coeFn_smul a x).trans (h.mono fun _ hx => congrArg (a • ·) hx)
lemma norm (h : Rep x f) : ‖x‖ = N tau f := (massNorm_of_ae h).symm
lemma inner (h : Rep x f) (k : Rep y g) : ⟪x,y⟫ = pair (some tau) f g := pair_of_ae h k
lemma mem (h : Rep x f) : L2Cell (some tau) f := (Lp.memLp x).ae_eq h
lemma zero : Rep 0 0 := Lp.coeFn_zero ..
end Rep

def HasGraph (b : Frame c tau) (x : Space) (f : Field) :=
  (b.B x : Field) = f ∧ Rep x (A c.upper f) ∧ Rep (b.angularOp x) (K f)

structure Angular (f : Field) : Prop where
  smooth : ContDiff ℝ 2 f
  per : Period f tau
  l2 : L2Cell (some tau) f
  y : L2Cell (some tau) (dy f)
  yy : L2Cell (some tau) (dy (dy f))

namespace Angular

lemma of_core (h : Core tau f) : Angular f :=
  ⟨c2 h.smooth,h.period,h.l2,h.second.l2,h.second.second.l2⟩

lemma pair_k (h : Angular f) (k : Angular g) :
    pair (some tau) f (K g) = pair (some tau) (dy f) (dy g) := by
  have hf := h.smooth.differentiable (by decide)
  have hg := diff_dy k.smooth
  have hy := h.y.integrable_mul k.y
  have hz := h.l2.integrable_mul k.yy
  have hi : IntegrableOn (dy (f*dy g)) (region (some tau)) := by
    rw [dy_mul hf hg]; exact hy.add hz
  have he := region_dy_zero (hf.mul hg) (t:=some tau)
    ⟨tau_pos,h.per.mul (k.per.dy (k.smooth.differentiable (by decide)))⟩
    (h.l2.integrable_mul k.y) hi
  rw [dy_mul hf hg,integral_add' hy hz] at he
  rw [pair,K,pair]
  simp only [Pi.mul_apply,Pi.neg_apply,mul_neg,integral_neg] at he ⊢
  exact (eq_neg_of_add_eq_zero_left he).symm

lemma identify (h : Angular f) (hb : (b.B x : Field) = f) :
    Rep (b.angularOp x) (K f) := by
  let km : L2Cell (some tau) (K f) := h.yy.neg
  have he : b.angularOp x = km.toLp _ := by
    apply ext_inner_right ℝ
    intro y
    refine (D.embed_dense b).induction_on
      (p:=fun v => ⟪b.angularOp x,v⟫ = ⟪km.toLp (K f),v⟫) y
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro u
    rw [← b.R_input,b.angular_green,b.R_input,b.angularOp_input,
      pair_of_ae (b.R_ae x) (D.ae _),pair_of_ae km.coeFn_toLp (D.ae _),hb]
    change pair (some tau) f (K u.val) = pair (some tau) (K f) u.val
    have hu := of_core u.good
    rw [pair_comm _ (K f),h.pair_k hu,hu.pair_k h,pair_comm]
  rw [he]
  exact km.coeFn_toLp

lemma graph (h : Angular f) (b : Frame c tau) (hi : L2Cell (some tau) (A c.upper f)) :
    ∃ x, HasGraph b x f := by
  have he := b.B_of_image h.smooth h.per h.l2 hi.coeFn_toLp
  exact ⟨_,he,hi.coeFn_toLp,h.identify he⟩

end Angular

lemma HasGraph.val (h : HasGraph b x f) : Rep (b.R x) f := by
  rw [← h.1]
  exact b.R_ae _

lemma HasGraph.mul (h : HasGraph b x f) (k : HasGraph b y g) :
    Rep (b.prod x y) (f*g) := by
  rw [← h.1,← k.1]
  exact b.prod_ae ..

end Tangential.Small
