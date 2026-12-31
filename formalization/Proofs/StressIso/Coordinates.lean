module
public import Proofs.StressIso.Green
public import Proofs.Local.Physical
public import Proofs.Continuation.Reflection

/-! Weak angular coordinates for the confining operator on a cylinder of length T. -/
@[expose] public noncomputable section
namespace Tangential.StressGraph
open Set Filter MeasureTheory Galerkin
open scoped ContDiff Topology RealInnerProductSpace

variable {c : Cells} {T k : ℝ} {x y : H T} {f g : Field} {v : GraphJet}

structure Scale (T k : ℝ) : Prop where
  pos : 0 < k
  eq : k*T = tau

def Image (k : ℝ) (x : H T) (f : Field) :=
  (x : Field) =ᵐ[volume.restrict (region (some T))] stretch k f

lemma pull_ae {r L : ℝ} (hr : 0 < r) (he : r*L = T)
    (h : f =ᵐ[volume.restrict (region (some T))] g) :
    stretch r f =ᵐ[volume.restrict (region (some L))] stretch r g := by
  have hm : QuasiMeasurePreserving (stretchPt r)
      (volume.restrict (region (some L))) (volume.restrict (region (some T))) :=
    ⟨(measurable_stretch _).aemeasurable,by rw [map_stretch hr he]; exact Measure.smul_absolutelyContinuous⟩
  exact hm.ae_eq_comp h

lemma Scale.inv (h : Scale T k) : k⁻¹*tau = T := by rw [← h.eq,inv_mul_cancel_left₀ h.pos.ne']

lemma Scale.iff (h : Scale T k) :
    (stretch k f =ᵐ[volume.restrict (region (some T))] stretch k g) ↔
      f =ᵐ[volume.restrict (slab tau)] g := by
  refine ⟨fun hh => ?_,pull_ae h.pos h.eq⟩
  simpa only [stretch_inv h.pos,region] using pull_ae (inv_pos.mpr h.pos) h.inv hh

namespace Image

lemma congr (h : Image k x f) (hs : Scale T k)
    (he : f =ᵐ[volume.restrict (slab tau)] g) : Image k x g := h.trans (hs.iff.mpr he)

lemma eq (h : Image k x f) (h' : Image k y f) : x = y := Lp.ext (h.trans h'.symm)

lemma cancel (h : Image k x f) (hs : Scale T k) (h' : Image k x g) :
    f =ᵐ[volume.restrict (slab tau)] g := hs.iff.mp (h.symm.trans h')

lemma mem (h : Image k x f) (hs : Scale T k) : L2Cell Ang f := by
  have hh : L2Cell (some T) (stretch k f) := (Lp.memLp x).ae_eq h
  simpa only [stretch_inv hs.pos] using hh.stretch (inv_pos.mpr hs.pos) hs.inv

lemma norm (h : Image k x f) (hs : Scale T k) : ‖x‖ = Real.sqrt k⁻¹ * N tau f :=
  (massNorm_of_ae h).symm.trans (massNorm_stretch (h.mem hs) hs.pos hs.eq)

lemma dual (h : Image k x f) (hs : Scale T k) (h' : Image k y g) :
    ⟪x,y⟫ = k⁻¹ * pair Ang f g := (pair_of_ae h h').trans
      (pair_stretch (h.mem hs) (h'.mem hs) hs.pos hs.eq)

lemma even (h : Image k x f) (b : Frame c T) (hs : Scale T k)
    (hp : Period f tau) (he : EvenZ f) : b.act .reverse x = x := by
  have hf := he.stretch k
  have e : stretch (-1) (stretch k f) = stretch k f := by
    funext p; rw [stretch_apply,neg_one_mul,hf]
  apply b.ext_inner
  intro u
  have hu := b.act_input .reverse u
  have hr : (b.act .reverse (b.input u) : Field) =ᵐ[volume.restrict (region (some T))]
      stretch (-1) (A c.upper u.val) := by
    rw [hu]
    exact (b.input_ae _).trans (.of_eq (Turn.reverse.operator c.upper u))
  have hz := b.act_inner .reverse x (b.act .reverse (b.input u))
  rw [b.reflect_twice,pair_of_ae h hr] at hz
  rw [hz,pair_of_ae h (b.input_ae u)]
  exact (congrArg (fun a => pair (some T) a (stretch (-1) (A c.upper u.val))) e.symm).trans
    (pair_reverse (hp.stretch hs.eq) (u.good.operator b.lines.isUpper).period)
end Image

variable (b : Frame c T)

lemma scaled_core (hs : Scale T k) (f : Field) :
    graphOp c.upper k (graphJet (stretch k⁻¹ f)) = stretch k⁻¹ (A c.upper f) := by
  ext p
  simp only [graphOp,graphJet,A,lap,dx_stretch,ddy_stretch,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,Pi.mul_apply,smul_eq_mul,stretch_apply,Pi.neg_apply,liftLine]
  field_simp [hs.pos.ne']
  ring

lemma core_image (hs : Scale T k) (u : D T) : Image k (D.embed u) (stretch k⁻¹ u.val) := by
  rw [Image,stretch_back hs.pos]; exact D.ae _

lemma core_input (hs : Scale T k) (u : D T) :
    Image k (b.input u) (graphOp c.upper k (graphJet (stretch k⁻¹ u.val))) := by
  rw [scaled_core hs,Image,stretch_back hs.pos]; exact b.input_ae _

lemma inverse (hs : Scale T k) (hv : GraphDomain v)
    (hx : Image k x (graphOp c.upper k v)) : Image k (b.R x) v.1.1 := by
  have hi := hv.squares.1.stretch hs.pos hs.eq
  have hy : Image k (hi.toLp _) v.1.1 := hi.coeFn_toLp
  suffices b.R x = hi.toLp _ by rw [this]; exact hy
  apply b.ext_inner
  intro u
  rw [b.R_green,b.R_input,hx.dual hs (core_image hs u),hy.dual hs (core_input b hs u),
    green b.lines hv (u.good.stretch hs.inv)]

include b in
lemma solve (hs : Scale T k) (hv : GraphDomain v) :
    ∃ x : H T, Image k x (graphOp c.upper k v) := by
  obtain ⟨_,_,hh⟩ := graph_bound b.lines.isUpper k
  exact ⟨((hh v hv).1.stretch hs.pos hs.eq).toLp _,MemLp.coeFn_toLp _⟩

lemma image_iff (hs : Scale T k) (hv : GraphDomain v) :
    Image k x (graphOp c.upper k v) ↔ Image k (b.R x) v.1.1 := by
  refine ⟨inverse b hs hv,fun h => ?_⟩
  obtain ⟨y,hy⟩ := solve b hs hv
  rw [b.R_injective (h.eq (inverse b hs hv hy))]
  exact hy

end Tangential.StressGraph
