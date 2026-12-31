module
public import Proofs.Traces.Error

/-! Continuity in the sup norm on the fixed angular cell and the
linear change of parameter. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Galerkin PeriodLaw Set Finset

lemma single_vanish {m : ℕ} {l : Table} (h : TraceZero m [l]) :
    Vanishes (fun p => |p.1|) 1 (eval m l unit) := by
  have he : predict m 1 [l] unit 1 = ((D:ℝ)⁻¹) • eval m l unit := by
    ext p
    simp [predict,poly,div_eq_inv_mul]
  have g : Modes (eval m l unit) (eval m l normal) (eval m l angle) := chunk_modes m 0 l
  have h₀ := predict_vanish h 1 1
  rw [he] at h₀
  have hd : (D:ℝ)⁻¹ ≠ 0 := by rw [D_cast]; positivity
  refine vanish_X g.smooth (fun p hp => ?_) g.axis (fun p hp => ?_)
  · exact (mul_eq_zero.mp (h₀.zero p hp)).resolve_left hd
  have hz := predict_edge h 1 1 p.2 (.inr rfl) p.1 hp
  rw [predict,poly] at hz
  simp only [sum_range_one,one_pow,one_mul,List.getElem?_cons_zero,Option.getD_some,
    div_eq_zero_iff] at hz
  rw [g.xx,Pi.smul_apply,hz.resolve_right (by rw [D_cast]; positivity),smul_zero]

def oneSeed {m : ℕ} {l : Table} (h : TraceZero m [l]) : SupField :=
  BoundedContinuousFunction.ofNormedAddCommGroup (seed (eval m l unit))
    (smooth_affineX ((single_vanish h).smooth_clip continuous_fst.abs) _ _).continuous
    (tableWeight m unit 0 l) fun p => by
      rw [Real.norm_eq_abs,seed_apply]
      split
      · exact eval_bound ..
      rw [abs_zero]; positivity

lemma TraceZero.get {m : ℕ} {u : Tables} (h : TraceZero m u) (i : ℕ) :
    TraceZero m [u[i]?.getD []] := by
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  cases hi : u[i]? with
  | none => simp
  | some t => exact h t (List.mem_of_getElem? hi)

namespace Panel
variable {v : Panel} {δ j a : ℝ}

def left (v : Panel) := (v.lo:ℝ)/1000
def right (v : Panel) := (v.hi:ℝ)/1000
def coord (v : Panel) (k : ℝ) := ((v.hi:ℝ)+v.lo-2000*k)/(v.hi-v.lo:ℝ)

def Spectral (v : Panel) (V : Line) (δ : ℝ) := ∀ t : ℝ, |t| ≤ 1 →
  Second V (tau/v.k t) (physical (v.k t) (v.W unit t)) δ

namespace Legal
variable (h : v.Legal δ j a)

def curve (t : ℝ) : SupField :=
  ((D:ℝ)⁻¹) • ∑ i ∈ range 4, t^i • oneSeed (h.trace.get i)

include h

lemma curve_eq (t : ℝ) : (h.curve t : Field) = seed (v.W unit t) := by
  ext p
  simp only [curve,_root_.smul_apply,_root_.sum_apply,
    smul_eq_mul,show ∀ i, oneSeed (h.trace.get i) p =
      seed (eval 39 (v.u[i]?.getD []) unit) p from fun _ => rfl,seed_apply]
  split
  · exact (div_eq_inv_mul ..).symm
  simp

lemma cont_curve : Continuous h.curve := by
  unfold curve
  fun_prop

lemma strictR : (v.lo:ℝ) < v.hi := by exact_mod_cast h.strict

lemma coord_left : v.coord v.left = 1 := by
  have hh := sub_pos.mpr h.strictR
  rw [coord,left,div_eq_iff hh.ne']
  ring

lemma coord_right : v.coord v.right = -1 := by
  have hh := sub_pos.mpr h.strictR
  rw [coord,right,div_eq_iff hh.ne']
  ring

lemma k_coord (w : ℝ) : v.k (v.coord w) = w := by
  have hh := sub_pos.mpr h.strictR
  rw [k,coord,← neg_sub (v.hi:ℝ) v.lo,neg_mul,mul_div_cancel₀ _ hh.ne']
  ring

lemma coord_bound {w : ℝ} (hw : w ∈ Icc v.left v.right) : |v.coord w| ≤ 1 := by
  have hh := sub_pos.mpr h.strictR
  rw [coord,abs_le,le_div_iff₀ hh,div_le_iff₀ hh]
  unfold left right at hw
  constructor <;> linarith [hw.1,hw.2]

lemma band {c : Cells} (hc : c.Lines) (hs : v.Spectral c.upper δ) :
    Band c.upper (Icc v.left v.right) δ (h.curve ∘ v.coord) := by
  refine ⟨(h.cont_curve.comp (show Continuous v.coord by unfold coord; fun_prop)).continuousOn,?_⟩
  intro w hw
  have ht := h.coord_bound hw
  have hk := h.kpos ht
  have hh := h.trial hc ht (mul_div_cancel₀ tau hk.ne') (hs _ ht)
  rw [h.k_coord] at hh
  rw [Function.comp_apply,h.curve_eq]
  exact hh

lemma descend {c : Cells} {F : ℝ → Field} {P : Line} {b : Frame c tau}
    (hp : ValleyPath c F P) (hs : v.Spectral c.upper δ)
    (h₀ : Located b F P v.right (h.curve (-1)) (δ/4)) :
    Located b F P v.left (h.curve 1) (δ/6) := by
  have hl : 0 < (v.lo:ℝ) := by exact_mod_cast h.pos
  have hh := Band.descend (m:=b) hp (h.band hp.lines hs)
    (by unfold left; positivity) (by unfold left right; linarith [h.strictR])
  rw [Function.comp_apply,h.coord_right,Function.comp_apply,h.coord_left] at hh
  exact hh h₀

end Legal
end Panel
end Tangential.Certificate
