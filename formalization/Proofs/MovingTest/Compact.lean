module
public import Proofs.MovingTest.Integral

/-! Compact smooth fields and tests supported in a bounded tangential interval. -/
@[expose] public noncomputable section
namespace Tangential.MovingTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak Rates

variable {f g R : Field} {c : Cells}

lemma good_direction (hc : c.Lines) (hw : PositiveCell c.upper f)
    (hv : Varies f) (hR : Direction c f R) : Good R :=
  of_atlas ((hR.frame hv).atlas (SmoothRapid.y ((hc.normalized hw).higher hc)))

lemma compact_rapid (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : SmoothRapid f := by
  intro n
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => hf,fun b _ => ?_⟩
    obtain ⟨C,hC⟩ := (hs.mul_right (f':=fun x => exp (b*|x.1|))).exists_bound_of_continuous
      (hf.continuous.mul (by fun_prop))
    refine ⟨|C|+1,by positivity,fun _ x => ?_⟩
    rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    simpa only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)] using
      ((hC x).trans (le_abs_self C)).trans (lt_add_one _).le
  | succ n ih =>
    exact ⟨ih hf hs,ih (dx_smooth hf) (Trace.compact_x (hf.of_le (by simp)) hs),
      ih (dy_smooth hf) (Trace.compact_y (hf.of_le (by simp)) hs)⟩

lemma of_compact (hs : HasCompactSupport f) : CompactZ f :=
  ⟨Prod.snd '' tsupport f,hs.isCompact.image continuous_snd,fun s z hz =>
    image_eq_zero_of_notMem_tsupport (fun h => hz ⟨(s,z),h,rfl⟩)⟩

namespace CompactZ

lemma x (h : CompactZ f) : CompactZ (dx f) := by
  obtain ⟨K,hK,he⟩ := h
  refine ⟨K,hK,fun s z hz => ?_⟩
  simp only [dx,he _ z hz,deriv_const']

lemma y (h : CompactZ f) : CompactZ (dy f) := by
  obtain ⟨K,hK,he⟩ := h
  refine ⟨K,hK,fun s z hz => ?_⟩
  have hh : (fun t => f (s,t)) =ᶠ[𝓝 z] fun _ => (0:ℝ) :=
    (show ∀ᶠ t in 𝓝 z, t ∉ K from hK.isClosed.isOpen_compl.mem_nhds hz).mono fun _ hu => he _ _ hu
  rw [dy,hh.deriv_eq,deriv_const']

lemma add (h : CompactZ f) (k : CompactZ g) : CompactZ (f+g) := by
  obtain ⟨K,hK,he⟩ := h
  obtain ⟨J,hJ,hj⟩ := k
  exact ⟨K ∪ J,hK.union hJ,fun _ _ hz => by
    rw [Pi.add_apply,he _ _ (not_or.mp hz).1,hj _ _ (not_or.mp hz).2,add_zero]⟩

lemma sub (h : CompactZ f) (k : CompactZ g) : CompactZ (f-g) := by
  obtain ⟨K,hK,he⟩ := h
  obtain ⟨J,hJ,hj⟩ := k
  exact ⟨K ∪ J,hK.union hJ,fun _ _ hz => by
    rw [Pi.sub_apply,he _ _ (not_or.mp hz).1,hj _ _ (not_or.mp hz).2,sub_zero]⟩

lemma left (h : CompactZ f) (g : Field) : CompactZ (g*f) := by
  obtain ⟨K,hK,he⟩ := h
  exact ⟨K,hK,fun _ _ hz => by rw [Pi.mul_apply,he _ _ hz,mul_zero]⟩

lemma projected (h : CompactZ f) (hf : Good f) (hg : Good g) : compactLine (proj g f) := by
  obtain ⟨K,hK,he⟩ := h
  refine ⟨hg.projected hf,HasCompactSupport.intro hK (fun t ht => ?_)⟩
  simp only [proj,he _ t ht,zero_mul,integral_zero]

lemma operator (h : CompactZ f) (V : Field) : CompactZ (op V f) :=
  (h.left V).sub (h.x.x.add h.y.y)

end CompactZ

end Tangential.MovingTest

