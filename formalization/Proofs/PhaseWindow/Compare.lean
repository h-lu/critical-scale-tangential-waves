module
public import Proofs.PhaseWindow.Drift

/-! Comparing two rapidly decreasing families up to a fixed order. -/
@[expose] public noncomputable section
namespace Tangential.PhaseWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseUpper PhaseBuild PhaseBound

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {F G J : ℝ → Profile} {K L : ℝ → Speed} {p : Point} {k : Point → ℝ}

structure Close (I : ℝ) (n : ℕ) (F G : ℝ → Profile) : Prop where
  left : Rapid (window I) 0 F
  right : Rapid (window I) 0 G
  error : Rapid (window I) n (F-G)

lemma Close.of_left (hf : Rapid (window I) 0 F) (he : Rapid (window I) n (F-G)) :
    Close I n F G := by
  refine ⟨hf,?_,he⟩
  simpa only [sub_sub_cancel] using hf.sub (he.lower (Nat.zero_le n))

lemma Close.of_right (hg : Rapid (window I) 0 G) (he : Rapid (window I) n (F-G)) :
    Close I n F G := by
  refine ⟨?_,hg,he⟩
  simpa only [sub_add_cancel] using (he.lower (Nat.zero_le n)).add hg

variable {U V : ℝ → Profile}

lemma Close.sub (h : Close I n F G) (k : Close I n U V) : Close I n (F-U) (G-V) := by
  refine ⟨h.left.sub k.left,h.right.sub k.right,?_⟩
  rw [show F-U-(G-V) = F-G-(U-V) by abel]
  exact h.error.sub k.error

lemma Close.scale (h : Close I n F G) (a : ℝ) :
    Close I n (fun t => a • F t) (fun t => a • G t) := by
  refine ⟨h.left.const_mul a,h.right.const_mul a,?_⟩
  simpa only [Pi.sub_apply,smul_sub] using! h.error.const_mul a

lemma Close.factor (h : Close I n F G) (hu : Moderate (window I) 0 U)
    (hv : Moderate (window I) n (U-V)) : Close I n (U*F) (V*G) := by
  apply Close.of_left (hu.times h.left)
  rw [show U*F-V*G = U*(F-G)+(U-V)*G by ring]
  have ha := hu.times h.error
  rw [zero_add] at ha
  exact ha.add (hv.times h.right)

lemma Close.mul (h : Close I n F G) (k : Close I n U V) : Close I n (F*U) (G*V) :=
  k.factor h.left.moderate h.error.moderate

lemma diff_sub (hf : smooth (window I) F) (hg : smooth (window I) G) (v : WPoint) :
    Near (window I) (PhaseBound.diff v (F-G))
      (PhaseBound.diff v F - PhaseBound.diff v G) := by
  filter_upwards [hf.differentiable,hg.differentiable] with t ht hs x hx
  filter_upwards [ht x hx,hs x hx] with y hy hz
  simp only [PhaseBound.diff,Pi.sub_apply,fderiv_sub hy hz,sub_apply]

lemma Close.normal (h : Close I n F G) : Close I n (ds F) (ds G) := by
  refine ⟨ds_rapid h.left,ds_rapid h.right,(h.error.next vertical).congr ?_⟩
  apply (diff_sub h.left.reg h.right.reg vertical).trans
  filter_upwards [ds_eq h.left.reg,ds_eq h.right.reg] with t ht hs x hx
  exact (ht x hx).sub (hs x hx)

lemma Close.angle (h : Close I n F G) (hg : g.Admissible) : Close I n (angleD F) (angleD G) := by
  refine ⟨angle_rapid hg h.left,angle_rapid hg h.right,(angle_rapid hg h.error).congr ?_⟩
  filter_upwards [h.left.reg.differentiable,h.right.reg.differentiable] with t ht hs x hx
  filter_upwards [ht x hx,hs x hx] with y hy hz
  simp only [angleD,angular,Pi.sub_apply,fderiv_sub hy hz,sub_apply]

lemma Close.move (h : Close I n F G) (hg : g.Admissible)
    (hk : Bounded (actions I) 0 K) (hr : Bounded (actions I) n (K-L)) :
    Close I n (PhaseWindow.move K F) (PhaseWindow.move L G) := by
  have hu := (h.angle hg).factor (pull_bounded hg hk).moderate
    (V:=pull L) (pull_bounded hg hr).moderate
  refine Close.of_left (move_rapid hg h.left hk) ?_
  rw [move_eq,move_eq,add_sub_add_comm,← mul_sub]
  have hl := (h.error.next along).congr (diff_sub h.left.reg h.right.reg along)
  have hw := (parameter (window I)).moderate.times hl
  rw [zero_add] at hw
  exact hw.add hu.error

lemma Close.near_right (h : Close I n F G) (he : Near (window I) G J) :
    Close I n F J := by
  refine Close.of_left h.left (h.error.congr ?_)
  filter_upwards [he] with t ht x hx
  exact (EventuallyEq.refl _ (F t)).sub (ht x hx)

lemma Close.transfer (h : Close I n F G) (hg : Rapid (window I) n G) :
    Rapid (window I) n F := by simpa only [sub_add_cancel] using h.error.add hg

end Tangential.PhaseWindow
