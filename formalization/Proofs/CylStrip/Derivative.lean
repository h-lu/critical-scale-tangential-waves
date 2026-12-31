module
public import Proofs.CylStrip.Smooth

/-! Uniform differentiation of the translated coefficient in the supremum norm. -/
@[expose] public noncomputable section
namespace Tangential.CylStrip
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

variable {R S : ℝ} {p t q : Pt} {χ η ζ : Field} {n : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : Pt → E}
def row (x y : E) : Pt →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight x + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y

lemma row_apply (x y : E) (p : Pt) : row x y p = p.1 • x + p.2 • y := rfl

lemma row_smooth {n : ℕ∞ω} (hF : ContDiff ℝ n F) (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (fun t => row (F t) (G t)) :=
  (((ContinuousLinearMap.smulRightL ℝ Pt E (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff).comp hF).add
    (((ContinuousLinearMap.smulRightL ℝ Pt E (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff).comp hG)

lemma row_cont (hF : Continuous F) (hG : Continuous G) :
    Continuous (fun t => row (F t) (G t)) :=
  (row_smooth (n:=0) (by simpa) (by simpa)).continuous
end

def ev (p : Pt) : SupField →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ p

lemma promote {F : Pt → SupField} {G : Pt → Pt →L[ℝ] SupField}
    (hG : Continuous G) (hF : ∀ p t : Pt, HasFDerivAt ((ev p) ∘ F) ((ev p).comp (G t)) t)
    (t : Pt) : HasFDerivAt F (G t) t := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp
    (hG.continuousAt.eventually (Metric.ball_mem_nhds (G t) hε))
  filter_upwards [Metric.ball_mem_nhds t hδ] with y hy
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro p
  have hd (z : Pt) : HasFDerivAt (fun x => ev p (F x) - ev p (G t x))
      ((ev p).comp (G z) - (ev p).comp (G t)) z :=
    (hF p z).sub ((ev p).comp (G t)).hasFDerivAt
  have h (z) (hz : z ∈ Metric.ball t δ) : ‖(ev p).comp (G z) - (ev p).comp (G t)‖ ≤ ε := by
    have hh : ‖G z - G t‖ < ε :=
      (dist_eq_norm (G z) (G t)).symm.trans_lt (hb (Metric.mem_ball.mp hz))
    apply ContinuousLinearMap.opNorm_le_bound _ hε.le
    intro x
    exact (((G z-G t) x).norm_coe_le_norm p).trans ((G z-G t).le_of_opNorm_le hh.le x)
  have he := (convex_ball t δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hd z).hasFDerivWithinAt) h (Metric.mem_ball_self hδ) hy
  change ‖ev p (F y - F t - G t (y-t))‖ ≤ _
  rw [map_sub,map_sub,map_sub,map_sub]
  exact le_trans (le_of_eq (congrArg norm (by abel))) he

lemma scalar_deriv (hf : Smooth T f) (p t : Pt) :
    HasFDerivAt (fun q => f (p+q)) (row (dx f (p+t)) (dy f (p+t))) t := by
  have he : fderiv ℝ f (p+t) = row (dx f (p+t)) (dy f (p+t)) := by
    apply ContinuousLinearMap.ext
    intro q
    rw [row_apply,dx_eq (hf.diff _),dy_eq (hf.diff _),← map_smul,← map_smul,← map_add]
    simp
  rw [← he]
  simpa using! (hf.diff (p+t)).hasFDerivAt.comp t ((hasFDerivAt_id (𝕜:=ℝ) t).const_add p)

lemma local_deriv (hχ : Strip T R χ) (hf : Smooth T f) (t : Pt) :
    HasFDerivAt (localize hχ hf)
      (row (localize hχ hf.first t) (localize hχ hf.second t)) t := by
  apply promote (row_cont (local_cont hχ hf.first) (local_cont hχ hf.second))
  intro p q
  have hh := (scalar_deriv hf p q).const_mul (χ p)
  convert hh using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro r
  change r.1 * (χ p * dx f (p+q)) + r.2 * (χ p * dy f (p+q)) =
    χ p * (r.1 * dx f (p+q) + r.2 * dy f (p+q))
  ring

theorem local_smooth (hχ : Strip T R χ) (hf : Smooth T f) :
    ContDiff ℝ ∞ (localize hχ hf) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero => simpa using local_cont hχ hf
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun t => (local_deriv hχ hf t).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (localize hχ hf) = fun t => row (localize hχ hf.first t)
        (localize hχ hf.second t) from funext fun t => (local_deriv hχ hf t).fderiv]
    exact row_smooth (ih hf.first) (ih hf.second)

end Tangential.CylStrip
