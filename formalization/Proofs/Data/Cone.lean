module
public import Proofs.Data.Line

/-! The pointwise cone identity, with a residual that controls both
the adjusted section and its removed component. -/
@[expose] public noncomputable section
namespace Tangential.Data
open MeasureTheory Set Filter

variable {p u v d q V g : Line} {γ : ℝ}

lemma weighted_norm (hp : NormalBound (liftLine p)) (hu : RapidLine u) :
    Integrable (fun x => p x*u x^2) := (hu.decay.sq.mul_left hp).slice 0

lemma separate (hp : NormalBound (liftLine p)) (hu : RapidLine u) (hd : RapidLine d) :
    lineQ univ p (u,d) = norm2 d + ∫ x, p x*u x^2 := by
  simp only [lineQ,Measure.restrict_univ,norm2]
  exact integral_add hd.square (weighted_norm hp hu)

lemma weighted_remove (hp : NormalBound (liftLine p)) (hu : RapidLine u) (a : ℝ) :
    (∫ x, p x*remove u a x^2) =
      (∫ x, p x*u x^2) - 2*a*(∫ x, p x*u x*eGauss x) + a^2*(∫ x, p x*eGauss x^2) := by
  have hk : Integrable (fun x => p x*u x*eGauss x) :=
    (show RapidLine (p*u) from ⟨hu.decay.mul_left hp⟩).times RapidLine.e
  have hl : Integrable (fun x => p x*u x^2 - 2*a*(p x*u x*eGauss x)) :=
    (weighted_norm hp hu).sub (hk.const_mul _)
  rw [← integral_const_mul,← integral_sub (weighted_norm hp hu) (hk.const_mul _),
    ← integral_const_mul,← integral_add hl ((weighted_norm hp RapidLine.e).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [remove,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring

lemma SectionEquation.q_adjust (h : SectionEquation p u d q) (a : ℝ) :
    lineQ univ p (remove u a,removeD d a) = dot q u-2*a*dot q eGauss+
      a^2*lineQ univ p (eGauss,_root_.deriv eGauss) := by
  have h1 := h.ibp h.val h.slope h.deriv
  rw [show dot d d = norm2 d by simp [dot,norm2,sq]] at h1
  simp_rw [mul_assoc,← sq] at h1
  have h2 := h.ibp RapidLine.e RapidLine.e' (fun x => (Rank.e_deriv x).differentiableAt.hasDerivAt)
  rw [separate h.bound (h.val.remove a) (h.slope.removeD a),
    separate h.bound RapidLine.e RapidLine.e',weighted_remove h.bound h.val,
    removeD,h.slope.norm_sub RapidLine.e',h1,h2]
  ring

def alpha (u v : Line) := (dot v eGauss + κCone*dot u eGauss)/(2*κCone)
def phi (u v : Line) := dot v u - 2*κCone*alpha u v^2
def diff (u v q : Line) := norm2 v + dot q u - 2*alpha u v*(dot q eGauss + κCone*dot v eGauss)
def cone (p u d : Line) (γ : ℝ) :=
  lineQ univ p (u,d) - γ^2*norm2 u + (γ+κCone)^2*dot u eGauss^2

lemma proj_sub (hv : RapidLine v) (hu : RapidLine u) (γ : ℝ) :
    dot (v-γ • u) eGauss = dot v eGauss - γ * dot u eGauss := by
  unfold dot
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc]
  rw [integral_sub (hv.times RapidLine.e) ((hu.times RapidLine.e).const_mul _),integral_const_mul]

set_option maxHeartbeats 500000 in
lemma SectionEquation.identity (h : SectionEquation p u d q) (hv : RapidLine v) (γ : ℝ) :
    let a := alpha u v
    diff u v q - 2*γ*phi u v =
      (norm2 (v-γ • u)-dot (v-γ • u) eGauss^2) +
      cone p (remove u a) (removeD d a) γ +
      (2*κCone*γ-κCone^2-lineQ univ p (eGauss,_root_.deriv eGauss))*a^2 := by
  dsimp only [diff,phi,cone]
  rw [h.q_adjust,hv.norm_sub h.val,proj_sub hv h.val,h.val.proj,
    show norm2 (remove u (alpha u v)) = _ from h.val.norm_sub RapidLine.e (alpha u v),
    show norm2 eGauss = 1 from Rank.e_total]
  unfold alpha κCone
  ring

lemma cone_bound {ε : ℝ} (hr : RankTest V g γ ε)
    (h : SectionEquation (fun x => V x-2*g x) u d q)
    (he : ∀ x, u (-x) = u x) (hv : RapidLine v) :
    ε*(norm2 (remove u (alpha u v)) + alpha u v^2) ≤ diff u v q - 2*γ*phi u v := by
  let a := alpha u v
  have he' : ∀ᵐ x, remove u a (-x) = remove u a x := by
    refine Eventually.of_forall fun x => ?_
    simp only [remove,Pi.sub_apply,Pi.smul_apply,he,eGauss,Rank.E_symm]
  have h1 : ε * norm2 (remove u a) ≤ cone (fun x => V x-2*g x) (remove u a) (removeD d a) γ := by
    simpa only [lineMass,norm2,Measure.restrict_univ,dot,cone] using hr.2.2 _ (h.domain a) he'
  have h2 := (hv.sub (h.val.scale γ)).proj_le
  have h3 := mul_le_mul_of_nonneg_right hr.2.1 (sq_nonneg a)
  rw [h.identity hv γ]
  unfold a at *
  linarith only [h1,h2,h3]

end Tangential.Data
