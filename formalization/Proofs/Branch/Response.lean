module
public import Proofs.Branch.Overtone

/-! Identification of the Hilbert-space response with the two classical
normal resolvents. No graph hypothesis on their derivatives is used. -/
public noncomputable section
namespace Tangential
open MeasureTheory Galerkin
open scoped RealInnerProductSpace
variable {c : Cells} {p q : Line}

lemma Cells.ZEquation.on_cos {t : ℝ} {j : ℤ} (hz : c.ZEquation t p)
    (he : Angle.freq c.LStar j ^ 2 = t*c.a) :
    A c.lower (tensor p (Angle.c c.LStar j)) =
      tensor (fun s => c.φ s^2) (Angle.c c.LStar j) := by
  have hdd (s : ℝ) : deriv (deriv (Angle.c c.LStar j)) s =
      -(Angle.freq c.LStar j)^2 * Angle.c c.LStar j s := by
    rw [show deriv (Angle.c c.LStar j) = fun z => -Angle.s c.LStar j z * Angle.freq c.LStar j
      from funext fun z => (Angle.c_der j z).deriv,
      ((Angle.s_der (T:=c.LStar) j s).fun_neg.mul_const _).deriv]
    ring
  ext x
  simp only [A,lap,dx_tensor,dy_tensor,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.mul_apply,
    smul_eq_mul,liftLine,tensor,hdd,he]
  linarith only [congrArg (· * Angle.c c.LStar j x.2) (hz.2.2 x.1)]

lemma overtone.equation (hc : c.Lines) (hp : c.ZEquation 0 p) (hq : c.ZEquation 4 q) :
    A c.lower (overtone c.LStar p q) = c.harmonic 1 * c.harmonic 1 := by
  have he : Angle.freq c.LStar 2 ^ 2 = 4*c.a := by
    rw [show (2:ℤ) = 1+1 by decide,Angle.add_freq]
    linarith only [hc.harmonic_resonant (Or.inl rfl)]
  rw [overtone.forcing hc,overtone,overtone,A_smul,
    A_add _ (smooth _ hp.1 _) (smooth _ hq.1 _),
    hp.on_cos (j:=0) (by simp [Angle.freq]),hq.on_cos he]

namespace Galerkin.Frame
variable (b : Frame c c.LStar)

lemma J_correct : b.J b.linePoint (b.correct (b.tone 1)) = b.prod (b.tone 1) (b.tone 1) := by
  obtain ⟨g,hg⟩ := b.branch_exists
  have hc := b.lines
  have h (j : ℤ) (hj : j = 1 ∨ j = -1) :
      b.modeFunc j (b.prod (b.tone 1) (b.tone 1)) = 0 := by
    change ⟪b.modeVec j,b.prod (b.tone 1) (b.tone 1)⟫ = _
    rw [real_inner_comm,modeVec,pair_of_ae (b.prod_ae _ _) (D.ae (b.lines.harmonicD j)),
      b.tone_B,overtone.forcing hc]
    exact overtone.perp hc hc.phi_sq hc.phi_sq hj
  rw [correct,b.J_response,forcing,hg.tune_zero,zero_smul,sub_zero,offMode,sub_apply,
    ContinuousLinearMap.id_apply,b.resonance_apply,h _ (Or.inl rfl),h _ (Or.inr rfl),
    zero_smul,zero_smul,zero_add,sub_zero]

lemma correct_equation :
    let f : Field := b.B (b.correct (b.tone 1))
    ContDiff ℝ 2 f ∧ A c.lower f = c.harmonic 1 * c.harmonic 1 := by
  have hh := b.J_correct
  rw [tone,b.prod_input] at hh
  obtain ⟨hr,he⟩ := b.J_classical (b.lines.bottom c.LStar) _ _ hh
  refine ⟨hr,?_⟩
  ext x
  have h := congrFun he x
  change A c.upper (b.B (b.correct (b.tone 1))) x =
    2 * (c.w₀ x.1*b.B (b.correct (b.tone 1)) x) + c.harmonic 1 x * c.harmonic 1 x at h
  simp only [A,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,liftLine,
    Cells.w₀,Pi.sub_apply] at h ⊢
  linarith only [h]

lemma correct_value (hp : c.ZEquation 0 p) (hq : c.ZEquation 4 q) :
    (b.B (b.correct (b.tone 1)) : Field) = overtone c.LStar p q := by
  have hc := b.lines
  have hu := hp.2.1
  have hv := hq.2.1
  have ha : Allowed (some c.LStar) (b.B (b.correct (b.tone 1))) := ⟨b.pos,b.period _⟩
  have hh := b.correct_equation
  have ho := overtone.reg c.LStar hp.1 hq.1
  have hi := b.B_l2 (b.correct (b.tone 1))
  have hj := overtone.l2 c.LStar hu hv
  apply sub_eq_zero.mp
  apply hc.harmonic_zero
  · refine ⟨hh.1.sub ho,ha.sub (overtone.allowed b.pos _ _),hi.sub hj,fun x => ?_⟩
    have he := congrFun (A_sub c.lower hh.1 ho) x
    rw [hh.2,overtone.equation hc hp hq,sub_self] at he
    simp only [A,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.zero_apply] at he
    linarith only [he]
  all_goals
    rw [pair_sub hi hj (hc.harmonic_core _).l2,← b.phaseCoeff_pair,correct,
      b.phase_response (by decide),overtone.perp hc hu hv (by decide),sub_zero]

theorem mode_correction (hp : c.ZEquation 0 p) (hq : c.ZEquation 4 q) :
    b.modeFunc 1 (b.prod (b.tone 1) (b.correct (b.tone 1))) = -c.cubic p q/c.LStar := by
  change ⟪b.modeVec 1,b.prod (b.tone 1) (b.correct (b.tone 1))⟫ = _
  rw [← b.R_tone,← b.prod_green,real_inner_comm,pair_of_ae (b.R_ae _) (b.prod_ae _ _),
    b.correct_value hp hq,b.tone_B,overtone.forcing b.lines,
    overtone.inner b.pos hp.2.1 hq.2.1 b.lines.phi_sq b.lines.phi_sq,Cells.cubic,Cells.coupling,
    Cells.coupling]
  ring

end Galerkin.Frame
end Tangential
