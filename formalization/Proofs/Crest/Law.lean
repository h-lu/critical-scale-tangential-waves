module
public import Proofs.Mixture.Eigenvalue

/-! The normalized crest equation with the monotone quantities of Lemma 3.2. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

structure Law (c : Cells) (f k : Line) : Prop where
  lines : c.Lines
  fc : EvenSmooth f
  kc : EvenSmooth k
  fp : ∀ s, 0 < f s
  kp : ∀ s, 0 < k s
  fcm : CompletelyMonotone f
  kcm : CompletelyMonotone k
  diff : CompletelyMonotone (Gamma f - k)
  ratio : AntitoneOn (k/f) (Ici 0)
  comparison : AntitoneOn (fun s => -Af c.V f k s / k s) (Ici 0)
  equation : deriv (deriv f) = c.V*f - f*f + k
  fd : NormalDecay (liftLine f)
  dd : NormalDecay (liftLine (deriv f))
  kd : NormalDecay (liftLine k)

lemma section_decay {W : Field} (h : NormalDecay W) : NormalDecay (liftLine (crest W)) := by
  refine ⟨h.1.comp (continuous_fst.prodMk continuous_const),fun b hb => ?_⟩
  obtain ⟨C,hC,hh⟩ := h.2 b hb
  exact ⟨C,hC,fun i p => hh i (p.1,0)⟩

theorem law {c : Cells} {W : Field} (hc : c.Lines) (hw : WaveOrPulse c.upper W) :
    Law c (crest (c.normalized W)) (crestK (c.normalized W)) := by
  have hn := hc.normalized hw.positive
  have hr := hn.axial hc
  obtain ⟨hk,_,hf,hk',hg,ha,hb⟩ := hc.monotonicity W hw
  have hd := hn.higher hc 2
  refine ⟨hc,hr.section_even 0,(hr.dy.dy.section_even 0).neg,fun s => ?_,hk,hf,hk',hg,ha,hb,
    ?_,section_decay (NormalDecay.of_higher hd),section_decay (NormalDecay.of_higher hd.2.1),
    ?_⟩
  · exact div_pos (hw.positive.2.2 _) hc.v₀_pos
  · ext s
    have he := congrFun hn.equation (s,0)
    change dx (dx (c.normalized W)) (s,0) = _
    simp only [lap,crest,crestK,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,liftLine] at he ⊢
    linarith only [he]
  have he := (section_decay (NormalDecay.of_higher hd.2.2.2.2)).scale (-1)
  simp only [neg_one_mul] at he
  exact he

def rate (f : Line) : Line := Gamma f / f

namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma ode (s : ℝ) : deriv (deriv f) s = c.V s*f s - f s^2 + k s := by
  rw [h.equation,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,sq]

lemma gap (s : ℝ) : k s ≤ Gamma f s := by
  have hg : 0 ≤ Gamma f |s| - k |s| := h.diff 0 |s| (abs_nonneg s)
  rw [h.fc.gamma.abs,h.kc.abs] at hg
  exact sub_nonneg.mp hg

lemma gp (s : ℝ) : 0 < Gamma f s := (h.kp s).trans_le (h.gap s)

lemma dom (s : ℝ) : Gamma k s ≤ Gamma (Gamma f) s := by
  have hh : Gamma (Gamma f - k) = Gamma (Gamma f) - Gamma k := by
    have hh := radial_sub (show Axial (liftLine (Gamma f)) from h.fc.gamma)
      (show Axial (liftLine k) from h.kc)
    exact funext fun t => congrFun hh (t,0)
  have hp : 0 ≤ Gamma (Gamma f - k) |s| := h.diff 1 |s| (abs_nonneg _)
  rw [hh,Pi.sub_apply,h.kc.gamma.abs,h.fc.gamma.gamma.abs] at hp
  exact sub_nonneg.mp hp

lemma fp_rate (s : ℝ) : 0 < rate f s := div_pos (h.gp s) (h.fp s)

lemma f_rate : AntitoneOn (rate f) (Ici 0) := h.fcm.ratio h.fc h.fp
lemma k_rate : AntitoneOn (rate k) (Ici 0) := h.kcm.ratio h.kc h.kp
lemma g_rate : AntitoneOn (rate (Gamma f)) (Ici 0) := h.fcm.next.ratio h.fc.gamma h.gp

lemma rate_le (s : ℝ) : rate f s ≤ rate (Gamma f) s :=
  (div_le_div_iff₀ (h.fp s) (h.gp s)).mpr (by
    rw [← sq,mul_comm (Gamma (Gamma f) s)]
    exact h.fcm.log_convex h.fc (h.fp s))

end Law
end Tangential.Crest
