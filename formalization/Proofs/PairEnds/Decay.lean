module
public import Proofs.PairEnds.Pulse

/-! Classification of matched pairs whose difference decays exponentially at one end. -/
@[expose] public noncomputable section
namespace Tangential.PairEnds
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModeWeight

variable {c : Cells} {W V f : Field} {σ : Line} {a ν C k x y t : ℝ}

def Quiet (c : Cells) (W : Field) := W = 0 ∨ Translate W c.Q

lemma divide (hc : c.Planar) (hw : Matched (c.U W)) : Quiet c W ∨ Repeats W := by
  rcases matched_cases hc hw with h|rfl|h|⟨T,hT,a,rfl⟩
  · exact .inl (.inl h)
  · exact .inr ⟨1,one_pos,rfl⟩
  · exact .inl (.inr h)
  have hp := (hc.2.2.2.2.1.1 T hT).1
  exact .inr ⟨T,hp.2.1,hp.2.2.1.shift a⟩

lemma Quiet.zero (h : Quiet c W) (hc : c.Planar) : c.stress W 0 = 0 := by
  rcases h with rfl | ⟨x,rfl⟩
  · simp [Cells.stress]
  rw [hc.1.stress_shift (GrowthGap.pulse hc).1,hc.1.pulse_stress _ (GrowthGap.pulse hc)]

lemma Quiet.limit (h : Quiet c W) (hc : c.Planar) (s : ℝ) :
    Tendsto (fun t => W (s,t)) atBot (𝓝 0) := by
  rcases h with rfl | ⟨x,rfl⟩
  · exact tendsto_const_nhds
  exact (fades ((GrowthGap.pulse hc).decays hc.1.isUpper) s).comp
    (tendsto_atBot_add_const_right atBot x tendsto_id)

def FastDecay (W V : Field) (ν : ℝ) := ∃ C : ℝ, ∀ p : Pt, |W p - V p| ≤ C*exp (ν*p.2)

lemma FastDecay.symm (h : FastDecay W V ν) : FastDecay V W ν := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun p => by rw [abs_sub_comm]; exact hC p⟩

lemma FastDecay.close (h : FastDecay W V ν) (hν : 0 < ν) : Close W V := by
  obtain ⟨C,hC⟩ := h
  intro s
  exact squeeze_zero_norm' (Eventually.of_forall fun t => by
    rw [norm_eq_abs]; exact hC (s,t)) (exponential hν C)

lemma FastDecay.translate (h : FastDecay W V ν) (x : ℝ) :
    FastDecay (Tangential.shift W x) (Tangential.shift V x) ν := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C*exp (ν*x),fun p => (hC (p.1,p.2+x)).trans ?_⟩
  rw [mul_add,exp_add,mul_assoc,mul_comm (exp (ν*x))]

lemma FastDecay.single (hc : c.Planar) (hν : c.μ < ν) (h : FastDecay (shift c.Q x) 0 ν) : False := by
  obtain ⟨C,hC⟩ := h.translate (-x)
  refine cannot hc hν (C:=C) (fun p => ?_)
  have he := hC p
  simp only [shift,Pi.zero_apply,sub_zero,show p.2 + -x+x = p.2 by ring,Prod.mk.eta] at he
  exact (le_abs_self _).trans he

lemma FastDecay.two (hc : c.Planar) (hν : c.μ < ν) (h : FastDecay (shift c.Q x) (shift c.Q y) ν)
    (hy : y < x) : False := by
  obtain ⟨C,hC⟩ := h.translate (-x)
  have hq := (GrowthGap.pulse hc).decays hc.1.isUpper
  have he (s t : ℝ) : c.Q (s,t) - c.Q (s,t-(x-y)) ≤ C*exp (ν*t) := by
    have hb := hC (s,t)
    simp only [shift,show t + -x+x = t by ring,show t + -x+y = t-(x-y) by ring] at hb
    exact (le_abs_self _).trans hb
  exact cannot hc hν (fun p => iterate (sub_pos.mpr hy) (hc.1.mu_pos.trans hν)
    (fades hq p.1) (he p.1) p.2)

lemma FastDecay.quiet (h : FastDecay W V ν) (hc : c.Planar) (hw : Quiet c W) (hv : Quiet c V)
    (hν : c.μ < ν) : W = V := by
  rcases hw with rfl|⟨x,rfl⟩ <;> rcases hv with rfl|⟨y,rfl⟩
  · rfl
  · exact (h.symm.single hc hν).elim
  · exact (h.single hc hν).elim
  rcases lt_trichotomy y x with lt|rfl|gt
  · exact (h.two hc hν lt).elim
  · rfl
  exact (h.symm.two hc hν gt).elim

theorem FastDecay.equal (h : FastDecay W V ν) (hc : c.Planar) (hw : Matched (c.U W))
    (hv : Matched (c.U V)) (hν : 0 < ν) (h₀ : c.stress W 0 = 0 → c.μ < ν) : W = V := by
  have hl := h.close hν
  rcases divide hc hw with q|p <;> rcases divide hc hv with r|s
  · exact h.quiet hc q r (h₀ (q.zero hc))
  · exact h.quiet hc q (.inl (hl.symm.vanish s (q.limit hc))) (h₀ (q.zero hc))
  · have q : Quiet c W := .inl (hl.vanish p (r.limit hc))
    exact h.quiet hc q r (h₀ (q.zero hc))
  exact hl.equal p s

end Tangential.PairEnds
