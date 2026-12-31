module
public import Proofs.PhasePath.Frequency

/-! Uniform margins for both the frequency and the twist, including zero action. -/
@[expose] public noncomputable section
namespace Tangential.PhasePath
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseDecay PhaseDisk PhaseGraph Galerkin

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {I I₀ ρ y s α a : ℝ}
  {Z : Pt} {p : Point} {x : WPoint} {q : KPoint} {u v : Point → Line} {K : Speed}

variable (b : Frame c c.LStar) (h : ActionData c F P) (hg : g.Admissible)
  (hi : I₀ < g.Imax c)

lemma freqDer_period (hp : Function.Periodic K (kShift g)) :
    Function.Periodic (freqDer K) (kShift g) := by
  rintro ⟨ρ,y,I⟩
  have he : (fun t => K (ρ,y+g.ell,t)) = fun t => K (ρ,y,t) := by
    funext t
    simpa only [kShift,Prod.mk_add_mk,add_zero] using hp (ρ,y,t)
  simp only [freqDer,kShift,Prod.mk_add_mk,add_zero,he]

lemma margin {f : Speed} (hg : g.Admissible)
    (hf : ContinuousOn f (kRange I₀)) (hp : Function.Periodic f (kShift g))
    (hn : ∀ q ∈ kRange I₀, 0 < f q) (hz : 0 ≤ I₀) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ q ∈ kRange I₀, f q ∈ Icc a C := by
  have hne : (sectionK g I₀).Nonempty :=
    ⟨(0,0,0),left_mem_Icc.mpr zero_le_one,left_mem_Icc.mpr hg.length.le,left_mem_Icc.mpr hz⟩
  obtain ⟨p,hp',hmin⟩ := (compactK g I₀).exists_isMinOn hne (hf.mono pieceK_range)
  obtain ⟨u,hu,hmax⟩ := (compactK g I₀).exists_isMaxOn hne (hf.mono pieceK_range)
  refine ⟨f p,f u,hn _ (pieceK_range hp'),hn _ (pieceK_range hu),?_⟩
  rintro ⟨ρ,y,I⟩ hq
  have hh : Function.Periodic (fun y => f (ρ,y,I)) g.ell := by
    intro y
    simpa only [kShift,Prod.mk_add_mk,add_zero] using hp (ρ,y,I)
  obtain ⟨t,ht,he⟩ := reduce hh hg y
  have hr : (ρ,t,I) ∈ sectionK g I₀ := ⟨hq.1,ht,hq.2⟩
  rw [← he]
  exact ⟨hmin hr,hmax hr⟩

include h hg hi in
theorem leading_control (hz : 0 ≤ I₀) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ q ∈ kRange I₀,
      g.Kpath c q ∈ Icc a C ∧ freqDer (g.Kpath c) q ∈ Icc (-C) (-a) := by
  have hd := fun q hq => speed_regular h hg hi (q:=q) hq
  have hp := speed_period hg c
  obtain ⟨a,B,ha,hB,hb⟩ := margin hg
    (fun q hq => (hd q hq).continuousAt.continuousWithinAt) hp
    (fun _ hq => positive h hg hi hq) hz
  obtain ⟨d,C,hd,hC,hc⟩ := margin hg (freqDer_cont hd).neg
    ((freqDer_period hp).comp Neg.neg) (fun q hq => neg_pos.mpr (negative h hg hi hq)) hz
  refine ⟨min a d,max B C,lt_min ha hd,hB.trans_le (le_max_left ..),fun q hq => ?_⟩
  have he := hc q hq
  exact ⟨⟨(min_le_left ..).trans (hb q hq).1,(hb q hq).2.trans (le_max_left ..)⟩,
    ⟨neg_le.mp (he.2.trans (le_max_right ..)),le_neg.mp ((min_le_right ..).trans he.1)⟩⟩

end Tangential.PhasePath
