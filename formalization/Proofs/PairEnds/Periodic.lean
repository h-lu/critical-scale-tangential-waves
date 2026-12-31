module
public import Proofs.ThreeModes.Window

/-! Periodicity and agreement at the negative end. -/
@[expose] public noncomputable section
namespace Tangential.PairEnds
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModeWeight

variable {c : Cells} {W V f : Field} {σ : Line} {a ν C k x y t : ℝ}

def Close (W V : Field) := ∀ s : ℝ, Tendsto (fun z => W (s,z) - V (s,z)) atBot (𝓝 0)

lemma Close.symm (h : Close W V) : Close V W := by
  intro s
  simpa only [neg_sub,neg_zero] using (h s).neg

lemma back (ha : 0 < a) (t : ℝ) :
    Tendsto (fun n : ℕ => t - n*a) atTop atBot := by
  rw [tendsto_atBot]
  intro r
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((t-r)/a))]
    with n hn
  linarith [(div_le_iff₀ ha).mp hn]

lemma const_end {u : Line} (ha : 0 < a) (hu : Function.Periodic u a)
    (hl : Tendsto u atBot (𝓝 0)) (t : ℝ) : u t = 0 := by
  have h := hl.comp (back ha t)
  simp only [Function.comp_def,hu.sub_nat_mul_eq] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

def Repeats (W : Field) := ∃ a > 0, Period W a

lemma Close.period (h : Close W V) (hw : Period W a) (hv : Repeats V) :
    Period V a := by
  obtain ⟨b,hb,hv⟩ := hv
  funext ⟨s,t⟩
  have ht := (h s).comp (tendsto_atBot_add_const_right atBot a tendsto_id)
  have hl : Tendsto (fun z => V (s,z+a) - V (s,z)) atBot (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,show ∀ z, W (s,z+a) = W (s,z) from hw.fiber s,
      sub_sub_sub_cancel_left,sub_self] using (h s).sub ht
  refine sub_eq_zero.mp (const_end hb ?_ hl t)
  intro z
  simp only [show ∀ z, V (s,z+b) = V (s,z) from hv.fiber s,
    add_right_comm z b a]

lemma Close.equal (h : Close W V) (hw : Repeats W) (hv : Repeats V) : W = V := by
  obtain ⟨a,ha,hw⟩ := hw
  have hV := h.period hw hv
  funext ⟨s,t⟩
  exact sub_eq_zero.mp (const_end ha ((hw.fiber s).sub (hV.fiber s)) (h s) t)

lemma Close.vanish (h : Close W V) (hw : Repeats W)
    (hv : ∀ s : ℝ, Tendsto (fun z => V (s,z)) atBot (𝓝 0)) : W = 0 := by
  obtain ⟨a,ha,hw⟩ := hw
  funext ⟨s,t⟩
  apply const_end ha (hw.fiber s) _ t
  simpa only [sub_add_cancel,zero_add] using (h s).add (hv s)

end Tangential.PairEnds
