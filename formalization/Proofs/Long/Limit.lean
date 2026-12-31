module
public import Proofs.StressPath.Action

/-! Identification of the only possible crest-centered limit of
arbitrary waves with diverging least periods. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology
variable {c : Cells} {W f : Field} {L s : ℝ} {F : ℕ → Field} {T : ℕ → ℝ}

lemma Wave.global_max (h : Wave c.upper W L) (hc : c.Lines) (p : Pt) :
    W p ≤ W (0,0) := by
  obtain ⟨t,ht⟩ := h.centered hc.isUpper
  exact (ht p).trans (h.1.max_normal hc.isUpper _ _)

namespace Cells.Lines
variable (hc : c.Lines) (hq : c.PulseStatement) (hw : ∀ n, Wave c.upper (F n) (T n))
  (hT : Tendsto T atTop atTop)
include hc hw hT

lemma long_stress (hs : Tendsto (fun n => c.stress (F n) 0) atTop (𝓝 s)) : s = 0 := by
  obtain ⟨G,P,h⟩ := hc.valley_path
  have hi (n) := (h.all_waves (hw n)).1
  have ht : Tendsto (fun n => c.lengthH G P (c.stress (F n) 0)) atTop atTop := by
    simp_rw [fun n => (h.all_waves (hw n)).2.2.symm]
    exact hT
  have h0 : 0 ≤ s := ge_of_tendsto' hs (fun n => (hi n).1.le)
  have h1 : s ≤ c.HStar := le_of_tendsto' hs (fun n => (hi n).2.le)
  rcases h0.eq_or_lt with he|h0
  · exact he.symm
  rcases h1.eq_or_lt with he|h1
  · subst s
    exact (not_tendsto_atTop_of_tendsto_nhds (h.length_line.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall fun n => (hi n).2⟩)) ht).elim
  exact (not_tendsto_atTop_of_tendsto_nhds
    ((h.length_analytic _ ⟨h0,h1⟩).continuousAt.tendsto.comp hs) ht).elim

include hq
lemma long_limit (hf : Continuous f)
    (hl : ∀ p, Tendsto (fun n => F n p) atTop (𝓝 (f p))) : f = c.Q := by
  have hp : c.v₀ ≤ f (0,0) := ge_of_tendsto' (hl _) (fun n => (hw n).peak_lower hc)
  have hn : f ≠ 0 := fun e => hc.v₀_pos.not_ge (by simpa only [e,Pi.zero_apply] using hp)
  have h := hc.isUpper.limit (fun n => (hw n).1) hf hl hn
  have he : EvenZ f := by
    intro s z
    have hh := hl (s,-z)
    simp_rw [fun n => (hw n).2.2.2.1 s z] at hh
    exact tendsto_nhds_unique hh (hl (s,z))
  have hs := hc.long_stress hw hT (hc.turning_limit (fun n => (hw n).1)
    (fun n => (hw n).2.2.2.1) (.inr h) he hl)
  have hc' : Centered f := ⟨0,fun p => le_of_tendsto_of_tendsto' (hl p) (hl (0,0))
    (fun n => (hw n).global_max hc p)⟩
  apply (hq.2.1 f).mp
  refine ⟨?_,hc'⟩
  rcases hc.orbit_alternatives h with hh|hh|⟨t,ht,_⟩
  · rw [hh] at hs
    exact (hc.hStar_pos.ne' hs).elim
  · exact hh
  obtain ⟨Y,hy,a,rfl⟩ := ht.center_cycle hc h
  rw [hc.stress_shift hy.cell] at hs
  exact ((hc.wave_stress (hy.wave hc)).ne' hs).elim

lemma long_wave : Tendsto F atTop (𝓝 c.Q) := by
  by_contra hn
  obtain ⟨S,hS,hb⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨a,ha,ha'⟩ := frequently_iff_seq_forall.mp hb
  obtain ⟨φ,g,hφ,hg,hl⟩ := hc.isUpper.extract (F:=F ∘ a) (fun n => (hw _).1)
  have he := hc.long_limit hq (F:=F ∘ a ∘ φ) (T:=T ∘ a ∘ φ) (fun n => hw _)
    (hT.comp (ha.comp hφ.tendsto_atTop)) hg hl
  subst g
  have ht : Tendsto (F ∘ a ∘ φ) atTop (𝓝 c.Q) := tendsto_pi_nhds.mpr hl
  obtain ⟨n,hn⟩ := (ht.eventually hS).exists
  exact ha' (φ n) hn

end Cells.Lines
end Tangential
