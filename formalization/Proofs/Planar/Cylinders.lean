module
public import Proofs.Repeat.Count

/-! Positive nonconstant periodic cells are precisely the repeats
of the unique centered orbit, with a freely chosen origin. -/
public noncomputable section
namespace Tangential
variable {c : Cells} {F : ℝ → Field} {P : Line} {T L : ℝ} {n : ℕ} {W : Field}

lemma Cells.Lines.repeat_range (hc : c.Lines) (hn : 1 ≤ n) :
    (n:ℝ) < T / c.LStar ↔ c.LStar < T/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hc.LStar_pos,lt_div_iff₀ hn',mul_comm]

namespace ValleyPath
variable (h : ValleyPath c F P)
include h

lemma minimizer (hw : Wave c.upper W L) : Variational c.upper L W := by
  obtain ⟨Z,hv,hz⟩ := h.lines.variational_wave h.lines.rank_bounds (h.wave_gt hw)
  rwa [h.wave_unique hw hz]

theorem cylinders (hw : c.WaveStatement) : c.Cylinders := by
  have hc := h.lines
  intro T ht
  have eq (n : ℕ) (hn : 1 ≤ n) : T = n * (T/n) := by
    have hh : (0:ℝ) < n := by exact_mod_cast hn
    exact (mul_div_cancel₀ T hh.ne').symm
  constructor
  · intro W
    constructor
    · rintro ⟨hm,hp,hv⟩
      rcases (hc.matched_iff _).mp hm with hz|hz
      · subst W
        obtain ⟨_,_,_,hh⟩ := hv
        exact (hh rfl).elim
      obtain ⟨L,hl⟩ := hz.least_of_period hc.isUpper hv ht hp
      obtain ⟨n,hn,he⟩ := hl.repeat ht hp
      obtain ⟨hL,hW,_⟩ := hw.2.2 _ _ hz hl
      refine ⟨n,hn,?_⟩
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      have hq : T/n = L := (div_eq_iff hn'.ne').mpr (he.trans (mul_comm ..))
      rw [hc.repeat_range hn,hq]
      exact ⟨hL,hW⟩
    rintro ⟨n,hn,hi,a,rfl⟩
    have hz := (hw.1 _ ((hc.repeat_range hn).mp hi)).1
    have hl := hz.least.shift a
    exact ⟨(hc.matched_iff _).mpr (.inr (hz.1.shift a)),Repeat.repeat_period hl.2.1 (eq n hn),
      hl.varies⟩
  rintro n hn hi W ⟨a,rfl⟩
  have hz := (hw.1 _ ((hc.repeat_range hn).mp hi)).1
  have hp := hz.1.shift a
  have hl := hz.least.shift a
  exact ⟨hl,Repeat.count hc hz (h.minimizer hz) (eq n hn) hn ht a,
    hl.varies.dy_ne (hp.1.1.differentiable (by decide)),
    h.repeat_kernel hp hl ht (Repeat.repeat_period hl.2.1 (eq n hn))⟩

theorem planar (hr : c.Reduction) (ha : c.AmplitudeBound) (hq : c.PulseStatement)
    (hf : ∀ L, c.LStar < L → Wave c.upper (c.W L) L) : c.Planar := by
  have hw := h.wave_statement hf
  exact ⟨h.lines,hr,ha,hq,hw,h.lines.exhaustion hq hw,h.cylinders hw,h.lines.line_counts hw⟩

end ValleyPath
end Tangential
