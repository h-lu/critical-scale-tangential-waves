module
public import Proofs.Blowup.Equation

@[expose] public noncomputable section
namespace Tangential.Wall.Blowup
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {H : ℕ → ℝ} {X : ℕ → Pt} {y t C : ℝ} {U : ℕ → Field}

structure Profile (g : Geometry) (y t : ℝ) (u : Field) : Prop where
  reg : ContDiff ℝ 2 u
  pde : ∀ z, lap u z = u z ^ 2 - affine g y t z ^ 2
  bounded : ∃ C, ∀ z, |u z - (|affine g y t z|)| ≤ C

def reaction (g : Geometry) (y t : ℝ) (p : Pt × ℝ) :=
  p.2^2 - affine g y t p.1 ^ 2

lemma reaction_smooth (g : Geometry) (y t : ℝ) :
    ContDiff ℝ ∞ (reaction g y t) :=
  (contDiff_snd.pow 2).sub (((affine_smooth g y t).comp contDiff_fst).pow 2)

namespace Sequence
variable (s : Sequence g H X y t C U)

lemma lap_limit {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    {u : Field} (hl : Follows (s.view ∘ σ) u) (z : Pt) :
    Tendsto (fun n => lap (s.view (σ n)) z) atTop (𝓝 (reaction g y t (z,u z))) := by
  have hc : Continuous (lap s.d.p) :=
    (Layer.Model.lap_reg (s.d.mul_smooth s.geo.smooth_p).smooth).continuous
  have hP : Tendsto (fun n => H n * lap s.d.p (move (X n) (H n) z)) atTop (𝓝 0) := by
    simpa using s.zero.mul (hc.continuousAt.tendsto.comp (s.moves z))
  have ht := (((hl.point z).pow 2).sub (((s.q_limit z).comp hσ).pow 2)).sub (hP.comp hσ)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hσ.eventually ((s.moves z).eventually s.tube_nhds)] with n hn
  exact (s.pde _ _ (s.d.band hn)).symm

include s in
theorem limit :
    ∃ (σ : ℕ → ℕ) (u : Field), StrictMono σ ∧ Profile g y t u ∧
      Follows (scan g H X U ∘ σ) u := by
  obtain ⟨σ,u,hσ,hc,hl⟩ := extract s.reg s.bounded s.rhs
  have ha := hσ.tendsto_atTop
  obtain ⟨hs,he⟩ := elliptic_limit (fun n => s.reg (σ n)) (s.bounded.subseq ha)
    (s.rhs.subseq ha) hc hl.point (reaction_smooth g y t) (s.lap_limit ha hl)
  have hv : Follows (scan g H X U ∘ σ) u := by
    intro z a hz
    have hw : Tendsto (fun n => move (X (σ n)) (H (σ n)) (a n)) atTop (𝓝 (g.γ y)) := by
      simpa [move] using (s.center.comp ha).add ((s.zero.comp ha).smul hz)
    exact (hl z a hz).congr' ((hw.eventually s.tube_nhds).mono
      fun _ hn => s.eq_scan _ _ (s.d.band hn))
  refine ⟨σ,u,hσ,⟨hs,he,C,fun z => ?_⟩,hv⟩
  apply le_of_tendsto ((hv.point z).sub ((s.q_limit z).comp ha).abs).abs
  filter_upwards [ha.eventually ((s.moves z).eventually s.tube_nhds)] with n hn
  have hu := s.size (σ n) _ hn.1
  simp only [Pi.sub_apply,Geometry.m,sub_add_eq_sub_sub] at hu
  simp only [Function.comp_apply,scan]
  rw [abs_div,abs_of_pos (s.pos _),← sub_div,abs_div,abs_of_pos (s.pos _),div_le_iff₀ (s.pos _)]
  exact hu

end Sequence

lemma Focus.profile (b : Focus g H X y t) (hC : 0 < C)
    (hs : ∀ n, g.Solution (H n) (U n)) (he : ∀ n, g.Size (U n-g.m) (C*H n)) :
    ∃ (σ : ℕ → ℕ) (u : Field), StrictMono σ ∧ Profile g y t u ∧
      Follows (scan g H X U ∘ σ) u := by
  obtain ⟨d⟩ := Layer.patch_exists b.geo
  exact Sequence.limit ⟨b,d,hC,hs,he⟩

end Tangential.Wall.Blowup
