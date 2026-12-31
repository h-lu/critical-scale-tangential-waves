module
public import Proofs.IndexDir.Project

/-! A single smooth negative family for the penalized form, with a positive additional mass margin. -/
@[expose] public noncomputable section
namespace Tangential.IndexDir
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Repeat Nodal

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v : Jet} {f W U Y : Field} {i j m : ℕ} {C B T M K l ε : ℝ}

open Galerkin

def score (T l K δ : ℝ) (U f : Field) :=
  bil T l K U (jet f) (jet f) + δ * pair (some T) f f

lemma score_smul (r : ℝ) : score T l K δ U (r • f) = r^2 * score T l K δ U f := by
  have he : (ends T l).indicator (r • f) = r • (ends T l).indicator f := by
    ext x
    by_cases hx : x ∈ ends T l <;> simp [hx]
  simp only [score,bil,jet_smul,energy_self,cellQ_smul,Prod.smul_fst,show (jet f).1 = f from rfl,
    he,pair_smul,pair_smul_right]
  ring

lemma Grid.smooth (G : Grid c W Y T l n) (K : ℝ) :
    ∃ δ > 0, ∃ F : Coef n →ₗ[ℝ] Field, (∀ a, Regular c.upper T (F a)) ∧
      ∀ a, a ≠ 0 → score T l K δ (c.U W) (F a) < 0 := by
  obtain ⟨b⟩ := frame G.lines G.allowed.1
  obtain ⟨s,_,hs⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset Index)
  obtain ⟨V,hv,he⟩ := G.negative K
  let δ (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)
  let F (k : ℕ) := project b (s k) G.allowed hv
  let q (k : ℕ) (a : Coef n) := score T l K (δ k) (c.U W) (F k a)
  have hh : ∀ᶠ k in atTop, ∀ a, a ≠ 0 → q k a < 0 := by
    apply uniform_neg
    · intro k r a
      unfold q
      rw [map_smul,score_smul]
    intro φ hφ a z ha hz
    have hm : InMass (some T) (fun k => F (φ k) (a k)) (combo V z).1 :=
      b.moving_limit (hs.comp hφ) (mass_combo hv ha)
    have hc := (combo_energy G.allowed G.lines.1.lift hv ha).add
      (correction_limit (l:=l) (K:=K) G.cell hm)
    rw [← split_bil G.lines G.cell (combo_form G.allowed hv z)] at hc
    have hd : Tendsto (δ ∘ φ) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ
    have h := hc.add (hd.mul (hm.pair hm))
    rw [zero_mul,add_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (strict G.allowed G.hu hv he hz))] with k hk
    have hF : Regular c.upper T (F (φ k) (a k)) := b.regular_proj _ _
    have hp := b.proj_energy (s (φ k)) (combo_form G.allowed hv (a k))
    unfold q score
    rw [split_bil G.lines G.cell hF.base.form]
    exact lt_of_le_of_lt (add_le_add_left (add_le_add_left hp _) _) hk
  obtain ⟨k,hk⟩ := hh.exists
  exact ⟨δ k,by unfold δ; positivity,F k,fun a => b.regular_proj _ _,hk⟩

end Tangential.IndexDir
