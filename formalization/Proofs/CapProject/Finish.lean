module
public import Proofs.CapProject.Circle

/-! Uniform projected paths with an adjustable remainder and a strict action margin. -/
@[expose] public noncomputable section
namespace Tangential.CapProject
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace CapEmbed

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e R L ε I₁ : ℝ} {u v : Field} {F : ℝ → Field}
    {X Y w z : Pt} {U V W : Space}

structure Regular (d : Built g c A I₀) (h : ℝ) (f : Field) : Prop where
  smooth : ContDiff ℝ ∞ (read d h f)
  square : ∀ t, squarePair (d.approx.X g h f t)

structure Path (d : Built g c A I₀) (I r e h : ℝ) (f : Field) (Z : ℝ → Pt) : Prop where
  projected : d.approx.Projected g h I₀ r f Z
  action_lt : ∀ t, action (Z t) < I
  small : ∀ t, ‖read d h f t-sheet d h (1,h*t,Z t)‖ < e
  zero : ∀ t, constraint d h (1,h*t,Z t) (read d h f t) = 0

lemma finish {f : Field} {Z : ℝ → Pt}
    (hc : Control d h C) (hr : r ≤ radius C) (hu : Unique d h r)
    (hs : Regular d h f) (hz : ∀ t, action (Z t) < I₀)
    (he : ∀ t, ‖read d h f t-sheet d h (1,h*t,Z t)‖ < r/2)
    (hf : ∀ t, constraint d h (1,h*t,Z t) (read d h f t) = 0) :
    d.approx.Projected g h I₀ r f Z := by
  have hb (t) : ‖read d h f t-sheet d h (1,h*t,Z t)‖ < r := by
    linarith [norm_nonneg (read d h f t-sheet d h (1,h*t,Z t)),he t]
  refine ⟨smooth hc hu hr hs.smooth hz hb hf,periodic hc.valid hu (read_period d hc.valid.1 f) hz hb hf,
    fun t => ⟨?_,?_⟩⟩
  · have hh := sheet_sq hc.valid (CapEmbed.in_zone (h*t) (hz t).le)
    refine ⟨hz t,difference (hs.square t) hh,?_,(original hc.valid (hs.square t) (hz t).le).mpr (hf t)⟩
    exact (compare (hs.square t) hh).2.trans_lt ((mul_lt_mul_of_pos_left (he t) two_pos).trans_eq
      (mul_div_cancel₀ r (by norm_num : (2:ℝ) ≠ 0)))
  intro z ho
  have hh := sheet_sq hc.valid (CapEmbed.in_zone (h*t) ho.1.le)
  exact hu (h*t) (read d h f t) (Z t) z (hz t).le ho.1.le (hb t).le
    ((compare (hs.square t) hh).1.trans ho.2.2.1.le) (hf t)
      ((original hc.valid (hs.square t) ho.1.le).mp ho.2.2.2)

theorem paths (d : Built g c A I₀) (hi : I₁ < I) (ht : I ≤ I₀) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < radius C ∧
      ∀ e : ℝ, 0 < e → ∃ ε > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Control d h C ∧
        ∀ f : Field, Regular d h f → d.approx.SectionTube g h I₁ ε f →
          ∃ Z : ℝ → Pt, Path d I r e h f Z := by
  obtain ⟨C,hC,hc⟩ := controlled d
  obtain ⟨r,hr,hr',hu⟩ := uniqueness d hC
  refine ⟨C,r,hC,hr,hr',fun e he => ?_⟩
  obtain ⟨ε,hε,hb⟩ := project d hC hi ht (lt_min (half_pos hr) he)
  refine ⟨ε,hε,?_⟩
  filter_upwards [hc,hu] with h H hU
  refine ⟨H,fun f hf hF => ?_⟩
  have hm (t) : ∃ Z, action Z < I ∧ ‖read d h f t-sheet d h (1,h*t,Z)‖ < min (r/2) e ∧
      constraint d h (1,h*t,Z) (read d h f t) = 0 := by
    obtain ⟨X,hx,ha,hs,ht⟩ := hF t
    exact hb h H (h*t) (read d h f t) X hx ((compare ha hs).1.trans ht)
  choose Z hz he hf' using hm
  exact ⟨Z,finish H hr'.le (hU H) hf (fun t => (hz t).trans_le ht)
    (fun t => (lt_min_iff.mp (he t)).1) hf',hz,fun t => (lt_min_iff.mp (he t)).2,hf'⟩

end Tangential.CapProject
