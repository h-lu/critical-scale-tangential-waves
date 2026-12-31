module
public import Proofs.CapProject.Neighborhood

/-! Existence on a uniform ball and uniqueness in the entire prescribed section neighborhood. -/
@[expose] public noncomputable section
namespace Tangential.CapProject
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace CapEmbed

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e R L ε I₁ : ℝ} {u v : Field} {F : ℝ → Field}
    {X Y w z : Pt} {U V W : Space}

open scoped NNReal
lemma fixed {f : Pt → Pt} (hr : 0 < r) (hs : ‖f Z - Z‖ ≤ r/2)
    (hc : ∀ x ∈ Metric.closedBall Z r, ∀ y ∈ Metric.closedBall Z r,
      ‖f y-f x‖ ≤ (1/2:ℝ)*‖y-x‖) : ∃ x ∈ Metric.closedBall Z r, f x = x := by
  have hm := Metric.mem_closedBall_self (x:=Z) hr.le
  have hf : MapsTo f (Metric.closedBall Z r) (Metric.closedBall Z r) := by
    intro x hx
    rw [Metric.mem_closedBall,dist_eq_norm] at hx ⊢
    have he := hc Z hm x (by rwa [Metric.mem_closedBall,dist_eq_norm])
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f Z) _).trans (by linarith)
  have hh : ContractingWith (⟨1/2,by norm_num⟩:ℝ≥0) (hf.restrict _ _ _) := by
    refine ⟨show (1/2:ℝ) < 1 by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (f x.val) (f y.val) ≤ (1/2:ℝ) * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    exact hc y.val y.property x.val x.property
  obtain ⟨x,hx,he,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hf hh hm (edist_ne_top _ _)
  exact ⟨x,hx,he⟩

lemma choose_size (hc : 0 < C) (hr : 0 < r) (he : 0 < e) :
    ∃ R > 0, R ≤ r ∧ ∃ ε > 0, 2*C*ε ≤ R/2 ∧ ε + 2*C*R < e := by
  let R := min r (e/(8*C))
  have hR : 0 < R := lt_min hr (by positivity)
  let ε := min (R/(4*C)) (e/2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  refine ⟨R,hR,min_le_left _ _,ε,hε,?_,?_⟩
  · linarith only [(le_div_iff₀ (by positivity : 0 < 4*C)).mp (show ε ≤ R/(4*C) from min_le_left _ _)]
  linarith only [he,(le_div_iff₀ (by positivity : 0 < 8*C)).mp (show R ≤ e/(8*C) from min_le_right _ _),
    show ε ≤ e/2 from min_le_right _ _]

lemma project (d : Built g c A I₀) (hc : 0 < C) (hi : I₁ < I) (ht : I ≤ I₀) (he : 0 < e) :
    ∃ ε > 0, ∀ h, Control d h C → ∀ y U X, action X ≤ I₁ → ‖U-sheet d h (1,y,X)‖ ≤ ε →
      ∃ Z, action Z < I ∧ ‖U-sheet d h (1,y,Z)‖ < e ∧ constraint d h (1,y,Z) U = 0 := by
  obtain ⟨r,hr,hm⟩ := margin hi
  obtain ⟨R,hR,hl,ε,hε,hb,hs⟩ := choose_size hc hr (lt_min he (radius_pos hc))
  obtain ⟨he',hr'⟩ := lt_min_iff.mp hs
  refine ⟨ε,hε,fun h hw y U X hx hu => ?_⟩
  have ha := hx.trans (hi.le.trans ht)
  have hf (Z) (hz : Z ∈ Metric.closedBall X R) := hm X hx Z (Metric.closedBall_subset_closedBall hl hz)
  have hd : ‖update d h y U X - X‖ ≤ R/2 := by
    rw [update,add_sub_cancel_left]
    exact (hw.pair (CapEmbed.in_zone y ha) _).trans
      ((mul_le_mul_of_nonneg_left hu (by positivity)).trans hb)
  obtain ⟨Z,hz,hz'⟩ := fixed hR hd (fun z h₁ w h₂ =>
    hw.near ha hu hr'.le ((hf _ h₁).le.trans ht) h₁ ((hf _ h₂).le.trans ht) h₂)
  exact ⟨Z,hf _ hz,(hw.inside ha ((hf _ hz).le.trans ht) hu hz).trans_lt he',
    (add_eq_left.mp hz')⟩

def Unique (d : Built g c A I₀) (h r : ℝ) :=
  ∀ y U X Y, action X ≤ I₀ → action Y ≤ I₀ →
    ‖U-sheet d h (1,y,X)‖ ≤ r → ‖U-sheet d h (1,y,Y)‖ ≤ r →
      constraint d h (1,y,X) U = 0 → constraint d h (1,y,Y) U = 0 → Y = X

lemma uniqueness (d : Built g c A I₀) (hc : 0 < C) :
    ∃ r > 0, r < radius C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), Control d h C → Unique d h r := by
  obtain ⟨R,hR,_,ε,hε,_,hb⟩ := choose_size hc one_pos (radius_pos hc)
  obtain ⟨a,ha,ht⟩ := separate d hR
  let r := min ε (a/4)
  have hr : 0 < r := lt_min hε (by positivity)
  have hu : r + 2*C*R ≤ radius C :=
    (add_le_add_left (min_le_left _ _) _).trans hb.le
  refine ⟨r,hr,lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hu,?_⟩
  filter_upwards [ht] with h hh H y U X Y hx hy h₁ h₂ h₃ h₄
  have hm : ‖sheet d h (1,y,Y) - sheet d h (1,y,X)‖ < a := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ U _).trans_lt ?_
    rw [norm_sub_rev _ U]
    linarith [show r ≤ a/4 from min_le_right _ _]
  have hz : Y ∈ Metric.closedBall X R := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (hh _ _ _ hy hx hm).le
  have hq := H.near hx h₁ hu hx (Metric.mem_closedBall_self hR.le) hy hz
  rw [update,update,h₃,h₄,add_zero,add_zero] at hq
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

end Tangential.CapProject
