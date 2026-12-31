module
public import Proofs.Branch.Nearby

/-! Convert the fixed-frame neighborhoods into the seven-component
norm in the statement. -/
public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter Set
open scoped Topology
variable {c : Cells} (b : Frame c c.LStar)

lemma upper_angles :
    ∃ C : ℝ, 0 < C ∧ ∀ x : H c.LStar, Core tau (b.angles x) →
      graphNorm (graphJet (b.angles x)) ≤ C * ‖x‖ := by
  obtain ⟨C,hC,h⟩ := b.graph_upper (inv_pos.mpr b.lines.kStar_pos) (Cells.Lines.critical_rescale c)
  exact ⟨C,hC,fun x hx => h x ((b.angles_core x).mp hx)⟩

lemma lower_angles :
    ∃ C : ℝ, 0 < C ∧ ∀ x : H c.LStar, Core tau (b.angles x) →
      ‖x‖ ≤ C * graphNorm (graphJet (b.angles x)) := by
  obtain ⟨C,hC,h⟩ := b.graph_lower (inv_pos.mpr b.lines.kStar_pos) (Cells.Lines.critical_rescale c)
  exact ⟨C,hC,fun x hx => h x ((b.angles_core x).mp hx)⟩

include b in
lemma base_core : Core tau (liftLine c.w₀) := (b.lines.bottom tau).good

variable {b} {g : ℝ → H c.LStar} {d β : Line} {γ : ℝ}
  (hg : b.Branch g) (h : b.Law g d γ) (hb : Parameter c d γ β)
include hg h hb

theorem Branch.radius :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k G, AnglePDE c.upper G k → EvenZ G → Varies G →
      |k-c.kStar| + graphNorm (graphJet (G-liftLine c.w₀)) < ε →
      k < c.kStar ∧ (G = b.family g β k ∨ G = shift (b.family g β k) Real.pi) := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hg.nearby_family h hb)
  obtain ⟨C,hC,hbound⟩ := b.lower_angles
  refine ⟨min c.kStar (min δ (δ/C)),by have := b.lines.kStar_pos; positivity,?_⟩
  intro k G hG he hv hh
  have hy := lt_of_le_of_lt (le_add_of_nonneg_right (graphNorm_nonneg _)) hh
  have hn := lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) hh
  simp only [lt_min_iff] at hy hn
  have hk : 0 < k := by linarith only [(abs_lt.mp hy.1).1]
  obtain ⟨x,hx⟩ := b.angles_rep hG hk
  let y := x-b.linePoint
  have hd : b.angles y = G-liftLine c.w₀ := by unfold y; rw [map_sub,hx,b.angles_line]
  have hc : Core tau (b.angles y) := hd.symm ▸ (hG.core b.lines hk).sub b.base_core
  have hsmall := hbound y hc
  rw [hd] at hsmall
  have hdist : (k,y) ∈ Metric.ball (c.kStar,0) δ := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,dist_zero_right]
    exact ⟨hy.2.1,hsmall.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hn.2.2)⟩
  have hne : y ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hd
    obtain ⟨s,z,t,ht⟩ := hv
    rw [sub_eq_zero.mp hd.symm] at ht
    exact ht rfl
  have hh' := hball hdist hne
  change EvenZ (b.angles (b.linePoint+y)) → AnglePDE c.upper (b.angles (b.linePoint+y)) k → _
    at hh'
  rw [show b.linePoint+y = x from add_sub_cancel _ _,hx] at hh'
  exact hh' he hG

theorem Branch.convergence :
    Tendsto (fun k => graphNorm (graphJet (b.family g β k - liftLine c.w₀)))
      (𝓝[<] c.kStar) (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := b.upper_angles
  let f := fun k => b.signedPoint g (Real.sqrt (β k)) - b.linePoint
  have hf : Tendsto f (𝓝 c.kStar) (𝓝 0) := by
    simpa [f,Function.comp_def] using
      (hg.point_limit.comp hb.sqrt_tendsto).sub (tendsto_const_nhds (x:=b.linePoint))
  have ht : Tendsto (fun k => C * ‖f k‖) (𝓝[<] c.kStar) (𝓝 0) := by
    simpa using (hf.mono_left nhdsWithin_le_nhds).norm.const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => graphNorm_nonneg _
  filter_upwards [hg.family_solutions h hb] with k hk
  have he : b.angles (f k) = b.family g β k - liftLine c.w₀ := by
    unfold f; rw [map_sub,b.angles_line]; rfl
  rw [← he]
  exact hC _ (he.symm ▸ ((hk.2.2.2.2.2.1.core b.lines hk.1).sub b.base_core))

end Tangential.Galerkin.Frame
