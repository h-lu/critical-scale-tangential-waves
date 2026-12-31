module
public import Proofs.Automatic.Distance

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {A : ℝ → Field} {a C m c d : ℝ} {x : Pt}

lemma Peak.exterior_mass (b : Peak g A a C) (hc : 0 < c) (hm : 0 < m) (hl : m ≤ b.M)
    (hx : Core g.Ω b.r b.w x c) (hr : d + 2*b.r ≤ g.distCurve x) :
    c*m^2*b.h^3 ≤ ∫ y in {y ∈ g.Ω | d ≤ g.distCurve y}, (A b.h y - b.u y)^3 := by
  let E := {y ∈ g.Ω | d ≤ g.distCurve y}
  have hs : g.Ω ∩ Metric.closedBall x b.r ⊆ E := by
    intro y hy
    have he := Decay.distance_triangle b.geo x y
    rw [dist_comm] at he
    exact ⟨hy.1,by linarith only [he,hr,Metric.mem_closedBall.mp hy.2]⟩
  have hi : E ⊆ g.Ω := fun _ hy => hy.1
  have hn : 0 ≤ᵐ[volume.restrict E] (fun y => b.w y^3) :=
    b.state.cubic_nonneg.filter_mono (ae_mono (Measure.restrict_mono hi le_rfl))
  have hw := le_trans hx (setIntegral_mono_set (b.state.cubic_int.mono_set hi)
    hn (Eventually.of_forall fun _ => @hs _))
  calc
    _ ≤ c*b.M^2*b.h^3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hl _) hc.le) (pow_nonneg b.hp.le _)
    _ = b.M^3*(c*b.r^2) := by rw [← b.scale];ring
    _ ≤ b.M^3 * ∫ y in E, b.w y^3 := mul_le_mul_of_nonneg_left hw (pow_nonneg b.mp.le _)
    _ = _ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => (b.cubic y).symm)

theorem far_of_large (hg : g.Admissible) (hC : 0 < C) (hm : 0 < m) :
    ∃ t d K : ℝ, 0 < t ∧ 0 < d ∧ 0 < K ∧ ∀ b : Peak g A a C, b.h ≤ t → m ≤ b.M →
      g.Far A d K b.h b.u := by
  obtain ⟨t,K,ht,hK,hu⟩ := uniform_upper (A:=A) (a:=a) hg hC
  obtain ⟨s,c,hs,hc,hb⟩ := core_uniform (A:=A) (a:=a) hg hC hm
  obtain ⟨l,hl,he⟩ := core_away (A:=A) (a:=a) hg hC hm hc
  obtain ⟨z,hz,ha⟩ := max_away (A:=A) (a:=a) hg hC hm
  let d := min (min (m/2) z) (min (l/2) (c*m^2))
  let e := min (min (min t s) (min l z)) (min 1 (l/4 * Real.sqrt m))
  refine ⟨e,d,K,by unfold e;positivity,by unfold d;positivity,hK,fun b hh hM => ?_⟩
  have ht' : b.h ≤ t ∧ b.h ≤ s := le_min_iff.mp ((le_min_iff.mp (le_min_iff.mp hh).1).1)
  have hl' : b.h ≤ l ∧ b.h ≤ z := le_min_iff.mp ((le_min_iff.mp (le_min_iff.mp hh).1).2)
  have hr : b.h ≤ 1 ∧ b.h ≤ l/4 * Real.sqrt m := le_min_iff.mp (le_min_iff.mp hh).2
  have hd₁ : d ≤ m/2 ∧ d ≤ z := le_min_iff.mp (min_le_left ..)
  have hd₂ : d ≤ l/2 ∧ d ≤ c*m^2 := le_min_iff.mp (min_le_right ..)
  obtain ⟨x,_,hx⟩ := hb b ht'.2 hM
  obtain ⟨h₁,h₂⟩ := he b hl'.1 hM x hx
  have h₃ := (b.small_radius hr.1 hm hM).trans ((div_le_iff₀ (Real.sqrt_pos.mpr hm)).mpr hr.2)
  refine ⟨(hd₁.1.trans (half_le_self hm.le)).trans hM,hu b ht'.1,?_,
    h₂.trans (neg_le_neg (hd₂.1.trans (half_le_self hl.le))),?_⟩
  · intro y hy hy'
    have hw := b.at_max hy hy'
    exact ⟨hd₁.2.trans (ha b hl'.2 hM y hy hw),
      (b.peak_values hy hw).2.1.trans (sub_le_sub_left
        (hd₁.1.trans (div_le_div_of_nonneg_right hM two_pos.le)) _)⟩
  exact (mul_le_mul_of_nonneg_right hd₂.2 (pow_nonneg b.hp.le _)).trans
    (b.exterior_mass hc hm hM hx (by linarith only [hd₂.1,h₁,h₃]))

end Tangential.Wall.Automatic
