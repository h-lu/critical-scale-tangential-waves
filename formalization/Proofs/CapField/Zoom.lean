module
public import Proofs.CapField.Slices

/-! Uniform differentiated tube estimates for the actual deficit, from a common physical patch. -/
@[expose] public noncomputable section
namespace Tangential.CapField
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry Wall Wall.Layer WaveTubeJets

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ}

lemma upper_sol (d : Built g c A I₀) : ∀ᶠ h in 𝓝[>] (0:ℝ), g.Solution h (A h) := by
  obtain ⟨_,_,_,_,ha⟩ := d.upper.1
  filter_upwards [small_iff.mp ha] with h hh using hh.1

lemma sample_size (hh : 0 < h) (hb : 0 < B) (hu : g.BoundedLayer A B h u)
    (ha : g.Size (A h - g.m) (C*h)) :
    g.Size (A h - g.m) ((C+B)*h) ∧ g.Size (u-g.m) ((C+B)*h) := by
  constructor
  · exact fun x hx => (ha x hx).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hb.le) hh.le)
  intro x hx
  have hv := hu.2 x hx
  rw [deficit,abs_div,abs_of_pos hh,div_le_iff₀ hh,abs_sub_comm] at hv
  rw [Pi.sub_apply,← sub_add_sub_cancel (u x) (A h x) (g.m x)]
  exact (abs_add_le ..).trans ((add_le_add hv (ha x hx)).trans (by rw [add_mul,add_comm]))

lemma zoom_near (b : Patch g) (hC : 0 < C) (ha : Sample g C) (hu : Sample g C)
    (he : ha.h = h) (hu' : hu.h = h) (hv : ha.u = A h)
    (hf : f = deficit A h hu.u) (hx : |h*x.2| < g.r₀) :
    raw g h f =ᶠ[𝓝 x] zoom b hC ha - zoom b hC hu := by
  filter_upwards [(show ContinuousAt (fun z : Pt => |h*z.2|) x by fun_prop).eventually
    (gt_mem_nhds hx)] with z hz
  rw [Pi.sub_apply,zoom_eq b hC ha (by rw [he]; exact hz),
    zoom_eq b hC hu (by rw [hu']; exact hz),he,hu',hv,hf,raw,Function.comp_apply,
    WaveSpatial.position,deficit]
  ring

lemma raw_jets (d : Built g c A I₀) (hb : 0 < B) (i j : ℕ) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ x : Pt, |h*x.2| < g.r₀ → |mixed (raw g h f) i j x| ≤ D := by
  rcases eq_zero_or_pos (i+j) with he|hp
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp he
    refine ⟨B,hb,Eventually.of_forall fun h f hf x hx => ?_⟩
    rw [mixed_zero]
    exact hf.size _ (subset_closure (loc d.geo hx))
  obtain ⟨_,C,_,hC,hA⟩ := d.upper.1
  obtain ⟨b⟩ := patch_exists d.geo
  have hc := add_pos hC hb
  obtain ⟨D,hD,hd⟩ := estimate b hc i j hp
  refine ⟨D+D,by positivity,?_⟩
  filter_upwards [small_iff.mp hA,d.valid,hd] with h ha hv he f hf x hx
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨ha',hs⟩ := sample_size hv.1 hb hu ha.2.2.2.1
  let v : Sample g (C+B) := ⟨h,A h,hv.2.1,ha.1,ha'⟩
  let w : Sample g (C+B) := ⟨h,u,hv.2.1,hu.1,hs⟩
  have hn := zoom_near (A:=A) b hc v w rfl rfl rfl hu' hx
  rw [(mixed_near hn i j).eq_of_nhds,mixed_sub (zoom_smooth b hc v) (zoom_smooth b hc w),
    Pi.sub_apply]
  exact (abs_sub ..).trans (add_le_add (he v rfl x hx) (he w rfl x hx))

end Tangential.CapField
