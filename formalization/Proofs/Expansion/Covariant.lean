module
public import Proofs.Expansion.Multipliers

@[expose] public noncomputable section
namespace Tangential.Wall.Expansion
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Jet

variable {g : Geometry} {F : Family} {A : ℝ → Field} {a C : ℝ}

def Covariant (g : Geometry) (F : Family) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ u : Field, ContDiff ℝ ∞ u ∧
    ∀ y, F h y = Blowup.lens (h⁻¹ • g.γ y) 1 u

def path (g : Geometry) (h : ℝ) (p : Pt) := h⁻¹ • g.γ p.1 + p.2 • g.normal p.1

lemma path_reg (hg : g.Admissible) (h : ℝ) : ContDiff ℝ ∞ (path g h) :=
  ((hg.smooth.comp contDiff_fst).const_smul h⁻¹).add
    (contDiff_snd.smul (hg.frame.normal_smooth.comp contDiff_fst))

lemma covariant_view (b : Jet.Chart g) (hs : Small fun t => Selected g A t a C) :
    Covariant g (b.view A) := by
  filter_upwards [small_iff.mp hs,small_one] with h hs hh
  exact ⟨_,b.us (C:=C) ⟨h,A h,hh.2,hs.sol,hs.size⟩,b.translate hs hh.2⟩

lemma Covariant.x (h : Covariant g F) : Covariant g (Jet.X F) := by
  filter_upwards [h] with t ht
  obtain ⟨u,hu,hf⟩ := ht
  refine ⟨dx u,dx_smooth hu,fun y => ?_⟩
  rw [Jet.X,hf,Blowup.lens_x (hu.differentiable (by simp)),one_smul]

lemma Covariant.y (h : Covariant g F) : Covariant g (Jet.Y F) := by
  filter_upwards [h] with t ht
  obtain ⟨u,hu,hf⟩ := ht
  refine ⟨dy u,dy_smooth hu,fun y => ?_⟩
  rw [Jet.Y,hf,Blowup.lens_y (hu.differentiable (by simp)),one_smul]

lemma trace_eq {h : ℝ} {u : Field} (he : ∀ y, F h y = Blowup.lens (h⁻¹ • g.γ y) 1 u) :
    trace g F h = u ∘ path g h := by
  funext p
  simp [trace,he,path,Blowup.lens,Blowup.move]

lemma Covariant.smooth (hf : Covariant g F) (hg : g.Admissible) :
    ∀ᶠ h in 𝓝[>] 0, ContDiff ℝ ∞ (trace g F h) := by
  filter_upwards [hf] with t ht
  obtain ⟨u,hu,hf⟩ := ht
  rw [trace_eq hf]
  exact hu.comp (path_reg hg t)

/- A global smooth representative for differentiation in the curve coordinates.
Only the germ at h = 0 from the right will be used. -/
open Classical in
def smoothTrace (g : Geometry) (F : Family) : Data := fun t =>
  if ContDiff ℝ ∞ (trace g F t) then trace g F t else 0

lemma smoothTrace_reg (g : Geometry) (F : Family) (h : ℝ) :
    ContDiff ℝ ∞ (smoothTrace g F h) := by
  unfold smoothTrace
  split
  · assumption
  exact contDiff_const

lemma Covariant.agree (hf : Covariant g F) (hg : g.Admissible) :
    ∀ᶠ h in 𝓝[>] 0, smoothTrace g F h = trace g F h :=
  (hf.smooth hg).mono fun _ ht => by simp [smoothTrace,ht]

end Tangential.Wall.Expansion
