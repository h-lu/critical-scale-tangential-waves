module
public import Proofs.Automatic.Coordinates

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {F G : ℕ → Field} {f g : Field}

/-- Convergence on moving points, also along reindexings. -/
def Tracks (F : ℕ → Field) (f : Field) :=
  ∀ ⦃τ : ℕ → ℕ⦄, Tendsto τ atTop atTop → ∀ ⦃z : Pt⦄ ⦃Z : ℕ → Pt⦄, Tendsto Z atTop (𝓝 z) →
    Tendsto (fun n => F (τ n) (Z n)) atTop (𝓝 (f z))

lemma box_eventually {P : ℕ → Pt → Prop}
    (h : ∀ ⦃τ : ℕ → ℕ⦄, Tendsto τ atTop atTop → ∀ ⦃z : Pt⦄, z ∈ box →
      ∀ ⦃Z : ℕ → Pt⦄, Tendsto Z atTop (𝓝 z) → ∀ᶠ n in atTop, P (τ n) (Z n)) :
    ∀ᶠ n in atTop, ∀ z ∈ box, P n z := by
  by_contra hn
  obtain ⟨τ,hτ,ht⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn)
  choose Z hZ hbad using fun n => not_forall.mp (ht n) |>.imp fun _ hu => not_imp.mp hu
  obtain ⟨z,hz,ρ,hρ,he⟩ := box_compact.tendsto_subseq hZ
  obtain ⟨k,hk⟩ := (h (hτ.comp hρ.tendsto_atTop) hz he).exists
  exact hbad (ρ k) hk

lemma Tracks.approx (h : Tracks F f) (hc : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ box, |F n z - f z| ≤ ε := by
  apply box_eventually
  intro τ hτ z _ Z hZ
  have ht := ((h hτ hZ).sub (hc.continuousAt.tendsto.comp hZ)).abs
  rw [sub_self,abs_zero] at ht
  exact ht.eventually (ge_mem_nhds hε)

structure Slope (F : ℕ → Field) (f : Field) : Prop where
  reg : ∀ n, ContDiff ℝ ∞ (F n)
  smooth : ContDiff ℝ ∞ f
  val : Tracks F f
  der : Tracks (fun n => dx (F n)) (dx f)

namespace Slope
lemma const (hf : ContDiff ℝ ∞ f) : Slope (fun _ => f) f :=
  ⟨fun _ => hf,hf,fun _ _ _ _ hZ => hf.continuous.continuousAt.tendsto.comp hZ,
    fun _ _ _ _ hZ => (dx_smooth hf).continuous.continuousAt.tendsto.comp hZ⟩

lemma add (h : Slope F f) (k : Slope G g) : Slope (fun n => F n+G n) (f+g) := by
  refine ⟨fun n => (h.reg n).add (k.reg n),h.smooth.add k.smooth,
    fun _ ht _ _ hz => (h.val ht hz).add (k.val ht hz),?_⟩
  intro τ ht z Z hz
  simp only [dx_add ((h.reg _).differentiable (by simp)) ((k.reg _).differentiable (by simp)),
    dx_add (h.smooth.differentiable (by simp)) (k.smooth.differentiable (by simp))]
  exact (h.der ht hz).add (k.der ht hz)

lemma mul (h : Slope F f) (k : Slope G g) : Slope (fun n => F n*G n) (f*g) := by
  refine ⟨fun n => (h.reg n).mul (k.reg n),h.smooth.mul k.smooth,
    fun _ ht _ _ hz => (h.val ht hz).mul (k.val ht hz),?_⟩
  intro τ ht z Z hz
  simp only [dx_mul ((h.reg _).differentiable (by simp)) ((k.reg _).differentiable (by simp)),
    dx_mul (h.smooth.differentiable (by simp)) (k.smooth.differentiable (by simp))]
  exact ((h.der ht hz).mul (k.val ht hz)).add ((h.val ht hz).mul (k.der ht hz))
end Slope

end Tangential.Wall.Automatic
