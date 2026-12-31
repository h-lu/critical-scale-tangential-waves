module
public import Proofs.CapInterp.Chain

/-! Interpolation on both coordinate segments at the eighth-root scale. -/
@[expose] public noncomputable section
namespace Tangential.CapInterp
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CapField CapOrbit WaveTubeJets Wall

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {l η : ℝ} {V : ℕ → Line} {H : ℕ → ℝ} {b₀ : Bool}

def partials (b : Bool) (u : Field) (i : ℕ) :=
  if b then mixed u i 0 else mixed u 0 i
def zoom (b : Bool) (u : Field) (x : Pt) (l : ℝ) (i : ℕ) : Line :=
  fun t => l^i * partials b u i (ray b x (l*t))

lemma partials_smooth (hu : ContDiff ℝ ∞ u) (b : Bool) (i : ℕ) :
    ContDiff ℝ ∞ (partials b u i) := by
  unfold partials
  split <;> exact mixed_smooth hu _ _

lemma partials_zero (u : Field) (b : Bool) : partials b u 0 = u := by
  simp only [partials,mixed_zero,ite_self]

lemma partials_succ (u : Field) (b : Bool) (i : ℕ) :
    partials b u (i+1) = step b (partials b u i) := by
  cases b <;> simp [partials,step,next_x,next_y]

lemma zoom_chain (hu : ContDiff ℝ ∞ u) (b : Bool) (x : Pt) (l : ℝ) :
    Chain (zoom b u x l) := by
  intro i t
  have he := ((derivative (partials_smooth hu b i) b x (l*t)).comp t
    ((hasDerivAt_id' t).const_mul l)).const_mul (l^i)
  rw [mul_one,mul_comm _ l,← mul_assoc,← pow_succ,← partials_succ] at he
  exact he

lemma interpolate (hn : 2 ≤ n) :
    ∃ C > 0, ∀ u : Field, ContDiff ℝ ∞ u → ∀ x : Pt, ∀ l > 0, ∀ η ≥ 0, ∀ b : Bool,
      (∀ t ∈ Icc (0:ℝ) 1, |u (ray b x (l*t))| ≤ 2*η) →
      (∀ y, l^n * |partials b u n y| ≤ η) →
        l * |step b u x| ≤ C*η ∧ l^2 * |step b (step b u) x| ≤ C*η := by
  obtain ⟨C,hC,hc⟩ := intermediate n hn
  refine ⟨C,hC,fun u hu x l hl η hη b hb hd => ?_⟩
  have ht : top (zoom b u x l) 0 ≤ 2*η := by
    apply top_le
    simpa only [zoom,pow_zero,one_mul,partials_zero] using hb
  have hx : top (zoom b u x l) n ≤ η := by
    apply top_le
    intro t _
    rw [zoom,abs_mul,abs_of_pos (pow_pos hl _)]
    exact hd _
  have he := hc _ (zoom_chain hu b x l) η hη ht hx
  have hz : ray b x (l*0) = x := by cases b <;> simp [ray]
  simpa only [zoom,hz,partials_succ,partials_zero,abs_mul,abs_pow,abs_of_pos hl,pow_one] using he

def scale (h : ℝ) := √(√(√h))
lemma scale_pos (hh : 0 < h) : 0 < scale h := by unfold scale; positivity
lemma scale_le (hh : h ≤ 1) : scale h ≤ 1 := by simp [scale,hh]
lemma scale_four (h : ℝ) : scale h^4 = √h := by
  rw [scale,show (4:ℕ) = 2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (sqrt_nonneg _)]
lemma scale_eight (hh : 0 < h) : scale h^8 = h := by
  rw [show (8:ℕ) = 4*2 by rfl,pow_mul,scale_four,sq_sqrt hh.le]

lemma scale_small (C : ℝ) (he : 0 < e) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), C * scale h ^ 2 ≤ e := by
  have ht : ContinuousAt (fun h => C*scale h^2) 0 := by unfold scale; fun_prop
  exact ht.continuousWithinAt.eventually (ge_mem_nhds (by simpa [scale] using he))

end Tangential.CapInterp
