module
public import Proofs.Layer.Periodic

@[expose] public noncomputable section
namespace Tangential.Wall.Layer
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {ι : Type*}

def speed (g : Geometry) (r y : ℝ) : Pt := deriv g.γ y + r • deriv g.normal y

lemma tube_diff (hg : g.Admissible) (r y : ℝ) :
    HasDerivAt (fun t => g.tube t r) (speed g r y) y :=
  (hg.smooth.differentiable (by simp) y).hasDerivAt.add
    ((hg.frame.normal_smooth.differentiable (by simp) y).hasDerivAt.const_smul r)

lemma tube_line (hg : g.Admissible) (r : ℝ) :
    ContDiff ℝ ∞ (fun t => g.tube t r) :=
  hg.smooth.add (hg.frame.normal_smooth.const_smul r)

lemma speed_bound (b : Model ι) (hg : g.Admissible) (n : ℕ) :
    b.Track g.r₀ n (fun _ r t => (speed g r t).1) ∧
    b.Track g.r₀ n (fun _ r t => (speed g r t).2) := by
  have h₁ := (contDiff_infty_iff_deriv.mp hg.smooth).2
  have h₂ := (contDiff_infty_iff_deriv.mp hg.frame.normal_smooth).2
  have c₁ : ∀ (_ : ι) (r : ℝ), |r| < g.r₀ → |(1:ℝ)| ≤ 1 := by simp
  have c₂ : ∀ (_ : ι) (r : ℝ), |r| < g.r₀ → |r| ≤ g.r₀ := fun _ _ h => h.le
  have a₁ := b.periodic_coeff n h₁.fst (hg.periodic.deriv.comp Prod.fst)
    hg.length one_pos (c:=fun _ _ => 1) c₁
  have a₂ := b.periodic_coeff n h₁.snd (hg.periodic.deriv.comp Prod.snd)
    hg.length one_pos (c:=fun _ _ => 1) c₁
  have d₁ := b.periodic_coeff n h₂.fst (hg.frame.n_period.deriv.comp Prod.fst)
    hg.length hg.tubular.1 (c:=fun _ r => r) c₂
  have d₂ := b.periodic_coeff n h₂.snd (hg.frame.n_period.deriv.comp Prod.snd)
    hg.length hg.tubular.1 (c:=fun _ r => r) c₂
  simp only [one_smul] at a₁ a₂
  exact ⟨a₁.add d₁,a₂.add d₂⟩

namespace Model
variable (b : Model ι)

def path (g : Geometry) (i : ι) (r y : ℝ) := (b.h i)⁻¹ • g.tube y r

def pull (g : Geometry) (F : ι → Field) : Lines ι := fun i r => F i ∘ b.path g i r

lemma path_eq (g : Geometry) (i : ι) (r y : ℝ) :
    b.h i • b.path g i r y = g.tube y r := smul_inv_smul₀ (b.pos _).ne' _

lemma path_smooth (hg : g.Admissible) (i : ι) (r : ℝ) :
    ContDiff ℝ ∞ (b.path g i r) :=
  (tube_line hg r).const_smul (b.h i)⁻¹

lemma chain (hg : g.Admissible) {F : ι → Field} (hf : ∀ i, ContDiff ℝ ∞ (F i)) :
    b.D (b.pull g F) = b.pull g (fun i => dx (F i)) * (fun _ r y => (speed g r y).1) +
      b.pull g (fun i => dy (F i)) * (fun _ r y => (speed g r y).2) := by
  funext i r y
  have hc := (hf i).differentiable (by simp) (b.path g i r y)
  have hp : HasDerivAt (b.path g i r) ((b.h i)⁻¹ • speed g r y) y :=
    (tube_diff hg r y).const_smul (b.h i)⁻¹
  have he := hc.hasFDerivAt.comp_hasDerivAt y hp
  simp only [D,pull,Pi.smul_apply,he.deriv,map_smul,smul_inv_smul₀ (b.pos i).ne']
  simp only [Wall.gradient_apply hc,dot2,grad,Pi.add_apply,Pi.mul_apply,pull,Function.comp_apply]

end Model

end Tangential.Wall.Layer
