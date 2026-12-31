module
public import Proofs.Jet.Moderate

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

/-- Successive quotients record an expansion at zero. Its coefficients
are smooth in the Cartesian variable and polynomially bounded there,
uniformly in the parameter. -/
def Expands (δ : ℝ) : ℕ → Family → Prop
  | 0,F => Moderate δ F
  | n+1,F => ∃ f, Nice f ∧ Expands δ n (step F f)

variable {δ : ℝ} {F G : Family} {f : Sheet} {n : ℕ}

namespace Expands

lemma moderate (h : Expands δ n F) : Moderate δ F := by
  induction n generalizing F with
  | zero => exact h
  | succ n ih =>
    obtain ⟨f,hf,h⟩ := h
    exact (ih h).of_step hf

lemma prev (h : Expands δ (n+1) F) : Expands δ n F := by
  induction n generalizing F with
  | zero => exact h.moderate
  | succ n ih =>
    obtain ⟨f,hf,h⟩ := h
    exact ⟨f,hf,ih h⟩

lemma congr (h : Expands δ n F)
    (he : ∀ᶠ h in 𝓝[>] 0, On δ h (fun y z => F h y z = G h y z)) :
    Expands δ n G := by
  induction n generalizing F G with
  | zero => exact h.moderate.congr he
  | succ n ih =>
    obtain ⟨f,hf,h⟩ := h
    refine ⟨f,hf,ih h ?_⟩
    filter_upwards [he] with t ht y z hz
    rw [step_val,step_val,ht y z hz]

lemma zero : Expands δ n 0 := by
  induction n with
  | zero => exact Moderate.zero
  | succ n ih =>
    refine ⟨0,Nice.zero,ih.congr (Eventually.of_forall fun t y z _ => ?_)⟩
    simp [step_val]

lemma constant (hf : Nice f) : Expands δ n (fixed f) := by
  cases n with
  | zero => exact hf.moderate δ
  | succ n =>
    refine ⟨f,hf,zero.congr (Eventually.of_forall fun t y z _ => ?_)⟩
    simp [step_val,fixed]

lemma neg (h : Expands δ n F) : Expands δ n (-F) := by
  induction n generalizing F with
  | zero => exact h.moderate.neg
  | succ n ih =>
    obtain ⟨f,hf,h⟩ := h
    refine ⟨-f,hf.neg,(ih h).congr (Eventually.of_forall fun t y z _ => ?_)⟩
    simp only [Pi.neg_apply,step_val]
    ring

lemma add (h : Expands δ n F) (k : Expands δ n G) : Expands δ n (F+G) := by
  induction n generalizing F G with
  | zero => exact h.moderate.add k.moderate
  | succ n ih =>
    obtain ⟨f,hf,h⟩ := h
    obtain ⟨g,hg,k⟩ := k
    refine ⟨f+g,hf.add hg,(ih h k).congr (Eventually.of_forall fun t y z _ => ?_)⟩
    simp only [Pi.add_apply,step_val]
    ring

lemma sub (h : Expands δ n F) (k : Expands δ n G) : Expands δ n (F-G) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma mul (h : Expands δ n F) (k : Expands δ n G) : Expands δ n (F*G) := by
  induction n generalizing F G with
  | zero => exact h.moderate.mul k.moderate
  | succ n ih =>
    have kg := k.prev
    obtain ⟨f,hf,h⟩ := h
    obtain ⟨g,hg,k⟩ := k
    refine ⟨f*g,hf.mul hg,((ih h kg).add (ih (constant hf) k)).congr
      (Eventually.of_forall fun t y z _ => ?_)⟩
    simp only [Pi.mul_apply,Pi.add_apply,step_val,fixed]
    ring

lemma head (h : Expands δ (n+1) F) (hd : 0 < δ)
    (he : ∀ y z, Tendsto (fun t => F t y z) (𝓝[>] 0) (𝓝 (f y z))) :
    Nice f ∧ Expands δ n (step F f) := by
  obtain ⟨g,hg,h⟩ := h
  have eq : f = g := funext fun y => funext fun z =>
    tendsto_nhds_unique (he y z) (h.moderate.limit hd y z)
  rw [eq]
  exact ⟨hg,h⟩

end Expands

end Tangential.Wall.Jet
