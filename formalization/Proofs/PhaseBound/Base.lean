module
public import Proofs.PhaseBuild.Frequency

/-! Local differential estimates on moving spatial domains with a normal coordinate. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

structure Domain (E : Type) where
  set : ℝ → Set E
  normal : E → ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D H : Domain E} {f g u : ℝ → E → ℝ} {p : E}
  {a b t r : ℝ} {m n k : ℕ} {P Q R : (ℝ → E → ℝ) → Prop}

def smooth (D : Domain E) (f : ℝ → E → ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ D.set t, ContDiffAt ℝ ∞ (f t) x

def Near (D : Domain E) (f g : ℝ → E → ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ D.set t, f t =ᶠ[𝓝 x] g t

def diff (v : E) (f : ℝ → E → ℝ) := fun t x => fderiv ℝ (f t) x v

omit [NormedSpace ℝ E] in
lemma Near.symm (he : Near D f g) : Near D g f :=
  he.mono fun _ ht x hx => (ht x hx).symm

omit [NormedSpace ℝ E] in
lemma Near.trans (he : Near D f g) (hh : Near D g u) : Near D f u := by
  filter_upwards [he,hh] with t ht hs x hx
  exact (ht x hx).trans (hs x hx)

lemma Near.next (he : Near D f g) (v : E) : Near D (diff v f) (diff v g) := by
  filter_upwards [he] with t ht x hx
  filter_upwards [(ht x hx).eventuallyEq_nhds] with y hy
  rw [diff,diff,hy.fderiv_eq]

lemma smooth.congr (hf : smooth D f) (he : Near D f g) : smooth D g := by
  filter_upwards [hf,he] with t ht hs x hx
  exact (ht x hx).congr_of_eventuallyEq (hs x hx).symm

lemma smooth.next (hf : smooth D f) (v : E) : smooth D (diff v f) := by
  filter_upwards [hf] with t ht x hx
  exact ((ht x hx).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

lemma smooth.differentiable (hf : smooth D f) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ D.set t, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f t) y := by
  filter_upwards [hf] with t ht x hx
  exact (((ht x hx).of_le (m:=1) (by simp)).eventually (by simp)).mono fun _ h =>
    h.differentiableAt one_ne_zero

class Closed (D : Domain E) (P : (ℝ → E → ℝ) → Prop) : Prop where
  zero : P 0
  plus : ∀ {f g}, P f → P g → P (f+g)
  minus : ∀ {f g}, P f → P g → P (f-g)
  congr : ∀ {f g}, P f → Near D f g → P g

def Tier (D : Domain E) (P : (ℝ → E → ℝ) → Prop) : ℕ → (ℝ → E → ℝ) → Prop
  | 0,f => smooth D f ∧ P f
  | n+1,f => Tier D P n f ∧ ∀ v, Tier D P n (diff v f)

def Jets (D : Domain E) (P : (ℝ → E → ℝ) → Prop) (f : ℝ → E → ℝ) :=
  ∀ n, Tier D P n f

lemma Tier.base (h : Tier D P n f) : smooth D f ∧ P f := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

lemma Tier.map (h : Tier D P n f) (hp : ∀ {f}, P f → Q f) : Tier D Q n f := by
  induction n generalizing f with
  | zero => exact ⟨h.base.1,hp h.base.2⟩
  | succ n ih => exact ⟨ih h.1,fun v => ih (h.2 v)⟩

lemma Tier.congr [Closed D P] (h : Tier D P n f) (he : Near D f g) : Tier D P n g := by
  induction n generalizing f g with
  | zero => exact ⟨h.base.1.congr he,Closed.congr h.base.2 he⟩
  | succ n ih => exact ⟨ih h.1 he,fun v => ih (h.2 v) (he.next v)⟩

lemma Jets.reg (h : Jets D P f) : smooth D f := (h 0).base.1
lemma Jets.base (h : Jets D P f) : P f := (h 0).base.2
lemma Jets.next (h : Jets D P f) (v : E) : Jets D P (diff v f) := fun n => (h (n+1)).2 v
lemma Jets.map (h : Jets D P f) (hp : ∀ {f}, P f → Q f) : Jets D Q f := fun n => (h n).map hp
lemma Jets.congr [Closed D P] (h : Jets D P f) (he : Near D f g) : Jets D P g :=
  fun n => (h n).congr he

end Tangential.PhaseBound
