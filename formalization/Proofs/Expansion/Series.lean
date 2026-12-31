module
public import Proofs.Jet.Cartesian

@[expose] public noncomputable section
namespace Tangential.Wall.Expansion
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Jet

abbrev Data := ℝ → Field
def pack (F : Data) : Family := fun h y z => F h (y,z.1)
def plain (f : Field) : Sheet := fun y z => f (y,z.1)
def Series (δ : ℝ) (F : Data) := ∀ n, Expands δ n (pack F)
def rem (F : Data) (f : Field) : Data := fun h => h⁻¹ • (F h - f)
def Order (δ : ℝ) (F : Data) :=
  ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ p : Pt, h * |p.2| ≤ δ → |F h p| ≤ C * (1+|p.2|)^n
def Growth (f : Field) := ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ p : Pt, |f p| ≤ C * (1+|p.2|)^n

lemma norm_pair (s : ℝ) : ‖(s,(0:ℝ))‖ = |s| := by simp [Prod.norm_def]

variable {δ : ℝ} {F G : Data} {f : Field}

lemma rem_value (h : ℝ) (p : Pt) : rem F f h p = (F h p - f p)/h := by
  rw [div_eq_inv_mul]
  rfl

namespace Series

lemma zero : Series δ 0 := fun _ => Expands.zero
lemma add (h : Series δ F) (k : Series δ G) : Series δ (F+G) :=
  fun n => (h n).add (k n)
lemma sub (h : Series δ F) (k : Series δ G) : Series δ (F-G) :=
  fun n => (h n).sub (k n)
lemma mul (h : Series δ F) (k : Series δ G) : Series δ (F*G) :=
  fun n => (h n).mul (k n)
lemma congr (h : Series δ F) (he : ∀ᶠ t in 𝓝[>] 0, F t = G t) : Series δ G :=
  fun n => (h n).congr (he.mono fun _ ht _ _ _ => congrFun ht _)

lemma order (h : Series δ F) : Order δ F := by
  obtain ⟨C,hC,n,hb⟩ := (h 0).moderate
  refine ⟨C,hC,n,?_⟩
  filter_upwards [hb] with t ht p hp
  simpa [Jet.W,norm_pair,pack] using ht p.1 (p.2,0) (by rwa [norm_pair])

lemma extract (h : Series δ F) (hd : 0 < δ) :
    ∃ f : Field, (∀ p, Tendsto (fun t => F t p) (𝓝[>] 0) (𝓝 (f p))) ∧
      Growth f ∧ Series δ (rem F f) := by
  obtain ⟨u,hu,hb⟩ := h (0+1)
  let f : Field := fun p => u p.1 (p.2,0)
  have hl (p : Pt) : Tendsto (fun t => F t p) (𝓝[>] 0) (𝓝 (f p)) :=
    hb.moderate.limit hd p.1 (p.2,0)
  have hh (n : ℕ) := (h (n+1)).head (f:=plain f) hd (fun y z => hl (y,z.1))
  obtain ⟨C,hC,m,hg⟩ := hu.2
  refine ⟨f,hl,⟨C,hC,m,fun p => ?_⟩,fun n => (hh n).2⟩
  simpa [f,Jet.W,norm_pair] using hg p.1 (p.2,0)

lemma tail (h : Series δ F) (hd : 0 < δ)
    (he : ∀ p, Tendsto (fun t => F t p) (𝓝[>] 0) (𝓝 (f p))) :
    Growth f ∧ Series δ (rem F f) := by
  obtain ⟨u,hu,he'⟩ := h.extract hd
  have hfu : f = u := funext fun p => tendsto_nhds_unique (he p) (hu p)
  rwa [hfu]

end Series

end Tangential.Wall.Expansion
