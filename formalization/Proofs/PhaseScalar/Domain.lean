module
public import Proofs.PhaseScalar.Divide

/-! Invariant parameter domains and extension of identities from nonzero action. -/
@[expose] public noncomputable section
namespace Tangential.PhaseScalar
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line}
  {p q : Point} {U : Set Point} {u v w : Data} {I α β s t : ℝ} {Z : Pt}

variable {f d : Point → ℝ} {x : Pt} {j : ℝ}

lemma constant (U : Set Point) (a : ℝ) : Basic U (fun _ => a) :=
  ⟨fun _ _ => contDiffAt_const,fun _ _ _ => rfl⟩

lemma basic_level (U : Set Point) : Basic U level :=
  ⟨fun p _ => level_smooth p,fun p _ => level_sweep p⟩

namespace Basic
lemma mono {V : Set Point} (h : Basic U f) (hs : V ⊆ U) : Basic V f :=
  ⟨fun p hp => h.smooth p (hs hp),fun p hp => h.inv p (hs hp)⟩
lemma add (h : Basic U f) (k : Basic U d) : Basic U (fun p => f p + d p) :=
  ⟨fun p hp => (h.smooth p hp).add (k.smooth p hp),
    fun p hp α => by rw [h.inv _ hp,k.inv _ hp]⟩
lemma sub (h : Basic U f) (k : Basic U d) : Basic U (fun p => f p - d p) :=
  ⟨fun p hp => (h.smooth p hp).sub (k.smooth p hp),
    fun p hp α => by rw [h.inv _ hp,k.inv _ hp]⟩
lemma mul (h : Basic U f) (k : Basic U d) : Basic U (fun p => f p * d p) :=
  ⟨fun p hp => (h.smooth p hp).mul (k.smooth p hp),
    fun p hp α => by rw [h.inv _ hp,k.inv _ hp]⟩
lemma div (h : Basic U f) (k : Basic U d) (hn : ∀ p ∈ U, d p ≠ 0) :
    Basic U (fun p => f p / d p) :=
  ⟨fun p hp => (h.smooth p hp).div (k.smooth p hp) (hn p hp),
    fun p hp α => by rw [h.inv _ hp,k.inv _ hp]⟩
end Basic

lemma basic_mean (hs : Stable U) (hu : Family U u) (hv : Family U v) : Basic U (mean u v) :=
  ⟨fun _ hp => mean_smooth hs hu hv hp,fun _ hp => mean_invariant hs hu hv hp⟩

lemma level_line (x : Pt) (t : ℝ) : level (line (t,x)) = t^2/2 := by
  simp [level,line,place,action,dot2,sq]

lemma through {A : Type*} [TopologicalSpace A] [T2Space A] {a b : Point → A}
    (hp : U ∈ 𝓝 p) (ha : ContinuousAt a p) (hb : ContinuousAt b p)
    (he : ∀ q ∈ U, 0 < level q → a q = b q) : a p = b p := by
  rcases (level_nonneg p).eq_or_lt with h0|h0
  · have ht : Tendsto (fun t => line (t,base p)) (𝓝[>] (0:ℝ)) (𝓝 p) := by
      have h := (line_smooth.continuous.comp
        (continuous_id'.prodMk (continuous_const (y:=base p)))).tendsto 0
      rw [Function.comp_apply,show line (0,base p) = p from at_axis h0.symm] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq (ha.tendsto.comp ht) (hb.tendsto.comp ht) ?_
    filter_upwards [ht.eventually hp,self_mem_nhdsWithin] with t hu (ht : 0 < t)
    exact he _ hu (by rw [level_line]; positivity)
  exact he p (mem_of_mem_nhds hp) h0

structure DiskDomain (c : Cells) (U : Set Point) : Prop where
  opened : IsOpen U
  stable : Stable U
  small : ∀ p ∈ U, level p < c.jMax

lemma DiskDomain.cut {V : Set Point} (h : DiskDomain c U) (hs : V ⊆ U) (ho : IsOpen V) (ht : Stable V) :
    DiskDomain c V := ⟨ho,ht,fun p hp => h.small p (hs hp)⟩

lemma DiskDomain.range (h : DiskDomain c U) (hp : p ∈ U) : level p ∈ Ico 0 c.jMax :=
  ⟨level_nonneg p,h.small p hp⟩

end Tangential.PhaseScalar
