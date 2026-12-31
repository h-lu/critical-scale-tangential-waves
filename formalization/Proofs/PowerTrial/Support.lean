module
public import Proofs.PowerTrial.Intervals

/-! Tangential support, vanishing of the whole jet off an interval, and disjointness of both forms. -/
@[expose] public noncomputable section
namespace Tangential.PowerTrial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux PowerForm

variable {c : Cells} {V W U R : Field} {ρ k d a b : ℝ} {f g : PowerForm.D}
  {ι : Type} {J I : Set ℝ} {S : Submodule ℝ PowerForm.D} {p q : Line}


def Lives (I : Set ℝ) (f : PowerForm.D) :=
  ∀ z ∉ I, ∀ᶠ t in 𝓝 z, ∀ s, f.val (s,t) = 0

def supported (I : Set ℝ) : Submodule ℝ PowerForm.D where
  carrier := {f | Lives I f}
  zero_mem' := fun _ _ => Eventually.of_forall fun _ _ => rfl
  add_mem' := by
    intro f g hf hg z hz
    filter_upwards [hf z hz,hg z hz] with t ht ht' s
    change f.val (s,t)+g.val (s,t) = 0
    rw [ht,ht',add_zero]
  smul_mem' := by
    intro a f hf z hz
    filter_upwards [hf z hz] with t ht s
    change a * f.val (s,t) = 0
    rw [ht,mul_zero]

lemma Lives.mono (h : Lives I f) (he : I ⊆ J) : Lives J f :=
  fun z hz => h z (fun hi => hz (he hi))

lemma Lives.jet (h : Lives I f) (x : Pt) (hx : x.2 ∉ I) :
    f.val x = 0 ∧ dx f x = 0 ∧ dy f x = 0 := by
  have hh := h _ hx
  refine ⟨hh.self_of_nhds _,?_,?_⟩
  · simp only [dx,hh.self_of_nhds,deriv_const']
  have hv : (fun z => f.val (x.1,z)) =ᶠ[𝓝 x.2] 0 := hh.mono fun _ ht => ht _
  rw [dy,hv.deriv_eq,deriv_zero]
  rfl

lemma off (hf : Lives I f) (hg : Lives J g) (h : Disjoint I J)
    (hv : Moderate (potential c W)) (ρ k : ℝ) :
    mass f g = 0 ∧ shifted hv ρ k f g = 0 := by
  have he (x : Pt) : f.val x * g.val x = 0 ∧ pairing c W (jet f) g x = 0 := by
    by_cases hx : x.2 ∈ I
    · obtain ⟨h₁,h₂,h₃⟩ := hg.jet x (disjoint_left.mp h hx)
      simp [pairing,jet,h₁,h₂,h₃]
    obtain ⟨h₁,h₂,h₃⟩ := hf.jet x hx
    simp [pairing,jet,h₁,h₂,h₃]
  have hm : mass f g = 0 := by
    rw [mass_apply]
    simp_rw [fun x => (he x).1,integral_zero]
  refine ⟨hm,?_⟩
  rw [shifted_apply,energy_pair,hm]
  simp only [fun x => (he x).2,integral_zero,mul_zero,add_zero]

lemma lives_product (hp : tsupport p ⊆ I)
    (he : f.val = transverse p * U) : Lives I f := by
  intro z hz
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show z ∉ tsupport p from
    fun h => hz (hp h))] with t ht s
  rw [he,Pi.mul_apply,transverse,ht,Pi.zero_apply,zero_mul]

end Tangential.PowerTrial
