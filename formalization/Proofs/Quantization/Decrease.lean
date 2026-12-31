module
public import Proofs.Interface.Derivative
public import Proofs.Layer.Power
public import Waves.Quantization

/-! Secant bounds for the phase integral, including both closed endpoints. -/
@[expose] public noncomputable section
namespace Tangential.Quantized
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

structure Decrease (f : Line) (L a C : ℝ) : Prop where
  pos : 0 < a
  bound : ∀ I ∈ Icc 0 L, deriv f I ∈ Icc (-C) (-a)

namespace Decrease
variable {f : Line} {L a C x y : ℝ} (hf : Decrease f L a C)
include hf

lemma diff (hx : x ∈ Icc 0 L) : DifferentiableAt ℝ f x := by
  by_contra hn
  have h := (hf.bound x hx).2.trans_lt (neg_neg_of_pos hf.pos)
  exact h.ne (deriv_zero_of_not_differentiableAt hn)

lemma cont : ContinuousOn f (Icc 0 L) :=
  fun _ hx => (hf.diff hx).continuousAt.continuousWithinAt

lemma anti : StrictAntiOn f (Icc 0 L) :=
  strictAntiOn_of_deriv_neg (convex_Icc ..) hf.cont
    fun t ht => (hf.bound t (interior_subset ht)).2.trans_lt (neg_neg_of_pos hf.pos)

lemma secant (hx : 0 ≤ x) (hy : y ≤ L) (hxy : x ≤ y) :
    a*(y-x) ≤ f x - f y ∧ f x - f y ≤ C*(y-x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hs : Icc x y ⊆ Icc 0 L := Icc_subset_Icc hx hy
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope f hlt (hf.cont.mono hs)
    (fun _ ht => (hf.diff (hs (Ioo_subset_Icc_self ht))).differentiableWithinAt)
  obtain ⟨hl,hr⟩ := hf.bound z (hs (Ioo_subset_Icc_self hz))
  rw [he] at hl hr
  constructor
  · linarith only [(div_le_iff₀ (sub_pos.mpr hlt)).mp hr]
  · linarith only [(le_div_iff₀ (sub_pos.mpr hlt)).mp hl]

lemma drop (hy : y ∈ Icc 0 L) : a*y ≤ f 0 - f y ∧ f 0 - f y ≤ C*y := by
  simpa only [sub_zero] using hf.secant le_rfl hy.2 hy.1

lemma solve (hx : 0 ≤ x) (hl : x ≤ L) {v : ℝ} :
    v ∈ Icc (f L) (f x) ↔ ∃! y ∈ Icc x L, f y = v := by
  have hs : Icc x L ⊆ Icc 0 L := Icc_subset_Icc hx le_rfl
  constructor
  · intro hv
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hl (hf.cont.mono hs) hv
    exact ⟨y,⟨hy,he⟩,fun z hz => hf.anti.injOn (hs hz.1) (hs hy) (hz.2.trans he.symm)⟩
  · rintro ⟨y,⟨hy,rfl⟩,_⟩
    exact ⟨hf.anti.antitoneOn (hs hy) (hs (right_mem_Icc.mpr hl)) hy.2,
      hf.anti.antitoneOn (hs (left_mem_Icc.mpr hl)) (hs hy) hy.1⟩

end Decrease

lemma tendsto_power {P : ℝ} (hp : 0 < P) :
    Tendsto (fun h : ℝ => h^P) (𝓝[>] 0) (𝓝 0) := by
  simpa only [zero_rpow hp.ne',id_eq] using
    (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).rpow_const
      (p:=P) (Or.inr hp.le)

end Tangential.Quantized
