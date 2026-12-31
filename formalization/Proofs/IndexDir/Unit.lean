module
public import Proofs.IndexDir.Penalty
public import Proofs.Limit.Product

/-! Compactness of the coefficient sphere and convergence of linear combinations in the mass norm. -/
@[expose] public noncomputable section
namespace Tangential.IndexDir
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Repeat Nodal

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v : Jet} {f W U Y : Field} {i j m : ℕ} {C B T M K l ε : ℝ}

abbrev Coef (n : ℕ) := Fin n → ℝ

def combo {E : Type} [AddCommGroup E] [Module ℝ E] (V : Fin n → E) : Coef n →ₗ[ℝ] E where
  toFun a := ∑ i, a i • V i
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r a := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]; rfl

lemma uniform_neg (q : ℕ → Coef n → ℝ) (hom : ∀ k r a, q k (r • a) = (r:ℝ)^2 * q k a)
    (lim : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (a : ℕ → Coef n) (z : Coef n), Tendsto a atTop (𝓝 z) → z ≠ 0 →
      ∀ᶠ i in atTop, q (φ i) (a i) < 0) :
    ∀ᶠ k in atTop, ∀ a, a ≠ 0 → q k a < 0 := by
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose φ hφ a ha hq using hn
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  let b (k : ℕ) := ‖a k‖⁻¹ • a k
  have hb (k) : ‖b k‖ = 1 := by
    unfold b
    rw [norm_smul,norm_inv,Real.norm_of_nonneg
      (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ha k))]
  obtain ⟨z,hz,ψ,hψ,hb'⟩ :=
    (isCompact_sphere (0 : Coef n) 1).tendsto_subseq (x:=b) fun k => by
      rw [Metric.mem_sphere,dist_zero_right,hb]
  have hne : z ≠ 0 := by
    rw [Metric.mem_sphere,dist_zero_right] at hz
    exact norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  obtain ⟨k,hk⟩ := (lim _ (ht.comp hψ.tendsto_atTop) _ _ hb' hne).exists
  change q (φ (ψ k)) (‖a (ψ k)‖⁻¹ • a (ψ k)) < 0 at hk
  rw [hom] at hk
  exact hk.not_ge (mul_nonneg (sq_nonneg _) (hq _))

lemma mass_combo {V : Fin n → Jet} {a : ℕ → Coef n} {z : Coef n}
    (hv : ∀ i, CellForm (some T) (V i)) (ha : Tendsto a atTop (𝓝 z)) :
    InMass (some T) (fun k => (combo V (a k)).1) (combo V z).1 := by
  have hs (s : Finset (Fin n)) :
      InMass (some T) (fun k => ∑ i ∈ s, a k i • (V i).1) (∑ i ∈ s, z i • (V i).1) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact InMass.const MemLp.zero
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((InMass.const (hv i).l2).smul (tendsto_pi_nhds.mp ha i)).add ih
  simp only [combo,LinearMap.coe_mk,AddHom.coe_mk,fst_jet_sum,Prod.smul_fst]
  exact hs _

lemma mass_ends {F : ℕ → Field} (h : InMass (some T) F f) :
    InMass (some T) (fun k => (ends T l).indicator (F k)) ((ends T l).indicator f) := by
  refine InMass.of_norm (fun k => (h.l2 k).indicator ends_meas.nullMeasurableSet)
    (h.last.indicator ends_meas.nullMeasurableSet) ?_
  refine squeeze_zero (fun _ => massNorm_nonneg _ _) ?_ (show Tendsto
    (fun k => 1 * massNorm (some T) (F k-f)) atTop (𝓝 0) by simpa using h.diff)
  intro k
  rw [show (ends T l).indicator (F k) - (ends T l).indicator f =
      (ends T l).indicator (F k-f) by ext x; by_cases hx : x ∈ ends T l <;> simp [hx]]
  refine massNorm_mono ((h.l2 k).sub h.last)
    (((h.l2 k).sub h.last).indicator ends_meas.nullMeasurableSet) zero_le_one ?_
  filter_upwards with x
  by_cases hx : x ∈ ends T l <;> simp [hx]

end Tangential.IndexDir
