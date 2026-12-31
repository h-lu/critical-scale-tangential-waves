module
public import Proofs.IndexDir.Interior

/-! An arbitrarily large bounded penalty on the end strips preserves the pairing of the interior pieces with their duals. -/
@[expose] public noncomputable section
namespace Tangential.IndexDir
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Repeat Nodal

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v : Jet} {f W U Y : Field} {i j m : ℕ} {C B T M K l ε : ℝ}

variable {w : Jet} {V : Fin n → Jet}

def bil (T l K : ℝ) (U : Field) (v w : Jet) :=
  energy (some T) U v w + K * pair (some T) v.1 ((ends T l).indicator w.1)

lemma comm (T l K : ℝ) (U : Field) (v w : Jet) :
    bil T l K U v w = bil T l K U w v := by
  unfold bil
  rw [energy_comm]
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ ends T l <;> simp [hx,mul_comm]

lemma sub (hU : Matched U) (hu : CellForm (some T) u) (hv : CellForm (some T) v)
    (hw : CellForm (some T) w) :
    bil T l K U (u-v) w = bil T l K U u w - bil T l K U v w := by
  unfold bil
  rw [energy_sub hU hu hv hw,Prod.fst_sub,pair_sub hu.l2 hv.l2 (hw.l2.indicator ends_meas.nullMeasurableSet)]
  ring

lemma linear (hU : Matched U) (a : Fin n → ℝ) (hv : ∀ i, CellForm (some T) (V i))
    (hw : CellForm (some T) w) :
    bil T l K U (∑ i, a i • V i) w = ∑ i, a i * bil T l K U (V i) w := by
  unfold bil
  rw [energy_linear hU a hv hw,pair_linear_jet a hv (hw.l2.indicator ends_meas.nullMeasurableSet),
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma correct (hU : Matched U) (ha : Allowed (some T) W)
    (hv : ∀ i, CellForm (some T) (V i)) (ho : ∀ i j, bil T l K U (V i) (V j) = 0)
    {D : Fin n → Jet} (hh : ∀ i, CellForm (some T) (D i))
    (he : ∀ i j, bil T l K U (V i) (D j) = if i = j then 1 else 0) :
    ∃ F : Fin n → Jet, (∀ i, CellForm (some T) (F i)) ∧
      ∀ i j, bil T l K U (F i) (F j) = if i = j then -2 else 0 := by
  let A (i j : Fin n) := bil T l K U (D i) (D j) / 2 + if i = j then 1 else 0
  let w (i : Fin n) := ∑ j, A i j • V j
  have hw (i) : CellForm (some T) (w i) := CellForm.sum ha _ (fun j _ => (hv j).smul _)
  have hz (i j) : bil T l K U (w i) (V j) = 0 := by
    unfold w
    rw [linear hU _ hv (hv j)]
    simp [ho]
  have h0 (i j) : bil T l K U (w i) (w j) = 0 := by
    rw [show bil T l K U (w i) (w j) = _ from linear hU (A i) hv (hw j)]
    simp_rw [comm _ _ _ _ _ (w j),hz]
    simp
  have ht (i j) : bil T l K U (w i) (D j) = A i j := by
    rw [show bil T l K U (w i) (D j) = _ from linear hU (A i) hv (hh j)]
    simp [he]
  refine ⟨fun i => D i - w i,fun i => (hh i).sub (hw i),fun i j => ?_⟩
  rw [sub hU (hh i) (hw i) ((hh j).sub (hw j)),comm _ _ _ _ (D i),
    sub hU (hh j) (hw j) (hh i),comm _ _ _ _ (w i),
    sub hU (hh j) (hw j) (hw i),comm _ _ _ _ (D j) (w i),ht,ht,h0]
  unfold A
  rw [comm _ _ _ _ (D j) (D i)]
  by_cases hij : i = j
  · subst j; simp only [ite_true]; ring
  simp only [hij,Ne.symm hij,ite_false]
  ring

lemma Grid.negative (G : Grid c W Y T l n) (K : ℝ) :
    ∃ F : Fin n → Jet, (∀ i, CellForm (some T) (F i)) ∧
      ∀ i j, bil T l K (c.U W) (F i) (F j) = if i = j then -2 else 0 := by
  obtain ⟨u,hu,h⟩ := dual_vectors G.hu G.allowed G.form G.independent
  have hz (i : Fin n) (w : Jet) : bil T l K (c.U W) (piece T l Y i) w =
      energy (some T) (c.U W) (piece T l Y i) w := by
    have hp : pair (some T) (piece T l Y i).1 ((ends T l).indicator w.1) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      by_cases hx : x ∈ ends T l
      · rw [G.vanishes i hx,zero_mul,Pi.zero_apply]
      rw [indicator_of_notMem hx,mul_zero,Pi.zero_apply]
    rw [bil,hp,mul_zero,add_zero]
  exact correct G.hu G.allowed G.form (fun i j => (hz i _).trans (G.neutral i j))
    hu (fun i j => (hz i _).trans (h i j))

end Tangential.IndexDir
