module
public import Proofs.PowerTrial.Span

/-! Transfer of the one-dimensional cutoff estimates to independent scalar trial directions in the frozen plane. -/
@[expose] public noncomputable section
namespace Tangential.PowerTrial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux PowerForm

variable {c : Cells} {V W U R : Field} {ρ k d a b : ℝ} {f g : PowerForm.D}
  {ι : Type} {J I : Set ℝ} {S : Submodule ℝ PowerForm.D} {p q : Line}

open Module

lemma direction (e : Model c W R ρ k d) (hw : PositiveCell c.upper W)
    (h : Translation (potential c W) R U) (ht : Trial (proj R U) I ((b-k)/ρ^2)) :
    ∃ u ∈ scalar R, Lives I u ∧ 0 < mass u u ∧ e.A u u ≤ b * mass u u := by
  obtain ⟨p,hp,hs,hm,hc⟩ := ht
  have hq : compactLine (p * proj R U) := ⟨hp.1.mul h.signed,hp.2.mul_right⟩
  let u := PowerForm.pure e.rapid hq
  have hv : u.val = transverse p*U := by
    ext x
    change p x.2 * proj R U x.2 * R x = p x.2 * U x
    rw [mul_assoc,← h.aligned]
  have hm' : mass u u = ∫ z, ((p * proj R U) z)^2 := by
    unfold u
    rw [mass_pure e.rapid e.axis.2.2.1 hq hq]
    simp only [line,sq]
  refine ⟨u,scalar_pure e.rapid hq,lives_product hs hv,hm'.symm ▸ hm,?_⟩
  rw [Model.A,shifted_apply,energy_diag,hv,LiftGap.cut_energy e.planar.1 hw h hp,hm']
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos e.pos)] at hc
  unfold gradient at hc
  linarith only [hc]

def Rich (e : Model c W R ρ k d) (b : ℝ) (I : Set ℝ) (n : ℕ) :=
  ∃ S : Submodule ℝ PowerForm.D, FiniteDimensional ℝ S ∧ S ≤ scalar R ∧ S ≤ supported I ∧
    finrank ℝ S = n ∧ ∀ x ∈ S, e.A x x ≤ b * mass x x

lemma assemble [Fintype ι] (e : Model c W R ρ k d) (hw : PositiveCell c.upper W)
    (h : Translation (potential c W) R U) {J : ι → Set ℝ} (hk : k < b)
    (hs : ∀ i, J i ⊆ I) (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    (ht : ∀ i ε, 0 < ε → Trial (proj R U) (J i) ε) : Rich e b I (Fintype.card ι) := by
  have he (i) := direction e hw h (ht i _ (div_pos (sub_pos.mpr hk) (sq_pos_of_pos e.pos)))
  choose u hu hv using he
  exact span e hs hd (v:=u) (fun i => ⟨hu i,hv i⟩)

lemma halves (e : Model c W R ρ k d) (hw : PositiveCell c.upper W)
    (h : Translation (potential c W) R U) (hk : k < b)
    {z : ℝ} (hz : proj R U z = 0) : Rich e b univ 2 := by
  let J : Fin 2 → Set ℝ := ![Iio z,Ioi z]
  have hd : Disjoint (Iio z) (Ioi z) :=
    disjoint_left.mpr fun _ hl hr => (show _ < z from hl).not_ge (le_of_lt hr)
  have he (i j : Fin 2) (hij : i ≠ j) : Disjoint (J i) (J j) := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.symm
    exact (hij rfl).elim
  rw [← Fintype.card_fin 2]
  refine assemble e hw h hk (fun i => subset_univ (J i)) he fun i ε hε => ?_
  have hh := half (profile h) (fun _ => h.simple) hz hε
  fin_cases i
  · exact hh.1
  exact hh.2

end Tangential.PowerTrial
