module
public import Proofs.CylSpectrum.Count

/-! Classical multiplicity and ordered levels for the unrestricted cylinder.
Every classical mode is tested, including ones initially assumed only C² and L². -/

@[expose] public noncomputable section
namespace Tangential.CylForm.System.Resolution
open Set Filter MeasureTheory
open Galerkin
open scoped Topology RealInnerProductSpace

variable {c : Cells} {T a : ℝ} {M V : Field} {d : System c T M V}
    (r : d.Resolution) {ι : Type*} {k : ι → ℕ}

lemma mode_dirs [Fintype ι] (hk : Function.Injective k) (hl : ∀ i, r.l (k i) = a) :
    Directions ℝ (mode T M V a) (Fintype.card ι) := by
  apply directions_card (fun i => r.vec (k i))
  intro z hz
  let x := ∑ i, z i • r.source (k i)
  have hx : d.Equation x a := d.sum_eigen _ _ (fun i _ => by rw [← hl i]; exact r.eq _)
  have he : (d.frame.B x:Field) = ∑ i, z i • r.vec (k i) := by
    funext p
    change BoundedContinuousFunction.evalCLM ℝ p (d.frame.B (∑ i, z i • r.source (k i))) = _
    rw [map_sum,map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul]; rfl
  rw [← he]
  apply d.equation_mode hx
  have hp := r.positive hk hz
  rw [← d.J_mass (r.domain_sum ..),r.J_sum] at hp
  intro h
  have hm : d.embed x = ∑ i, z i • r.basis (k i) := by
    simp only [x,map_sum,map_smul,r.mass]
  rw [← hm,h,norm_zero] at hp
  norm_num at hp

lemma count_mode [Fintype ι] (hk : Function.Injective k) (hl : ∀ i, r.l (k i) = a)
    (hs : ∀ i, r.l i = a → ∃ t, k t = i) :
    Count ℝ (mode T M V a) (Fintype.card ι) := by
  refine ⟨r.mode_dirs hk hl,fun hh => ?_⟩
  obtain ⟨f,hf,hf'⟩ := basis_test hh
  obtain ⟨z,hz,ho⟩ := r.cancel k (Nat.lt_succ_self _) f (fun i => (hf i).2.2.2.1)
  apply r.vanish (hf' z hz)
  intro i hi
  obtain ⟨t,rfl⟩ := hs i hi
  exact ho t

include r in
theorem ordered : Ordered (CellForm (some T)) (CylForm.mass T M) (form T M V)
    (mode T M V) (Tangential.level (CellForm (some T)) (CylForm.mass T M) (form T M V)) := by
  have ht : Tendsto (Tangential.level (CellForm (some T)) (CylForm.mass T M) (form T M V))
      atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [r.level]
    exact r.top
  refine ⟨?_,ht,?_,fun a => ?_,fun a => ?_⟩
  · rintro (_|i) hi (_|j) hj hij
    · simp at hi
    · simp at hi
    · simp at hj
    rw [r.level,r.level]
    exact r.mono (Nat.le_of_succ_le_succ hij)
  · rintro (_|i) hi
    · omega
    refine ⟨rfl,?_⟩
    rw [r.level]
    exact ⟨_,r.eigen i⟩
  · let D := {i | r.l i < a}
    have hd : D.Finite := (r.finite_le a).subset fun i (hi : r.l i < a) => hi.le
    let := hd.fintype
    refine ⟨D.ncard,r.exactly (· < a) hd,?_⟩
    rw [← fintypeCard_eq_ncard]
    exact r.count_below (k:=fun i : D => i.val) Subtype.val_injective (fun i => i.property)
      (fun i hi => ⟨⟨i,hi⟩,rfl⟩)
  let N := {i | r.l i = a}
  have hn : N.Finite := (r.finite_le a).subset fun i (hi : r.l i = a) => hi.le
  let := hn.fintype
  refine ⟨N.ncard,r.exactly (· = a) hn,?_⟩
  rw [← fintypeCard_eq_ncard]
  exact r.count_mode (k:=fun i : N => i.val) Subtype.val_injective (fun i => i.property)
    (fun i hi => ⟨⟨i,hi⟩,rfl⟩)

end Tangential.CylForm.System.Resolution
