module
public import Proofs.IndexSpectrum.Energy
public import Proofs.Counts.Dimension

/-! A free-end upper bracket excludes the next Neumann level, also counting modes at zero. -/
@[expose] public noncomputable section
namespace Tangential.IndexSpectrum
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexBlock IndexLimit IndexSum WaveTube IndexTube

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f : Field} {i j m : ℕ} {C B T R l : ℝ} {L : Steps} {U : Solutions} {H : Line}

open WaveCut TubeMeasure

def restrictMap (g : Geometry) (h : ℝ) : Field →ₗ[ℝ] Field where
  toFun := read g h
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

lemma upper {b : Wall.System g h u} (w : b.Resolution) (hg : g.Admissible)
    (he : ∀ x ∈ g.Ω \ zone g, h ≤ g.potential h u x)
    (hj : (coeff g h u).Upper 0 (g.ell/h) j) :
    h ≤ g.eigenvalue h u (j+1) := by
  rw [w.level]
  by_contra! hneg
  obtain ⟨F,hF⟩ := domain_span w hneg
  obtain ⟨Q,hQ⟩ := hj
  rw [outer b.positive,tile_eq b.positive] at hQ
  obtain ⟨z,hz,hz'⟩ := excess_coordinates (ι:=Fin j) (j+1) (by simp)
    (fun i => Q (restrictMap g h (F i)))
  obtain ⟨hf,hl⟩ := hF z hz
  obtain ⟨hi,hn⟩ := restricted b hg he hf hl
  apply hn.not_ge
  apply hQ _ (fun x hx => (read_reg hg hx hf).contDiffWithinAt) hi
  change Q (restrictMap g h (∑ i, z i • F i)) = 0
  ext k
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  exact hz' k

lemma total_le {levels : ℕ → ℝ} {D R : ℕ}
    (hm : MonotoneOn levels (Ici 1))
    (hd : Exactly {i : ℕ | 1 ≤ i ∧ levels i < 0} D)
    (hr : Exactly {i : ℕ | 1 ≤ i ∧ levels i = 0} R)
    (hj : 0 < levels (j+1)) : D+R ≤ j := by
  let S := {i : ℕ | 1 ≤ i ∧ levels i < 0}
  let N := {i : ℕ | 1 ≤ i ∧ levels i = 0}
  have hdis : Disjoint S N := disjoint_left.mpr fun _ hs hn => hs.2.ne hn.2
  have hsub : S ∪ N ⊆ Ico 1 (j+1) := by
    intro i hi
    have hh : 1 ≤ i ∧ levels i ≤ 0 := hi.elim
      (fun hs => ⟨hs.1,hs.2.le⟩) (fun hn => ⟨hn.1,hn.2.le⟩)
    exact ⟨hh.1,lt_of_not_ge fun he =>
      hj.not_ge ((hm (Nat.succ_pos _) hh.1 he).trans hh.2)⟩
  have h := ncard_le_ncard hsub (finite_Ico ..)
  rw [ncard_union_eq hdis hd.1 hr.1,hd.2,hr.2,ncard_Ico_nat] at h
  simpa using h

end Tangential.IndexSpectrum
