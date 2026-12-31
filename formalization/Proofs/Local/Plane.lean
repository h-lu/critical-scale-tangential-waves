module
public import Proofs.Local.Gap

/-! A nonpositive two-plane must contain the translation field modulo
mass-zero representatives. This is used both for weak jets and for
the continuous nodal cuts. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory
variable {t : Option ℝ} {U f : Field} {v w : Jet}

structure LowModes (t : Option ℝ) (U f : Field) : Prop where
  matched : Matched U
  mode : StrongMode t U 0 f
  nonzero : f ≠ 0
  separation : ∃ (δ : ℝ) (u : Jet), ThreeGap t U δ ∧ SoftDirection t U δ u

namespace LowModes
variable (h : LowModes t U f)
include h

theorem plane (hv : CellForm t v) (hw : CellForm t w)
    (hn : ∀ a b : ℝ, cellQ t U (a • v + b • w) ≤ 0) :
    ∃ a b d : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ cellQ t U (a • v + b • w) = 0 ∧
      cellMass t (d • jet f + (a • v + b • w)) = 0 := by
  obtain ⟨δ,u,⟨e,he,hg⟩,hu⟩ := h.separation
  let z : Fin 4 → Jet := ![u,jet f,v,w]
  have hz (i) : CellForm t (z i) := by
    fin_cases i
    · exact hu.form
    · exact h.mode.form
    · exact hv
    · exact hw
  obtain ⟨r,hr,ho⟩ := excess_coordinates 4 (ι:=Fin 3) (by simp)
    (fun i j => pair t (z i).1 (e j))
  let x := r 2 • v + r 3 • w
  let y := r 1 • jet f + x
  have hx : CellForm t x := (hv.smul _).add (hw.smul _)
  have hy : CellForm t y := (h.mode.form.smul _).add hx
  have hh : cellQ t U y = cellQ t U x := by
    have h0 := h.mode.energy_left h.mode.form
    rw [energy_self,zero_mul] at h0
    unfold y
    rw [cellQ_linear h.matched h.mode.form hx,h0,h.mode.energy_left hx]
    ring
  have hperp (j) : pair t (r 0 • u + y).1 (e j) = 0 := by
    have hm := pair_linear_jet r hz (he j)
    rw [ho j] at hm
    simpa [z,y,x,Fin.sum_univ_succ,add_assoc] using hm
  obtain ⟨hr0,heq,hm⟩ := hu.eliminate h.matched hy (hh.trans_le (hn _ _)) (r 0)
    (hg _ ((hu.form.smul _).add hy) hperp)
  refine ⟨r 2,r 3,r 1,?_,hh.symm.trans heq,hm⟩
  by_contra! he'
  have hz' : cellMass t (r 1 • jet f) = 0 := by
    simpa [y,x,he'.1,he'.2] using hm
  have hf := (h.mode.form.smul _).eq_zero_of_mass (h.mode.smooth.continuous.const_smul _) hz'
  have hr1 := (smul_eq_zero.mp (show r 1 • f = 0 from hf)).resolve_right h.nonzero
  apply hr
  funext i
  fin_cases i
  · exact hr0
  · exact hr1
  · exact he'.1
  · exact he'.2

lemma continuous_plane (hv : CellForm t v) (hw : CellForm t w)
    (hv' : Continuous v.1) (hw' : Continuous w.1)
    (hn : ∀ a b : ℝ, cellQ t U (a • v + b • w) ≤ 0) :
    ∃ a b d : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ cellQ t U (a • v + b • w) = 0 ∧
      a • v.1 + b • w.1 = d • f := by
  obtain ⟨a,b,d,hab,hq,hm⟩ := h.plane hv hw hn
  have hy := (h.mode.form.smul d).add ((hv.smul a).add (hw.smul b))
  have hz : d • f + (a • v.1 + b • w.1) = 0 := hy.eq_zero_of_mass
    ((h.mode.smooth.continuous.const_smul d).add
      ((hv'.const_smul a).add (hw'.const_smul b))) hm
  exact ⟨a,b,-d,hab,hq,by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hz⟩

lemma index : ¬ Directions ℝ (Negative t U) 2 := by
  intro hm
  obtain ⟨z,hz,he⟩ := basis_test hm
  have hn (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
      cellQ t U (a • z 0 + b • z 1) < 0 := by
    have hne : ![a,b] ≠ (0 : Fin 2 → ℝ) := by
      intro h0
      exact hab.elim (fun h => h (congrFun h0 0)) (fun h => h (congrFun h0 1))
    simpa [Fin.sum_univ_two] using (he _ hne).2.2
  obtain ⟨a,b,_,hab,hq,_⟩ := h.plane (hz 0).1 (hz 1).1 (fun a b => by
    by_cases h' : a ≠ 0 ∨ b ≠ 0
    · exact (hn a b h').le
    push Not at h'
    rw [h'.1,h'.2,zero_smul,zero_smul,zero_add,← energy_self,energy_zero])
  exact (hn a b hab).ne hq

end LowModes
end Tangential
