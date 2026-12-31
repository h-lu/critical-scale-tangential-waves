module
public import Proofs.ScalarCut.Select

/-! Nonvanishing Cauchy data prevent a scalar mode from vanishing on an open subarc. -/
@[expose] public noncomputable section
namespace Tangential.ScalarCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ScalarRow ModeTurns PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit TubeMoment ReflectLift
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R u f : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {v : Jet} {x y : space b} {n : ℕ} {p q : Line}

variable {l r T : ℝ} {z : Pt} {D : Set Pt}


lemma alive (hc : Continuous q) (hd : ∀ t, Turns.data h q t ≠ 0)
    (hlt : l < r) (he : q =ᵐ[volume.restrict (Ioo l r)] 0) :
    False := by
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr hlt
  have hz : EqOn q 0 (Ioo l r) :=
    Measure.eqOn_of_ae_eq he hc.continuousOn continuous_zero.continuousOn
      (by rw [isOpen_Ioo.interior_eq]; exact subset_closure)
  have ha : q =ᶠ[𝓝 s] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using hz ht
  apply hd s
  simp [Turns.data,hz hs,ha.deriv_eq]

lemma restrict {F G : Line} (hl : 0 ≤ l) (hr : r ≤ T)
    (he : F =ᵐ[volume.restrict (Ico 0 T)] G) : F =ᵐ[volume.restrict (Ioo l r)] G :=
  he.filter_mono (ae_mono (Measure.restrict_mono
    (show Ioo l r ⊆ Ico 0 T from fun _ ht => ⟨hl.trans ht.1.le,ht.2.trans_le hr⟩) le_rfl))

lemma independent (P : Chain T q n) (hc : Continuous q) (hd : ∀ t, Turns.data h q t ≠ 0)
    {w : Fin n → ℝ} (hw : w ≠ 0) : ¬ sum P w =ᵐ[volume.restrict (Ico 0 T)] 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  intro he
  apply alive hc hd (P.arc i).lt
  filter_upwards [restrict (P.arc i).lo (P.arc i).hi.le he,
    ae_restrict_mem measurableSet_Ioo] with t ht hz
  exact (mul_eq_zero.mp ((single P w (i:=i) hz).symm.trans ht)).resolve_left hi

lemma dead (P : Chain T q n) (w : Fin n → ℝ) (hc : Continuous p)
    (hd : ∀ t, Turns.data h p t ≠ 0)
    (he : p =ᵐ[volume.restrict (Ico 0 T)] sum P w) : False := by
  apply alive hc hd P.hi
  filter_upwards [restrict P.lo le_rfl he,ae_restrict_mem measurableSet_Ioo] with t ht hz
  exact ht.trans (unused P w hz.1)

end Tangential.ScalarCut
