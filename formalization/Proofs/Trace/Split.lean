module
public import Proofs.Trace.Barrier

/-! The hypothesis ZeroNormalTrace is used exactly to justify the weak
equations of the two zero extensions. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped Topology ContDiff

lemma WeakJet.sub {u v : Jet} (hu : WeakJet univ u) (hv : WeakJet univ v) :
    WeakJet univ (u-v) := by
  obtain ⟨h1,h2⟩ := weak_jet_iff.mp hu
  obtain ⟨h3,h4⟩ := weak_jet_iff.mp hv
  exact weak_jet_iff.mpr ⟨h1.sub h3,h2.sub h4⟩

namespace Trace
def halves (S : Set Pt) (v : Jet) : Jet :=
  (S.indicator v.1,S.indicator v.2.1,S.indicator v.2.2)
def plus := {x : Pt | 0 < x.1}

lemma plus_meas : MeasurableSet plus := measurable_fst measurableSet_Ioi
lemma ne_axis (t : Option ℝ) : ∀ᵐ x ∂volume.restrict (region t), x.1 ≠ 0 := by
  apply ae_restrict_of_ae
  rw [ae_iff, show {x : Pt | ¬x.1 ≠ 0} = ({0} : Set ℝ) ×ˢ univ by ext; simp]
  change (volume.prod volume) _ = 0
  rw [Measure.prod_prod,measure_singleton,zero_mul]

variable {S : Set Pt} {t : Option ℝ} {v : Jet} {U : Field}

lemma confined (hv : Confined (region t) v) (hS : MeasurableSet S) :
    Confined (region t) (halves S v) := by
  have h := hS.nullMeasurableSet (μ := volume.restrict (region t))
  refine ⟨⟨hv.1.1.indicator h,hv.1.2.1.indicator h,hv.1.2.2.indicator h⟩,?_⟩
  have he : (fun x => |x.1| * (halves S v).1 x ^ 2) =
      S.indicator (fun x => |x.1| * v.1 x ^ 2) := by
    funext x
    by_cases hx : x ∈ S <;> simp [halves,hx]
  rw [he]; exact hv.2.indicator hS

lemma period {T : ℝ} {f : Field} (h : Period f T)
    (hS : ∀ x : Pt, (x.1,x.2+T) ∈ S ↔ x ∈ S) :
    Period (S.indicator f) T := by
  funext x
  have he : f (x.1,x.2+T) = f x := congrFun h x
  by_cases hx : x ∈ S
  · simp only [shift,indicator_of_mem hx,indicator_of_mem ((hS x).mpr hx),he]
  · simp only [shift,indicator_of_notMem hx,indicator_of_notMem (mt (hS x).mp hx)]

lemma form (hv : CellForm t v) (hS : MeasurableSet S)
    (h : WeakJet univ (halves S v))
    (hi : ∀ x : Pt, ∀ z, (x.1,z) ∈ S ↔ x ∈ S) :
    CellForm t (halves S v) := by
  refine ⟨h,confined hv.2.1 hS,?_⟩
  cases t with
  | none => trivial
  | some T =>
    have hp : 0 < T ∧ PeriodJet T v := hv.2.2
    exact ⟨hp.1,period hp.2.1 (fun x => hi x _),period hp.2.2.1 (fun x => hi x _),
      period hp.2.2.2 (fun x => hi x _)⟩

lemma split (hv : CellForm t v) (hz : ZeroNormalTrace v) :
    CellForm t (halves plus v) ∧ CellForm t (halves plusᶜ v) := by
  have he (f : Field) : plus.indicator f = cutPositive f := by
    ext x; by_cases hx : 0 < x.1 <;> simp [indicator,plus,cutPositive,hx]
  have hw : WeakJet univ (halves plus v) := by
    simp only [halves,he]; exact hz
  have h : halves plusᶜ v = v - halves plus v := by
    ext x <;> by_cases hx : x ∈ plus <;> simp [halves,hx]
  refine ⟨form hv plus_meas hw (fun _ _ => Iff.rfl),
    form hv plus_meas.compl ?_ (fun _ _ => Iff.rfl)⟩
  rw [h]; exact hv.1.sub hw

lemma mass_split (h1 : CellForm t (halves S v)) (h2 : CellForm t (halves Sᶜ v)) :
    cellMass t v = cellMass t (halves S v)+cellMass t (halves Sᶜ v) := by
  unfold cellMass sqMass
  rw [← integral_add h1.int_mass h2.int_mass]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S <;> simp [halves,hx]

lemma q_split (h1 : CellForm t (halves S v)) (h2 : CellForm t (halves Sᶜ v)) (hu : Matched U) :
    cellQ t U v = cellQ t U (halves S v)+cellQ t U (halves Sᶜ v) := by
  rw [q_eq,q_eq,q_eq,← integral_add (h1.int_density hu) (h2.int_density hu)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S <;> simp [density,halves,hx]

end Trace
end Tangential

