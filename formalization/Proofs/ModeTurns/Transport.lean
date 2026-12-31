module
public import Proofs.ModeTurns.Along

/-! The count is constant on a continuous indexed level all of whose modes are marked. -/
@[expose] public noncomputable section
namespace Tangential.ModeTurns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation Turns
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R r u f v : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {x y : space b} {n : ℕ}

abbrev path (g : Geometry) (h : ℝ) (u R : Field) (n : ℕ) (η : ℝ) :=
  g.reflectedLevel h u R η (n+1)

abbrev interval := Icc (0:ℝ) 1


lemma constant (hu : g.Solution h u) (hξ : GaussianCutoff ξ)
    (hc : ContinuousOn (path g h u R n) interval)
    (hm : ∀ η ∈ interval, Marking g c ξ h u R η (path g h u R n η))
    (e : ∀ z : interval, Sample d z (path g h u R n z))
    (he : ∀ z, UnitMode d.tube d.S z.val (path g h u R n z.val) (e z).x)
    (s t : interval) : (e s).val = (e t).val := by
  have hcont : Continuous (fun z => (e z).val) := by
    apply SeqContinuous.continuous
    intro Z z ht
    apply tendsto_nhds_of_eventually_eq
    exact eventual hu hξ ((continuous_subtype_val.tendsto z).comp ht) z.property
      (fun i => (Z i).property) ((hc.domRestrict.tendsto z).comp ht)
      (fun i => e (Z i)) (e z) (fun i => he (Z i)) (hm z z.property)
      (fun i => hm _ (Z i).property)
  exact hcont.isConst_of_preconnectedSpace s t

theorem transport (hu : g.Solution h u) (hξ : GaussianCutoff ξ)
    (hc : ContinuousOn (path g h u R n) interval)
    (hm : ∀ η ∈ interval, Marking g c ξ h u R η (path g h u R n η))
    (s : Sample d 0 (path g h u R n 0))
    (t : Sample d 1 (path g h u R n 1)) : s.val = t.val := by
  choose e he using fun z : interval => choose_mode d hu z.property n
  let a : interval := ⟨0,le_rfl,zero_le_one⟩
  let b : interval := ⟨1,zero_le_one,le_rfl⟩
  exact (s.equal (e a) hξ a.property (hm _ a.property)).trans
    ((constant hu hξ hc hm e he a b).trans ((e b).equal t hξ b.property (hm _ b.property)))

end Tangential.ModeTurns
