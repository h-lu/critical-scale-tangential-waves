module
public import Proofs.NeumannGap.Reflection
public import Proofs.NeumannGap.Subspace

/-! Shifting the potential and preserving the full line form on the graph. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

structure Shift (U : Line) (A : LineForm.Weight) (d : ℝ) : Prop where
  even : ∀ s, U (-s) = U s
  square : ∀ s, 1 + A s^2 = U s + d
  lower : ∀ s, |s| ≤ (2 * A s)^2
  integrable : ∀ v : LineJet, Rank.Weighted v → Integrable (fun s => U s * v.1 s^2)

variable {A : LineForm.Weight} {d : ℝ} {U k : Line} {u : LineJet}

lemma make (hj : MemLp u.1 2) (hd : MemLp u.2 2) (hm : MemLp (fun t => A t * u.1 t) 2)
    (hw : Weak u.1 u.2) :
    ∃ v : graph A, ⇑(J A v) =ᵐ[volume] u.1 ∧ ⇑(D A v) =ᵐ[volume] u.2 := by
  let x : Triple := WithLp.toLp 2 (hj.toLp _,WithLp.toLp 2 (hd.toLp _,hm.toLp _))
  suffices hx : x ∈ graph A from ⟨⟨x,hx⟩,hj.coeFn_toLp,hd.coeFn_toLp⟩
  apply (mem_graph _ x).mpr
  intro φ
  change ⟪testD φ,hj.toLp _⟫ = -⟪test φ,hd.toLp _⟫ ∧
    ⟪testW A φ,hj.toLp _⟫ = ⟪test φ,hm.toLp _⟫
  rw [inner_ae (testD_ae _) hj.coeFn_toLp,inner_ae (test_ae _) hd.coeFn_toLp,
    inner_ae (testW_ae _ _) hj.coeFn_toLp,inner_ae (test_ae _) hm.coeFn_toLp]
  exact ⟨(weak_iff (hj.locallyIntegrable (by norm_num)) (hd.locallyIntegrable (by norm_num))
    ).mp hw φ,integral_congr_ae (Eventually.of_forall fun _ => by ring)⟩

lemma norm_repr {v : H} {f : Line} (h : ⇑v =ᵐ[volume] f) : ‖v‖^2 = ∫ t, f t^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_ae h h]
  simp only [sq]

namespace Shift
variable (h : Shift U A d)
include h

lemma square_even (s : ℝ) : A (-s)^2 = A s^2 := by
  linarith only [h.square (-s),h.square s,h.even s]

lemma int_sq (hu : Rank.Weighted u) :
    Integrable (fun s => (A s * u.1 s)^2) ∧
      (∫ s, (A s * u.1 s)^2) = (∫ s, U s * u.1 s^2) + (d-1) * ∫ s, u.1 s^2 := by
  have he : (fun s => (A s * u.1 s)^2) =
      (fun s => U s * u.1 s^2 + (d-1) * u.1 s^2) := by
    ext s
    simp only [mul_pow,show A s^2 = U s+d-1 by linarith [h.square s]]
    ring
  rw [he,integral_add (h.integrable u hu) (hu.sq.const_mul (d-1)),integral_const_mul]
  exact ⟨(h.integrable _ hu).add (hu.sq.const_mul _),rfl⟩

lemma norm {v : graph A} (hu : Rank.Weighted u)
    (hj : ⇑(J A v) =ᵐ[volume] u.1) (hd : ⇑(D A v) =ᵐ[volume] u.2) :
    ‖v‖^2 = lineQ univ U u + d * lineMass univ u := by
  have hm : ⇑(M A v) =ᵐ[volume] fun t => A t * u.1 t :=
    (weight_ae v).trans (EventuallyEq.rfl.mul hj)
  rw [graph_sq,norm_repr hj,norm_repr hd,norm_repr hm,(h.int_sq hu).2,
    lineQ,lineMass,Measure.restrict_univ,integral_add hu.dsq (h.integrable _ hu)]
  ring

theorem descend (hk : MemLp k 2) (he : ∀ t, k (-t) = k t) (hg : Gap A d (hk.toLp k)) :
    ∃ a : ℝ, 0 < a ∧ ∀ u, LineDomain ray u → (∫ s in ray, k s * u.1 s) = 0 →
      a * lineMass ray u ≤ lineQ ray U u := by
  obtain ⟨κ,hκ,hb⟩ := hg
  refine ⟨κ-d,sub_pos.mpr hκ,fun w hw ho => ?_⟩
  have hu := Rank.weighted (lifted hw)
  have hm := (memLp_two_iff_integrable_sq
    (A.continuous.aestronglyMeasurable.mul hu.mass.aestronglyMeasurable)).mpr (h.int_sq hu).1
  obtain ⟨v,hj,hd⟩ := make hu.mass hu.der hm (weak_fold hw)
  have hp : v ∈ pairs A := of_sym hj hd (ev_neg _) (od_neg _)
  have hq : ⟪hk.toLp k,J A v⟫ = 0 := by
    rw [inner_ae hk.coeFn_toLp hj]
    change (∫ s, k s * ev w.1 s) = 0
    rw [pair_lift he hk hw,ho,mul_zero]
  have hn := hb v ⟨hp,hq⟩
  have hJ : ‖J A v‖^2 = lineMass univ (lift w) := by
    rw [lineMass,Measure.restrict_univ,norm_repr hj]
  rw [h.norm hu hj hd,hJ,mass_lift hw,cost_lift h.even (h.integrable _ hu) hw] at hn
  linarith only [hn]

end Shift

end Tangential.NeumannGap

