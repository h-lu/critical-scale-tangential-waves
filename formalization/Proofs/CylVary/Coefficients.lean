module
public import Proofs.CylVary.Relative

/-! Two-sided coefficient comparison for mass and shifted energy on the fixed circle. -/
@[expose] public noncomputable section
namespace Tangential.CylVary
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear CylTrack

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {C B L D e m : ℝ} {η : ℝ → ℝ} {u v M V : Field} {S : Set Pt} {X : ℝ → Pt}


def tangent (d : Built g c A I₀) (η : ℝ → ℝ) (t : ℝ) : Field :=
  fun x => (η t)^2 / metric d η t x

def shifted (d : Built g c A I₀) (η : ℝ → ℝ) (I δ L t : ℝ) : Field :=
  fun x => metric d η t x * (potential d η I δ t x + L)

def Systems (d : Built g c A I₀) (η : ℝ → ℝ) (I δ L : ℝ) :=
  ∀ t ∈ segment, ∃ S : CylForm.System c (g.ell/η t) (met d (η t) t) (pot d (η t) t I δ),
    S.offset = L

def Compare (d : Built g c A I₀) (η : ℝ → ℝ) (I δ L t s r : ℝ) :=
  ∀ x : Pt, x.2 ∈ Icc 0 g.ell →
    Ratio r (metric d η t x) (metric d η s x) ∧
    Ratio r (tangent d η t x) (tangent d η s x) ∧
    Ratio r (shifted d η I δ L t x) (shifted d η I δ L s x)

lemma Compare.symm (h : Compare d η I δ L t s r) : Compare d η I δ L s t r :=
  fun x hx => ⟨(h x hx).1.symm,(h x hx).2.1.symm,(h x hx).2.2.symm⟩

namespace Run
variable (H : Run d η I n a C) (G : Systems d η I δ L)

include G in
lemma metric_pos (ht : t ∈ segment) (x : Pt) : 0 < metric d η t x := by
  obtain ⟨S,_⟩ := G t ht
  exact S.pos _

include G in
lemma shifted_pos (ht : t ∈ segment) (x : Pt) : 0 < shifted d η I δ L t x := by
  obtain ⟨S,rfl⟩ := G t ht
  exact zero_lt_one.trans_le (S.positive _)

include H G
lemma tangent_cont : ContinuousOn (Function.uncurry (tangent d η)) parameters :=
  (H.first.pow 2).div H.metric_cont (fun p hp => (metric_pos G hp.1 p.2).ne')

omit G in
lemma shifted_cont (δ L : ℝ) : ContinuousOn (Function.uncurry (shifted d η I δ L)) parameters :=
  H.metric_cont.mul ((H.potential_cont δ).add continuousOn_const)

lemma compare (ht : t ∈ segment) (hr : 1 < r) :
    ∀ᶠ s in 𝓝[segment] t, Compare d η I δ L t s r := by
  obtain ⟨R,D,_,_,hD⟩ := H.exterior δ
  obtain ⟨e,he,hm⟩ := margin d.geo ht hr
  let E := D + |L|
  let R' := max R ((r+1)*E/(2*e))
  have hc := compact_ratio H.metric_cont (metric_pos G ht) ht hr R' g.ell
  have hq := compact_ratio (H.tangent_cont G)
    (fun x => div_pos (pow_pos (H.pos ht) 2) (metric_pos G ht x)) ht hr R' g.ell
  have hz := compact_ratio (H.shifted_cont δ L) (shifted_pos G ht) ht hr R' g.ell
  have hk (u) (hu : u ∈ segment) (x : Pt) (hx : R ≤ |x.1|) :
      |shifted d η I δ L u x - 2*g.slopePath u x.2*(|x.1|)| ≤ E := by
    rw [shifted,(hD _ hu x hx).1,one_mul,add_sub_right_comm]
    exact (abs_add_le ..).trans (add_le_add (hD _ hu x hx).2 le_rfl)
  have hh := (H.cont t ht).tendsto.pow 2
  have hp := lt_mul_of_one_lt_left (pow_pos (H.pos ht) 2) hr
  filter_upwards [hc,hq,hz,hm,self_mem_nhdsWithin,hh.eventually (ge_mem_nhds hp),
    (hh.const_mul r).eventually (le_mem_nhds hp)] with s hu hv hw h hs hul hll x hx
  rcases le_or_gt |x.1| R' with hl|hl
  · exact ⟨hu _ ⟨abs_le.mp hl,hx⟩,hv _ ⟨abs_le.mp hl,hx⟩,hw _ ⟨abs_le.mp hl,hx⟩⟩
  have h₁ := (le_max_left ..).trans hl.le
  have h₂ := (le_max_right ..).trans hl.le
  refine ⟨?_,?_,far_ineq hr he h₂ (h _ hx).1 (hk t ht x h₁) (hk s hs x h₁),
    far_ineq hr he h₂ (h _ hx).2 (hk s hs x h₁) (hk t ht x h₁)⟩
  · simp only [(hD _ ht x h₁).1,(hD _ hs x h₁).1,Ratio,mul_one,and_self,hr.le]
  · simp only [tangent,(hD _ ht x h₁).1,(hD _ hs x h₁).1,div_one]
    exact ⟨hll,hul⟩

end Run

end Tangential.CylVary
