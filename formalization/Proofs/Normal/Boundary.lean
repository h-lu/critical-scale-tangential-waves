module
public import Proofs.Normal.Commute
public import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
public import Mathlib.Analysis.Calculus.FDeriv.Extend
@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Metric TauCeti
variable {O S : Set Pt} {n : ℕ} {f A B : Field} {p : Pt}

def pairD (A B : Field) (p : Pt) : Pt →L[ℝ] ℝ :=
  A p • ContinuousLinearMap.fst ℝ ℝ ℝ + B p • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma pairD_apply (A B : Field) (p q : Pt) : pairD A B p q = A p*q.1+B p*q.2 := rfl

lemma pairD_smooth (ha : ContDiffOn ℝ n A S) (hb : ContDiffOn ℝ n B S) :
    ContDiffOn ℝ n (pairD A B) S :=
  (ha.smul contDiffOn_const).add (hb.smul contDiffOn_const)

lemma classical_deriv {hS : IsOpen S} (hf : ContinuousOn f S) (ha : ContinuousOn A S)
    (hb : ContinuousOn B S) (hx : W hS (1,0) f A) (hy : W hS (0,1) f B)
    (hp : p ∈ S) : HasFDerivAt f (pairD A B p) p := by
  have hw : HasWeakFDerivOn volume ⟨S,hS⟩ f (pairD A B) := by
    apply hasWeakFDerivOn_iff.mpr
    intro v
    have he := (hx.smul_direction v.1).add_direction (hy.smul_direction v.2)
    rw [show v.1 • ((1,0):Pt) + v.2 • ((0,1):Pt) = v by ext <;> simp] at he
    exact he.congr_ae_deriv (Eventually.of_forall fun z => by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pairD_apply,mul_comm])
  exact hw.hasFDerivAt_of_continuousOn hf
    ((ha.smul continuousOn_const).add (hb.smul continuousOn_const)) hp

lemma rim_closure (hO : IsOpen O) : rim O ⊆ closure (side O) := by
  intro z hz
  apply _root_.mem_closure_iff.mpr
  intro U hu hzu
  obtain ⟨w,⟨hw,hwo⟩,hwd⟩ := _root_.mem_closure_iff.mp hz.1 (U ∩ O) (hu.inter hO) ⟨hzu,hz.2⟩
  exact ⟨w,hw,hwd,hwo⟩

lemma convex_D : Convex ℝ D :=
  convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear _

lemma extend_rim {G : Pt → Pt →L[ℝ] ℝ} (hO : IsOpen O)
    (hf : ContinuousOn f (rim O)) (hg : ContinuousOn G (rim O))
    (hd : ∀ p ∈ side O, HasFDerivAt f (G p) p) (hp : p ∈ rim O) :
    HasFDerivWithinAt f (G p) (rim O) p := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hp.2)
  let U := ball p r
  have hi : side U ⊆ side O := inter_subset_inter_right _ (ball_subset_closedBall.trans hb)
  have hc : closure (side U) ⊆ rim O := by
    intro z hz
    have he := closure_inter_subset_inter_closure D U hz
    exact ⟨he.1,hb (closure_ball_subset_closedBall he.2)⟩
  have hj := hi.trans (side_sub O)
  have ht : Tendsto (fun z => fderiv ℝ f z) (𝓝[side U] p) (𝓝 (G p)) :=
    ((hg p hp).mono hj).congr' (eventually_mem_nhdsWithin.mono fun z hz =>
      (hd z (hi hz)).fderiv.symm)
  have hu := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (s:=side U) (fun z hz => (hd z (hi hz)).differentiableAt.differentiableWithinAt)
    (convex_D.inter (convex_ball p r)) (side_open isOpen_ball)
    (fun z hz => (hf z (hc hz)).mono hj) ht
  apply hu.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr)] with z hz hm
  exact rim_closure (O:=U) isOpen_ball ⟨hz.1,hm⟩

lemma rim_deriv {hO : IsOpen O} (hf : ContinuousOn f (rim O))
    (ha : ContinuousOn A (rim O)) (hb : ContinuousOn B (rim O))
    (hx : W (side_open hO) (1,0) f A) (hy : W (side_open hO) (0,1) f B) (hp : p ∈ rim O) :
    HasFDerivWithinAt f (pairD A B p) (rim O) p :=
  extend_rim hO hf ((ha.smul continuousOn_const).add (hb.smul continuousOn_const))
    (fun _ hz => classical_deriv (hf.mono (side_sub O)) (ha.mono (side_sub O))
      (hb.mono (side_sub O)) hx hy hz) hp

end Tangential.Wall.Flat
