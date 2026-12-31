module
public import Proofs.TubeWeak.Equation

/-! Periodization of compact tests as locally finite sums with their classical derivatives. -/
@[expose] public noncomputable section
namespace Tangential.PeriodicWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeWeak

variable {T h x : ℝ} {p q f m d l : Line}

def fold (T : ℝ) (f : Line) (y : ℝ) := ∑' n : ℤ, f (y+n • T)

lemma periodic (T : ℝ) (f : Line) : Function.Periodic (fold T f) T := by
  intro y
  have he := (Equiv.addRight (1:ℤ)).tsum_eq (fun n => f (y+n • T))
  simpa only [Equiv.coe_addRight,add_smul,one_smul,add_assoc,add_comm T,fold] using he

lemma finite (ht : 0 < T) (hf : HasCompactSupport f) {s : Set ℝ} (hs : IsCompact s) :
    ∃ S : Finset ℤ, ∀ n ∉ S, ∀ y ∈ s, y+n • T ∉ tsupport f := by
  obtain ⟨C,hC⟩ := hf.isCompact.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨N,hN⟩ := exists_nat_gt ((C+M)/T)
  refine ⟨Finset.Icc (-(N:ℤ)) N,fun n hn y hy hy' => hn ?_⟩
  have hp : |(n:ℝ)*T| ≤ C+M := by
    have hj := hC _ hy'
    have hk := hM _ hy
    simp only [id,Real.norm_eq_abs,zsmul_eq_mul] at hj hk
    rw [← add_sub_cancel_left y ((n:ℝ)*T)]
    exact (abs_sub _ _).trans (add_le_add hj hk)
  rw [abs_mul,abs_of_pos ht] at hp
  have hn' := abs_le.mp (((le_div_iff₀ ht).mpr hp).trans hN.le)
  rw [Finset.mem_Icc]
  exact_mod_cast hn'

lemma local_sum (ht : 0 < T) (hf : HasCompactSupport f) (x : ℝ) :
    ∃ S : Finset ℤ, ∀ᶠ y in 𝓝 x, ∀ n ∉ S, y+n • T ∉ tsupport f := by
  obtain ⟨S,hS⟩ := finite ht hf (isCompact_Icc (a:=x-1) (b:=x+1))
  refine ⟨S,?_⟩
  filter_upwards [Icc_mem_nhds (by linarith : x-1 < x) (by linarith : x < x+1)] with y hy
  exact fun n hn => hS n hn y hy

lemma smooth (ht : 0 < T) (hd : ContDiff ℝ ∞ f) (hf : HasCompactSupport f) :
    ContDiff ℝ ∞ (fold T f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨S,hS⟩ := local_sum ht hf x
  have hh : ContDiff ℝ ∞ (fun y : ℝ => ∑ n ∈ S, f (y+n • T)) :=
    ContDiff.sum fun n _ => hd.comp (contDiff_id.add contDiff_const)
  apply hh.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hS] with y hy
  exact tsum_eq_sum fun n hn => image_eq_zero_of_notMem_tsupport (hy n hn)

lemma derivative (ht : 0 < T) (hd : ContDiff ℝ ∞ f) (hf : HasCompactSupport f) :
    deriv (fold T f) = fold T (deriv f) := by
  funext x
  obtain ⟨S,hS⟩ := local_sum ht hf x
  have he : fold T f =ᶠ[𝓝 x] fun y => ∑ n ∈ S, f (y+n • T) := by
    filter_upwards [hS] with y hy
    exact tsum_eq_sum fun n hn => image_eq_zero_of_notMem_tsupport (hy n hn)
  have hh : ∀ n ∈ S, HasDerivAt (fun y => f (y+n • T)) (deriv f (x+n • T)) x := by
    intro n _
    simpa using! ((hd.differentiable (by simp) _).hasDerivAt.comp x
      ((hasDerivAt_id' x).add_const (n • T)))
  rw [he.deriv_eq,(HasDerivAt.fun_sum hh).deriv]
  exact (tsum_eq_sum fun n hn => image_eq_zero_of_notMem_tsupport
    (mt (fun h => tsupport_deriv_subset h) (hS.self_of_nhds n hn))).symm

end Tangential.PeriodicWeak
