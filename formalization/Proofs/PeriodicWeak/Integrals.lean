module
public import Proofs.PeriodicWeak.Series

/-! Integration over the arclength cover and one fundamental period. -/
@[expose] public noncomputable section
namespace Tangential.PeriodicWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeWeak

variable {T h x : ℝ} {p q f m d l : Line}

def tile (T : ℝ) (n : ℤ) := Ico (n • T) ((n+1) • T)

lemma ordered (ht : 0 < T) {i j : ℤ} (hij : i < j) : Disjoint (tile T i) (tile T j) := by
  have he : (i+1) • T ≤ j • T := by
    rw [zsmul_eq_mul,zsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i+1 ≤ j by omega)) ht.le
  exact disjoint_left.mpr fun _ ha hb => ha.2.not_ge (he.trans hb.1)

lemma translate (ht : 0 < T) (f : Line) (n : ℤ) :
    (∫ x in tile T n, f x) = ∫ y in Ico 0 T, f (y+n • T) := by
  have he := intervalIntegral.integral_comp_add_right (a:=0) (b:=T) f (n • T)
  rw [intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_of_le
    (add_le_add_left ht.le _),zero_add] at he
  rw [tile,integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc,
    add_smul,one_smul,add_comm _ T,he]

lemma whole (ht : 0 < T) (hf : Integrable f) (hc : HasCompactSupport f) :
    (∫ y in Ico 0 T, fold T f y) = ∫ x, f x := by
  have hu : ⋃ n : ℤ, tile T n = univ := iUnion_Ico_zsmul ht
  have hd : Pairwise (Function.onFun Disjoint (tile T)) := by
    intro i j hne
    exact hne.lt_or_gt.elim (ordered ht) fun h => (ordered ht h).symm
  have hi (n : ℤ) : IntegrableOn (fun y => f (y+n • T)) (Ico 0 T) :=
    (hf.comp_add_right (n • T)).integrableOn
  obtain ⟨S,hS⟩ := finite ht hc (isCompact_Icc (a:=0) (b:=T))
  have hz (n : ℤ) (hn : n ∉ S) (y) (hy : y ∈ Ico (0:ℝ) T) : f (y+n • T) = 0 :=
    image_eq_zero_of_notMem_tsupport (hS _ hn _ (Ico_subset_Icc_self hy))
  have he := integral_iUnion (fun n => (show MeasurableSet (tile T n) from measurableSet_Ico))
    hd (hf.integrableOn (s:=⋃ n, tile T n))
  rw [hu,setIntegral_univ] at he
  rw [he,tsum_eq_sum (s:=S) (fun n hn => (translate ht f n).trans
    (setIntegral_eq_zero_of_forall_eq_zero (hz n hn)))]
  simp_rw [translate ht f]
  rw [← integral_finsetSum _ (fun n _ => hi n)]
  exact setIntegral_congr_fun measurableSet_Ico fun y hy =>
    tsum_eq_sum (fun n hn => hz n hn y hy)

lemma locally (ht : 0 < T) (hp : Function.Periodic f T) (hf : IntegrableOn f (Ico 0 T)) :
    LocallyIntegrable f volume := by
  have hi := hp.intervalIntegrable₀ ht.ne'
    ((intervalIntegrable_iff_integrableOn_Ico_of_le ht.le).mpr hf)
  apply locallyIntegrable_iff.mpr
  intro s hs
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  refine ((intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_self (abs_nonneg C))).mp
    (hi _ _)).mono_set (fun x hx => abs_le.mp ?_)
  rw [← Real.norm_eq_abs]
  exact (hC _ hx).trans (le_abs_self _)

end Tangential.PeriodicWeak
