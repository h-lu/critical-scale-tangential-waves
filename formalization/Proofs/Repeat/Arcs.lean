module
public import Proofs.Repeat.Isotropic

/-! Open subintervals lifted to the real covering. Their boundary
consists only of translates of the two endpoints. -/
@[expose] public noncomputable section
namespace Tangential.Repeat
open Set Filter
open scoped Topology
variable {T h : ℝ} {d i j : ℕ} {x : Pt}

def seg (h : ℝ) (i : ℕ) := Ioo (i*h) (((i+1:ℕ):ℝ)*h)
def arc (T h : ℝ) (i : ℕ) := {x : Pt | ∃ k : ℤ, x.2 - k • T ∈ seg h i}

lemma opened (T h : ℝ) (i : ℕ) : IsOpen (arc T h i) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨k,hk⟩
  filter_upwards [((continuous_snd.sub (continuous_const (y:=k • T))).continuousAt
    (x:=x)).preimage_mem_nhds (isOpen_Ioo.mem_nhds hk)] with y hy
  exact ⟨k,hy⟩

lemma repeated (T h : ℝ) (i : ℕ) : Nodal.repeats (arc T h i) T := by
  intro x
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k-1,by rw [sub_smul,one_smul,show x.2 - (k • T - T) = x.2+T-k • T by abel]; exact hk⟩
  rintro ⟨k,hk⟩
  exact ⟨k+1,by rw [add_smul,one_smul,move,add_sub_add_right_eq_sub]; exact hk⟩

lemma interior_unique (ht : 0 < T) {k m : ℤ} {z : ℝ}
    (hk : z-k • T ∈ Ioo 0 T) (hm : z-m • T ∈ Ioo 0 T) : k = m := by
  obtain ⟨n,_,hn⟩ := existsUnique_sub_zsmul_mem_Ico ht z 0
  exact (hn k (by rw [zero_add]; exact ⟨hk.1.le,hk.2⟩)).trans
    (hn m (by rw [zero_add]; exact ⟨hm.1.le,hm.2⟩)).symm

lemma inside (hh : 0 < h) (he : T = d*h) (hi : i < d) : seg h i ⊆ Ioo 0 T := by
  intro z hz
  refine ⟨lt_of_le_of_lt (by positivity) hz.1,hz.2.trans_le ?_⟩
  rw [he]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh.le

lemma local_arc (ht : 0 < T) (hh : 0 < h) (he : T = d*h) (hi : i < d)
    {k : ℤ} (hk : x.2-k • T ∈ Ioo 0 T) (hx : x ∈ arc T h i) : x.2-k • T ∈ seg h i := by
  obtain ⟨m,hm⟩ := hx
  rwa [interior_unique ht hk (inside hh he hi hm)]

lemma disjoint (ht : 0 < T) (hh : 0 < h) (he : T = d*h) (hi : i < d) (hj : j < d)
    (hn : i ≠ j) : Disjoint (arc T h i) (arc T h j) := by
  apply disjoint_left.mpr
  rintro x ⟨k,hk⟩ hx
  have hm := local_arc ht hh he hj (inside hh he hi hk) hx
  rcases hn.lt_or_gt with h|h
  · exact hk.2.not_ge (hm.1.le.trans' (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hh.le))
  exact hm.2.not_ge (hk.1.le.trans' (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hh.le))

lemma boundary (ht : 0 < T) (hh : 0 < h) (he : T = d*h) (hi : i < d)
    (hx : x ∈ frontier (arc T h i)) :
    ∃ k : ℤ, ∃ j : ℕ, x.2 - k • T = j*h := by
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico ht x.2 0
  rw [zero_add] at hk
  rcases hk.1.eq_or_lt with hz|hz
  · exact ⟨k,0,by rw [Nat.cast_zero,zero_mul,hz]⟩
  let p : Pt → ℝ := fun y => y.2-k • T
  have hp : Continuous p := continuous_snd.sub continuous_const
  have ho : IsOpen (p ⁻¹' Ioo 0 T) := isOpen_Ioo.preimage hp
  have hm : p x ∈ Icc (i*h) (((i+1:ℕ):ℝ)*h) := by
    by_contra hn
    have hc : IsOpen (p ⁻¹' (Icc (i*h) (((i+1:ℕ):ℝ)*h))ᶜ) := isClosed_Icc.isOpen_compl.preimage hp
    obtain ⟨y,⟨hy,hy'⟩,hy''⟩ := mem_closure_iff.mp hx.1 _ (ho.inter hc) ⟨⟨hz,hk.2⟩,hn⟩
    exact hy' (Ioo_subset_Icc_self (local_arc ht hh he hi hy hy''))
  rcases hm.1.eq_or_lt with hl|hl
  · exact ⟨k,i,hl.symm⟩
  rcases hm.2.eq_or_lt with hr|hr
  · exact ⟨k,i+1,hr⟩
  exact (hx.2 (by rw [(opened ..).interior_eq]; exact ⟨k,hl,hr⟩)).elim

lemma midpoint (T : ℝ) (hh : 0 < h) (i : ℕ) :
    ((0,i*h+h/2) : Pt) ∈ arc T h i := by
  refine ⟨0,?_⟩
  simp only [seg,Nat.cast_add,Nat.cast_one,zero_smul,sub_zero,mem_Ioo]
  constructor <;> linarith

end Tangential.Repeat
