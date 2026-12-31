module
public import Proofs.Repeat.Arcs

/-! On the open half-periods the translation derivative is
nowhere zero. On every interface it vanishes, so restrictions
to the lifted intervals give actual periodic weak jets. -/
public noncomputable section
namespace Tangential.Repeat
open Set Nodal
variable {c : Cells} {L T z : ℝ} {d i : ℕ} {W : Field}

lemma shifted_odd (hw : Wave c.upper W L) (s z : ℝ) (i : ℕ) :
    dy W (s,-z+i*(L/2)) = -dy W (s,z+i*(L/2)) := by
  have hd := hw.1.1.1.differentiable (by decide)
  have hh := (even_shift hw.2.2.2.1 hw.2.2.1 i).odd
    ((smooth_shift hw.1.1.1 _).differentiable (by decide)) s z
  rw [dy_shift hd] at hh
  exact hh

lemma axes (hw : Wave c.upper W L) (s : ℝ) (i : ℕ) : dy W (s,i*(L/2)) = 0 := by
  have hh := shifted_odd hw s 0 i
  rw [neg_zero,zero_add] at hh
  linarith only [hh]

lemma open_half (hw : Wave c.upper W L) (s : ℝ) (i : ℕ) (hz : z ∈ Ioo 0 (L/2)) :
    dy W (s,z+i*(L/2)) ≠ 0 := by
  induction i generalizing z with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact (hw.2.2.2.2 s _ hz).ne
  | succ i ih =>
    intro he
    have hh := shifted_odd hw s z (i+1)
    rw [he,neg_zero,show -z+((i+1:ℕ):ℝ)*(L/2) = L/2-z+i*(L/2) by push_cast; ring] at hh
    exact ih ⟨sub_pos.mpr hz.2,sub_lt_self _ hz.1⟩ hh

lemma side (hc : c.Lines) (hw : Wave c.upper W L) (ha : Allowed (some T) W)
    (ht : T = d*(L/2)) (hi : i < d) : Side (arc T (L/2) i) (dy W) := by
  have hl := half_pos hw.2.1
  have hd := ha.2.dy (hw.1.1.1.differentiable (by decide))
  have he (x : Pt) (k : ℤ) : dy W (x.1,x.2-k • T) = dy W x :=
    ((hd.smul_int k).fiber x.1).sub_eq x.2
  refine ⟨(hw.1.core hc.isUpper ha.2).second.smooth.of_le (by simp),opened ..,?_,?_⟩
  · intro x hx
    obtain ⟨k,j,hj⟩ := boundary ha.1 hl ht hi hx
    rw [← he x k,hj,axes hw]
  rintro x ⟨k,hk⟩
  have hm := hk.2
  rw [Nat.cast_succ,add_mul,one_mul] at hm
  have hz : x.2-k • T-i*(L/2) ∈ Ioo 0 (L/2) := ⟨sub_pos.mpr hk.1,by linarith only [hm]⟩
  have hh := open_half hw x.1 i hz
  rw [sub_add_cancel,he] at hh
  exact hh

lemma nondegenerate {v : Fin d → Jet} (hc : c.Lines) (hw : Wave c.upper W L)
    (ha : Allowed (some T) W) (ht : T = ((d+1:ℕ):ℝ)*(L/2))
    (hv : ∀ i, CellForm (some T) (v i))
    (hh : ∀ i, (v i).1 = (arc T (L/2) i).indicator (dy W)) (a : Fin d → ℝ)
    (hn : ∀ w, CellForm (some T) w → energy (some T) (c.U W) (∑ i, a i • v i) w = 0) :
    a = 0 := by
  have hl := half_pos hw.2.1
  let y := ∑ i, a i • v i
  have hy : CellForm (some T) y := CellForm.sum ha _ (fun i _ => (hv i).smul _)
  have he : y.1 = ∑ i, a i • (arc T (L/2) i).indicator (dy W) := by
    simp only [y,fst_jet_sum,Prod.smul_fst,hh]
  have hcont : Continuous y.1 := by
    rw [he]
    rw [show (∑ i, a i • (arc T (L/2) i).indicator (dy W)) =
      fun x => ∑ i, (a i • (arc T (L/2) i).indicator (dy W)) x from funext fun x =>
        Finset.sum_apply ..]
    exact continuous_finsetSum _ (fun (i : Fin d) _ =>
      (side hc hw ha ht (Nat.lt_succ_of_lt i.isLt)).continuous.const_smul (a i))
  have hk := hc.weak_kernel hw.1 ha.2 hy hcont hn
  have hz : y.1 = 0 := by
    apply hc.kernel_zero hc.rank_bounds hw.1 hk (a := (d:ℝ)*(L/2)+(L/2)/2)
    have hm := midpoint T hl d
    have ho := (opened ..).mem_nhds hm
    filter_upwards [((continuous_const (y:=(0:ℝ))).prodMk continuous_id).continuousAt.preimage_mem_nhds
      ho] with z hz
    intro s
    rw [he,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have h1 : (s,z) ∈ arc T (L/2) d := hz
    have h2 := disjoint_left.mp (disjoint ha.1 hl ht (Nat.lt_succ_self d)
      (Nat.lt_succ_of_lt i.isLt) i.isLt.ne') h1
    simp [h2]
  ext i
  let p : Pt := (0,(i:ℝ)*(L/2)+(L/2)/2)
  have hp : p ∈ arc T (L/2) i := midpoint T hl i
  have h0 := congrFun hz p
  rw [he,Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro j _ hj
    have h2 := disjoint_left.mp (disjoint ha.1 hl ht (Nat.lt_succ_of_lt i.isLt)
      (Nat.lt_succ_of_lt j.isLt) (fun h => hj (Fin.ext h.symm))) hp
    simp [h2])] at h0
  rw [Pi.smul_apply,indicator_of_mem hp,smul_eq_mul,Pi.zero_apply] at h0
  exact (mul_eq_zero.mp h0).resolve_right
    ((side hc hw ha ht (Nat.lt_succ_of_lt i.isLt)).interior p hp)

end Tangential.Repeat
