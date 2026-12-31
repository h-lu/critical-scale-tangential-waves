module
public import Proofs.CylTrack.Root

/-! Continuation through the original circuit, with fixed winding, action and free phase. -/
@[expose] public noncomputable section
namespace Tangential.CylTrack
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {C B L D e m : ℝ} {η : ℝ → ℝ}


namespace Range
variable (H : Range d a b L e)
include H

lemma region (hm : 0 < m) (he : b/m < e) : Icc (a/m) (b/m) ⊆ Ioo 0 e :=
  fun _ ht => ⟨(div_pos H.lower hm).trans_le ht.1,ht.2.trans_lt he⟩

lemma anti (hi : I ∈ Icc 0 I₀) (hr : ρ ∈ Icc (0:ℝ) 1) (hm : L < m) (he : b/m < e) :
    StrictAntiOn (fun t => d.approx.Dpath g t ρ I - m*t) (Icc (a/m) (b/m)) := by
  intro u hu v hv huv
  have hh := H.region (H.lip.trans hm) he
  have hl := (H.rise u v (hh hu).1 huv (hh hv).2 ρ hr I hi).trans_lt
    (mul_lt_mul_of_pos_right hm (sub_pos.mpr huv))
  linarith only [hl]

lemma solve (hi : I ∈ Icc 0 I₀) (hm : L < m) (he : b/m < e) :
    ∃ η : ℝ → ℝ, ContinuousOn η (Icc (0:ℝ) 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, η t ∈ Icc (a/m) (b/m) ∧ d.approx.Dpath g (η t) t I = m*η t := by
  have hp := H.lip.trans hm
  have hh := H.region hp he
  have hab := div_le_div_of_nonneg_right H.order hp.le
  let F := fun ρ t => d.approx.Dpath g t ρ I - m*t
  have h₁ (ρ) (hr : ρ ∈ Icc (0:ℝ) 1) : ∃ x ∈ Icc (a/m) (b/m), F ρ x = 0 := by
    have hc : ContinuousOn (F ρ) (Icc (a/m) (b/m)) :=
      (D_cont d hi continuousOn_id continuousOn_const (fun _ ht => (hh ht).1)
        (fun _ _ => hr)).sub (continuousOn_const.mul continuousOn_id)
    apply intermediate_value_Icc' hab hc
    simp only [F,mul_div_cancel₀ _ hp.ne',mem_Icc,sub_nonpos,sub_nonneg]
    exact ⟨(H.band _ (hh ⟨hab,le_rfl⟩) ρ hr I hi).2,(H.band _ (hh ⟨le_rfl,hab⟩) ρ hr I hi).1⟩
  choose! η hη using h₁
  refine ⟨η,root_cont hη ?_ (fun ρ hr => H.anti hi hr hm he),
    fun t ht => ⟨(hη t ht).1,sub_eq_zero.mp (hη t ht).2⟩⟩
  intro x hx
  exact (D_cont d hi continuousOn_const continuousOn_id (fun _ _ => (hh hx).1)
    (fun _ hr => hr)).sub continuousOn_const

lemma carry (hh : h ∈ Ioo 0 e) (z : Circuit d h ρ I n)
    (hm : L*h < a) (he : (b/a)*h < e) :
    ∃ η : ℝ → ℝ, ContinuousOn η (Icc (0:ℝ) 1) ∧ η ρ = h ∧
      ∀ t ∈ Icc (0:ℝ) 1, Circuit d (η t) t I n ∧ η t ≤ (b/a)*h := by
  let m := tau*n
  have hz : m*h ∈ Icc a b := z.close ▸ H.band _ hh ρ z.slope I z.act
  have hl : L < m := lt_of_mul_lt_mul_right (hm.trans_le hz.1) hh.1.le
  have hp := H.lip.trans hl
  have hv : b/m ≤ (b/a)*h := by
    have ha := H.lower
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hp ha,mul_assoc,mul_comm h m]
    exact mul_le_mul_of_nonneg_left hz.1 (ha.le.trans H.order)
  have hw := hv.trans_lt he
  obtain ⟨η,hη,hq⟩ := H.solve z.act hl hw
  refine ⟨η,hη,?_,fun t ht =>
    ⟨⟨⟨H.valid _ (H.region hp hw (hq t ht).1),ht,z.act⟩,z.wind,(hq t ht).2⟩,
      (hq t ht).1.2.trans hv⟩⟩
  apply (H.anti z.act z.slope hl hw).injOn (hq ρ z.slope).1
    ⟨(div_le_iff₀' hp).mpr hz.1,(le_div_iff₀' hp).mpr hz.2⟩
  simp only [(hq ρ z.slope).2,z.close,m,sub_self]

end Range

end Tangential.CylTrack
