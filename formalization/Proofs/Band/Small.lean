module
public import Proofs.Band.Comparison

/-! The second level tends to zero uniformly in the twist. -/
public noncomputable section
namespace Tangential.Band
open Floquet Twist Filter Set
open scoped Topology ContDiff
variable {c : Cells} {F : ℝ → Field} {P : Line} {T β B : ℝ} {W : Field}

lemma second_lower (h : ValleyPath c F P) (hw : Wave c.upper W T)
    (hb : ∀ p, -B ≤ 2*c.U W p) (r : Resolution T β (c.U W)) :
    -cost B (freq T β) ≤ r.l 1 := by
  let j (i : Fin 2) := i.val
  let v (i : Fin 2) := cjet (r.v (j i))
  let k := freq T β
  have hd (i) := back_domain (r.dom (j i)) (r.mode _).1.1
  have hv := h.minimizer hw
  obtain ⟨z,hz,ho⟩ := avoid (ι:=Fin 1) (by simp) (fun i => back k (v i)) (fun _ => W*W)
    (fun i => (hd i).l2) (fun _ => (hv.norms h.lines).2)
  let f := r.jetSum j Finset.univ z
  have hf : TwistDomain T β f := r.domSum ..
  have hg : TwistDomain T 0 (back k f) := by
    simp only [f,Resolution.jetSum,map_sum,map_smul]
    exact TwistDomain.sum hw.2.1 _ fun i _ => (hd i).smul _
  have hm : 0 ≤ twistQ T (c.U W) (back k f) := by
    apply moment_positive hv hg
    · simp only [f,Resolution.jetSum,map_sum,map_smul]
      exact (ho 0).1
    simp only [f,Resolution.jetSum,map_sum,map_smul]
    exact (ho 0).2
  have h1 := (freq_range hw.2.1 β).1
  have hu := hm.trans (gauge_bound h1 hf hg r.matched hb)
  have hl : twistQ T (c.U W) f ≤ r.l 1*twistMass T f := by
    rw [show f = _ from rfl,r.jet_Q (j:=j) Fin.val_injective,r.jet_mass (j:=j) Fin.val_injective,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (r.mono (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)
  have hp : 0 < twistMass T f :=
    (r.below_sum (j:=j) Fin.val_injective (a:=1)
      (fun i => lt_of_le_of_lt ((r.mono (show j i ≤ 1 from Nat.le_of_lt_succ i.isLt)).trans
        (second_le h.lines hw r)) zero_lt_one) hz).2.1
  have hq := hl.trans (mul_nonpos_of_nonpos_of_nonneg (second_le h.lines hw r) hp.le)
  apply le_of_mul_le_mul_right _ hp
  change -(cost B k) * _ ≤ _
  change 0 ≤ (1+k)*_+cost B k * _ at hu
  linarith only [hl,hu,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ k from h1) hq]

lemma potential_lower (hc : c.Lines) : ∃ B : ℝ, 0 < B ∧
    ∀ {T W}, Wave c.upper W T → ∀ p, -B ≤ 2*c.U W p := by
  obtain ⟨D,hD,hb⟩ := hc.isUpper.amplitude_cap
  refine ⟨2*D,by positivity,fun {_ _} hw p => ?_⟩
  simp only [Cells.U,Pi.sub_apply,liftLine]
  linarith only [(hw.1.bound p).trans (hb _ hw.1),hc.isUpper.pos p.1]

lemma cost_tends (B : ℝ) : Tendsto (fun T => cost B (tau/T)) atTop (𝓝 0) := by
  have h := tendsto_const_nhds (x:=tau) |>.div_atTop (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  simpa only [cost,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using
    (h.const_mul (1+B)).add (h.pow 2)

lemma second_small (h : ValleyPath c F P) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ W, Wave c.upper W T → ∀ β : ℝ,
      |twistLevel T β (c.U W) 2| ≤ ε := by
  obtain ⟨B,hB,hb⟩ := potential_lower h.lines
  filter_upwards [(cost_tends B).eventually (gt_mem_nhds he)] with T ht W hw β
  obtain ⟨r⟩ := resolution h.lines hw.1 hw.2.1 hw.2.2.1 β
  rw [r.level 1,abs_of_nonpos (second_le h.lines hw r)]
  have hk := freq_range hw.2.1 β
  have hm : cost B (freq T β) ≤ cost B (tau/T) :=
    add_le_add (mul_le_mul_of_nonneg_left hk.2 (by positivity))
      (pow_le_pow_left₀ hk.1 hk.2 2)
  linarith only [ht,hm,second_lower h hw (hb hw) r]

end Tangential.Band
