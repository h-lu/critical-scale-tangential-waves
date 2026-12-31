module
public import Proofs.Twist.Decay

/-! Two half-period moment constraints on smooth nonperiodic trial
functions. Applied to the actual negative spectral space, these rule
out a third negative complex direction for every twist. -/
public noncomputable section
namespace Tangential.Twist
open Floquet Set MeasureTheory Repeat Galerkin
open scoped ContDiff
variable {c : Cells} {W f : Field} {T β : ℝ} {F : ℝ → Field} {P : Line}

lemma half_nonneg (hc : c.Lines) (hw : Variational c.upper T W) (he : EvenZ W)
    (hf : Core 0 f) (ho : ∀ i : Fin 2, pair (some T) f (test T W i) = 0) :
    0 ≤ cellQ (some T) (c.U W) (jet f) := by
  have ht := hw.allowed.1
  have ht' : T = ((2:ℕ):ℝ)*(T/2) := by push_cast; ring
  have hi := ((hf.decay.on_slab T).confined (hf.first.decay.on_slab T)
    (hf.second.decay.on_slab T)).int_density ((hc.matched_iff W).mpr (.inr hw.cell))
  rw [q_eq,region,partition ht ht' hi]
  apply Finset.sum_nonneg
  intro i _
  let a := (i.val:ℝ)*(T/2)
  have hm := half_bound hc (hw.rotate hc a) (even_shift he hw.allowed.2 i) (hf.rotate a)
  obtain ⟨hW,hW'⟩ := hw.norms hc
  rw [cubic_rotate hw.allowed hW hW' a,jet,dx_shift,dy_shift hf.diff] at hm
  have hx := ho i
  rw [test_pair ht ht' i,block_int] at hx
  have hz : pair (some (T/2)) (shift f a) (shift W a*shift W a) = 0 := hx
  rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at hm
  rw [block_int]
  exact nonneg_of_mul_nonneg_right hm hw.pos

lemma two_bound (h : ValleyPath c F P) (hw : Wave c.upper W T)
    (r : Resolution T β (c.U W)) : 0 ≤ r.l 2 := by
  by_contra! hneg
  let j (i : Fin 3) := i.val
  let v (i : Fin 3) := cjet (r.v (j i))
  have hc := hw.1.core h.lines.isUpper hw.2.2.1
  obtain ⟨z,hz,ho⟩ := avoid (ι:=Fin 2) (by simp) v (fun i => test T W i)
    (fun i => (r.dom (j i)).l2) (fun i => test_l2 hc T i)
  have hb := r.below_sum (j:=j) Fin.val_injective
    (fun i => (r.mono (show j i ≤ 2 from Nat.le_of_lt_succ i.isLt)).trans_lt hneg) hz
  let u (i : Fin 3) := z i • r.v (j i)
  have hu (i) : RapidField (u i) := (rapid_mode h.lines hw (r.mode _).1).smul _
  obtain ⟨hs,he⟩ := RapidField.sum Finset.univ (fun i _ => hu i)
  have he' : cjet (∑ i, u i) = ∑ i, z i • v i := by
    simpa only [u,cjet_smul,v] using he
  have hn := hb.2.2
  rw [zero_mul,twistQ] at hn
  change cellQ _ _ (reJet (∑ i, z i • v i)) + cellQ _ _ (imJet (∑ i, z i • v i)) < 0 at hn
  simp_rw [← he',re_cjet hs.diff,im_cjet hs.diff] at ho hn
  have hv := h.minimizer hw
  exact hn.not_ge (add_nonneg
    (half_nonneg h.lines hv hw.2.2.2.1 hs.1 (fun i => (ho i).1))
    (half_nonneg h.lines hv hw.2.2.2.1 hs.2 (fun i => (ho i).2)))

end Tangential.Twist
