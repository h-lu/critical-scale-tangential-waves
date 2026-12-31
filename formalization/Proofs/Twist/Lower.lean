module
public import Proofs.Twist.Trial

/-! The two nodal halves of the translation derivative are isotropic
and independent over the complex numbers at every twist. -/
@[expose] public noncomputable section
namespace Tangential.Twist
open Floquet Set MeasureTheory Repeat Nodal
open scoped InnerProductSpace
variable {c : Cells} {W : Field} {T β : ℝ} {F : ℝ → Field} {P : Line}

def trial (T : ℝ) (W : Field) (i : Fin 2) := part (arc T (T/2) i) (dy W)
def twistedTrial (T β : ℝ) (W : Field) (i : Fin 2) := windJet T β (trial T W i)
lemma halves (T : ℝ) : T = ((2:ℕ):ℝ)*(T/2) := by push_cast; ring

lemma trial_dom (hc : c.Lines) (hw : Wave c.upper W T) (β : ℝ) (i : Fin 2) :
    TwistDomain T β (twistedTrial T β W i) := by
  have ha : Allowed (some T) W := ⟨hw.2.1,hw.2.2.1⟩
  have hs := side hc hw ha (halves T) i.isLt
  exact wind_domain i.isLt hs (hs.form (repeated T _ _)
    (hw.1.dy_mode hc.isUpper ha hw.2.1).form)

lemma trial_cont (hc : c.Lines) (hw : Wave c.upper W T) (β : ℝ) (i : Fin 2) :
    Continuous (twistedTrial T β W i).1 :=
  wind_cont hw.2.1 i.isLt (side hc hw (T:=T) ⟨hw.2.1,hw.2.2.1⟩ (halves T) i.isLt)

lemma trial_disjoint (ht : 0 < T) {i j : Fin 2} (hne : i ≠ j) :
    Disjoint (arc T (T/2) i) (arc T (T/2) j) :=
  Repeat.disjoint ht (half_pos ht) (halves T) i.isLt j.isLt (mt Fin.ext hne)

lemma trial_orthogonal (hc : c.Lines) (hw : Wave c.upper W T) (i j : Fin 2) (z w : ℂ) :
    E T (c.U W) (z • twistedTrial T β W i) (w • twistedTrial T β W j) = 0 := by
  apply wind_orthogonal ((hc.matched_iff _).mpr (.inr hw.1))
    (trial_dom hc hw β i) (trial_dom hc hw β j)
  by_cases he : i = j
  · subst j
    have ha : Allowed (some T) W := ⟨hw.2.1,hw.2.2.1⟩
    have hs := side hc hw ha (halves T) i.isLt
    have hm := hw.1.dy_mode hc.isUpper ha hw.2.1
    rw [energy_self]
    exact Nodal.part_zero hm (hs.form (repeated T _ _) hm.form)
  exact Nodal.disjoint (trial_disjoint hw.2.1 he) _ _ _

lemma trial_Q (hc : c.Lines) (hw : Wave c.upper W T) (z : Fin 2 → ℂ) :
    twistQ T (c.U W) (∑ i, z i • twistedTrial T β W i) = 0 := by
  have hu := (hc.matched_iff W).mpr (.inr hw.1)
  have hd (i : Fin 2) (_ : i ∈ Finset.univ) := (trial_dom hc hw β i).smul (z i)
  have hv := TwistDomain.sum hw.2.1 Finset.univ hd
  rw [← E_self hu hv,E_sum hu hv _ hd]
  exact Finset.sum_eq_zero fun i hi => by
    rw [E_comm,E_sum hu (hd i hi) _ hd]
    exact Finset.sum_eq_zero fun j _ => trial_orthogonal hc hw i j _ _

lemma trial_ne (hw : Wave c.upper W T) {z : Fin 2 → ℂ} (hz : z ≠ 0) :
    (∑ i, z i • twistedTrial T β W i).1 ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  let p : Pt := (0,i.val*(T/2)+T/2/2)
  have hp : p ∈ arc T (T/2) i := midpoint T (half_pos hw.2.1) _
  have hn : dy W p ≠ 0 := by
    have hm := Repeat.open_half hw 0 i (z:=T/2/2)
      ⟨half_pos (half_pos hw.2.1),half_lt_self (half_pos hw.2.1)⟩
    rw [add_comm] at hm
    exact hm
  intro he
  rw [fst_sum] at he
  have hh := congrFun he p
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hh
  · simp only [Prod.smul_fst,Pi.smul_apply,smul_eq_mul,twistedTrial,windJet,trial,part,
      wind,indicator_of_mem hp,Pi.zero_apply] at hh
    exact mul_ne_zero hi (mul_ne_zero (zpow_ne_zero _ (mul_ne _)) (Complex.ofReal_ne_zero.mpr hn)) hh
  intro j _ hj
  have hq := Set.disjoint_left.mp (trial_disjoint hw.2.1 hj.symm) hp
  simp [twistedTrial,windJet,trial,part,wind,hq]

lemma second_le (hc : c.Lines) (hw : Wave c.upper W T) (r : Resolution T β (c.U W)) :
    r.l 1 ≤ 0 := by
  choose x hx using fun i => represented r.k (trial_dom hc hw β i).l2
  obtain ⟨z,hz,he⟩ := r.cancel (fun _ : Fin 1 => 0) (by simp) x
  let f := ∑ i, z i • twistedTrial T β W i
  let y := ∑ i, z i • x i
  have hf : TwistDomain T β f := TwistDomain.sum hw.2.1 _ fun i _ => (trial_dom hc hw β i).smul _
  have hy : Rep r.k y f.1 := by
    rw [show f = _ from rfl,fst_sum]
    exact Rep.sum _ fun i _ => (hx i).smul _
  have hn : y ≠ 0 := by
    intro hh
    rw [hh] at hy
    apply trial_ne (β:=β) hw hz
    refine hy.vanish hw.2.1 hf.2.1 ?_
    rw [show f = _ from rfl,fst_sum]
    simpa only [← Finset.sum_apply,Prod.smul_fst] using
      continuous_finsetSum Finset.univ fun i _ => (trial_cont hc hw β i).const_smul (z i)
  have hl := r.lower (a:=r.l 1) hf hy fun i hi => by
    have : i < 1 := lt_of_not_ge (fun h => hi.not_ge (r.mono h))
    rw [show i = 0 by omega]
    exact he 0
  have hq : twistQ T (c.U W) f = 0 := trial_Q hc hw z
  exact nonpos_of_mul_nonpos_left (hl.trans_eq hq) (hy.mass_pos hn)

end Tangential.Twist
