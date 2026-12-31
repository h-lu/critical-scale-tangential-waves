module
public import Waves.Physical
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting

/-! Half-turn count of a nonvanishing periodic pair via the continuous logarithm on the arclength cover. -/
@[expose] public noncomputable section
namespace Tangential.Turns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation

variable {L h a b t x y : ℝ} {X Y : ℝ → Pt} {f g : Line} {k : ℤ}


def number (p : Pt) : ℂ := ⟨p.2,p.1⟩

lemma number_ne {p : Pt} (hp : p ≠ 0) : number p ≠ 0 := by
  intro hn
  exact hp (Prod.ext (congrArg Complex.im hn) (congrArg Complex.re hn))

lemma number_cont : Continuous number :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.prodMk continuous_fst)

structure Loop (L : ℝ) (X : ℝ → Pt) : Prop where
  cont : Continuous X
  per : Function.Periodic X L
  nz : ∀ t, X t ≠ 0

structure Lift (X : ℝ → Pt) (v : ℝ → ℂ) : Prop where
  cont : Continuous v
  val : ∀ t, Complex.exp (v t) = number (X t)

lemma Loop.exists_lift (hX : Loop L X) : ∃ v, Lift X v := by
  let f : C(ℝ,ℂ) := ⟨fun t => number (X t),number_cont.comp hX.cont⟩
  have hf (t) : f t ≠ 0 := number_ne (hX.nz t)
  obtain ⟨v,⟨_,hv⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
    (Complex.exp_log (hf 0)) (fun t => hf t)
  exact ⟨v,v.continuous,fun t => congrFun hv t⟩

variable {u v : ℝ → ℂ}

lemma Lift.diff (hu : Lift X u) (hv : Lift X v) (t : ℝ) :
    u t - u 0 = v t - v 0 := by
  let D : ℝ → ℂ := fun t => u t - v t
  have he (x) : Complex.exp (D x) = 1 := by
    rw [show D x = _ from rfl,Complex.exp_sub,hu.val,hv.val]
    exact div_self (hv.val x ▸ Complex.exp_ne_zero (v x))
  have hc : IsLocallyConstant D := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hm : Tendsto (fun t => (D t - D x).im) (𝓝 x) (𝓝 0) := by
      have hh := (Complex.continuous_im.comp
        ((hu.cont.sub hv.cont).sub (continuous_const (y:=D x)))).tendsto x
      simpa [D,Function.comp_def] using hh
    filter_upwards [hm.eventually (Ioo_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos)] with y hy
    have hb := Complex.log_exp (x:=D y-D x) hy.1 hy.2.le
    rw [Complex.exp_sub,he,he,div_one,Complex.log_one] at hb
    exact sub_eq_zero.mp hb.symm
  have hh : u t-v t = u 0-v 0 := hc.apply_eq_of_preconnectedSpace t 0
  exact sub_eq_sub_iff_sub_eq_sub.mp hh

def turns (L : ℝ) (X : ℝ → Pt) : ℕ := by
  classical
  exact if h : Loop L X then ⌊((h.exists_lift.choose L - h.exists_lift.choose 0).im / π)⌋.toNat
    else 0

lemma Loop.count (hX : Loop L X) (hu : Lift X u) :
    turns L X = ⌊((u L-u 0).im/π)⌋.toNat := by
  rw [turns,dite_eq_left hX,hX.exists_lift.choose_spec.diff hu]

end Tangential.Turns
