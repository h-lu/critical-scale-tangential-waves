module
public import Proofs.Turns.Lift

/-! Preservation of the half-turn count under straight segments avoiding zero and constant rescaling. -/
@[expose] public noncomputable section
namespace Tangential.Turns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation

variable {L h a b t x y : ℝ} {X Y : ℝ → Pt} {f g : Line} {k : ℤ}


lemma slit {p q : Pt} (hp : p ≠ 0) (h : Avoids p q) :
    number q / number p ∈ Complex.slitPlane := by
  let r := number q / number p
  rw [Complex.mem_slitPlane_iff]
  by_contra! he
  have ha : r.re ≤ 0 := he.1
  have hb : r.im = 0 := he.2
  have hd : number q = r * number p := (div_mul_cancel₀ _ (number_ne hp)).symm
  have hx : q.1 = r.re*p.1 := by
    have hh := congrArg Complex.im hd
    simpa only [Complex.mul_im,hb,zero_mul,add_zero,number] using hh
  have hy : q.2 = r.re*p.2 := by
    have hh := congrArg Complex.re hd
    simpa only [Complex.mul_re,hb,zero_mul,sub_zero,number] using hh
  have ht : 0 < 1-r.re := by linarith
  apply h (1/(1-r.re)) ⟨by positivity,(div_le_iff₀ ht).mpr (by linarith)⟩
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,hx,hy,Prod.fst_zero,Prod.snd_zero] <;> field_simp <;> ring

lemma Loop.transfer (hX : Loop L X) (hY : Loop L Y) (v : ℝ → ℂ)
    (hc : Continuous v) (hp : Function.Periodic v L)
    (he : ∀ t, number (Y t) = Complex.exp (v t) * number (X t)) :
    turns L X = turns L Y := by
  obtain ⟨u,hu⟩ := hX.exists_lift
  have h : Lift Y (fun t => v t + u t) := by
    refine ⟨hc.add hu.cont,fun t => ?_⟩
    rw [Complex.exp_add,hu.val,he]
  have hn : v L = v 0 := by simpa using hp 0
  rw [hX.count hu,hY.count h,hn,add_sub_add_left_eq_sub]

lemma Loop.equal (hX : Loop L X) (hY : Loop L Y) (ha : ∀ t, Avoids (X t) (Y t)) :
    turns L X = turns L Y := by
  have hc : Continuous (fun t => number (Y t)/number (X t)) :=
    (number_cont.comp hY.cont).div (number_cont.comp hX.cont) (fun t => number_ne (hX.nz t))
  refine hX.transfer hY _ (hc.clog (fun t => slit (hX.nz t) (ha t))) (fun t => ?_) (fun t => ?_)
  · rw [hX.per t,hY.per t]
  rw [Complex.exp_log (div_ne_zero (number_ne (hY.nz t)) (number_ne (hX.nz t))),
    div_mul_cancel₀ _ (number_ne (hX.nz t))]

lemma Loop.scale (hX : Loop L X) (hY : Loop L Y) (ha : a ≠ 0)
    (he : ∀ t, Y t = a • X t) : turns L X = turns L Y := by
  refine hX.transfer hY (fun _ => Complex.log a) continuous_const (fun _ => rfl) (fun t => ?_)
  rw [Complex.exp_log (Complex.ofReal_ne_zero.mpr ha),he]
  apply Complex.ext <;> simp [number]

end Tangential.Turns
