module
public import Proofs.TwistTest.Pieces

/-! Exact complex pairing of each cut mode against the two scalar phase tests. -/
@[expose] public noncomputable section
namespace Tangential.TwistTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap Inertia DeformTest Floquet
open scoped ComplexConjugate
open Twist

variable {c : Cells} {T β k : ℝ} {W Z : Field}

lemma real_eval (h : Ends.Facts c W T) (hz : UnitFrame W Z) (hk : Twisted T β (χ k))
    (i : Fin 2) (z : ℂ) :
    E T (c.U W) (z • twistedTrial T β W i) (probe k Z) =
      z.re * jump T W Z (cosine k) i + z.im * jump T W Z (sine k) i := by
  have ha (u : Jet) : agree T u u := fun _ _ => ⟨rfl,rfl,rfl⟩
  have hp := (probe_fixed h.lines h.wave hz hk).dom
  have hr := wind_re (β:=β) h.wave.2.1 (trial T W i) z
  have hi := wind_im (β:=β) h.wave.2.1 (trial T W i) z
  rw [E_eq h.matched ((trial_dom h.lines h.wave β i).smul z) hp,
    (components hz k).1,(components hz k).2,twistedTrial,hr.energy_eq (ha _),hi.energy_eq (ha _),
    energy_smul,energy_smul,evaluate h hz (cos_prof T k),evaluate h hz (sin_prof T k)]

lemma first (h : Ends.Facts c W T) (hz : UnitFrame W Z) (hk : Twisted T β (χ k)) :
    H T (c.U W) (twistedTrial T β W 0) (probe k Z) =
      (slope W Z (T/2):ℂ) * conj (ph k (T/2)) - (slope W Z 0:ℂ) := by
  have h1 := real_eval h hz hk 0 1
  rw [one_smul] at h1
  have h2 := real_eval h hz hk 0 Complex.I
  apply Complex.ext <;>
    simp [H,h1,h2,jump,cosine,sine,ph,χ_trig,join_re,join_im,C,S,Complex.mul_re,Complex.mul_im]

lemma last (h : Ends.Facts c W T) (hz : UnitFrame W Z) (hk : Twisted T β (χ k)) :
    H T (c.U W) (twistedTrial T β W 1) (probe k Z) =
      (slope W Z 0:ℂ) * conj (multiplier β) - (slope W Z (T/2):ℂ) * conj (ph k (T/2)) := by
  have h1 := real_eval h hz hk 1 1
  rw [one_smul] at h1
  have h2 := real_eval h hz hk 1 Complex.I
  have he : ph k T = multiplier β := by
    have hh := hk 0 0
    rw [zero_add,show χ k (0,0) = 1 by simp [χ],mul_one] at hh
    exact hh
  rw [← he]
  apply Complex.ext <;>
    simp [H,h1,h2,jump,cosine,sine,ph,χ_trig,join_re,join_im,C,S,Complex.mul_re,Complex.mul_im]
  ring

def combination (T β : ℝ) (W : Field) (z : Fin 2 → ℂ) : CJet :=
  z 0 • twistedTrial T β W 0 + z 1 • twistedTrial T β W 1

lemma fixed (h : Ends.Facts c W T) (hz : UnitFrame W Z) (β : ℝ) (z : Fin 2 → ℂ) :
    Fixed T β Z (combination T β W z) :=
  ((trial_fixed h.lines h.wave hz β 0).smul hz _).add
    ((trial_fixed h.lines h.wave hz β 1).smul hz _) hz

lemma isotropic (h : Ends.Facts c W T) (β : ℝ) (z : Fin 2 → ℂ) :
    twistQ T (c.U W) (combination T β W z) = 0 := by
  simpa only [combination,Fin.sum_univ_two] using trial_Q (β:=β) h.lines h.wave z

lemma linear (h : Ends.Facts c W T) (β : ℝ) (z : Fin 2 → ℂ) {v : CJet}
    (hv : TwistDomain T β v) :
    H T (c.U W) (combination T β W z) v =
      z 0 * H T (c.U W) (twistedTrial T β W 0) v +
      z 1 * H T (c.U W) (twistedTrial T β W 1) v := by
  have hd := trial_dom h.lines h.wave β
  rw [combination,H_add h.matched ((hd 0).smul _) ((hd 1).smul _) hv,
    H_scale h.matched (hd 0) hv,H_scale h.matched (hd 1) hv]

lemma combined (h : Ends.Facts c W T) (hz : UnitFrame W Z) (hk : Twisted T β (χ k))
    (z : Fin 2 → ℂ) :
    H T (c.U W) (combination T β W z) (probe k Z) =
      (z 0-z 1) * slope W Z (T/2) * conj (ph k (T/2)) +
        (z 1 * conj (multiplier β)-z 0) * slope W Z 0 := by
  rw [linear h β z (probe_fixed h.lines h.wave hz hk).dom,first h hz hk,last h hz hk]
  ring

end Tangential.TwistTest

