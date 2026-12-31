module
public import Proofs.MovingTest.Compact

/-! Distributional derivatives of moving moments of weak jets on the plane. -/
@[expose] public noncomputable section
namespace Tangential.MovingTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak Rates

variable {f g R : Field} {u : Jet} {p q r : Line}

def line (p q : Line) := ∫ t, p t * q t
def pair (f g : Field) := ∫ x, f x * g x
def speed (f : Field) (u : Jet) : Line := proj f u.2.2 + proj (dy f) u.1

lemma proj_loc (hu : OnStrips g) (hf : Good f) : LocallyIntegrable (proj f g) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn continuous_id'.continuousOn
  let T := |B|+1
  have hs : K ⊆ Ioo (-T) T := by
    intro z hz
    apply abs_lt.mp
    simpa only [Real.norm_eq_abs] using ((hB z hz).trans (le_abs_self _)).trans_lt (lt_add_one _)
  have h := (hu T (by unfold T; positivity)).integrable_mul (hf.on_strips _ (by unfold T; positivity))
  rw [band_prod] at h
  exact h.integral_prod_right.mono_measure (Measure.restrict_mono hs le_rfl)

lemma speed_loc (hu : localForm u) (hf : Good f) : LocallyIntegrable (speed f u) volume :=
  (proj_loc (snd hu) hf).add (proj_loc (val hu) hf.y)

lemma pair_cut (hu : OnStrips g) (hf : Good f) (hp : compactLine p) :
    pair g (transverse p*f) = line (proj f g) p := by
  unfold pair line proj
  refine (integral_prod_symm _ ((hf.cut hp).int hu)).trans ?_
  simp only [Pi.mul_apply,transverse,← integral_mul_const,mul_assoc,mul_comm (p _) (f _)]

lemma line_int (hp : LocallyIntegrable p volume) (hq : compactLine q) :
    Integrable (fun z => p z * q z) :=
  hp.integrable_smul_right_of_hasCompactSupport hq.1.continuous hq.2

lemma line_add (hp : LocallyIntegrable p volume) (hq : LocallyIntegrable q volume)
    (hr : compactLine r) : line (p+q) r = line p r + line q r := by
  simp only [line,Pi.add_apply,add_mul]
  exact integral_add (line_int hp hr) (line_int hq hr)

lemma pair_add (hu : OnStrips R) (hf : GrowingWeak.Test f) (hg : GrowingWeak.Test g) :
    pair R (f+g) = pair R f + pair R g := by
  simp only [pair,Pi.add_apply,mul_add]
  exact integral_add (hf.int hu) (hg.int hu)

lemma weak_iff (hp : LocallyIntegrable p volume) (hq : LocallyIntegrable q volume) :
    LineForm.Weak p q ↔ ∀ r, compactLine r → line p (deriv r) = -line q r := by
  rw [LineForm.weak_iff hp hq]
  constructor
  · intro h r hr
    simpa only [line,mul_comm] using h ⟨r,hr⟩
  intro h φ
  simpa only [line,mul_comm] using h φ.val φ.property

lemma dy_cut (hp : compactLine p) (hf : Good f) :
    dy (transverse p*f) = transverse (deriv p)*f + transverse p*dy f := by
  rw [dy_mul (show Differentiable ℝ (transverse p) from (hp.1.comp contDiff_snd).differentiable (by simp)) hf.diff,dy_transverse]

theorem weak_proj (hu : localForm u) (hf : Good f) :
    LineForm.Weak (proj f u.1) (speed f u) := by
  refine (weak_iff (proj_loc (val hu) hf) (speed_loc hu hf)).mpr fun p hp => ?_
  have he := by_parts_y hu (hf.mul_left (transverse_growth hp)).smooth (hf.cut hp)
    (by rw [dy_cut hp hf]; exact (hf.cut hp.der).add (hf.y.cut hp))
  change pair u.2.2 (transverse p*f) = -pair u.1 (dy (transverse p*f)) at he
  rw [dy_cut hp hf,pair_add (val hu) (hf.cut hp.der) (hf.y.cut hp),
    pair_cut (snd hu) hf hp,pair_cut (val hu) hf hp.der,pair_cut (val hu) hf.y hp] at he
  rw [speed,line_add (proj_loc (snd hu) hf) (proj_loc (val hu) hf.y) hp]
  linarith only [he]

end Tangential.MovingTest

