module
public import Proofs.ModeBounds.Block

/-! Uniform bounds on the weighted fiber pairing, including reflected profiles. -/
@[expose] public noncomputable section
namespace Tangential.ModeBounds
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource TubeWeak ReflectLift Rates ModeDecay
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a b K y s : ℝ} {f r R V : Field}
  {l : Steps} {F G H U T W : Solutions} {A : ℝ → Field} {cell : Cells}

variable {L M N : ℝ} {w : Deformation.Double}

def Pairing (g : Geometry) (a C L : ℝ) :=
  ∀ {h R}, Setup g h R → ∀ {r}, TubeLap.Profile g h r → Estimate a C r →
    ∀ {f : Field} {y M : ℝ}, 0 < M → (∀ s ∈ band h, |f (y,s)| ≤ M) →
      |g.sectionPair h f r y| ≤ L * M

lemma pairing (hg : g.Admissible) (ha : 0 < a) (hC : 0 < C) :
    ∃ L > 0, Pairing g a C L := by
  obtain ⟨d,hd,hb⟩ := factor_lower hg
  let I := ∫ s : ℝ, exp (-a*|s|)
  have hI : 0 ≤ I := integral_nonneg fun _ => (exp_pos _).le
  refine ⟨C/d * I + 1,by positivity,fun {h R} u {r} hr he {f y M} hM hf => ?_⟩
  have hi := (exp_abs_int ha).const_mul (M*C/d)
  rw [truncate u hr,← norm_eq_abs]
  apply (norm_integral_le_of_norm_le hi.integrableOn ?_).trans
  · apply (setIntegral_le_integral hi (Eventually.of_forall fun s =>
      show 0 ≤ M*C/d*exp (-a*|s|) by positivity)).trans
    rw [integral_const_mul]
    change M*C/d*I ≤ _
    linarith only [hM,show M*C/d*I = C/d*I*M by ring]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hx := hb h (y,s) (band_in u hs)
  rw [Reflection.inner,norm_eq_abs,abs_div,abs_mul,abs_of_pos (hd.trans_le hx)]
  exact (div_le_div₀ (by positivity) (mul_le_mul (hf s hs) (he (y,s)) (abs_nonneg _) hM.le)
    hd hx).trans_eq (by ring)

lemma mirror_est (hp : Pairing g a C L) (hL : 0 < L) (ha : 0 < a) (hC : 0 < C)
    (u : Setup g h R) (hR : Estimate a C R) (hr : Estimate a C r) :
    Estimate a (2*(L*C)*C+C) (mirror g h R r) := by
  intro p
  have he := hp u (TubeLap.base u) hR (y:=p.1) (f:=r) hC
    (fun _ _ => hr.bound ha hC _)
  rw [mirror_eq]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),add_mul,mul_assoc (2*(L*C))]
  exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
    (hR p) (abs_nonneg _) (by positivity)) (hr p)

def Readout (g : Geometry) (a C L : ℝ) :=
  ∀ {h R}, Setup g h R → Estimate a C R → ∀ {r}, TubeLap.Profile g h r → Estimate a C r →
    ∀ {f : Field} {y M : ℝ}, 0 < M → (∀ s ∈ band h, |g.tubeField h f (y,s)| ≤ M) →
      |g.projected h r f y| ≤ L * M ∧ |backward g h R f r y| ≤ L * M

lemma readout (hg : g.Admissible) (ha : 0 < a) (hC : 0 < C) :
    ∃ L > 0, Readout g a C L := by
  obtain ⟨L,hL,hp⟩ := pairing hg ha hC
  obtain ⟨N,hN,hq⟩ := pairing hg ha (show 0 < 2*(L*C)*C+C by positivity)
  refine ⟨L+N,add_pos hL hN,fun {_ _} u hR {_} hr he {_ _ _} hM hf => ?_⟩
  exact ⟨(hp u hr he hM hf).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hN.le) hM.le),
    (hq u (moving u hr) (mirror_est hp hL ha hC u hR he) hM hf).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL.le) hM.le)⟩

end Tangential.ModeBounds
