module
public import Proofs.Jet.Leading

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {δ a : ℝ} {F V R : Family} {f v r : Sheet} {n : ℕ}

lemma step_smooth (hf : ContDiff ℝ 2 (F a δ)) (hg : Nice f) :
    ContDiff ℝ 2 (step F f a δ) := (hf.sub (c2 (hg.1 δ))).const_smul a⁻¹

lemma step_lap {h y : ℝ} (hf : ContDiff ℝ 2 (F h y)) (hg : Nice f) (z : Pt) :
    lap (step F f h y) z = (lap (F h y) z - lap (f y) z)/h := by
  change lap (h⁻¹ • (F h y - f y)) z = _
  rw [lap_smul,Pi.smul_apply,smul_eq_mul,lap_sub hf.contDiffAt (c2 (hg.1 y)).contDiffAt,
    div_eq_inv_mul]

lemma Solves.next (hs : Solves δ F V R) (hf : Nice f)
    (he : ∀ y z, lap (f y) z = v y z * f y z + r y z) :
    Solves δ (step F f) V (step V v * fixed f + step R r) := by
  filter_upwards [hs] with h hs
  refine ⟨fun y => step_smooth (hs.1 y) hf,fun y z hz => ?_⟩
  simp only [step_lap (hs.1 y) hf,hs.2 y z hz,he,Pi.mul_apply,Pi.add_apply,fixed,step_val]
  ring

theorem linear (hd : 0 < δ) (ha : 0 < a) (hp : Positive δ a V)
    (hs : Solves δ F V R) (hF : Moderate δ F)
    (hv : Expands δ n V) (hr : Expands δ n R) : Expands δ n F := by
  induction n generalizing F R with
  | zero => exact hF
  | succ n ih =>
    have hv' := hv.prev
    obtain ⟨v,hv,hV⟩ := hv
    obtain ⟨r,hr,hR⟩ := hr
    obtain ⟨f,hf,he⟩ := leading hd hF hv hr hV.moderate hR.moderate hs
    have hs' := hs.next hf he
    have hr' := (hV.mul (Expands.constant hf)).add hR
    exact ⟨f,hf,ih hs' (step_control hd ha hp hF hf hr'.moderate hs') hv' hr'⟩

end Tangential.Wall.Jet
