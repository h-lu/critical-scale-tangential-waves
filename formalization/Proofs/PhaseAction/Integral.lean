module
public import Proofs.PhaseAction.Pull

/-! An integral representation at arbitrary action, including the origin. -/
@[expose] public noncomputable section
namespace Tangential.PhaseAction
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseBuild PhaseUpper PhaseBound PhaseAverage PhaseInterior

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t r : ℝ} {q v : KPoint} {p : Point} {U : Set Point} {K : Speed}
  {H : ℝ → Speed} {n m : ℕ}

lemma primitive (ho : IsOpen U) (hk : Smooth U K) (hr : contract r p ∈ U) :
    HasDerivAt (fun x => x * dir j K (toSpeed (contract x p)))
      (dir e (dir e (K ∘ toSpeed)) (contract r p)) r := by
  have hd := (pull_d (hk.next j (contract r p) hr)).comp r
    ((hasDerivAt_id' r).mul_const p.2.2.1)
  rw [second ho hk hr]
  convert (hasDerivAt_id' r).mul hd using 1
  · rfl
  simp only [Function.comp_apply,axis,value]
  ring

lemma integral (h : Motion U 1 contract) (hk : Smooth U K) (hp : p ∈ U) (w : ℝ) :
    avg 1 contract (fun _ => w) (dir e (dir e (K ∘ toSpeed))) p =
      w * dir j K (toSpeed p) := by
  have hc : ContinuousOn (fun r => dir e (dir e (K ∘ toSpeed)) (contract r p)) (Icc 0 1) :=
    (smooth_dir h (smooth_dir h hk.compose e) e).continuousOn.comp
      (continuous_contract.clm_apply continuous_const).continuousOn (fun r hr => h.maps r hr hp)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun r hr => primitive h.opened hk (h.maps r (by rwa [uIcc_of_le zero_le_one] at hr) hp))
    (hc.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    one_mul,zero_mul,sub_zero,show contract 1 p = p by simp [value]] at hi
  rw [avg,integral_const_mul,hi]

lemma base_direction (hk : ContDiffAt ℝ ∞ K (toSpeed p)) (v : KPoint) :
    dir (horizontal v) (K ∘ toSpeed) p = fderiv ℝ K (toSpeed p) (v.1,v.2.1,0) := by
  let a (r : ℝ) : Point := (p.1+r*v.1,p.2.1+r*v.2.1,p.2.2)
  have hx : a 0 = p := by simp [a]
  have hd (x y : ℝ) : HasDerivAt (fun r => x+r*y) y 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x
  have hu : HasDerivAt a (horizontal v) 0 :=
    (hd _ _).prodMk ((hd _ _).prodMk (hasDerivAt_const _ _))
  have hv : HasDerivAt (toSpeed ∘ a) (v.1,v.2.1,0) 0 :=
    (hd _ _).prodMk ((hd _ _).prodMk (hasDerivAt_const _ (PhaseScalar.level p)))
  rw [← hx] at hk ⊢
  have h₁ := ((hk.comp (a 0) PhaseWindow.speed_smooth.contDiffAt).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt _ hu
  exact h₁.unique ((hk.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hv)

lemma directions (h : Motion U 1 contract) (hk : Smooth U K) (hp : p ∈ U) (v : KPoint) :
    dir (horizontal v) (K ∘ toSpeed) p +
      avg 1 contract (fun _ => v.2.2) (dir e (dir e (K ∘ toSpeed))) p =
    dir v K (toSpeed p) := by
  rw [base_direction (hk _ hp),integral h hk hp,dir,← smul_eq_mul,← map_smul,← map_add]
  simp [dir,j]

end Tangential.PhaseAction
