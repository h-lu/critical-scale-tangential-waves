module
public import Proofs.Rectangle.Scale

/-! Transfer from a finite inequality on a fixed square to the
one-functional estimate on the whole periodic cylinder. -/
public noncomputable section
namespace Tangential.Rect
open Set Real MeasureTheory PeriodLaw
variable {V : Line} {f U C : Field} {w k T z d : ℝ}

lemma pull_Q (hf : ContDiff ℝ 2 f) (hv : Continuous V) (hu : Continuous U)
    (hk : 0 < k) (d : ℝ) :
    J (pull k (dens V U d f)) = Q k d (potential V U k) (pull k f) := by
  let g := pull k f
  let a := dx g
  let b := dy g
  let c := potential V U k
  have hg : Continuous g := cont_pull hf.continuous _
  have ha : Continuous a := (diff_dx (smooth_pull hf k)).continuous
  have hb : Continuous b := (diff_dy (smooth_pull hf k)).continuous
  have hc := cont_potential hv hu k
  have he : pull k (dens V U d f) =
      (1/81:ℝ) • (a*a) + (k/π)^2 • (b*b) + c*g*g + (-d) • (g*g) := by
    ext p
    simp only [a,b,c,g,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
      dx_pull (hf.differentiable (by decide)),dy_pull,potential,pull,dens]
    field_simp
    ring
  have h₁ : Continuous ((1/81:ℝ) • (a*a)) := (ha.mul ha).const_smul _
  have h₂ : Continuous ((k/π)^2 • (b*b)) := (hb.mul hb).const_smul _
  have h₃ : Continuous (c*g*g) := (hc.mul hg).mul hg
  rw [he,J_add ((h₁.add h₂).add h₃) ((hg.mul hg).const_smul (-d)),J_add (h₁.add h₂) h₃,
    J_add h₁ h₂,J_smul,J_smul,J_smul]
  change _ = J (a*a)/81 + _ * J (b*b) + J (c*g*g) - d*J (g*g)
  ring

lemma extend_constraint (s : Finset ℕ) (r : ℕ → Idx) (v : Vec) (k : ℝ) :
    ∃ l : Field →ₗ[ℝ] ℝ, ∀ f, Continuous f → l f = constraint s r v (pull k f) := by
  let p : Submodule ℝ Field := {
    carrier := {g | Continuous g}
    add_mem' := fun hg hh => Continuous.add hg hh
    zero_mem' := continuous_const
    smul_mem' := fun a _ hg => Continuous.const_smul hg a }
  let m : p →ₗ[ℝ] ℝ := {
    toFun := fun x => constraint s r v (pull k x)
    map_add' := fun x y =>
      constraint_add _ _ _ (cont_pull x.property k) (cont_pull y.property k)
    map_smul' := fun a x => constraint_smul _ _ _ a (pull k x) }
  obtain ⟨l,hl⟩ := m.exists_extend
  exact ⟨l,fun x hx => LinearMap.congr_fun hl ⟨x,hx⟩⟩

theorem Check.second {s : Finset ℕ} {r : ℕ → Idx} {v : Vec}
    (h : Check s r w z C v) (hk : 0 < k) (ht : 0 < T) (hl : tau/k ≤ T)
    (hv : Continuous V) (hev : Function.Even V) (hu : Continuous U)
    (hb : BoundedField U) (hp : Period U T) (hs : Data.Even U) (ha : EvenZ U)
    (ho : Exterior V U d (tau/k) T)
    (hw : w^2 ≤ k^2) (hm : ∀ x ∈ sqr, C x-z ≤ potential V U k x-d) :
    Second V T U d := by
  obtain ⟨l,he⟩ := extend_constraint s r v k
  refine ⟨l,fun f hf hz => ?_⟩
  rw [he f hf.smooth.continuous] at hz
  have ht' := h.compare (smooth_pull hf.smooth k) hz (cont_potential hv hu k) hw hm
  have hl' := exterior_bound hf ht hl hv hu hb hp ho
  rw [central_integral (cont_dens hv hu hf.smooth d) (dens_even hev hs hf d)
    (dens_evenZ V ha hf d) hk,pull_Q hf.smooth hv hu hk] at hl'
  exact sub_nonneg.mp ((mul_nonneg (by positivity) ht').trans hl')

end Tangential.Rect
