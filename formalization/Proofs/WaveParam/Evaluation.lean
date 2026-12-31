module
public import Proofs.WaveGerm.Solve
public import Proofs.WaveOps.Uniform

/-! Smooth curves in the continuous functions on the closed physical domain. -/
@[expose] public noncomputable section
namespace Tangential.WaveParam
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath WaveTrial WaveResidual WaveOps WaveGerm

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {f u : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {v : ℝ → E}

lemma iterated_smooth (hv : ContDiff ℝ ∞ v) (i : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv i v) := by
  induction i with
  | zero => rwa [iteratedDeriv_zero]
  | succ i ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

lemma linear_iterated (L : E →L[ℝ] F) (hv : ContDiff ℝ ∞ v) (i : ℕ) :
    iteratedDeriv i (L ∘ v) = L ∘ iteratedDeriv i v := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ,ih]
    funext t
    exact (L.hasFDerivAt.comp_hasDerivAt t
      ((iterated_smooth hv i).differentiable (by simp) t).hasDerivAt).deriv

lemma packed_cont (g : Geometry) (hf : Joint Y) :
    Continuous (fun t => pack g (Y t)) := by
  let F : C(ℝ × ↥(closure g.Ω),ℝ) := ⟨fun p => Y p.1 p.2,
    (ContDiff.continuous hf).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))⟩
  have he : (fun t => pack g (Y t)) = ⇑F.curry := funext fun t => ContinuousMap.ext
    fun x => pack_at (hf.at_phase t).continuous.continuousOn x
  rw [he]
  exact F.curry.continuous

variable [CompactSpace (↥(closure g.Ω))]

lemma packed_deriv (hf : Joint Y) (t : ℝ) :
    HasDerivAt (fun t => pack g (Y t)) (pack g (phaseDeriv Y t)) t := by
  let D := fun s => pack g (phaseDeriv Y s)
  have hb : Continuous D := packed_cont g hf.next
  have he : (fun s => pack g (Y s)) = fun s =>
      (∫ r in (0:ℝ)..s, D r) + pack g (Y 0) := by
    funext s
    apply ContinuousMap.ext
    intro p
    let ev : Wall.Space g.Ω →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ p
    have hi := ev.intervalIntegral_comp_comm (hb.intervalIntegrable (μ:=volume) (0:ℝ) s)
    have ht (r : ℝ) : ev (D r) = phaseDeriv Y r p :=
      pack_at (hf.next.at_phase r).continuous.continuousOn p
    have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => (show HasDerivAt (fun r => Y r p) (ev (D r)) r by rw [ht]; exact hf.has r p))
      ((ev.continuous.comp hb).intervalIntegrable (0:ℝ) s)
    rw [ContinuousMap.add_apply,pack_at (hf.at_phase s).continuous.continuousOn,
      pack_at (hf.at_phase 0).continuous.continuousOn]
    change _ = ev (∫ r in (0:ℝ)..s, D r) + _
    rw [← hi,hr,sub_add_cancel]
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
    (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt).add_const _

lemma packed_smooth (hf : Joint Y) : ContDiff ℝ ∞ (fun t => pack g (Y t)) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing Y with
  | zero => simpa using packed_cont g hf
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    exact ⟨fun t => (packed_deriv hf t).differentiableAt,by simp,by
      rw [show deriv (fun t => pack g (Y t)) = fun t => pack g (phaseDeriv Y t) from
        funext fun t => (packed_deriv hf t).deriv]
      exact ih hf.next⟩

lemma packed_iterated (hy : ∀ t, ContinuousOn (Y t) g.closed)
    (hf : ContDiff ℝ ∞ (fun t => pack g (Y t))) (i : ℕ) (t : ℝ) (x : closure g.Ω) :
    iteratedDeriv i (fun t => pack g (Y t)) t x = phaseJet Y i t x := by
  let ev : Wall.Space g.Ω →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have he := linear_iterated ev hf i
  rw [show ev ∘ (fun t => pack g (Y t)) = (fun t => Y t x) from
    funext fun t => pack_at (hy t) x] at he
  exact congrFun he.symm t

end Tangential.WaveParam
