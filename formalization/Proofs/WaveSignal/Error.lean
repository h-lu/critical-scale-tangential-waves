module
public import Proofs.WaveSignal.Trace

/-! Separate scales for the reference-subtracted trace and the unmodified trace. -/
@[expose] public noncomputable section
namespace Tangential.WaveSignal
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild WaveShape WaveSheet WaveSpatial WaveTrial WaveParam CylPath PhaseBound PhaseWindow

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {α β μ ε C B L K e : ℝ} {φ : Profile} {F G : ℝ → Profile}
  {f : Line} {u v : Field} {i j : ℕ}

lemma vanish (d : Built g c A I₀) (h y α : ℝ) (i : ℕ) :
    signal d (i+1) h (face y 0 α) = 0 := by
  rw [signal,Function.iterate_succ_apply',spin_value _ _ le_rfl,angular_eq]
  simp

lemma gain (b : Bool) (hh : h ∈ Ioc (0:ℝ) 1) (hP : 0 < P) (hi : h^P ≤ I) :
    h^P ≤ weight b I := by
  cases b
  · exact Real.rpow_le_one hh.1.le hh.2 hP.le
  exact WaveResidual.radius hh hP hi

lemma weight_pos (b : Bool) (hi : 0 < I) : 0 < weight b I := by
  cases b <;> simp [weight,hi]

lemma principal_bound (d : Built g c A I₀) (i : ℕ) :
    ∃ B > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I, Path d h 1 I → ∀ δ t (b : Bool),
      |select b (mixed (base d h I δ) (i+1) 0 (t,0)) (mixed (base d h 0 0) (i+1) 0 (t,0)) -
        signal d (i+1) h (face (h*t) I (phase d h 1 I δ t))| ≤ B*h*weight b I := by
  obtain ⟨B,hB,hb⟩ := uniform d (i+1)
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,WaveSheet.evaluate d (PhaseReference.truncate d 0).left (i+1) 0]
    with h ht hu I z δ t b
  rw [base,base,hu _ z δ,hu _ (path_zero z) 0]
  have he : point d h 0 0 (t,0) = face (h*t) 0 0 := by
    simp [point,face,Approximation.longPoint,polar]
  obtain ⟨h₁,h₂⟩ := ht (h*t) I (phase d h 1 I δ t) z.act
  have hx : point d h I δ (t,0) = face (h*t) I (phase d h 1 I δ t) := rfl
  simp only [err,Pi.sub_apply,vanish,sub_zero] at h₁ h₂
  cases b
  · rw [weight,ite_eq_right (by decide),mul_one]
    exact h₁
  simp only [select,ite_true,WaveSheet.read,Function.comp_apply,hx,he,weight]
  rw [sub_right_comm]
  exact h₂

lemma jet_bound (d : Built g c A I₀) (hP : 0 < P) (i : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n I, (waves d).Root g I₀ P h n I →
      ∀ δ, (waves d).Critical g A h n I δ → ∀ t (b : Bool),
      |iteratedDeriv (i+1) (scan (observed d b h I δ) h) t -
        signal d (i+1) h (face (h*t) I (phase d h 1 I δ t))| ≤ C*h*weight b I := by
  obtain ⟨C,hC,hc⟩ := ready d hP
  obtain ⟨B,hB,hb⟩ := principal_bound d i
  obtain ⟨K,hK,hk⟩ := WaveSpatial.flat d hP one_pos (i+1) 0 (P+1) (by positivity)
  refine ⟨B+K,by positivity,?_⟩
  filter_upwards [hc,hb,Wall.small_iff.mp hk,Wall.Jet.small_one]
    with h hz hu hv hh n I hr δ hδ t b
  have z := hz n I hr δ hδ
  have ht := hv n I hr δ hδ (t,0) (by simp)
  rw [Real.rpow_add hh.1,Real.rpow_one,mul_comm (h^P),← mul_assoc] at ht
  have he := ht.trans (mul_le_mul_of_nonneg_left (gain b hh hP z.low) (mul_pos hK hh.1).le)
  rw [jets z b hC,add_sub_right_comm,add_mul,add_mul]
  exact (abs_add_le ..).trans (add_le_add (hu _ z.path.toPath δ t b) he)

def Approx (d : Built g c A I₀) (h I δ t : ℝ) (b : Bool) (e : ℝ) :=
  let k := CylPath.rate d h 1 I (h*t)
  let α := phase d h 1 I δ t
  let f := scan (observed d b h I δ) h
  |deriv f t - k*(√(2*I)*slope d (h*t) I α)| ≤ e ∧
  |deriv (deriv f) t - k^2*(√(2*I)*bend d (h*t) I α)| ≤ e

theorem comparison (d : Built g c A I₀) (hP : 0 < P) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n I, (waves d).Root g I₀ P h n I →
      ∀ δ, (waves d).Critical g A h n I δ → ∀ t (b : Bool),
        Approx d h I δ t b (C*h*weight b I) := by
  obtain ⟨B,hB,hb⟩ := jet_bound d hP 0
  obtain ⟨K,hK,hk⟩ := jet_bound d hP 1
  refine ⟨B+K,by positivity,?_⟩
  filter_upwards [hb,hk,second d,d.valid] with h hx hy he hv n I hr δ hδ t b
  have z := WaveTrial.circuit (b:=(waves d).w) (P:=P) hv hr
  have hi := (Real.rpow_pos_of_pos z.pos P).trans_le hr.2.1.1
  have h₁ := hx _ _ hr δ hδ t b
  have h₂ := hy _ _ hr δ hδ t b
  rw [Nat.zero_add,iteratedDeriv_one,first d hi.le] at h₁
  rw [iteratedDeriv_succ,iteratedDeriv_one,he _ _ _ z.act] at h₂
  have hw := weight_pos b hi
  have hh := z.pos
  exact ⟨h₁.trans (by rw [add_mul,add_mul]; exact le_add_of_nonneg_right (by positivity)),
    h₂.trans (by rw [add_mul,add_mul]; exact le_add_of_nonneg_left (by positivity))⟩

end Tangential.WaveSignal
