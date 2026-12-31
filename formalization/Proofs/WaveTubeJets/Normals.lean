module
public import Proofs.WaveSheet.Radial
public import Proofs.Layer.Finish

/-! Uniform normal jets of rescaled Neumann solutions on the compact tubular region. -/
@[expose] public noncomputable section
namespace Tangential.WaveTubeJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall Wall.Layer Rates

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {ι : Type*} {m : Model ι} {F G : ι → Field} {i j k : ℕ} {C B R e : ℝ}
  {u v f : Field}

def normalJet (m : Model ι) (g : Geometry) (F : ι → Field) (j : ℕ) : Lines ι :=
  fun a r y => m.h a ^ j * iteratedDeriv j (fun s => m.pull g F a s y) r

lemma normal_chain (m : Model ι) (g : Geometry) (hf : ∀ i, ContDiff ℝ ∞ (F i))
    (a : ι) (y : ℝ) :
    deriv (fun s => m.pull g F a s y) = fun s => (m.h a)⁻¹ *
      (m.pull g (fun i => dx (F i)) a s y * (g.normal y).1 +
       m.pull g (fun i => dy (F i)) a s y * (g.normal y).2) := by
  funext s
  have hs : HasDerivAt (fun r => g.tube y r) (g.normal y) s := by
    simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const (g.normal y)).const_add (g.γ y)
  have hp : HasDerivAt (fun r => m.path g a r y) ((m.h a)⁻¹ • g.normal y) s :=
    hs.const_smul (m.h a)⁻¹
  have he := (hf a).differentiable (by simp) (m.path g a s y)
  have hc := he.hasFDerivAt.comp_hasDerivAt s (f:=fun r => m.path g a r y) hp
  refine hc.deriv.trans ?_
  rw [map_smul,Wall.gradient_apply he]
  rfl

lemma normal_succ (m : Model ι) (g : Geometry) (hf : ∀ i, ContDiff ℝ ∞ (F i)) (j : ℕ) :
    normalJet m g F (j+1) =
      normalJet m g (fun a => dx (F a)) j * (fun _ _ y => (g.normal y).1) +
      normalJet m g (fun a => dy (F a)) j * (fun _ _ y => (g.normal y).2) := by
  funext a r y
  have hp : ContDiff ℝ ∞ (fun s => m.path g a s y) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).const_smul _
  have hx : ContDiff ℝ ∞ (fun s => m.pull g (fun i => dx (F i)) a s y) :=
    (dx_smooth (hf a)).comp hp
  have hy : ContDiff ℝ ∞ (fun s => m.pull g (fun i => dy (F i)) a s y) :=
    (dy_smooth (hf a)).comp hp
  simp only [normalJet,Pi.add_apply,Pi.mul_apply]
  rw [iteratedDeriv_succ',normal_chain m g hf,iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add ((hx.mul contDiff_const).contDiffAt.of_le (by simp))
      ((hy.mul contDiff_const).contDiffAt.of_le (by simp)),
    iteratedDeriv_mul_const_field,iteratedDeriv_mul_const_field,pow_succ]
  have hh := m.pos a
  field_simp

lemma coefficients (m : Model ι) (hg : g.Admissible) (i : ℕ) :
    m.Track g.r₀ i (fun _ _ y => (g.normal y).1) ∧
      m.Track g.r₀ i (fun _ _ y => (g.normal y).2) := by
  have h₁ := hg.frame.normal_smooth
  have h₂ := hg.frame.n_period
  have hc : ∀ (_ : ι) (r : ℝ), |r| < g.r₀ → |(1:ℝ)| ≤ 1 := by simp
  have hx := m.periodic_coeff i h₁.fst (h₂.comp Prod.fst) hg.length one_pos (c:=fun _ _ => 1) hc
  have hy := m.periodic_coeff i h₁.snd (h₂.comp Prod.snd) hg.length one_pos (c:=fun _ _ => 1) hc
  simp only [one_smul] at hx hy
  exact ⟨hx,hy⟩

lemma track_normals (hg : g.Admissible) (ho : tubeSet g ⊆ m.O)
    (hf : Higher m.Bound (i+j) F) : m.Track g.r₀ i (normalJet m g F j) := by
  induction j generalizing F with
  | zero =>
    have he : normalJet m g F 0 = m.pull g F := by
      funext a r y; simp only [normalJet,pow_zero,one_mul,iteratedDeriv_zero]
    rw [he]
    exact Model.track_pull hg ho hf
  | succ j ih =>
    rw [normal_succ m g hf.base.1]
    obtain ⟨hx,hy⟩ := coefficients m hg i
    exact ((ih hf.2.1).mul hx).add ((ih hf.2.2).mul hy)

end Tangential.WaveTubeJets
