module
public import Proofs.WaveParam.Evaluation

/-! The filter of all allowed physical roots, keeping phase uniform and independent of the winding. -/
@[expose] public noncomputable section
namespace Tangential.WaveParam
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath WaveTrial WaveResidual WaveOps WaveGerm

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {f u : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

def roots (d : Built g c A I₀) (P : ℝ) : Filter Pt where
  sets := {S | ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I → (h,I) ∈ S}
  univ_sets := by
    simp only [Set.mem_ofPred_eq]
    exact Eventually.of_forall fun _ _ _ _ _ => mem_univ _
  sets_of_superset := by
    intro S T hs he
    simp only [Set.mem_ofPred_eq] at hs ⊢
    filter_upwards [hs] with h hh I n z hi using he (hh I n z hi)
  inter_sets := by
    intro S T hs ht
    simp only [Set.mem_ofPred_eq] at hs ht ⊢
    filter_upwards [hs,ht] with h hu hv I n z hi using ⟨hu I n z hi,hv I n z hi⟩

def run (d : Built g c A I₀) (P : ℝ) : Regime Pt where
  base := roots d P
  scale := Prod.fst
  pos := show ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I → 0 < h from
    Eventually.of_forall fun _ _ _ z _ => z.pos
  tend := by
    refine tendsto_def.mpr (fun S hs => ?_)
    change ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I → h ∈ S
    exact Eventually.mono (mem_nhdsWithin_of_mem_nhds hs : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ S)
      (fun h hh _ _ _ _ => hh)

lemma along {Q : Pt → Prop} :
    (∀ᶠ p in (run d P).base, Q p) ↔
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I → Q (h,I) := Iff.rfl

lemma circuits {Q : Pt → Prop} (hq : ∀ h I n, Circuit d h 1 I n → h^P ≤ I → Q (h,I)) :
    ∀ᶠ p in (run d P).base, Q p := along.mpr (Eventually.of_forall hq)

lemma scale (d : Built g c A I₀) (P : ℝ) (p : Pt) : (run d P).scale p = p.1 := rfl

lemma upper_reg (d : Built g c A I₀) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ContDiffOn ℝ ∞ (g.Bh A h) g.closed := by
  obtain ⟨_,_,_,_,hh⟩ := d.upper.1
  filter_upwards [Wall.small_iff.mp hh] with h he
  exact (he.2.1.sub d.geo.2.2.2.2.1).div_const _

lemma defect_reg (z : Circuit d h 1 I n) (hr : ContDiffOn ℝ ∞ (g.Bh A h) g.closed) (δ : ℝ) :
    ContDiffOn ℝ ∞ (defect d h I δ) g.closed := by
  have hu := (WaveTrial.test z δ).1
  have he : ContDiff ℝ ∞ (lap (trial d h I δ)) :=
    (dx_smooth (dx_smooth hu)).add (dy_smooth (dy_smooth hu))
  exact ((contDiffOn_const.mul he.contDiffOn).add
    ((contDiffOn_const.mul hr).mul hu.contDiffOn)).sub (hu.contDiffOn.pow 2)

lemma trial_bound (d : Built g c A I₀) (i : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → ∀ δ x,
      |phaseJet (trial d h I) i δ x| ≤ C := by
  obtain ⟨C,hC,hb⟩ := evaluate_bound d (PhaseReference.truncate d 0).left i
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h he I n z δ x
  by_cases hx : x ∈ TubeMeasure.zone g
  · obtain ⟨p,hp,rfl⟩ := ReflectLift.coordinates (h:=h) ⟨d.geo,z.pos⟩ hx
    rw [phaseJet]
    simp_rw [lifted z _ hp]
    simpa only [pow_zero,mul_one,sheet,Function.comp_apply] using he I n z p δ
  have ho (t : ℝ) : trial d h I t x = 0 := WaveTube.off ⟨d.geo,z.pos⟩ hx
  have ht (j : ℕ) : iteratedDeriv j (fun _ : ℝ => (0:ℝ)) = fun _ => 0 := by
    induction j with
    | zero => rw [iteratedDeriv_zero]
    | succ j ih => rw [iteratedDeriv_succ,ih]; ext; simp
  simp_rw [phaseJet,ho,ht i,abs_zero]
  exact hC.le

end Tangential.WaveParam
