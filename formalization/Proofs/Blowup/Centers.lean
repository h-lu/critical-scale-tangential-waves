module
public import Proofs.Blowup.Cap

@[expose] public noncomputable section
namespace Tangential.Wall.Blowup
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {H : ℕ → ℝ} {X : ℕ → Pt} {L : ℝ}

lemma q_upper (hg : g.Admissible) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Layer.tubeSet g, |g.q x| ≤ C * g.distCurve x := by
  obtain ⟨d⟩ := Layer.patch_exists hg
  have hq := d.mul_smooth hg.smooth_q
  obtain ⟨K,hK⟩ := hq.smooth.lipschitzWith_of_hasCompactSupport hq.compact (by simp)
  refine ⟨K,K.coe_nonneg,fun x hx => ?_⟩
  obtain ⟨y,he,_⟩ := hg.frame.nearest x
  have hy : g.γ y ∈ Layer.tubeSet g := ⟨subset_closure (hg.mem y),
    (Decay.distance_zero hg (hg.gamma y)).trans_le hg.tubular.1.le⟩
  have hd := hK.dist_le_mul x (g.γ y)
  change dist (d.q _) (d.q _) ≤ _ at hd
  rw [d.q_eq (d.band hx),d.q_eq (d.band hy),hg.vanishes,dist_zero_right,
    Real.norm_eq_abs,dist_eq_norm] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left ((norm_le_mag _).trans_eq he) K.coe_nonneg)

lemma centers (hg : g.Admissible) (hp : ∀ n, 0 < H n) (hh : Tendsto H atTop (𝓝[>] 0))
    (hx : ∀ n, X n ∈ g.closed) (hd : ∀ n, g.distCurve (X n) ≤ L*H n) :
    ∃ (σ : ℕ → ℕ) (y t : ℝ), StrictMono σ ∧ Focus g (H ∘ σ) (X ∘ σ) y t := by
  have hl : Tendsto (fun n => L*H n) atTop (𝓝 0) := by
    simpa using (hh.mono_right nhdsWithin_le_nhds).const_mul L
  have hz : Tendsto (fun n => g.distCurve (X n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => hg.frame.distance_nonneg _) hd
  obtain ⟨x,_,σ,hσ,hs⟩ := hg.compact.tendsto_subseq hx
  have he : g.distCurve x = 0 := tendsto_nhds_unique
    ((Decay.distance_cont hg).continuousAt.tendsto.comp hs) (hz.comp hσ.tendsto_atTop)
  obtain ⟨y,r,hy,hr⟩ := hg.frame.represent x
  rw [he,abs_eq_zero] at hr
  rw [hr,Arc.tube_zero] at hy
  rw [hy] at hs
  obtain ⟨C,hC,hb⟩ := q_upper hg
  have hf : ∀ᶠ n in atTop, g.q (X n)/H n ∈ Icc (-(C*L)) (C*L) := by
    filter_upwards [hz.eventually (ge_mem_nhds hg.tubular.1)] with n hn
    rw [mem_Icc,← abs_le,abs_div,abs_of_pos (hp n),div_le_iff₀ (hp n),mul_assoc]
    exact (hb _ ⟨hx n,hn⟩).trans (mul_le_mul_of_nonneg_left (hd n) hC)
  obtain ⟨t,_,τ,hτ,ht⟩ := isCompact_Icc.tendsto_subseq'
    (x:=fun n => g.q (X (σ n))/H (σ n)) (hσ.tendsto_atTop.eventually hf).frequently
  exact ⟨σ ∘ τ,y,t,hσ.comp hτ,hg,fun _ => hp _,hh.comp (hσ.comp hτ).tendsto_atTop,
    hs.comp hτ.tendsto_atTop,ht⟩

end Tangential.Wall.Blowup
