module
public import Proofs.Automatic.Comparable

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {A : ℝ → Field} {a C : ℝ}

/-- Fixed sign and limiting tangent frame at an outermost point. -/
structure OuterScale (g : Geometry) (A : ℝ → Field) (a C : ℝ) where
  b : ℕ → Peak g A a C
  X : ℕ → Pt
  d : Jet.Chart g
  y : ℝ
  σ : ℝ
  L : ℝ
  out : ∀ n, Outermost (b n) (X n)
  center : Tendsto X atTop (𝓝 (g.γ y))
  unit : σ^2 = 1
  sign : ∀ n, σ*g.q (X n) = |g.q (X n)|
  pos : ∀ n, 0 < |g.q (X n)|
  lp : 0 < L
  bound : ∀ n, (b n).M ≤ L*|g.q (X n)|
  small : Tendsto (fun n => |g.q (X n)|) atTop (𝓝 0)
  ratio : Tendsto (fun n => (b n).h / |g.q (X n)|) atTop (𝓝 0)

theorem Drift.outerScale (s : Drift g A a C) : Nonempty (OuterScale g A a C) := by
  choose Y hY using fun n => (s.b n).outer
  obtain ⟨l,hl,hb⟩ := s.comparable hY
  have hf : ∃ᶠ n in atTop, 0 ≤ g.q (Y n) ∨ g.q (Y n) ≤ 0 :=
    (Eventually.of_forall fun _ => le_total ..).frequently
  have hs : ∃ σ : ℝ, σ^2 = 1 ∧ ∃ᶠ n in atTop, σ*g.q (Y n) = |g.q (Y n)| := by
    rcases frequently_or_distrib.mp hf with h|h
    · exact ⟨1,one_pow _,h.mono fun _ hn => by rw [one_mul,abs_of_nonneg hn]⟩
    exact ⟨-1,by norm_num,h.mono fun _ hn => by rw [neg_one_mul,abs_of_nonpos hn]⟩
  obtain ⟨σ,hσ,hs⟩ := hs
  obtain ⟨f,hf,he⟩ := frequently_iff_seq_forall.mp (hs.and_eventually hb)
  obtain ⟨x,_,τ,hτ,hx⟩ := s.geo.compact.tendsto_subseq (x:=Y ∘ f) (fun n => (hY _).mem)
  let k := f ∘ τ
  have hk : Tendsto k atTop atTop := hf.comp hτ.tendsto_atTop
  have hq := s.outer_q hY
  have hn := s.near (fun n => (hY n).mem) hq
  have hz : g.distCurve x = 0 := tendsto_nhds_unique
    ((Decay.distance_cont s.geo).continuousAt.tendsto.comp hx) (hn.comp hk)
  obtain ⟨y,r,hy,hr⟩ := s.geo.frame.represent x
  rw [hz,abs_eq_zero] at hr
  rw [hr,Arc.tube_zero] at hy
  rw [hy] at hx
  obtain ⟨d⟩ := Jet.chart_exists s.geo
  have hm (n) : l*(s.b (k n)).M ≤ |g.q (Y (k n))| := (he (τ n)).2
  have hp (n) := (mul_pos hl (s.b (k n)).mp).trans_le (hm n)
  refine ⟨s.b ∘ k,Y ∘ k,d,y,σ,l⁻¹,fun n => hY _,hx,hσ,fun n => (he (τ n)).1,hp,
    inv_pos.mpr hl,fun n => (le_inv_mul_iff₀ hl).mpr (hm n),hq.comp hk,?_⟩
  have hv : Tendsto (fun n => (s.b (k n)).h / (l*(s.b (k n)).M)) atTop (𝓝 0) := by
    simpa only [div_div_eq_mul_div,div_mul_eq_div_div_swap,zero_div,Function.comp_apply]
      using (s.ratio.comp hk).div_const l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun n => (div_pos (s.b (k n)).hp (hp n)).le)
    (fun n => div_le_div_of_nonneg_left (s.b (k n)).hp.le (mul_pos hl (s.b (k n)).mp) (hm n))

end Tangential.Wall.Automatic
