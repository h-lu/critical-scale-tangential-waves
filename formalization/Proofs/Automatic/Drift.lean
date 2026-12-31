module
public import Proofs.Automatic.Alternative

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {A : ℝ → Field} {a C B : ℝ} {c : Cells}

structure Drift (g : Geometry) (A : ℝ → Field) (a C : ℝ) where
  b : ℕ → Peak g A a C
  small : Tendsto (fun n => (b n).M) atTop (𝓝 0)
  ratio : Tendsto (fun n => (b n).h/(b n).M) atTop (𝓝 0)

lemma drift_of_bad (hl : g.Localization c A) (hb : c.AmplitudeBound)
    (hg : g.Admissible) (hB : g.Bmax c < B) (hn : ¬Gap g A a C B) :
    Nonempty (Drift g A a C) := by
  have he (t : ℝ) (ht : 0 < t) :
      ∃ b : Peak g A a C, b.h ≤ t ∧ B ≤ b.m ∧ b.M < t := by
    by_contra! hf
    exact hn ⟨t,t,ht,ht,hf⟩
  obtain ⟨T,_,hp,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose b hh hm hM using fun n => he (T n) (hp n)
  have hl' : Tendsto (fun n => (b n).h) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ht (fun n => (b n).hp.le) hh,
      Eventually.of_forall fun n => (b n).hp⟩
  have hu : Tendsto (fun n => (b n).m) atTop atTop := by
    apply tendsto_atTop.mpr
    intro L
    let k := max B L
    have hk : 0 < k := ((Blowup.Bmax_pos hg hb).trans hB).trans_le (le_max_left ..)
    have hε := half_pos (sub_pos.mpr hB)
    filter_upwards [hl'.eventually (small_iff.mp ((hl.2 k hk).2.2 _ hε))] with n hn'
    by_contra! hf
    have hv := hn' (b n).u ⟨(b n).sol,fun x hx => ((b n).sel.sup (b n).sol x hx).trans
      (hf.le.trans (le_max_right ..))⟩
    have hi : B ≤ g.Bmax c + (B-g.Bmax c)/2 := (hm n).trans hv
    linarith only [hi,hB]
  refine ⟨b,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (b n).mp.le) (fun n => (hM n).le),?_⟩
  exact hu.inv_tendsto_atTop.congr (fun n => by rw [Pi.inv_apply,← (b n).ratio,inv_div])

namespace Drift
variable (s : Drift g A a C)

include s
lemma geo : g.Admissible := (s.b 0).geo
lemma cp : 0 < C := (s.b 0).cp
lemma zero : Tendsto (fun n => (s.b n).h) atTop (𝓝 0) := by
  simpa only [zero_mul] using (s.ratio.mul s.small).congr
    (fun n => div_mul_cancel₀ _ (s.b n).mp.ne')

lemma relative : Tendsto (fun n => (s.b n).r / (s.b n).M) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => Real.sqrt (((s.b n).h/(s.b n).M)^3)) atTop (𝓝 0) := by
    simpa using (s.ratio.pow 3).sqrt
  apply ht.congr
  intro n
  have hm := (s.b n).mp
  have hr := (s.b n).rp
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_pos hr hm).le).mp
  rw [Real.sq_sqrt (pow_nonneg (div_pos (s.b n).hp hm).le _),div_pow,div_pow,(s.b n).r_sq]
  ring

lemma radius : Tendsto (fun n => (s.b n).r) atTop (𝓝 0) := by
  simpa only [zero_mul] using (s.relative.mul s.small).congr
    (fun n => div_mul_cancel₀ _ (s.b n).mp.ne')

end Drift

end Tangential.Wall.Automatic
