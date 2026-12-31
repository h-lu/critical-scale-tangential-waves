module
public import Proofs.Jet.Control

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Blowup
variable {δ : ℝ} {F V R : Family} {v r : Sheet} {H : ℕ → ℝ}

lemma Moderate.limited (h : Moderate δ F) (hd : 0 < δ) (ht : Tendsto H atTop (𝓝[>] 0))
    (y : ℝ) : Limited (fun n => F (H n) y) := by
  obtain ⟨C,hC,k,hb⟩ := h
  intro K hK
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  have hl : Tendsto (fun n => H n * B) atTop (𝓝 0) := by
    simpa using (ht.mono_right nhdsWithin_le_nhds).mul_const B
  refine ⟨C*(1+|B|)^k,by positivity,?_⟩
  filter_upwards [ht.eventually hb,ht.eventually small_one,hl.eventually (ge_mem_nhds hd)]
    with n hn hp he z hz
  have h₁ : ‖z‖ ≤ B := hB z hz
  have h₂ : W z ≤ 1+|B| := add_le_add le_rfl (h₁.trans (le_abs_self B))
  exact (hn y z ((mul_le_mul_of_nonneg_left h₁ hp.1.le).trans he)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos _).le h₂ _) hC.le)

def op (v r : Field) (p : Pt × ℝ) := v p.1*p.2 + r p.1

lemma op_reg {u w : Field} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (op u w) :=
  ((hu.comp contDiff_fst).mul contDiff_snd).add (hw.comp contDiff_fst)

/-- Existence of a leading coefficient via compactness on fixed balls.
The expanding-ball comparison below promotes this subsequential
coefficient to an approximation along the full filter. -/
lemma leading (hd : 0 < δ) (hF : Moderate δ F) (hv : Nice v) (hr : Nice r)
    (hV : Moderate δ (step V v)) (hR : Moderate δ (step R r)) (hs : Solves δ F V R) :
    ∃ f, Nice f ∧ ∀ y z, lap (f y) z = v y z * f y z + r y z := by
  obtain ⟨H,hH,hs'⟩ := frequently_iff_seq_forall.mp hs.frequently
  have hm : Moderate δ (fun h y => lap (F h y)) := by
    apply (((hV.of_step hv).mul hF).add (hR.of_step hr)).congr
    filter_upwards [hs] with h hs y z hz
    exact (hs.2 _ _ hz).symm
  obtain ⟨C,hC,k,hb⟩ := hF
  have hE (y : ℝ) : ∃ f : Field, (ContDiff ℝ ∞ f ∧ ∀ z, |f z| ≤ C*W z^k) ∧
      ∀ z, lap f z = v y z * f z + r y z := by
    have hu : Moderate δ F := ⟨C,hC,k,hb⟩
    have hi := hu.limited hd hH y
    have hj := hm.limited hd hH y
    obtain ⟨σ,f,hσ,hf,hl⟩ := extract (fun n => (hs' n).1 y) hi hj
    have ht := hH.comp hσ.tendsto_atTop
    have ha := op_reg (hv.1 y) (hr.1 y)
    have he (z : Pt) : Tendsto (fun n => lap (F (H (σ n)) y) z) atTop
        (𝓝 (op (v y) (r y) (z,f z))) := by
      apply ((((hV.limit hd y z).comp ht).mul (hl.point z)).add
        ((hR.limit hd y z).comp ht)).congr'
      filter_upwards [ht.eventually (inside hd z)] with n hn
      exact (hs' (σ n)).2 y z hn |>.symm
    obtain ⟨hc,he'⟩ := elliptic_limit (fun n => (hs' (σ n)).1 y)
      (hi.subseq hσ.tendsto_atTop) (hj.subseq hσ.tendsto_atTop) hf hl.point ha he
    refine ⟨f,⟨semilinear_smooth hc (ha.comp ((Tangential.coord.contDiff.comp contDiff_fst).prodMk
      contDiff_snd)) (fun _ => he' _),fun z => ?_⟩,he'⟩
    apply le_of_tendsto (hl.point z).abs
    filter_upwards [ht.eventually hb,ht.eventually (inside hd z)] with n hn hi
    exact hn y z hi
  choose f hf he using hE
  exact ⟨f,⟨fun y => (hf y).1,C,hC,k,fun y => (hf y).2⟩,he⟩

end Tangential.Wall.Jet
