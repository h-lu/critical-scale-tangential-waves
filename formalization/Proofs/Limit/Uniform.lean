module
public import Proofs.Limit.Product

/-! Compact interpolation gives a uniform limit on the full cover. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory Galerkin
open scoped Topology
variable {t : Option ℝ} {F : ℕ → Field} {f : Field} {c : Cells} {T M : ℝ}

lemma InMass.identify (hf : ∀ n, L2Cell t (F n)) {x : HCell t}
    (h : Tendsto (fun n => (hf n).toLp _) atTop (𝓝 x))
    (hu : ∀ p, Tendsto (fun n => F n p) atTop (𝓝 (f p))) : InMass t F f := by
  obtain ⟨φ,hφ,he⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have hh : f =ᵐ[volume.restrict (region t)] x := by
    filter_upwards [he,ae_all_iff.mpr (fun n => (hf n).coeFn_toLp)] with p hp hg
    apply tendsto_nhds_unique ((hu p).comp hφ.tendsto_atTop)
    exact hp.congr' (Eventually.of_forall fun n => hg (φ n))
  have hl := (Lp.memLp x).ae_eq hh.symm
  refine ⟨hf,hl,?_⟩
  rw [show hl.toLp f = x from Lp.ext (hl.coeFn_toLp.trans hh)]
  exact h

namespace Galerkin
lemma A_sub (V : Line) {f g : Field} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    A V (f-g) = A V f-A V g := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ g,A_add V hf (g := (-1:ℝ) • g) (hg.const_smul (-1:ℝ)),
    A_smul,neg_one_smul,sub_eq_add_neg]

lemma uniform_compact (hc : c.Lines) (hr : ∀ n, Regular c.upper T (F n))
    (hb : ∀ n, N T (A c.upper (F n)) ≤ M)
    (hk : CauchySeq (fun n => (hr n).base.l2.toLp _)) :
    ∃ f, TendstoUniformly F f atTop := by
  have ht : 0 < T := (hr 0).base.allow.1
  have hp := (massNorm_nonneg _ _).trans (hb 0)
  let D := 2*T⁻¹+4
  have hd : 0 < D := by unfold D; positivity
  have hh : UniformCauchySeqOn F atTop univ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε he
    obtain ⟨k,hk'⟩ := Metric.cauchySeq_iff.mp hk (ε^2/(D*(2*M+1))) (by positivity)
    refine ⟨k,fun m hm n hn x _ => ?_⟩
    have hl := hk' m hm n hn
    rw [massNorm_dist,lt_div_iff₀ (by positivity)] at hl
    have hh := ((hr m).sub hc.isUpper.smooth (hr n)).uniform hc x
    rw [Pi.sub_apply,A_sub _ (hr m).base.smooth (hr n).base.smooth] at hh
    have hg : N T (A c.upper (F m)-A c.upper (F n)) ≤ 2*M+1 :=
      (massNorm_sub (hr m).base.image (hr n).base.image).trans (by linarith [hb m,hb n])
    have h1 := mul_le_mul_of_nonneg_left hg
      (mul_nonneg hd.le (massNorm_nonneg (some T) (F m-F n)))
    rw [Real.dist_eq]
    apply lt_of_pow_lt_pow_left₀ 2 he.le
    refine hh.trans_lt (h1.trans_lt ?_)
    rwa [mul_comm D,mul_assoc]
  have hu (x : Pt) : CauchySeq (fun n => F n x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := Metric.uniformCauchySeqOn_iff.mp hh ε hε
    exact ⟨k,fun m hm n hn => hk m hm n hn x trivial⟩
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hu x)
  exact ⟨f,tendstoUniformlyOn_univ.mp (hh.tendstoUniformlyOn_of_tendsto fun x _ => hf x)⟩

theorem extract (b : Frame c T) (hr : ∀ n, Regular c.upper T (F n))
    (he : ∀ n, E c.upper T (F n) ≤ 1) (hb : ∀ n, N T (A c.upper (F n)) ≤ M) :
    ∃ (φ : ℕ → ℕ) (f : Field), StrictMono φ ∧ InMass (some T) (F ∘ φ) f ∧
      TendstoUniformly (F ∘ φ) f atTop := by
  let u := fun n => (hr n).base.l2.toLp _
  have hu (n : ℕ) : u n ∈ Frame.unitSet c T :=
    ⟨_,(hr n).base.form,he n,(hr n).base.l2.coeFn_toLp⟩
  obtain ⟨x,_,φ,hφ,hl⟩ := b.compact.tendsto_subseq fun n => subset_closure (hu n)
  obtain ⟨f,hf⟩ := uniform_compact (F := F ∘ φ) b.lines (fun n => hr (φ n))
    (fun n => hb (φ n)) hl.cauchySeq
  exact ⟨φ,f,hφ,InMass.identify (fun n => (hr (φ n)).base.l2) hl hf.tendsto_at,hf⟩

end Galerkin
end Tangential

