module
public import Proofs.Band.Approx

/-! The single bounded Jacobi direction of the pulse is removed by
one nonzero point evaluation. Approximate maxima stay near the pulse. -/
public noncomputable section
namespace Tangential.Band
open Set Filter Data Real
open scoped Topology
variable {c : Cells} {v : Field} (hc : c.Lines) (hq : c.PulseStatement)
include hc hq

lemma pin_zero (he : v pin = 0) (hb : BoundedField v)
    (hv : SlowJacobi (c.U c.Q) v) : v = 0 := by
  have hw := ((hq.2.1 _).mpr rfl).1
  obtain ⟨z,hz⟩ := hc.pulse_bounded_injective hw
  have hd := hw.1.1.1.differentiable (by decide)
  have hk : CellKernel none (c.U c.Q) (dy c.Q) :=
    hw.1.dy_kernel hc.isUpper trivial (hw.decays hc.isUpper)
  have hψ : observe (c.normalized (dy c.Q)) z ≠ 0 := fun e =>
    (hw.varies hc.isUpper).dy_ne hd (hz _ (hk.slow hc hw.1) (hc.kernel_bounded hw.1 hk) e)
  let a := observe (c.normalized v) z / observe (c.normalized (dy c.Q)) z
  have ha := hk.smul a
  have hn := hc.normalized hw.1
  have he' := congrArg Prod.fst (observe_sub ((hc.bounded_field hv hb).higher hc hn hn le_rfl 1)
    ((hc.kernel_field hw.1 ha).higher hc hn hn le_rfl 1) z)
  simp only [data_eq,Prod.fst_sub,Cells.normalized_smul,observe_smul] at he'
  have hm : v = a • dy c.Q := by
    apply sub_eq_zero.mp
    apply hz _ (hv.sub (ha.slow hc hw.1)) (hb.sub (hc.kernel_bounded hw.1 ha))
    rw [Cells.normalized_sub,Cells.normalized_smul,he']
    unfold a
    rw [div_mul_cancel₀ _ hψ,sub_self]
  have hp : dy c.Q pin ≠ 0 := (hq.2.2.2.1 0 1 one_pos).ne
  rw [hm,Pi.smul_apply,smul_eq_mul] at he
  rw [hm,(mul_eq_zero.mp he).resolve_right hp,zero_smul]

lemma compact_low :
    ∃ K : Set Pt, IsCompact K ∧ ∀ᶠ T in atTop, ∀ W, Wave c.upper W T →
      ∀ p ∈ window T, 2*c.U W p ≤ c.upper 0 → p ∈ K := by
  obtain ⟨B,_,hB⟩ := hc.isUpper.amplitude_cap
  obtain ⟨C,b,_,hb,hc'⟩ := hc.end_estimate hq
  have ht : Tendsto (fun t : ℝ => C * exp (-t)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
  obtain ⟨R,hR⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos (hc.isUpper.pos 0))))
  let A := B + c.upper 0
  refine ⟨Icc (-A) A ×ˢ Icc (-(R/b)) (R/b),isCompact_Icc.prod isCompact_Icc,?_⟩
  filter_upwards [hc'] with T h W hw p hp he
  simp only [Cells.U,Pi.sub_apply,liftLine] at he
  have h1 : |p.1| ≤ A := by
    unfold A
    linarith only [hc.isUpper.above p.1,he,(hw.1.bound p).trans (hB _ hw.1),hc.isUpper.pos 0]
  have h2 : |p.2| < R/b := by
    apply lt_div_iff₀ hb |>.mpr
    by_contra! h2
    have h3 : C * exp (-b*|p.2|) < c.upper 0/2 := by
      rw [neg_mul,mul_comm b]
      exact hR _ h2
    linarith only [he,h3,hc.isUpper.minimum p.1,(le_abs_self _).trans (h W (.inl hw) _ hp)]
  exact ⟨abs_le.mp h1,abs_le.mp h2.le⟩

lemma exclude :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ T in atTop, ∀ W f, Approx c T ε W f →
      ∀ p : Pt, |p.2| < T/2 → f p ≠ 1 := by
  obtain ⟨K,hK,hk⟩ := compact_low hc hq
  by_contra hn
  push Not at hn
  let ε := fun n => min (c.upper 0) (rate n)
  have hε (n) : 0 < ε n := lt_min (hc.isUpper.pos 0) (rate_pos n)
  have hh (n : ℕ) : ∃ T : ℝ, n ≤ T ∧ ∃ W f, Approx c T (ε n) W f ∧ ∃ x ∈ K, f x = 1 := by
    obtain ⟨T,⟨W,f,hd,p,hp,he⟩,ht,hT⟩ :=
      ((hn (ε n) (hε n)).and_eventually (hk.and (eventually_ge_atTop (n:ℝ)))).exists
    have hl : IsLocalMax f p := by
      filter_upwards [(continuous_snd.abs.continuousAt (x:=p)).eventually (ge_mem_nhds hp)] with y hy
      exact ((le_abs_self _).trans (hd.size y hy)).trans_eq he.symm
    have hL := lap_nonpos hd.reg.continuous.continuousAt hl
    have hr := (abs_le.mp (hd.residual p hp.le)).1
    simp only [err,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,he,mul_one] at hr
    exact ⟨T,hT,W,f,hd,p,ht W hd.wave p hp.le (by
      linarith only [hL,hr,show ε n ≤ c.upper 0 from min_le_left ..]),he⟩
  choose T ht W D hd x hx h1 using hh
  have hT := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  have he (n) : ε n ≤ 1 := (min_le_right ..).trans (rate_le n)
  have hE : Tendsto ε atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds rate_lim
      (fun n => (hε n).le) (fun _ => min_le_right ..)
  obtain ⟨q,_,b,hb,hq'⟩ := hK.tendsto_subseq hx
  obtain ⟨φ,f,hφ,hf,hl⟩ := Approx.extract hc (T:=T ∘ b) (D:=D ∘ b) (W:=W ∘ b) (ε:=ε ∘ b)
    (hT.comp hb.tendsto_atTop) (fun n => hd _) (fun n => he _)
  have hg := hb.tendsto_atTop.comp hφ.tendsto_atTop
  obtain ⟨hp,hu,hv⟩ := Approx.limit hc hq (T:=T ∘ b ∘ φ) (D:=D ∘ b ∘ φ)
    (W:=W ∘ b ∘ φ) (ε:=ε ∘ b ∘ φ) (hT.comp hg) (fun n => hd _) (fun n => he _)
    (hE.comp hg) hf (fun p => hl p (fun _ => p) tendsto_const_nhds)
  have h0 := pin_zero hc hq hp hu hv
  have hq1 : f q = 1 := tendsto_nhds_unique (hl q _ (hq'.comp hφ.tendsto_atTop))
    (tendsto_const_nhds.congr fun n => (h1 (b (φ n))).symm)
  rw [h0,Pi.zero_apply] at hq1
  exact zero_ne_one hq1

end Tangential.Band
