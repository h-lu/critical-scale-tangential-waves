module
public import Proofs.SmallGap.Stretch
public import Proofs.StressPath.Small

/-! Uniformity in the physical period near the bifurcation point. -/
@[expose] public noncomputable section
namespace Tangential.SmallGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open EvenGap
open HalfGap Galerkin Galerkin.Frame

variable {c : Cells} {b : Frame c c.LStar} {g : ℝ → H c.LStar} {d β : Line} {γ δ : ℝ}

lemma potential_bound (hg : b.Branch g) (hb : Parameter c d γ β) (hd : 0 < δ) :
    ∀ᶠ k in 𝓝[<] c.kStar, ∀ p, 2*(k/c.kStar)^2*c.lower p.1 + (δ/4-(k/c.kStar)^2*(δ/2)) ≤
      2*c.U (stretch (k/c.kStar) (b.B (b.signedPoint g (Real.sqrt (β k))))) p := by
  have hc := b.lines
  obtain ⟨C,hC⟩ := hc.2.1.2.2
  have hk := hc.kStar_pos
  have hh : ∀ᶠ k in 𝓝 c.kStar,
      δ/4-(k/c.kStar)^2*(δ/2) + 2*(1-(k/c.kStar)^2)*C + 2*(δ/16) < 0 := by
    refine (show Continuous (fun k => δ/4-(k/c.kStar)^2*(δ/2) +
      2*(1-(k/c.kStar)^2)*C + 2*(δ/16)) by fun_prop).continuousAt.eventually (gt_mem_nhds ?_)
    simp only [div_self hk.ne',one_pow]
    linarith
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,
    (hb.sqrt_tendsto.eventually (hg.uniform (show 0 < δ/16 by positivity))).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hk)]
    with k hh ha hk' hk0 p
  have hr := div_pos hk0 hk
  have hr' := (div_lt_one hk).mpr (show k < c.kStar from hk')
  have hu := (abs_lt.mp (ha (p.1,k/c.kStar*p.2))).2
  have hv : -C ≤ c.lower p.1 := by linarith [(abs_le.mp (hC p.1)).1,abs_nonneg p.1]
  simp only [stretch_apply,Cells.U,liftLine,Pi.sub_apply,Cells.w₀] at hu ⊢
  linarith only [hh,hu,mul_le_mul_of_nonneg_left hv (show 0 ≤ 1-(k/c.kStar)^2 by nlinarith)]

def Positive (c : Cells) (a T : ℝ) (W : Field) :=
  ∀ v, CellForm (some T) v → Orth (slab T) (dy W) v.1 →
    a * cellMass (some T) v ≤ cellQ (some T) (c.U W) v

lemma small_branch (hg : b.Branch g) (h : b.Law g d γ) (hb : Parameter c d γ β)
    (hd : 0 < δ) (hs : Bound c δ) :
    ∀ᶠ k in 𝓝[<] c.kStar, ∀ W, Wave c.upper W (tau/k) → Positive c (δ/4) (tau/k) W := by
  have hc := b.lines
  obtain ⟨F,P,hp⟩ := hc.valley_path
  obtain ⟨h0,h1⟩ := tangent hg h hb
  filter_upwards [hg.physical_family h hc.rank_bounds hb,fixed hc h0 hd hs,h1,
    potential_bound hg hb hd,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hc.kStar_pos)]
    with k hw hg' ht hu hk hk' W hW
  have he := hp.wave_unique hW hw.1
  rw [family,profile,b.angles_physical] at he
  subst W
  intro v hv ho
  exact transfer (div_pos hk' hc.kStar_pos) ((div_le_one hc.kStar_pos).mpr
    (le_of_lt hk)) (hc.ratio_period hk') hc ((hc.matched_iff _).mpr (.inr hW.1)) hv ht ho hu hg'

theorem near (hc : c.Lines) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ {W T}, Wave c.upper W T →
      c.HStar-ε < c.stress W 0 → Positive c δ T W := by
  obtain ⟨b⟩ := frame hc hc.LStar_pos
  obtain ⟨g,hg⟩ := b.branch_exists
  obtain ⟨p,q,hp,hq,h0,h1⟩ := hc.cubic_bound
  obtain ⟨d,hd⟩ := hg.law hp hq (h0.trans_le h1)
  obtain ⟨β,hb⟩ := hd.parameter
  obtain ⟨δ,hδ,hs⟩ := bound hc
  obtain ⟨F,P,h⟩ := hc.valley_path
  have ht : Tendsto (fun u => tau / c.lengthH F P u) (𝓝[<] c.HStar) (𝓝[<] c.kStar) := by
    have hl := hc.LStar_pos
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh := (tendsto_const_nhds (x:=tau)).div h.length_line hl.ne'
      rwa [show tau/c.LStar = c.kStar from (div_eq_iff hl.ne').mpr hc.critical_period.symm] at hh
    · filter_upwards [Ioo_mem_nhdsLT hc.hStar_pos] with u hu
      have hh := h.period_gt hu
      exact (div_lt_iff₀ (hl.trans hh)).mpr
        (hc.critical_period.symm.trans_lt (mul_lt_mul_of_pos_left hh hc.kStar_pos))
  obtain ⟨a,ha,hh⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (ht.eventually (small_branch hg hd hb hδ hs))
  refine ⟨δ/4,c.HStar-a,by positivity,sub_pos.mpr ha,fun {W T} hw hu => ?_⟩
  obtain ⟨hi,_,he⟩ := h.all_waves hw
  have hz : ∀ w, Wave c.upper w (tau/(tau/c.lengthH F P (c.stress W 0))) →
      Positive c (δ/4) (tau/(tau/c.lengthH F P (c.stress W 0))) w := hh ⟨by linarith,hi.2⟩
  rw [← he,div_div_cancel₀ tau_pos.ne'] at hz
  exact hz W hw

end Tangential.SmallGap

