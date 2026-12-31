module
public import Proofs.Local.Angle
public import Proofs.RankFull

/-! Proposition 2.5 with a common interval, a common remainder constant
and the two-sided uniqueness neighborhood of the reviewed statement. -/
public noncomputable section
namespace Tangential
open Filter Set Galerkin
open scoped Topology
variable {c : Cells} {p q : Line}

lemma Galerkin.Frame.Branch.regime {b : Frame c c.LStar} {g : ℝ → H c.LStar}
    {d β : Line} (hg : b.Branch g) (hp : c.ZEquation 0 p) (hq : c.ZEquation 4 q)
    (h : b.Law g d (c.cubic p q)) (hb : Frame.Parameter c d (c.cubic p q) β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in 𝓝[<] c.kStar,
      let f := b.family g β k
      let a := c.amplitude f
      0 < a ∧ AnglePDE c.upper f k ∧ (∀ x, 0 < f x) ∧ EvenZ f ∧
        (∀ s, ∀ α ∈ Ioo 0 Real.pi, dy f (s,α) < 0) ∧
        graphNorm (graphJet (f - c.expansion p q a)) ≤ C*a^3 ∧
        |k^2 - c.a + c.cubic p q*a^2| ≤ C*a^4 ∧ AngleSpectrum c.upper f k := by
  obtain ⟨C,hC,hg'⟩ := hg.graph_remainder hp hq
  obtain ⟨D,_,hd⟩ := h.remainder
  refine ⟨max C D,hC.trans_le (le_max_left ..),?_⟩
  filter_upwards [hg.family_solutions h hb,hg.physical_family h b.lines.rank_bounds hb,
    mem_nhdsWithin_of_mem_nhds (hb.sqrt_tendsto.eventually (hg'.and hd))] with k hk hw hr
  obtain ⟨hpos,ha,_,he,ham,hpde,hu,hev⟩ := hk
  obtain ⟨hW,hidx⟩ := hw
  dsimp only
  rw [ham]
  refine ⟨ha,hpde,hu,hev,hW.angle_decreasing hpos,?_,?_,hidx.angle hpos⟩
  · exact (hr.1 ha.le (hpde.core b.lines hpos)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  rw [he,add_sub_cancel_left]
  exact hr.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

theorem Cells.Lines.local_branch (hc : c.Lines) : c.LocalBranch := by
  obtain ⟨p,q,hp,hq,hpos,hle⟩ := hc.cubic_bound
  obtain ⟨b⟩ := frame hc hc.LStar_pos
  obtain ⟨g,hg⟩ := b.branch_exists
  obtain ⟨d,h⟩ := hg.law hp hq (hpos.trans_le hle)
  obtain ⟨β,hb⟩ := h.parameter
  obtain ⟨C,hC,he⟩ := hg.regime hp hq h hb
  obtain ⟨u,hu,hi⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  obtain ⟨r,hr,hs⟩ := hg.radius h hb
  let ε := min (c.kStar/2) (min (c.kStar-u) r)
  have hε : 0 < ε := lt_min (half_pos hc.kStar_pos) (lt_min (sub_pos.mpr hu) hr)
  have hk : ε < c.kStar := (min_le_left _ _).trans_lt (half_lt_self hc.kStar_pos)
  have hv : ε ≤ c.kStar-u := (min_le_right _ _).trans (min_le_left _ _)
  have hw : ε ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨p,q,hp,hq,hpos,hle,b.family g β,ε,C,hε,hk,hC,?_,hg.convergence h hb,
    fun k hmem => hi (a:=k) ⟨?_,hmem.2⟩,
    fun k F hf hv' hn hsmall => hs k F hf hv' hn (hsmall.trans_le hw),hg.flux h hb⟩
  · rw [Frame.family,hb.zero,Real.sqrt_zero,b.profile_zero]
  linarith only [hv,hmem.1]

theorem Support.local_branch : ∃ c : Cells, c.Lines ∧ c.LocalBranch := by
  obtain ⟨_,_,_,_,_,_,h⟩ := exists_lines
  have hc := h 0 0 0 0 0
  exact ⟨_,hc,hc.local_branch⟩

end Tangential
