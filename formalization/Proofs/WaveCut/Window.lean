module
public import Proofs.WaveCut.Band

/-! All algebraic orders on every admissible positive-action root, uniformly in phase. -/
@[expose] public noncomputable section
namespace Tangential.WaveCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {k : ℕ} {m θ : ℝ}


theorem windows (d : Built g c A I₀) (hP : 0 < P) :
    ∃ a > 0, Flat fun e h => ∀ I n, Circuit d h 1 I n → h^P ≤ I →
      ∀ δ, Window d h I δ n (a*gapScale h I) e := by
  obtain ⟨a,ha,hw⟩ := CylOrder.windows d hP
  obtain ⟨K,_,hg⟩ := guards d
  refine ⟨a/2,half_pos ha,fun m hm => ?_⟩
  let M := max m (P+2+1)
  have hM : 0 < M := hm.trans_le (le_max_left ..)
  obtain ⟨k,B,hB,hb⟩ := budgets_real M
  obtain ⟨D,hD,hd⟩ := hw M hM
  have hC : 0 < B+D := by positivity
  refine ⟨3*(B+D),by positivity,Wall.small_iff.mpr ?_⟩
  filter_upwards [hg,Wall.small_iff.mp hd,Wall.Jet.small_one,
    CylReturn.smaller d.range.1 hC (show 0 < a/24 by positivity) P,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < 1/2/a by positivity))]
    with h hv ht hh hs hcap I n z hi δ
  obtain ⟨S,ε,he,_,hr⟩ := ht 1 I n z hi δ
  obtain ⟨W⟩ := S.resolution
  have hp := Real.rpow_pos_of_pos z.pos M
  have hle (r : ℝ) (hr : r ≤ M) : (B+D)*h^M ≤ (B+D)*h^r :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 hr) hC.le
  have h₁ := (hle _ (le_max_right ..)).trans_lt (hs I ⟨hi,z.act.2⟩)
  have h₂ := gap_bound z.pos ((Real.rpow_pos_of_pos z.pos P).trans_le hi)
  have h₃ := (lt_div_iff₀' ha).mp (show h < 1/2/a from hcap)
  refine ⟨3*((B+D)*h^M),?_,?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hle m (le_max_left ..)) (by norm_num)
  rw [show a/2*gapScale h I = (a*gapScale h I)/2 by ring]
  refine transfer (k:=k) z (hv _ _ z δ) W hr
    (he.trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)) (mul_pos hC hp)
    (by linarith only [h₁]) ((mul_le_mul_of_nonneg_left h₂ ha.le).trans h₃.le) ?_
  exact fun l t hu => hb h hh l t ((mul_le_mul_of_nonneg_right
    (show B ≤ B+D by linarith) hp.le).trans hu)

lemma spectrum (z : Circuit d h 1 I n) (hv : Guard d h I δ C) :
    g.Spectrum h (state d h I δ) := by
  obtain ⟨U⟩ := system z hv
  obtain ⟨W⟩ := U.resolution
  exact W.spectrum

theorem Window.unrestricted (z : Circuit d h 1 I n) (hv : Guard d h I δ C)
    (hw : Window d h I δ n γ e) : UnrestrictedGap (HOne g.Ω) g.mass (g.Q h (state d h I δ))
      (g.Mode h (state d h I δ)) n γ e := by
  obtain ⟨ε,he,hb⟩ := hw
  obtain ⟨ho,hn,hl,hs,hc,hu⟩ := hb.unrestricted (spectrum z hv) rfl
  exact ⟨ho,hn,hl.trans he,hs,hc,hu⟩

end Tangential.WaveCut
