module
public import Proofs.SelectEntry.Circle

/-! Uniform entry of the entire selected subsequence below the global threshold, for each larger disk. -/
@[expose] public noncomputable section
namespace Tangential.SelectEntry
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample SelectCell SelectAverage SelectLaw

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {T K ε I₁ α : ℝ} {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

variable {J₀ : ℝ} {D₀ : Built g c A J₀}

lemma local_entry (w : Chosen D₀ B L U S) (d : Built g c A I₀)
    (hy : Tendsto Y atTop (𝓝 y)) (hw : LocalSmooth (TubeLimit.seen g A L Y U) W)
    (hi : g.limitingI c (SelectCell.level g S) y < I₁) (h₁ : I₁ < I₀) (he : 0 < ε) :
    ∀ᶠ n in atTop, Near d (L n) (data A L U n) I₁ ε (Y n) := by
  have hl := rule w
  let I := g.limitingI c (SelectCell.level g S) y
  have hi₀ : I ∈ Icc 0 I₀ := ⟨hl.action_nonneg _,(hi.trans h₁).le⟩
  have hp := hl.positive (((hi.trans h₁).trans d.range.2).trans_le (d.geo.imax_le d.act y))
  have hj : g.jy y I = c.j (SelectCell.level g S y) := by
    unfold I
    rw [jy,limitingI,mul_div_cancel_left₀ _ (fourThirds_pos (d.geo.pos y)).ne']
  have z : Zoom d B L U Y y W := ⟨w.loc,w.pos,w.seq,hy,hw⟩
  obtain ⟨α,hα⟩ := cell d z.matched (SelectCell.Chosen.identify w hy hw)
    ⟨hp,(hl.range _).2⟩ hj
  exact approach z hi₀ hi.le hα he

lemma uniform_entry (w : Chosen D₀ B L U S) (d : Built g c A I₀)
    (hi : g.limitingI c (SelectCell.level g S) y < I₁) (h₁ : I₁ < I₀) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ Icc 0 g.ell, Near d (L n) (data A L U n) I₁ ε z := by
  have hg := (rule w).global ((hi.trans h₁).trans d.range.2)
  by_contra hn
  have hh := not_eventually.mp hn
  simp only [not_forall] at hh
  obtain ⟨i,hi',hbad⟩ := frequently_iff_seq_forall.mp hh
  choose Y hY hno using hbad
  obtain ⟨j,hj,hij⟩ := strictMono_subseq_of_tendsto_atTop hi'
  obtain ⟨z,_,k,hk,hz⟩ := isCompact_Icc.tendsto_subseq (x:=Y ∘ j) fun n => hY (j n)
  have u := w.subseq (hij.comp hk)
  obtain ⟨φ,hφ,W,hW,_⟩ := TubeLimit.extract d.geo d.upper u.pos u.seq hz
  have ht := local_entry (u.subseq hφ) d (hz.comp hφ.tendsto_atTop) (W:=W) hW
    ((hg z).trans_lt hi) h₁ he
  obtain ⟨n,hn'⟩ := ht.exists
  exact hno (j (k (φ n))) hn'

theorem tube (w : Chosen D₀ B L U S) (d : Built g c A I₀)
    (hi : g.limitingI c (SelectCell.level g S) y < I₁) (h₁ : I₁ < I₀) (he : 0 < ε) :
    ∀ᶠ n in atTop, d.approx.SectionTube g (L n) I₁ ε (deficit A (L n) (U n)) := by
  filter_upwards [uniform_entry w d hi h₁ he,w.seq.1.eventually d.valid,
    w.seq.1.eventually (upper_sol d),bound_data w.seq] with n hn hh ha hf
  exact enter hh ha hf h₁.le hn

theorem criterion (w : Chosen D₀ B L U S) {b : ℝ → Waves}
    (hb : ∀ I₀ ∈ Ioo 0 (g.Imax c), ∃ d : Built g c A I₀, b I₀ = WaveParam.waves d) :
    g.CaptureCriterion c A b L U (SelectCell.level g S) := by
  intro y _ I₁ I₀ hi h₁ h₀
  obtain ⟨d,hd⟩ := hb I₀ ⟨((rule w).action_nonneg y).trans_lt (hi.trans h₁),h₀⟩
  rw [hd]
  exact ⟨CapFinish.capture d w.loc,fun _ he => tube w d hi h₁ he⟩

end Tangential.SelectEntry
