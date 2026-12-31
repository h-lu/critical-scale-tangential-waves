module
public import Proofs.Automatic.Contact

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {K δ ε : ℝ} {v F : Field} {z : Pt} {t : ℝ}

lemma works_sup (hv : ContDiff ℝ ∞ v)
    (ht : t ∈ strip) (hh : ∀ r ∈ strip, t < r → Works v r) : Works v t := by
  intro z hz
  rcases hz.1.1.eq_or_lt with h|h
  · rw [diff_value,mirror_eq h.symm,sub_self]
  have hc : Continuous (fun r => diff v r z) :=
    (diff_cont hv).comp (continuous_id.prodMk continuous_const)
  apply ge_of_tendsto (hc.continuousWithinAt (s:=Ioi t))
  filter_upwards [Ioo_mem_nhdsGT h] with r hr
  exact hh r ⟨ht.1.trans hr.1.le,hr.2.le.trans hz.1.2⟩ hr.1 z ⟨⟨hr.2.le,hz.1.2⟩,hz.2⟩

lemma Ready.no_contact (b : Ready K δ ε v F) (ht : t ∈ strip) (hw : Works v t)
    {T : ℕ → ℝ} {Z : ℕ → Pt} (hT : Tendsto T atTop (𝓝 t)) (hZ : Tendsto Z atTop (𝓝 z))
    (h : ∀ n, Z n ∈ region (T n)) (hh : ∀ n, diff v (T n) (Z n) < 0) : False := by
  have hz : z ∈ region t :=
    ⟨⟨le_of_tendsto_of_tendsto' hT hZ.fst_nhds (fun n => (h n).1.1),
      le_of_tendsto' hZ.fst_nhds (fun n => (h n).1.2)⟩,
      isClosed_Icc.mem_of_tendsto hZ.snd_nhds (Eventually.of_forall fun n => (h n).2)⟩
  have hl : diff v t z ≤ 0 :=
    le_of_tendsto' ((diff_cont b.reg).continuousAt.tendsto.comp (hT.prodMk_nhds hZ))
      (fun n => (hh n).le)
  have hx := le_antisymm (sub_nonpos.mp
    (nonpos_of_mul_nonpos_right ((b.strict ht hw z hz).trans hl) (rate_pos b.pos))) hz.1.1
  choose c hc he using fun n => bad_point b.reg (h n) (hh n)
  have hr : Tendsto (fun n => reflect (T n) (Z n)) atTop (𝓝 z) := by
    have hr' := reflect_cont.continuousAt.tendsto.comp (hT.prodMk_nhds hZ)
    simp only [mirror_eq hx] at hr'
    exact hr'
  have hc' : Tendsto c atTop (𝓝 z.1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hr.fst_nhds hZ.fst_nhds
      (fun n => (hc n).1.le) (fun n => (hc n).2.le)
  have hd := (dx_smooth b.reg).continuous.continuousAt.tendsto.comp
    (hc'.prodMk_nhds hZ.snd_nhds)
  exact (plane_contact b ht hw (abs_le.mpr hz.2) hx).not_ge
    (ge_of_tendsto' hd (fun n => (he n).le))

theorem Ready.sliding (b : Ready K δ ε v F) (ht : t ∈ strip) : Works v t := by
  by_contra hn
  let S := {r ∈ strip | ¬Works v r}
  have hS : S.Nonempty := ⟨t,ht,hn⟩
  have hB : BddAbove S := ⟨width,fun _ hr => hr.1.2⟩
  have hs : sSup S ∈ strip := ⟨ht.1.trans (le_csSup hB (show t ∈ S from ⟨ht,hn⟩)),
    csSup_le hS (fun _ hr => hr.1.2)⟩
  have hw : Works v (sSup S) := works_sup b.reg hs (fun r hr h => by
    by_contra he
    exact h.not_ge (le_csSup hB (show r ∈ S from ⟨hr,he⟩)))
  obtain ⟨T,_,hT,h⟩ := exists_seq_tendsto_sSup hS hB
  have he (n) : ∃ z ∈ region (T n), diff v (T n) z < 0 := by
    simpa only [Works,not_forall,not_le,exists_prop] using (h n).2
  choose Z hZ hh using he
  obtain ⟨z,_,τ,hτ,hc⟩ := inner_compact.tendsto_subseq (x:=Z) (fun n =>
    region_in (h n).1 (hZ n))
  exact b.no_contact hs hw (hT.comp hτ.tendsto_atTop) hc (fun _ => hZ _) (fun _ => hh _)

end Tangential.Wall.Automatic
