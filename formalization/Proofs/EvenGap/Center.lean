module
public import Proofs.EvenGap.Limit

/-! A single compact rectangle catches a maximum even as the periods diverge. -/
@[expose] public noncomputable section
namespace Tangential.EvenGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology


variable {c : Cells}

def width (c : Cells) := min 1 (c.upper 0)
lemma width_pos (hc : c.Lines) : 0 < width c := lt_min one_pos (hc.isUpper.pos 0)

lemma rectangle (hc : c.Lines) (hq : c.PulseStatement) :
    ∃ K : Set Pt, IsCompact K ∧ ∀ {W T f a p}, Wave c.upper W T → a ≤ width c →
      Peak c W T a f p → p ∈ K := by
  obtain ⟨B,_,hB⟩ := hc.isUpper.amplitude_cap
  obtain ⟨C,b,_,hb,hc'⟩ := hc.end_estimate hq
  obtain ⟨L,hL⟩ := eventually_atTop.mp hc'
  have ht : Tendsto (fun t : ℝ => C * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
  obtain ⟨R,hR⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos (hc.isUpper.pos 0))))
  let M := max (R/b) (L/2)
  refine ⟨Icc (-(B+1)) (B+1) ×ˢ Icc (-M) M,isCompact_Icc.prod isCompact_Icc,
    fun {W T f a p} hw ha h => ?_⟩
  have he : 2*(c.upper p.1 - W p) ≤ min 1 (c.upper 0) := h.potential.trans ha
  have hx := h.loc
  change |p.2| ≤ T/2 at hx
  refine ⟨abs_le.mp ?_,abs_le.mp ?_⟩
  · linarith only [hc.isUpper.above p.1,he.trans (min_le_left _ _),
      (hw.1.bound p).trans (hB _ hw.1)]
  rcases le_total T L with hl|hl
  · exact (hx.trans (by linarith only [hl] : T/2 ≤ L/2)).trans (le_max_right _ _)
  apply le_trans _ (le_max_left _ _)
  apply le_of_not_gt
  intro hp
  have h1 : C * exp (-b*|p.2|) < c.upper 0 / 2 := by
    rw [neg_mul,mul_comm b]
    exact hR _ ((div_lt_iff₀ hb).mp hp).le
  have h2 := (le_abs_self _).trans (hL T hl W (Or.inl hw) p hx)
  linarith only [he.trans (min_le_right _ _),h1,h2,hc.isUpper.minimum p.1]

lemma nonzero_limit (hc : c.Lines) (hq : c.PulseStatement) {W f : ℕ → Field} {V : Field}
    {T a : ℕ → ℝ} {p : ℕ → Pt} (hw : ∀ n, Wave c.upper (W n) (T n))
    (ha : ∀ n, |a n| ≤ width c) (hd : ∀ n, Peak c (W n) (T n) (a n) (f n) (p n))
    (hp : PositiveCell c.upper V) (hv : Tendsto W atTop (𝓝 V)) (ha' : Tendsto a atTop (𝓝 0)) :
    ∃ g : Field, g ≠ 0 ∧ EvenZ g ∧ BoundedField g ∧ SlowJacobi (c.U V) g ∧
      ∀ L : ℝ, Tendsto T atTop (𝓝 L) → Period g L := by
  obtain ⟨K,hK,hk⟩ := rectangle hc hq
  have h1 (n) : |a n| ≤ 1 := (ha n).trans (min_le_left ..)
  obtain ⟨q,_,b,hb,hq'⟩ := hK.tendsto_subseq (x:=p)
    (fun n => hk (hw n) ((le_abs_self _).trans (ha n)) (hd n))
  obtain ⟨u,g,hu,hg,hl⟩ := extract hc (W:=W ∘ b) (T:=T ∘ b) (a:=a ∘ b) (p:=p ∘ b)
    (f:=f ∘ b) (fun n => (hw _).1) (fun n => h1 _) (fun n => hd _)
  let j := b ∘ u
  have hj : Tendsto j atTop atTop := hb.tendsto_atTop.comp hu.tendsto_atTop
  obtain ⟨he,hb',hh⟩ := limit hc (W:=W ∘ j) (f:=f ∘ j) (T:=T ∘ j) (a:=a ∘ j) (p:=p ∘ j)
    (fun n => (hw _).1) (fun n => h1 _) (fun n => hd _) hp (hv.comp hj) (ha'.comp hj) hg
    (fun x => hl x _ tendsto_const_nhds)
  refine ⟨g,?_,he,hb',hh,fun L hL => ?_⟩
  · have hq1 : g q = 1 := tendsto_nhds_unique (hl q _ (hq'.comp hu.tendsto_atTop))
      (tendsto_const_nhds.congr fun n => (hd (j n)).value.symm)
    intro hz
    rw [hz,Pi.zero_apply] at hq1
    exact zero_ne_one hq1
  · ext ⟨s,z⟩
    have h0 : Tendsto (fun n => (s,z+T (j n))) atTop (𝓝 (s,z+L)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.add (hL.comp hj))
    exact tendsto_nhds_unique ((hl _ _ h0).congr fun n => (hd (j n)).period.fiber s z)
      (hl (s,z) _ tendsto_const_nhds)

end Tangential.EvenGap

