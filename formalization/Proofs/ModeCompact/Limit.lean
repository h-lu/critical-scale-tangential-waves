module
public import Proofs.ModeCompact.Cauchy

/-! Identification of the locally uniform gradient limit without derivative estimates on the source. -/
@[expose] public noncomputable section
namespace Tangential.ModeCompact
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup SmoothLimit

variable {F G : Solutions} {f u v : Field} {r K M ε : ℝ} {p : Pt}

def Converges (F : Solutions) (u : Field) := TendstoLocallyUniformlyOn F u atTop univ

lemma complete (h : ∀ x, UniformCauchySeqOn F atTop (Metric.closedBall x 1)) :
    ∃ u, Converges F u := by
  have he (x : Pt) := cauchySeq_tendsto_of_complete
    (u:=fun n => F n x) ((h x).cauchy_map (Metric.mem_closedBall_self zero_le_one))
  choose u hu using he
  refine ⟨u,Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x _ => ?_⟩
  exact ⟨Metric.closedBall x 1,mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x one_pos),
    Metric.tendstoUniformlyOn_iff.mp
      ((h x).tendstoUniformlyOn_of_tendsto (fun y _ => hu y)) ε hε⟩

lemma Converges.continuous (h : Converges F u) (hc : ∀ n, Continuous (F n)) :
    Continuous u :=
  continuousOn_univ.mp (TendstoLocallyUniformlyOn.continuousOn h
    (Eventually.of_forall (fun n => (hc n).continuousOn)).frequently)

lemma Converges.follows (h : Converges F u) (hc : Continuous u) : Follows F u := by
  intro x y hy
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S,hs,he⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp h (ε/2) (half_pos hε) x (mem_univ x)
  rw [nhdsWithin_univ] at hs
  filter_upwards [he,hy.eventually hs,Metric.tendsto_nhds.mp
    ((hc.tendsto x).comp hy) _ (half_pos hε)] with n hn hm ht
  exact (dist_triangle _ (u (y n)) _).trans_lt (by
    rw [dist_comm (F n (y n))]
    change dist (u (y n)) (u x) < ε / 2 at ht
    linarith only [hn _ hm,ht])

structure First (F : Solutions) (f : Field) : Prop where
  regular : ContDiff ℝ 1 f
  value : Follows F f
  normal : Follows (fun n => dx (F n)) (dx f)
  tangent : Follows (fun n => dy (F n)) (dy f)

lemma first (hs : ∀ n, ContDiff ℝ 2 (F n)) (h : Limited F)
    (hl : Limited (fun n => lap (F n))) (hf : Follows F f) : First F f := by
  have ht (x : Pt) {ε : ℝ} (hε : 0 < ε) := difference hs h hl hf.point x hε
  obtain ⟨u,hu⟩ := complete (F:=fun n => dx (F n)) (fun x =>
    Metric.uniformCauchySeqOn_iff.mpr fun ε hε => by
      obtain ⟨N,hN⟩ := ht x hε
      exact ⟨N,fun m hm n hn p hp => (hN m hm n hn p hp).1⟩)
  obtain ⟨v,hv⟩ := complete (F:=fun n => dy (F n)) (fun x =>
    Metric.uniformCauchySeqOn_iff.mpr fun ε hε => by
      obtain ⟨N,hN⟩ := ht x hε
      exact ⟨N,fun m hm n hn p hp => (hN m hm n hn p hp).2⟩)
  have hc := hu.continuous (fun n => (diff_dx (hs n)).continuous)
  have hd := hv.continuous (fun n => (diff_dy (hs n)).continuous)
  let X₁ := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let X₂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have ha := X₁.uniformContinuous.comp_tendstoLocallyUniformlyOn hu
  have hb := X₂.uniformContinuous.comp_tendstoLocallyUniformlyOn hv
  have he (p : Pt) : HasFDerivAt f (Expansion.differential u v p) p :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ (ha.add hb)
      (fun n z _ => Expansion.actual ((hs n).differentiable (by simp)) z)
      (fun z _ => hf.point z) (mem_univ p)
  have ht' : Differentiable ℝ f := fun p => (he p).differentiableAt
  have hx : dx f = u := by
    ext p
    rw [dx_eq (ht' p),(he p).fderiv]
    simp [Expansion.differential]
  have hy : dy f = v := by
    ext p
    rw [dy_eq (ht' p),(he p).fderiv]
    simp [Expansion.differential]
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨ht',?_⟩,hf,hx.symm ▸ hu.follows hc,hy.symm ▸ hv.follows hd⟩
  rw [show fderiv ℝ f = Expansion.differential u v from funext fun p => (he p).fderiv]
  exact (X₁.continuous.comp hc).add (X₂.continuous.comp hd)

end Tangential.ModeCompact
