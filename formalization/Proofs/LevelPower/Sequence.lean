module
public import Proofs.LevelPower.Fields

/-! Failure of the upper comparison would give arbitrarily long controlled chains at a fixed positive separation. -/
@[expose] public noncomputable section
namespace Tangential.LevelPower
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelPure LevelInverse
open scoped RealInnerProductSpace

variable {g : Geometry} {h k a d : ℝ} {u R f : Field} {x y : graph g.Ω}
  {n m N : ℕ} {S : Wall.System g h u}

variable {c : Cells} {A : ℝ → Field} {B t C : ℝ} {H E : Steps} {U F : Solutions}
  {X Y : ℕ → Solutions} {P : ℕ → ℕ → Line}

structure Sequence (g : Geometry) (c : Cells) (A : ℝ → Field) (B : ℝ)
    (H : Steps) (U F : Solutions) (t C d : ℝ) (E : Steps)
    (X Y : ℕ → Solutions) (P : ℕ → ℕ → Line) : Prop where
  planar : c.Planar
  geo : g.Admissible
  upper : g.Upper c A
  size : 0 < B
  data : g.SequenceBound A B H U
  sections : g.Sections c A H U F
  pos : 0 < t
  bound : 0 < C
  gap : C+1 < d
  threshold : Tendsto E atTop (𝓝 0)
  small : ∀ n, ModeBounds.SmallStep g (H n)
  setup : ∀ n, Setup g (H n) (F n)
  solution : ∀ n, g.Solution (H n) (U n)
  walls : ∀ n, ModeDecay.Walls g (H n) (TubeWeak.pot g (H n) (U n) 0) t C
  limit : ∀ n, 0 ≤ E n ∧ C+1+E n ≤ d
  chain : ∀ n, Fields g (H n) (U n) (F n) (C+1) (E n) d n (X n) (Y n) (P n)

def Possible (g : Geometry) (c : Cells) (A : ℝ → Field) (B : ℝ) :=
  ∃ H U F t C d E X Y P, Sequence g c A B H U F t C d E X Y P

lemma floor (S : Wall.System g h u) (ht : 0 < t) (hg : g.Admissible)
    (hw : ModeDecay.Walls g h (TubeWeak.pot g h u 0) t C) : Floor g h u (C+1) := by
  intro v hv
  rw [show 1-(C+1) = -C by ring]
  refine LevelMode.form_lower S hv (fun p hp => ?_)
  have he := hw.lower p hp
  rw [TubeWeak.pot,sub_zero] at he
  linarith only [he,div_nonneg (mul_nonneg ht.le (hg.frame.distance_nonneg p)) S.positive.le]

theorem reduce (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hs : g.SequenceBound A B H U) (hr : g.Sections c A H U F)
    (i : ℕ → ℕ) (hi : ∀ n, 1 ≤ i n)
    (he : Tendsto (fun n => g.eigenvalue (H n) (U n) (i n)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) (hf : ¬ ∀ᶠ n in atTop, Trials g (H n) (U n) (F n) ε (i n)) :
    Possible g c A B := by
  obtain ⟨D,hD,hd⟩ := ModeDecay.layer_size hB hu
  obtain ⟨t,C,ht,hC,hw⟩ := ModeDecay.bounds hg hD
  let E n := max (g.eigenvalue (H n) (U n) (i n)) 0
  have hv : Tendsto E atTop (𝓝 0) := by simpa only [max_self,E] using he.max (tendsto_const_nhds (x:=0))
  have hh := (not_eventually.mp hf).and_eventually ((((hs.2.and
    (hs.1.eventually hd)).and (hs.1.eventually (ModeBounds.small_step hg))).and
      (LevelEnergy.families hg hs hr)).and (hv.eventually (gt_mem_nhds hε)))
  obtain ⟨l,hl,he'⟩ := frequently_iff_seq_forall.mp hh
  obtain ⟨j,_,hN⟩ := strictMono_subseq_of_tendsto_atTop hl
  let N := l ∘ j
  have hm (n) := he' (j n)
  let b := fun n => Classical.choice (hm n).2.1.2
  have hwall (n) : ModeDecay.Walls g (H (N n)) (TubeWeak.pot g (H (N n)) (U (N n)) 0) t C :=
    hw _ (b n).tube.pos _ ((hm n).2.1.1.1.2 _ (hm n).2.1.1.1.1) 0 (by norm_num)
  have hlim (n) : 0 ≤ E (N n) ∧ C+1+E (N n) ≤ C+1+ε :=
    ⟨le_max_right _ _,add_le_add_right (hm n).2.2.le _⟩
  have hchain (n) := failure (b n) (floor (b n).S ht hg (hwall n))
    (by positivity) (show 0 < C+1+ε by positivity)
    (show 0 < C+1+E (N n) from add_pos_of_pos_of_nonneg (by positivity) (hlim n).1)
    (hi (N n)) (le_max_left _ _) (by rw [add_sub_cancel_left]; exact (hm n).1) n
  choose X Y P hp using hchain
  refine ⟨H ∘ N,U ∘ N,F ∘ N,t,C,C+1+ε,E ∘ N,X,Y,P,hc,hg,hu,hB,
    ⟨hs.1.comp hN.tendsto_atTop,hN.tendsto_atTop.eventually hs.2⟩,
    ModePeak.sections_subseq hr hN,ht,hC,lt_add_of_pos_right _ hε,hv.comp hN.tendsto_atTop,
    fun n => (hm n).2.1.1.2,fun n => (b n).tube,fun n => (hm n).2.1.1.1.1.1,hwall,hlim,hp⟩

end Tangential.LevelPower
