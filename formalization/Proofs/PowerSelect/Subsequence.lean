module
public import Proofs.PowerSelect.Sample

/-! Pass to subsequences while retaining at least the first n iterates and n scales in row n. -/
@[expose] public noncomputable section
namespace Tangential.PowerSelect
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection LevelPower Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h k a d : ℝ} {u R f : Field}
  {c : Cells} {A : ℝ → Field} {B t C : ℝ} {H E : Steps} {U F : Solutions}
  {X Y : ℕ → Solutions} {P : ℕ → ℕ → Line}

variable {D K y Z : ℝ} {n m : ℕ} {V W : Solutions} {p : ℕ → Line} {N : ℕ → ℕ}

lemma prefix_chain (hm : m ≤ n) (hc : Fields g h u R k a d n V W p) :
    Fields g h u R k a d m V W p :=
  { hc with backward := fun j hj => hc.backward j (hj.trans hm) }

lemma prefix_sample (hm : m ≤ n) (hs : Sample g h u k K n V W y Z) :
    Sample g h u k K m V W y Z :=
  { hs with
    high := fun j hj l hl => hs.high j (hj.trans hm) l (hl.trans hm)
    low := fun j hj l hl => hs.low j (hj.trans hm) l (hl.trans hm) }

variable (e : LevelPower.Sequence g c A B H U F t C d E X Y P)
include e

lemma subseq (hn : StrictMono N) :
    LevelPower.Sequence g c A B (H ∘ N) (U ∘ N) (F ∘ N) t C d (E ∘ N)
      (X ∘ N) (Y ∘ N) (P ∘ N) :=
  ⟨e.planar,e.geo,e.upper,e.size,
    ⟨e.data.1.comp hn.tendsto_atTop,hn.tendsto_atTop.eventually e.data.2⟩,
    ModePeak.sections_subseq e.sections hn,e.pos,e.bound,e.gap,e.threshold.comp hn.tendsto_atTop,
    fun _ => e.small _,fun _ => e.setup _,fun _ => e.solution _,fun _ => e.walls _,
    fun _ => e.limit _,fun _ => prefix_chain (hn.id_le _) (e.chain _)⟩

lemma samples :
    ∃ K > 0, ∃ N : ℕ → ℕ, StrictMono N ∧ ∃ L Z : Steps, ∃ y,
      Tendsto L atTop (𝓝 y) ∧ ∀ n,
      Sample g (H (N n)) (U (N n)) (C+1) K n (X (N n)) (Y (N n)) (L n) (Z n) := by
  obtain ⟨D,hD,hb⟩ := factor_lower e.geo
  have hd : 0 < d := lt_trans (add_pos e.bound one_pos) e.gap
  have ht := mul_pos e.pos e.geo.tubular.1
  have hl : ∀ᶠ n in atTop, 2*d*H n ≤ t*g.r₀ := by
    have hh := (tendsto_const_nhds (x:=2*d)).mul (tendsto_nhdsWithin_iff.mp e.data.1).1
    rw [mul_zero] at hh
    exact hh.eventually (ge_mem_nhds ht)
  obtain ⟨m,hm⟩ := eventually_atTop.1 hl
  have hs (n : ℕ) := sample e.geo (e.solution (n+m)) e.pos (wall (e.walls _)) hd
    (e.limit _).2 hD (hb _) (hm _ (Nat.le_add_left m n)) (e.chain _)
  choose L Z hz using hs
  obtain ⟨y,_,i,hi,hy⟩ := isCompact_Icc.tendsto_subseq
    (fun n => Ico_subset_Icc_self (hz n).center)
  let N := fun n => i n + m
  have hN : StrictMono N := fun _ _ h => Nat.add_lt_add_right (hi h) _
  exact ⟨_,by positivity,N,hN,L ∘ i,Z ∘ i,y,hy,
    fun n => prefix_sample (hN.id_le n) (hz (i n))⟩

end Tangential.PowerSelect
