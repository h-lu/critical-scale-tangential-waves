module
public import Proofs.PowerRank.Pulse

/-! A finite set of complete periods covers every test in a fixed finite-dimensional space. -/
@[expose] public noncomputable section
namespace Tangential.PowerRank
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux PowerForm PowerTrial
open Module PowerSpace

variable {c : Cells} {V W U R : Field} {ρ k d a b : ℝ} {f g : PowerForm.D}
  {ι : Type} {J I : Set ℝ} {S : Submodule ℝ PowerForm.D} {p q : Line}

variable {X : Field} {t δ x y z T : ℝ} {E : Submodule ℝ PowerForm.D}

variable {i j : ℤ} {s : Finset ℤ} {l : ℝ}

def point (c : Cells) (x t : ℝ) := (t-x)/c.unitScale

def block (c : Cells) (x T : ℝ) (i : ℤ) :=
  Ioo (point c x (i • T)) (point c x (T+i • T))

def unionBand (c : Cells) (x T : ℝ) (s : Finset ℤ) :=
  {z : ℝ | ∀ i, z ∈ block c x T i → i ∈ s}

lemma point_mono (hc : c.Lines) (x : ℝ) : StrictMono (point c x) :=
  fun _ _ h => div_lt_div_of_pos_right (sub_lt_sub_right h x) hc.unitScale_pos

lemma separate (hc : c.Lines) (ht : 0 < T) (h : i < j) :
    Disjoint (block c x T i) (block c x T j) := by
  have h₀ : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  have he : T + i • T ≤ j • T := by
    simp only [zsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right h₀ ht.le]
  exact disjoint_left.mpr fun _ h₁ h₂ =>
    ((h₁.2.trans_le ((point_mono hc x).monotone he)).not_ge h₂.1.le)

lemma unique_block (hc : c.Lines) (ht : 0 < T) (hi : z ∈ block c x T i)
    (hj : z ∈ block c x T j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (disjoint_left.mp (separate hc ht h) hi hj).elim
  · exact h
  exact (disjoint_left.mp (separate hc ht h) hj hi).elim

lemma whole_block (hc : c.Lines) (ht : 0 < T) (hi : i ∈ s) :
    block c x T i ⊆ unionBand c x T s := by
  intro z hz j hj
  exact (unique_block hc ht hz hj) ▸ hi

lemma some_band (hE : FiniteDimensional ℝ E) :
    ∃ B > 0, E ≤ supported (Icc (-B) B) := by
  obtain ⟨s,hs⟩ := Module.Finite.iff_fg.mp hE
  have he : ∀ᶠ B : ℝ in atTop, ∀ f ∈ (s : Set PowerForm.D), Lives (Icc (-B) B) f := by
    refine (eventually_all_finite s.finite_toSet).mpr fun f _ => ?_
    obtain ⟨T,_,h⟩ := (bounded f).supp
    filter_upwards [eventually_ge_atTop T] with B hB z hz
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hz] with y hy a
    exact h (a,y) (fun h' => hy (abs_le.mp (le_trans (le_of_lt h') hB)))
  obtain ⟨B,hB,hf⟩ := ((eventually_gt_atTop 0).and he).exists
  exact ⟨B,hB,hs ▸ Submodule.span_le.mpr (fun f h => hf f h)⟩

lemma cover (hc : c.Lines) (hE : FiniteDimensional ℝ E) (ht : 0 < T) (x : ℝ) :
    ∃ s : Finset ℤ, E ≤ supported (unionBand c x T s) := by
  obtain ⟨B,hB,hf⟩ := some_band hE
  let C := c.unitScale*B+|x|+T
  obtain ⟨n,hn⟩ := exists_int_gt (C/T)
  rw [div_lt_iff₀ ht] at hn
  have hs : Icc (-B) B ⊆ unionBand c x T (Finset.Icc (-n) n) := by
    intro z hz i hi
    have h₁ := (div_lt_iff₀ hc.unitScale_pos).mp hi.1
    have h₂ := (lt_div_iff₀ hc.unitScale_pos).mp hi.2
    have h₃ := mul_le_mul_of_nonneg_right hz.1 hc.unitScale_pos.le
    have h₄ := mul_le_mul_of_nonneg_right hz.2 hc.unitScale_pos.le
    simp only [zsmul_eq_mul] at h₁ h₂
    unfold C at hn
    rw [Finset.mem_Icc]
    have ha : -(n:ℝ) ≤ i := le_of_mul_le_mul_right
      (by linarith only [h₂,h₃,hn,neg_le_abs x]) ht
    have hb : (i:ℝ) ≤ n := le_of_mul_le_mul_right
      (by linarith only [h₁,h₄,hn,le_abs_self x,ht]) ht
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩
  exact ⟨_,fun f hg => Lives.mono (hf hg) hs⟩

end Tangential.PowerRank
