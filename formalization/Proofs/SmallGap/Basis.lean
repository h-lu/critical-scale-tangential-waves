module
public import Proofs.Local.Bands
public import Proofs.HalfGap.Positive

/-! A quantitative estimate on the complement of the three resonant bands. -/
@[expose] public noncomputable section
namespace Tangential.SmallGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open EvenGap

lemma penalized {ι : Type} {t : Option ℝ} {b : ι → Field} {μ : ι → ℝ} {U : Field}
    {a δ : ℝ} {v : Jet} (hb : RealBasis t b) (hu : Matched U)
    (he : ∀ i, StrongMode t U (μ i) (b i)) (hv : CellForm t v)
    (s : Finset ι) (hl : ∀ i, -a ≤ μ i) (hg : ∀ i, μ i < δ → i ∈ s) :
    δ * cellMass t v ≤ cellQ t U v + (δ+a) * ∑ i ∈ s, pair t v.1 (b i)^2 := by
  let w := finitePart t b v s
  have hw : CellForm t w := CellForm.sum hv.pair.1.val _ (fun i _ => (he i).form.smul _)
  have hz (i) (hi : i ∈ s) : pair t (b i) (v-w).1 = 0 := hb.proj_residual hv s hw hi
  have hz1 : pair t w.1 (v-w).1 = 0 := by
    rw [hb.proj_pair v s (hv.sub hw).l2]
    exact Finset.sum_eq_zero fun i hi => by rw [hz i hi,mul_zero]
  have hz2 : energy t U w (v-w) = 0 := by
    rw [RealBasis.proj_energy hu he v s (hv.sub hw)]
    exact Finset.sum_eq_zero fun i hi => by rw [hz i hi,mul_zero,mul_zero]
  have hr := hb.minmax hu he (hv.sub hw) (a:=δ)
    (fun i h => (pair_comm _ _ _).trans (hz i (hg i h)))
  rw [cellMass,← pair_self,← energy_self] at hr
  rw [residual_energy hu hv hw hz2,residual_mass hv hw hz1] at hr
  have hm : pair t w.1 v.1 = ∑ i ∈ s, pair t v.1 (b i)^2 := by
    rw [hb.proj_pair v s hv.l2]
    exact Finset.sum_congr rfl fun i _ => by rw [pair_comm t (b i),sq]
  have hle : -a * pair t w.1 v.1 ≤ energy t U w v := by
    rw [hm,Finset.mul_sum,RealBasis.proj_energy hu he v s hv]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pair_comm t (b i),mul_left_comm _ (μ i),← sq]
    exact mul_le_mul_of_nonneg_right (hl i) (sq_nonneg _)
  rw [← hm,cellMass,← pair_self,← energy_self]
  linarith

def low : Finset ℤ := {0,1,-1}

def Bound (c : Cells) (δ : ℝ) := ∀ v, CellForm (some c.LStar) v →
  δ * cellMass (some c.LStar) v ≤ cellQ (some c.LStar) (liftLine c.lower) v +
    (δ+c.a) * ∑ j ∈ low, pair (some c.LStar) v.1 (c.harmonic j)^2

theorem bound {c : Cells} (hc : c.Lines) : ∃ δ, 0 < δ ∧ Bound c δ := by
  have ht := hc.LStar_pos
  have ha : c.a ≤ 2*(tau/c.LStar)^2 := by
    rw [show tau/c.LStar = c.kStar from (div_eq_iff ht.ne').mpr hc.critical_period.symm,
      hc.kStar_sq]
    linarith [hc.a_pos]
  let T := c.LStar
  have ht : 0 < T := ht
  obtain ⟨l,e,hl,_,h0,h2,he,_,h,_,htot⟩ := hc.lower_spectrum
  let δ := min c.a (l 2)
  refine ⟨δ,lt_min hc.a_pos h2,fun v hv => ?_⟩
  let b := fun r : ℕ × ℤ => tensor (e (r.1+1)) (Angle.q T r.2)
  let m := fun i => l (i+1)
  have hmodes (i : ℕ) := (h (i+1) (by omega)).1
  have hb (r : ℕ × ℤ) : StrongMode (some T) (liftLine c.lower) (bands T m r) (b r) :=
    (hmodes r.1).tensor_mode hc.lower_confines hc.2.1 ht r.2
  have hf : RealBasis (some T) b := by
    refine ⟨fun i => (hb i).l2,?_,?_,?_⟩
    · intro r
      unfold b
      rw [pair_tensor,spanZ,Angle.inner ht,ite_eq_left rfl,mul_one]
      simpa only [sq] using (h (r.1+1) (by omega)).2
    · rintro ⟨i,j⟩ ⟨k,u⟩ hne
      simp only [b,pair_tensor,spanZ,Angle.inner ht]
      split
      next hj =>
        have hn : i ≠ k := fun he => hne (Prod.ext he hj)
        have hl' : l (i+1) ≠ l (k+1) := hl.injOn.ne (show i+1 ∈ Ici 1 from Nat.succ_pos _)
          (show k+1 ∈ Ici 1 from Nat.succ_pos _) (by omega)
        rw [(hmodes i).orthogonal (hmodes k) hc.lower_confines hl',zero_mul]
      next => exact mul_zero _
    · intro v hv hv'
      refine tensor_complete ht (e := fun i => e (i+1)) (fun i => (hmodes i).2.1)
        (fun f hf hf' => htot f hf ?_) hv (fun i j => hv' (i,j))
      rintro (_|i) hi
      · omega
      · exact hf' i
  let s := low.image (fun j => ((0:ℕ),j))
  have heq : ∑ i ∈ s, pair (some T) v.1 (b i)^2 =
      ∑ j ∈ low, pair (some T) v.1 (c.harmonic j)^2 := by
    unfold s
    rw [Finset.sum_image (by intro i _ j _ h'; exact (Prod.mk.inj h').2)]
    simp [b,he,Cells.harmonic,T]
  rw [← heq]
  apply penalized hf hc.2.1.lift hb hv s
  · rintro ⟨i,k⟩
    have hi := hl.monotoneOn (by decide : 1 ∈ Ici (1:ℕ))
      (show i+1 ∈ Ici 1 from Nat.succ_pos i) (by omega)
    rw [h0] at hi
    exact hi.trans (le_add_of_nonneg_right (sq_nonneg _))
  rintro ⟨i,k⟩ hk
  change l (i+1) + (Angle.freq T k)^2 < δ at hk
  by_cases hi : i = 0
  · subst i
    rw [zero_add,h0] at hk
    have hs : k = 0 ∨ k = 1 ∨ k = -1 := by
      by_contra hn
      exact hk.not_ge ((min_le_left _ _).trans (high_band ha hn))
    exact Finset.mem_image.mpr ⟨k,by simpa [low] using hs,rfl⟩
  have hle : l 2 ≤ l (i+1) := hl.monotoneOn (by decide : 2 ∈ Ici (1:ℕ))
    (show i+1 ∈ Ici 1 from Nat.succ_pos i) (by omega)
  exact (hk.not_ge (((min_le_right _ _).trans hle).trans
    (le_add_of_nonneg_right (sq_nonneg _)))).elim


end Tangential.SmallGap

