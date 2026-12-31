module
public import Proofs.Small.Normal

/-! The first normal eigenvalue is at least -2.8. Every other
even eigenfunction has eigenvalue at least 3.4. Odd eigenfunctions
will be annihilated by spatial reflection. -/
public noncomputable section
namespace Tangential.Small
open Spectral PeriodLaw Galerkin MeasureTheory
variable {V : Line} {u v : Field} {a b : ℝ}

lemma mode_second (hv : IsUpper V)
    (hu : Domain V base u) (hw : Domain V base v)
    (hu' : linearized V (liftLine X₀) u = a • u)
    (hw' : linearized V (liftLine X₀) v = b • v)
    (hn : pair (some base) u u = 1) (hm : pair (some base) v v = 1)
    (ho : pair (some base) u v = 0) (hab : a < b) : 34/10 ≤ b := by
  obtain ⟨l,hl⟩ := second_bound hv
  by_contra! hb
  have he : l u ≠ 0 := by
    intro h
    have hh := hl _ hu h
    rw [N,massNorm_sq,hu',pair_smul_right,hn] at hh
    linarith only [hh,hb,hab]
  let t := -(l v) / l u
  have hz : l (v + t • u) = 0 := by
    rw [map_add,map_smul,smul_eq_mul,show t*l u = -l v from div_mul_cancel₀ _ he,add_neg_cancel]
  have h := hl _ (hw.add (hu.smul t)) hz
  have hvu : pair (some base) v u = 0 := (pair_comm ..).trans ho
  have h₁ := hw.mass
  have h₂ := hu.mass
  rw [linearized_add V _ hw.smooth (hu.smul t).smooth,linearized_smul,hw',hu',N,massNorm_sq,
    pair_comm _ (v+_) (b • v+_),pair_add (h₁.const_smul b) ((h₂.const_smul a).const_smul t)
      (h₁.add (h₂.const_smul t)),pair_smul,pair_smul,pair_smul,
    pair_add h₁ (h₂.const_smul t) (h₁.add (h₂.const_smul t)),pair_smul,
    pair_comm _ v (v+_),pair_comm _ u (v+_),
    pair_add h₁ (h₂.const_smul t) h₁,pair_add h₁ (h₂.const_smul t) h₂,
    pair_smul,pair_smul,hn,hm,ho,hvu] at h
  linarith only [h,hb,mul_le_mul_of_nonneg_left (hab.trans hb).le (sq_nonneg t)]

variable {l : ℕ → ℝ} {e : ℕ → Line}
  (hv : IsUpper V) (h : ModeList (V-X₀) l e)
include hv h

lemma ground_even : Function.Even (e 1) := by
  rcases parity hv (h.mode 1 le_rfl).1 with he | ho
  · exact he
  have hh := ho 0
  rw [neg_zero] at hh
  linarith [h.pos 0]

lemma normal_min (i : ℕ) (hi : 1 ≤ i) : -28/10 ≤ l i := by
  have ht := h.mode 1 le_rfl
  obtain ⟨ha,he⟩ := mode_axis hv ht.1 (ground_even hv h)
  have hh := first_bound hv ha
  rw [N,massNorm_sq,he,pair_smul_right,mode_unit base_pos ht.2,mul_one,mul_one] at hh
  exact hh.trans (h.inc.monotoneOn (show (1:ℕ) ∈ Set.Ici 1 from Nat.le_refl _) hi hi)

lemma normal_next {i : ℕ} (hi : 1 < i) (he : Function.Even (e i)) : 34/10 ≤ l i := by
  have h₀ := h.mode 1 le_rfl
  have h₁ := h.mode i hi.le
  obtain ⟨ha,ha'⟩ := mode_axis hv h₀.1 (ground_even hv h)
  obtain ⟨hb,hb'⟩ := mode_axis hv h₁.1 he
  have hl := h.inc (show (1:ℕ) ∈ Set.Ici 1 from Nat.le_refl _) hi.le hi
  refine mode_second hv ha hb ha' hb' (mode_unit base_pos h₀.2 _) (mode_unit base_pos h₁.2 _) ?_ hl
  rw [mode,mode,pair_tensor,h₀.1.orthogonal h₁.1 (confines hv) hl.ne,zero_mul]

lemma basis : RealBasis (some tau) (fun r : ℕ × ℤ => mode tau (e (r.1+1)) r.2) := by
  refine ⟨fun r => mode_mass hv tau_pos (h.mode (r.1+1) (by omega)).1 _,
    fun r => mode_unit tau_pos (h.mode (r.1+1) (by omega)).2 _,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨k,u⟩ hne
    simp only [mode,pair_tensor,spanZ,Angle.inner tau_pos]
    split
    next hj =>
      have hi : i ≠ k := fun he => hne (Prod.ext he hj)
      have hl := h.inc.injOn.ne (show i+1 ∈ Set.Ici 1 from Nat.succ_pos _)
        (show k+1 ∈ Set.Ici 1 from Nat.succ_pos _) (by omega)
      rw [(h.mode _ (Nat.succ_pos i)).1.orthogonal (h.mode _ (Nat.succ_pos k)).1
        (confines hv) hl,zero_mul]
    exact mul_zero _
  intro f hf hu
  refine tensor_complete tau_pos (e:=fun i => e (i+1)) (fun i => (h.mode _ (Nat.succ_pos i)).1.2.1)
    (fun g hg hg' => h.total g hg ?_) hf (fun i j => hu (i,j))
  rintro (_|i) hi
  · omega
  exact hg' i

end Tangential.Small
