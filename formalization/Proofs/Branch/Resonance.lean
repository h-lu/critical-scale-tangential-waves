module
public import Proofs.Graph.Jacobi
public import Proofs.Implicit.Regular

/-! The first tangential resonance at the lower line, on the full
cylinder. Both real Fourier modes are kept. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin MeasureTheory Rates
open scoped ContDiff
variable {c : Cells} {T : ℝ} {v : Field}

namespace Cells
def harmonic (c : Cells) (j : ℤ) := tensor c.φ (Angle.q c.LStar j)
lemma U_w₀ (c : Cells) : c.U (liftLine c.w₀) = liftLine c.lower := by
  ext p
  simp [U,liftLine,w₀]

namespace Lines
variable (hc : c.Lines)
include hc
lemma positive_line : PositiveCell c.upper (liftLine c.w₀) :=
  hc.deficit.lift hc.1.1.continuous

def bottom (T : ℝ) : D T := ⟨_,hc.positive_line.core hc.isUpper rfl⟩
lemma bottom_val (T : ℝ) : (hc.bottom T).val = liftLine c.w₀ := rfl

lemma harmonic_mode (j : ℤ) :
    StrongMode (some c.LStar) (liftLine c.lower) (-c.a+(Angle.freq c.LStar j)^2)
      (c.harmonic j) :=
  hc.lower_mode.1.tensor_mode hc.lower_confines hc.2.1 hc.LStar_pos j

lemma harmonic_core (j : ℤ) : Core c.LStar (c.harmonic j) := by
  have h := hc.harmonic_mode j
  refine ⟨h.allowed.2,fun n => ?_⟩
  induction n with
  | zero =>
    have hq := Angle.test hc.LStar_pos j
    obtain ⟨C,hC⟩ := periodic_bound hc.LStar_pos hq.1.continuous hq.2
    have hr : NormalBound (transverse (Angle.q c.LStar j)) :=
      NormalBound.bounded (hq.1.continuous.comp continuous_snd) (fun p => hC p.2)
    exact ⟨fun _ => ((hc.lower_mode.1.smooth hc.2.1).comp contDiff_fst).mul
      (hq.1.comp contDiff_snd), ((hc.lower_mode.1.decay hc.lower_confines).mul hr).2⟩
  | succ n ih =>
    apply Higher.next Rapid.gradient ih
    have hv : Higher Growth n (fun _ : Unit => liftLine c.lower) := by
      rw [← U_w₀]
      exact Higher.sub Growth.sub (Rates.upper Unit hc.isUpper n)
        (Higher.map (fun _ h => h.growth) (hc.positive_line.higher hc.isUpper n))
    have he : (fun _ : Unit => lap (c.harmonic j)) =
        ((fun (_ : Unit) (_ : Pt) => (2:ℝ)) * (fun (_ : Unit) => liftLine c.lower) -
          (fun (_ : Unit) (_ : Pt) => -c.a+(Angle.freq c.LStar j)^2)) *
            (fun (_ : Unit) => c.harmonic j) := by
      funext i p
      simp only [Pi.mul_apply,Pi.sub_apply]
      linarith only [h.eq p]
    rw [he]
    exact Higher.mul Rapid.add Growth.mul_rapid
      (Higher.sub Growth.sub (Higher.mul Growth.add Growth.mul (higher_const _ _ _) hv)
        (higher_const _ _ _)) ih

def harmonicD (j : ℤ) : D c.LStar := ⟨_,hc.harmonic_core j⟩

lemma freq_one : Angle.freq c.LStar 1 = c.kStar := by
  rw [Angle.freq,LStar,Int.cast_one,mul_one]
  field_simp [hc.kStar_pos.ne',tau_pos.ne']

lemma harmonic_resonant {j : ℤ} (hj : j = 1 ∨ j = -1) :
    (Angle.freq c.LStar j)^2 = c.a := by
  have h : (Angle.freq c.LStar 1)^2 = c.a := by
    rw [hc.freq_one,kStar,Real.sq_sqrt hc.a_pos.le]
  rcases hj with rfl|rfl
  · exact h
  simpa [Angle.freq,neg_div] using h

lemma harmonic_kernel {j : ℤ} (hj : j = 1 ∨ j = -1) :
    CellKernel (some c.LStar) (liftLine c.lower) (c.harmonic j) := by
  simpa only [hc.harmonic_resonant hj,neg_add_cancel,zero_div,sub_zero] using (hc.harmonic_mode j).kernel

lemma harmonic_pair (i j : ℤ) : pair (some c.LStar) (c.harmonic i) (c.harmonic j) =
    if i = j then 1 else 0 := by
  rw [harmonic,harmonic,pair_tensor,spanZ,Angle.inner hc.LStar_pos]
  have h := hc.lower_mode.2.1
  simp only [sq] at h
  rw [h,one_mul]

lemma harmonic_zero (hv : CellKernel (some c.LStar) (liftLine c.lower) v)
    (h₁ : pair (some c.LStar) v (c.harmonic 1) = 0)
    (h₂ : pair (some c.LStar) v (c.harmonic (-1)) = 0) : v = 0 := by
  obtain ⟨l,b,h0,hp,hh,hb,he⟩ :=
    hc.lower_spectrum.cylinder hc.2.1 hc.lower_confines hc.LStar_pos
  refine hv.2.1.eq_zero hv.1.continuous (hb.total v hv.2.2.1 ?_)
  rintro ⟨i,j⟩
  by_cases hd : bands c.LStar l (i,j) = 0
  · have hi : i = 0 := bands_base hp le_rfl hd.le
    subst i
    have hr := hc.resonant_labels hc.LStar_pos 1 le_rfl (by simp)
    have hj : j ∈ {j : ℤ | -c.a+(tau*j/c.LStar)^2 = 0} := by
      simpa only [bands,h0,Angle.freq,Set.mem_ofPred_eq] using hd
    rw [hr] at hj
    rw [hh]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Nat.cast_one] at hj
    rcases hj with rfl|rfl
    · exact h₁
    · exact h₂
  exact CellKernel.orthogonal (a:=0) (by simpa using hv) (he (i,j)) hd

end Lines
end Cells
end Tangential

