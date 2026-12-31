module
public import Proofs.Cubic.Bound

/-! The constant and second cosine components of the square of a
mass-normalized resonant mode. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Galerkin
open scoped ContDiff
variable {c : Cells} {T : ℝ} {p q u v : Line}

def overtone (T : ℝ) (p q : Line) : Field :=
  T⁻¹ • (tensor p (Angle.c T 0) + tensor q (Angle.c T 2))

namespace overtone

lemma smooth (T : ℝ) (hp : ContDiff ℝ 2 p) (j : ℤ) :
    ContDiff ℝ 2 (tensor p (Angle.c T j)) :=
  (hp.comp contDiff_fst).mul (((Angle.c_smooth (T:=T) j).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp contDiff_snd)

lemma reg (T : ℝ) (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q) :
    ContDiff ℝ 2 (overtone T p q) :=
  ((smooth T hp 0).add (smooth T hq 2)).const_smul T⁻¹

lemma allowed (ht : 0 < T) (p q : Line) : Allowed (some T) (overtone T p q) := by
  have h (f : Line) (j : ℤ) : Allowed (some T) (tensor f (Angle.c T j)) :=
    ⟨ht,funext fun x => congrArg (f x.1 * ·) (Angle.c_period ht j x.2)⟩
  exact ((h p 0).add (h q 2)).smul _

lemma l2_cos (T : ℝ) (hp : MemLp p 2) (j : ℤ) :
    L2Cell (some T) (tensor p (Angle.c T j)) :=
  tensor_l2 hp (Angle.localL2 (Angle.c_smooth _).continuous)
lemma l2 (T : ℝ) (hp : MemLp p 2) (hq : MemLp q 2) :
    L2Cell (some T) (overtone T p q) :=
  ((l2_cos T hp 0).add (l2_cos T hq 2)).const_smul _

lemma inner (ht : 0 < T) (hp : MemLp p 2) (hq : MemLp q 2)
    (hu : MemLp u 2) (hv : MemLp v 2) :
    pair (some T) (overtone T p q) (overtone T u v) =
    ((∫ s, p s*u s) + (∫ s, q s*v s)/2)/T := by
  have hp' := l2_cos T hp 0
  have hq' := l2_cos T hq 2
  have hu' := l2_cos T hu 0
  have hv' := l2_cos T hv 2
  rw [overtone,overtone,pair_smul,pair_smul_right,pair_add hp' hq' (hu'.add hv'),
    pair_comm,pair_add hu' hv' hp',pair_comm _ _ (tensor u _ + _),pair_add hu' hv' hq']
  simp only [pair_tensor,spanZ,Angle.cc ht]
  norm_num
  simp only [mul_comm (u _) (p _),mul_comm (v _) (q _)]
  field_simp

lemma perp (hc : c.Lines) (hp : MemLp p 2) (hq : MemLp q 2)
    {j : ℤ} (hj : j = 1 ∨ j = -1) :
    pair (some c.LStar) (overtone c.LStar p q) (c.harmonic j) = 0 := by
  have ht := hc.LStar_pos
  rw [overtone,pair_smul,pair_add (l2_cos _ hp _) (l2_cos _ hq _) (hc.harmonic_core j).l2,
    Cells.harmonic,pair_tensor,pair_tensor,spanZ]
  have h (i : ℤ) (hi : i = 0 ∨ i = 2) :
      (∫ z in Set.Ioo 0 c.LStar, Angle.c c.LStar i z * Angle.q c.LStar j z) = 0 := by
    simp only [Angle.q,← mul_div_assoc,integral_div]
    rw [← show Angle.raw c.LStar i = Angle.c c.LStar i by rw [Angle.raw,ite_eq_left (by omega)],
      Angle.off ht i j (by omega),zero_div]
  rw [h _ (Or.inl rfl),h _ (Or.inr rfl)]
  ring

lemma cos_two (hc : c.Lines) (z : ℝ) : Angle.c c.LStar 2 z = Real.cos (2*(c.kStar*z)) := by
  rw [Angle.c,show (2:ℤ) = 1+1 by decide,Angle.add_freq,hc.freq_one]
  congr 1
  ring

lemma forcing (hc : c.Lines) :
    c.harmonic 1 * c.harmonic 1 =
    overtone c.LStar (fun s => c.φ s^2) (fun s => c.φ s^2) := by
  have ht := hc.LStar_pos
  have hs := Angle.positive ht 1
  have he : Angle.scale c.LStar 1 ^ 2 = c.LStar/2 := by
    rw [Angle.scale,ite_eq_right (by decide),Real.sq_sqrt (by positivity)]
  ext x
  simp only [Cells.harmonic,tensor,Pi.mul_apply,overtone,Pi.smul_apply,smul_eq_mul,Pi.add_apply,
    Angle.q,Angle.raw,ite_eq_left (by decide : (0:ℤ) ≤ 1),cos_two hc,Real.cos_two_mul,
    show Angle.c c.LStar 0 x.2 = 1 by simp [Angle.c,Angle.freq],
    show Angle.c c.LStar 1 x.2 = Real.cos (c.kStar*x.2) by rw [Angle.c,hc.freq_one]]
  field_simp
  rw [he]
  ring

end overtone
end Tangential
