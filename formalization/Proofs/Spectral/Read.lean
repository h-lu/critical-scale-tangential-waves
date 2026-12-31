module
public import Proofs.Spectral.Reflect

/-! Projection errors are measured in units 10⁻¹⁴. Integer division
is toward minus infinity. The estimate includes negative moments. -/
@[expose] public noncomputable section
namespace Tangential.Spectral
open Certificate
variable {f g : Field} {s m n r i j : ℕ} {p : Slice} {d v w : ℤ}

def Close (d : ℤ) (i j : ℕ) (C : ℝ) (f : Field) (v : ℤ) :=
  |(M:ℝ)*avg (wave f i j) - v| ≤ C * (d:ℝ)

def Accurate (q : Query) (f : Field) :=
  ∀ i ≤ 24, ∀ j, |(quant:ℝ)*Rect.M f (Rect.e (i,j)) - (q.row j).get i| ≤ 2

lemma Close.add {A B : ℝ} (h : Close d i j A f v) (k : Close d i j B g w)
    (hf : Continuous f) (hg : Continuous g) :
    Close d i j (A+B) (f+g) (v+w) := by
  have he : wave (f+g) i j = wave f i j + wave g i j := by
    ext; simp only [wave,Pi.add_apply,mul_add]
  unfold Close at *
  rw [he,avg_add (wave_continuous hf ..) (wave_continuous hg ..),Int.cast_add,mul_add,
    add_sub_add_comm,add_mul]
  exact (abs_add_le ..).trans (add_le_add h k)

lemma read_error {x : ℝ} {C : ℝ} (hd : 0 < d) (hc : C ≤ 30000000000)
    (h : |(M:ℝ)*((d:ℝ)*x) - v| ≤ C * (d:ℝ)) :
    |(quant:ℝ)*x - ((quant*v/(M*d):ℤ):ℝ)| ≤ 2 := by
  have hm : 0 < M*d := mul_pos (by decide) hd
  have hh := (Int.ediv_eq_iff_of_pos hm).mp (rfl : quant*v/(M*d) = _)
  let t := quant*v/(M*d)
  change t * (M*d) ≤ _ ∧ _ < t * (M*d) + _ at hh
  obtain ⟨h₁,h₂⟩ := hh
  rify at h₁ h₂ hm hd
  have he := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right hc hd.le))
  change |(quant:ℝ)*x - (t:ℝ)| ≤ 2
  apply le_of_mul_le_mul_right _ hm
  rw [← abs_of_pos hm,← abs_mul,abs_of_pos hm,abs_le]
  simp only [M,quant] at h₁ h₂ he ⊢
  push_cast at h₁ h₂ he ⊢
  constructor <;> linarith only [hd,h₁,h₂,he.1,he.2]

lemma Close.get {A : ℝ} (hd : 0 < p.d) (hc : A ≤ 30000000000)
    (h : Close p.d i j A ((p.d:ℝ) • f) (p.raw i))
    (hf : Continuous f) (hm : mirror f) :
    |(quant:ℝ)*Rect.M (onSquare f) (Rect.e (i,j)) - p.get i| ≤ 2 := by
  apply read_error hd hc
  unfold Close at h
  rw [show wave ((p.d:ℝ) • f) i j = fun x => (p.d:ℝ)*wave f i j x by
    ext x; simp only [wave,Pi.smul_apply,smul_eq_mul]; ring,
    avg_const,avg_onSquare hf hm] at h
  exact h

lemma term {u : Tape} (h : Enc bits s n m u f) (hv : sound s m r u d = true)
    (hi : i ≤ 24) (j : ℕ) :
    Close d i j 10000000000 (powField r f)
      (extract (window (productCode s m r u) (n+(m+24)+s*j)) i) :=
  shift_avg h hv hi j

end Tangential.Spectral
