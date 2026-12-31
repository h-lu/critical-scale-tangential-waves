module
public import Proofs.Frozen.Transform

/-! At the lower line, uniqueness from two Gaussian section data
leaves just the first cosine and sine on the entire plane. -/
@[expose] public noncomputable section
namespace Tangential.Frozen
open Set Data Real
variable {c : Cells} {v : Field}
def X (c : Cells) : Field := fun p => c.φ p.1 * cos (c.kStar*p.2)
def Y (c : Cells) : Field := fun p => c.φ p.1 * sin (c.kStar*p.2)

variable (hc : c.Lines)
include hc

lemma cos_field : BoundedJacobi (c.U (liftLine c.w₀)) (X c) := by
  have hk := hc.harmonic_kernel (j:=1) (.inl rfl)
  rw [← c.U_w₀] at hk
  have hs := (BoundedJacobi.of_kernel hc hc.positive_line hk).smul (sqrt (c.LStar/2))
  have h := hc.LStar_pos
  have he : sqrt (c.LStar/2) • c.harmonic 1 = X c := by
    ext p
    simp only [Pi.smul_apply,smul_eq_mul,Cells.harmonic,tensor,Angle.q,Angle.raw,Angle.c,
      Angle.scale,ite_eq_left (by decide : (0:ℤ) ≤ 1),ite_eq_right (by decide : (1:ℤ) ≠ 0),
      hc.freq_one,X]
    field_simp
  rwa [he] at hs

lemma sin_field : BoundedJacobi (c.U (liftLine c.w₀)) (Y c) := by
  have hk := hc.harmonic_kernel (j:=-1) (.inr rfl)
  rw [← c.U_w₀] at hk
  have hs := (BoundedJacobi.of_kernel hc hc.positive_line hk).smul (-sqrt (c.LStar/2))
  have h := hc.LStar_pos
  have hf : Angle.freq c.LStar (-1) = -c.kStar := by
    simpa [Angle.freq,neg_div] using congrArg Neg.neg hc.freq_one
  have he : -sqrt (c.LStar/2) • c.harmonic (-1) = Y c := by
    ext p
    simp only [Pi.smul_apply,smul_eq_mul,Cells.harmonic,tensor,Angle.q,Angle.raw,Angle.s,
      Angle.scale,ite_eq_right (by decide : ¬(0:ℤ) ≤ -1),ite_eq_right (by decide : (-1:ℤ) ≠ 0),
      hf,neg_mul,sin_neg,Y]
    field_simp
  rwa [he] at hs

lemma x_ne : observe (c.normalized (X c)) 0 ≠ 0 := by
  intro hn
  have he : EvenZ (X c) := by intro s z; simp [X]
  have h0 := hc.slow_even hc.positive_line (cos_field hc).slow he
    (by rw [Cells.signal,zero_mul,average_eq,hn,mul_zero])
  exact (hc.phi_pos 0).ne' (by simpa [X] using congrFun h0 (0,0))

lemma y_ne : observe (dy (c.normalized (Y c))) 0 ≠ 0 := by
  intro hn
  have h0 := hc.slow_zero hc.positive_line (sin_field hc).slow (by intro s; simp [Y]) hn
  have hz := congrFun h0 (0,(π/2)/c.kStar)
  simp only [Y,mul_div_cancel₀ _ hc.kStar_pos.ne',sin_pi_div_two,mul_one,Pi.zero_apply] at hz
  exact (hc.phi_pos 0).ne' hz

lemma line_span (hv : SlowJacobi (c.U (liftLine c.w₀)) v) :
    ∃ a b : ℝ, v = a • X c + b • Y c := by
  have hx := (cos_field hc).slow
  have hy := (sin_field hc).slow
  let a := observe (c.normalized v) 0 / observe (c.normalized (X c)) 0
  let w := v - a • X c
  have hw : SlowJacobi (c.U (liftLine c.w₀)) w := hv.sub (hx.smul _)
  let b := observe (dy (c.normalized w)) 0 / observe (dy (c.normalized (Y c))) 0
  have hu : observe (c.normalized w) 0 = 0 := by
    have he := congrArg Prod.fst (hc.slow_data_sub hc.positive_line hv hx a)
    simpa only [w,data_eq,Prod.fst_sub,Prod.smul_fst,smul_eq_mul,a,
      div_mul_cancel₀ _ (x_ne hc),sub_self] using he
  have hz : observe (c.normalized (Y c)) 0 = 0 := by
    simp [observe,dot,row,Cells.normalized,Y]
  have he : w - b • Y c = 0 := by
    apply hc.slow_unique hc.positive_line (hw.sub (hy.smul _))
    rw [hc.slow_data_sub hc.positive_line hw hy]
    simp [data_eq,hu,hz,b,div_mul_cancel₀ _ (y_ne hc)]
  exact ⟨a,b,by rw [add_comm]; exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp he)⟩

end Tangential.Frozen
