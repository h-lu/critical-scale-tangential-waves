module
public import Proofs.Spectral.Read

/-! The same two queries apply to the normal tests and to the
centers of the regular panels. The scale d in each query multiplies
the actual potential or its square before moment extraction. -/
@[expose] public noncomputable section
namespace Tangential.Spectral
open Certificate
variable {g : Grid} {l : Table}

def Shape (g : Grid) (l : Table) := 32 ≤ g.m ∧ l.length ≤ g.n+1
def center (g : Grid) (l : Table) : Field := fun p => eval g.m l unit p / Certificate.D
def full (g : Grid) (l : Table) : Field := fun p => 2*Upper.val p.1-2*center g l p
def part (g : Grid) (l : Table) : Field := Grid.flat + ((-2:ℤ):ℝ) • eval g.m l unit
def termX : Field := fun _ => ((9*Certificate.D:ℤ):ℝ)

lemma full_cont (g : Grid) (l : Table) : Continuous (full g l) := by
  have hv : Continuous Upper.val := continuous_iff_continuousAt.mpr fun x =>
    (Upper.val_D x).continuousAt
  have hm : Modes (eval g.m l unit) (eval g.m l normal) (eval g.m l angle) :=
    chunk_modes g.m 0 l
  exact (continuous_const.mul (hv.comp continuous_fst)).sub
    (continuous_const.mul (hm.smooth.continuous.div_const _))

lemma full_mirror (g : Grid) (l : Table) : mirror (full g l) := by
  have hm : Modes (eval g.m l unit) (eval g.m l normal) (eval g.m l angle) :=
    chunk_modes g.m 0 l
  intro x z
  rw [full,full,center,center,mirror.of_even hm.per hm.axial x z]

lemma Shape.linear_enc (h : Shape g l) :
    Enc bits (stride g) (origin g) g.m (linear g l) (part g l) := by
  have ha := ((eval_enc bits (stride g) 32 0 Upper.data unit (by decide)).times 2).pad
    (origin g-32) (g.m-32)
  have hn : 32 ≤ origin g := h.1.trans (Nat.le_add_right _ _)
  rw [Nat.mul_zero,Nat.add_zero,Nat.add_sub_of_le hn,Nat.add_sub_of_le h.1] at ha
  have he := ha.add (Enc.const bits (stride g) (origin g) g.m (9*Certificate.D))
  rw [Int.cast_ofNat] at he
  exact he.add ((eval_enc bits (stride g) g.m g.n l unit h.2).times (-2))

lemma power_enc (g : Grid) :
    Enc bits (stride g) (origin g) g.m (power g) termX := Enc.const bits (stride g) (origin g) g.m (9*Certificate.D)

lemma full_eq (g : Grid) (l : Table) :
    powField 0 (part g l)+powField 1 termX = (Certificate.D:ℝ) • full g l := by
  ext p
  have he := Grid.flat_eq p
  simp only [powField,part,Pi.add_apply,Pi.smul_apply,smul_eq_mul,termX,full,center,
    Int.cast_neg,Int.cast_mul,Int.cast_ofNat,D_cast] at he ⊢
  norm_num
  linarith only [he]

lemma squared_eq (g : Grid) (l : Table) :
    powField 0 (part g l*part g l) +
      powField 1 (((2:ℤ):ℝ) • (part g l*termX)) + powField 2 (termX*termX) =
      ((Certificate.D*Certificate.D:ℤ):ℝ) • (full g l * full g l) := by
  rw [Int.cast_mul,show ((Certificate.D:ℝ)*Certificate.D) • (full g l * full g l) =
    ((Certificate.D:ℝ) • full g l) * ((Certificate.D:ℝ) • full g l) by
      ext; simp only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul]; ring,
    ← full_eq]
  ext p
  simp only [powField,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Int.cast_ofNat]
  norm_num
  ring

lemma Shape.accurate (h : Shape g l) (ha : admissible g l = true) :
    Accurate (first g l) (Rect.profile (center g l)) ∧
    Accurate (second g l) (Rect.profile (center g l)*Rect.profile (center g l)) := by
  simp only [admissible,Bool.and_eq_true] at ha
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := ha
  have e := h.linear_enc
  have a := power_enc g
  have c := full_cont g l
  have m := full_mirror g l
  constructor
  · intro i hi j
    have hq := (term e h₀ hi j).add (term a h₁ hi j)
      (pow_continuous e.continuous 0) (pow_continuous a.continuous 1)
    rw [full_eq] at hq
    refine Close.get (p:=(first g l).row j) (show 0 < Certificate.D by decide)
      (by norm_num : (10000000000:ℝ)+10000000000 ≤ 30000000000) ?_ c m
    have he (n : ℕ) : extract (window 0 n) i = 0 := by
      rw [extract_window _ _ hi]
      exact (Carries.zero _ _).read (by rw [mul_zero]; exact digits_pos ..)
    unfold Slice.raw
    simp only [Query.row,first,he,add_zero]
    exact hq
  intro i hi j
  have ef := e.mul e
  have ef' := (e.mul a).times 2
  have ee := a.mul a
  have hh := (term ef h₂ hi j).add (term ef' h₃ hi j)
    (pow_continuous ef.continuous 0) (pow_continuous ef'.continuous 1)
  have hq := hh.add (term ee h₄ hi j)
    ((pow_continuous ef.continuous 0).add (pow_continuous ef'.continuous 1))
    (pow_continuous ee.continuous 2)
  rw [squared_eq] at hq
  exact Close.get (p:=(second g l).row j) (show 0 < Certificate.D*Certificate.D by decide)
    (by norm_num : (10000000000:ℝ)+10000000000+10000000000 ≤ 30000000000)
    hq (c.mul c) (m.mul m)

end Tangential.Spectral
