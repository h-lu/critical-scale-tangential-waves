module
public import Proofs.PhaseBound.Algebra

/-! Polynomial orders in the small parameter and signed exponential rates in the normal coordinate. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {E : Type} {D : Domain E} {f g : ℝ → E → ℝ}
  {a b t r : ℝ} {m n k : ℕ}

def weight (D : Domain E) (n : ℕ) (a t : ℝ) (x : E) :=
  exp (a * |D.normal x|) * t^n

lemma weight_pos (D : Domain E) (n : ℕ) (a : ℝ) (ht : 0 < t) (x : E) :
    0 < weight D n a t x := mul_pos (exp_pos _) (pow_pos ht _)

def Rate (D : Domain E) (n : ℕ) (a : ℝ) (f : ℝ → E → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ D.set t, |f t x| ≤ C * weight D n a t x

def Growth (D : Domain E) (n : ℕ) (f : ℝ → E → ℝ) :=
  ∃ a, 0 ≤ a ∧ Rate D n a f

def Decay (D : Domain E) (n : ℕ) (f : ℝ → E → ℝ) := ∀ a, Rate D n a f

lemma Rate.mono (h : Rate D n a f) (hm : m ≤ n) (hb : a ≤ b) : Rate D m b f := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,Wall.Jet.small_one] with t hf ht x hx
  refine (hf x hx).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (abs_nonneg _)))
    (pow_le_pow_of_le_one ht.1.le ht.2 hm) (pow_nonneg ht.1.le _) (exp_pos _).le

lemma Rate.add (h : Rate D n a f) (l : Rate D n a g) : Rate D n a (f+g) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨B,hB,l⟩ := l
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [h,l] with t hf hg x hx
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add (hf x hx) (hg x hx))

lemma Rate.neg (h : Rate D n a f) : Rate D n a (-f) := by simpa [Rate] using h

lemma Rate.mul (h : Rate D n a f) (l : Rate D m b g) : Rate D (n+m) (a+b) (f*g) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨B,hB,l⟩ := l
  refine ⟨C*B,by positivity,?_⟩
  filter_upwards [h,l] with t hf hg x hx
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul]
  refine (mul_le_mul (hf x hx) (hg x hx) (abs_nonneg _) (le_trans (abs_nonneg _) (hf x hx))).trans_eq ?_
  simp only [weight,add_mul,exp_add,pow_add]
  ring

lemma Growth.add (h : Growth D n f) (l : Growth D n g) : Growth D n (f+g) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,_,l⟩ := l
  exact ⟨max a b,ha.trans (le_max_left ..),
    (h.mono le_rfl (le_max_left ..)).add (l.mono le_rfl (le_max_right ..))⟩

lemma Growth.mul (h : Growth D n f) (l : Growth D m g) : Growth D (n+m) (f*g) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,l⟩ := l
  exact ⟨_,add_nonneg ha hb,h.mul l⟩

lemma Growth.times (h : Growth D n f) (l : Decay D m g) : Decay D (n+m) (f*g) := by
  obtain ⟨a,_,h⟩ := h
  exact fun b => (h.mul (l (b-a))).mono le_rfl (by linarith)

lemma Decay.grow (h : Decay D n f) : Growth D n f := ⟨0,le_rfl,h 0⟩

variable [NormedAddCommGroup E]

instance rateClosed : Closed D (Rate D n a) where
  zero := by
    refine ⟨1,one_pos,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht x _
    simpa using (weight_pos D n a ht x).le
  plus := Rate.add
  minus h k := by rw [sub_eq_add_neg]; exact h.add k.neg
  congr h he := by
    obtain ⟨C,hC,h⟩ := h
    refine ⟨C,hC,?_⟩
    filter_upwards [h,he] with t ht hh x hx
    rw [← (hh x hx).eq_of_nhds]
    exact ht x hx

instance growthClosed : Closed D (Growth D n) where
  zero := ⟨0,le_rfl,(rateClosed (D:=D)).zero⟩
  plus := Growth.add
  minus h k := by
    obtain ⟨a,ha,k⟩ := k
    rw [sub_eq_add_neg]
    exact h.add ⟨a,ha,k.neg⟩
  congr h he := by
    obtain ⟨a,ha,h⟩ := h
    exact ⟨a,ha,Closed.congr h he⟩

instance decayClosed : Closed D (Decay D n) where
  zero _ := (rateClosed (D:=D)).zero
  plus h l a := (h a).add (l a)
  minus h l a := (rateClosed (D:=D)).minus (h a) (l a)
  congr h he a := Closed.congr (h a) he

end Tangential.PhaseBound
