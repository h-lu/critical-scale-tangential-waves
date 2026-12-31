module
public import Proofs.Pulse.Vanish

/-! Joint estimates. A solution decaying at infinity has one positive
tangential exponential rate and every normal exponential rate. Rates may
decrease as the number of derivatives increases. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Set
open scoped ContDiff
namespace Rates

variable {ι : Type*} {F G : ι → Field}

def Joint (F : ι → Field) := Rapid F ∧
  ∃ b : ℝ, 0 < b ∧ Bound (-b) (fun i => swapField (F i))

lemma Joint.add (h : Joint F) (k : Joint G) : Joint (F+G) := by
  obtain ⟨a,ha,ha'⟩ := h.2
  obtain ⟨b,hb,hb'⟩ := k.2
  exact ⟨h.1.add k.1,min a b,lt_min ha hb,
    (ha'.mono (neg_le_neg (min_le_left _ _))).add (hb'.mono (neg_le_neg (min_le_right _ _)))⟩

lemma Joint.times (hf : Growth F) (hg : Joint G) : Joint (F*G) := by
  obtain ⟨b,hb,hb'⟩ := hg.2
  obtain ⟨C,hC,hc⟩ := hb'
  have h := (hf.mul hf).mul_rapid hg.1
  obtain ⟨D,hD,hd⟩ := (h 1 one_pos).mono (show -(1:ℝ) ≤ 0 by norm_num)
  refine ⟨hf.mul_rapid hg.1,b/2,half_pos hb,Real.sqrt (D*C),by positivity,fun i x => ?_⟩
  have h1 : |F i (x.2,x.1) * F i (x.2,x.1) * G i (x.2,x.1)| ≤ D := by
    simpa using hd i (x.2,x.1)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← Real.exp_nat_mul]
  simp only [Nat.cast_ofNat]
  rw [show 2*(-(b/2)*|x.1|) = -b*|x.1| by ring,mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul h1 (hc i x) (abs_nonneg _) hD.le)
  simp only [swapField,Pi.mul_apply,abs_mul]
  ring

lemma Joint.gradient (hf : Joint F) (hl : Joint (fun i => lap (F i)))
    (hc : ∀ i, ContDiff ℝ ∞ (F i)) :
    Joint (fun i => dx (F i)) ∧ Joint (fun i => dy (F i)) := by
  have hd := hf.1.gradient hl.1 hc
  obtain ⟨a,ha,ha'⟩ := hf.2
  obtain ⟨b,hb,hb'⟩ := hl.2
  have he (i) : swapField (lap (F i)) = lap (swapField (F i)) :=
    funext fun x => (lap_swap _ x).symm
  simp_rw [he] at hb'
  have h := (ha'.mono (neg_le_neg (min_le_left a b))).gradient
    (hb'.mono (neg_le_neg (min_le_right _ _))) (fun i => smooth_swap (hc i))
  simp only [dx_swap,dy_swap] at h
  exact ⟨⟨hd.1,_,lt_min ha hb,h.2⟩,⟨hd.2,_,lt_min ha hb,h.1⟩⟩

lemma Joint.localized (h : Joint F) (i : ι) (hc : Continuous (F i)) :
    Localized none (F i) := by
  obtain ⟨a,ha,C,hC,hc'⟩ := h.2
  refine ⟨⟨hc,?_⟩,fun b hb => ?_⟩
  · obtain ⟨r,hr,D,hD,hd⟩ := h.1.growth
    exact ⟨r,hr,D,hD,fun _ => hd i⟩
  obtain ⟨D,hD,hd⟩ := h.1 (2*b) (by positivity)
  refine ⟨fun y => Real.sqrt (D*C)*Real.exp (-(a/2)*|y|),
    ((exp_abs_int (half_pos ha)).const_mul _).integrableOn,fun x => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← Real.exp_nat_mul,← Real.exp_nat_mul]
  simp only [Nat.cast_ofNat]
  rw [show 2*(-b*|x.1|) = -(2*b)*|x.1| by ring,show 2*(-(a/2)*|x.2|) = -a*|x.2| by ring]
  have he := mul_le_mul (hd i x) (hc' i (x.2,x.1)) (abs_nonneg _) (by positivity)
  change |F i x| * |F i x| ≤ D * _ * (C * Real.exp (-a*|x.2|)) at he
  rw [← sq] at he
  exact he.trans_eq (by ring)

end Rates

variable {V : Line} {W : Field}
lemma PositiveCell.joint (h : PositiveCell V W) (hV : IsUpper V) (hd : Decays W) :
    Rates.Joint (fun _ : Unit => W) := by
  obtain ⟨R,hR⟩ := hd _ (hV.pos 0)
  obtain ⟨B,hB⟩ := h.2.1
  have hp := (abs_pos.mpr (h.2.2 0).ne').trans_le (hB 0 trivial)
  have hm : ∀ x, swapField W x ≤ B := fun _ => (le_abs_self _).trans (hB _ trivial)
  have he (x : Pt) (hx : R < |x.1|) :
      (Real.sqrt (V 0))^2 * swapField W x ≤ lap (swapField W) x := by
    rw [Real.sq_sqrt (hV.pos 0).le,lap_swap,swapField]
    have hh : W (x.2,x.1) < V 0 := lt_of_le_of_lt (le_abs_self _)
      (hR _ (hx.le.trans (snd_le_mag (x.2,x.1))))
    have hg : V 0 ≤ 2*V x.2 - W (x.2,x.1) := by linarith [hV.minimum x.2]
    linarith [h.1.2 (x.2,x.1),mul_le_mul_of_nonneg_right hg (h.2.2 (x.2,x.1)).le]
  have hs := Real.sqrt_pos.mpr (hV.pos 0)
  have hh := exponential_comparison (smooth_swap h.1.1) hp hs hm he
  exact ⟨(h.higher hV 0).base.2,_,hs,_,mul_pos hp (Real.exp_pos _),
    fun _ x => by rw [abs_of_pos (show 0 < swapField W x from h.2.2 _)]; exact hh x⟩

theorem PositiveCell.joint_higher (h : PositiveCell V W) (hV : IsUpper V) (hd : Decays W)
    (n : ℕ) : Rates.Higher Rates.Joint n (fun _ : Unit => W) := by
  induction n with
  | zero => exact ⟨fun _ => h.smooth hV,h.joint hV hd⟩
  | succ n ih =>
    apply Rates.Higher.next Rates.Joint.gradient ih
    have he : (fun _ : Unit => lap W) =
        ((fun (_ : Unit) (_ : Pt) => (2:ℝ)) * (fun _ => liftLine V) - (fun _ => W)) *
          (fun _ => W) := by
      funext i x
      simp only [Pi.mul_apply,Pi.sub_apply,liftLine]
      nlinarith [h.1.2 x]
    rw [he]
    exact Rates.Higher.mul Rates.Joint.add Rates.Joint.times
      (Rates.Higher.sub Rates.Growth.sub (Rates.Higher.mul Rates.Growth.add Rates.Growth.mul
        (Rates.higher_const _ 2 n) (Rates.upper _ hV n))
        (Rates.Higher.map (fun _ hh => hh.1.growth) ih)) ih

end Tangential

