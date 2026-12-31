module
public import Proofs.Tail.Total

/-! The rescaled value and tangential acceleration at the trough.
Both converge to explicit multiples of the same normal mode. -/
@[expose] public noncomputable section
namespace Tangential.Tail
open Set Filter MeasureTheory Rates Real
open scoped Topology
variable {c : Cells} {W : Field} {φ : Line} {a t ν : ℝ}

def trace (c : Cells) (t : ℝ) (W : Field) : Line := fun s => amp c t*W (s,t/2)

lemma trace_proj (φ : Line) (c : Cells) (t : ℝ) (W : Field) :
    (∫ s, trace c t W s*φ s) = amp c t * proj φ W (t/2) := by
  simp only [trace,mul_assoc,integral_const_mul,proj]

lemma regular {ι : Type*} {F : ι → Field} {b : ℝ} (h : Higher (Tilted b) 1 F) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ i, Regular C D (fun s => F i (s,0)) := by
  obtain ⟨C,hC,hc⟩ := h.base.2 1 one_pos
  obtain ⟨D,hD,hd⟩ := h.2.1.base.2 1 one_pos
  refine ⟨C,D,hC,hD,fun i => ⟨(h.base.1 i).continuous.comp
    (continuous_id.prodMk continuous_const),fun s => ?_,?_⟩⟩
  · simpa only [abs_zero,mul_zero,add_zero] using hc i (s,0)
  refine line_dist_le (g:=fun s => F i (s,0)) (h:=fun s => dx (F i) (s,0))
    (fun s => slice_x (h.diff i) (s,0)) (fun s => ?_)
  apply le_trans _ (unweight hD s)
  simpa only [abs_zero,mul_zero,add_zero] using hd i (s,0)

variable {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {G : α → Field} {T : α → ℝ}
variable (hc : c.Lines) (hq : c.PulseStatement)
variable (hG : ∀ᶠ i in l, Wave c.upper (G i) (T i)) (ht : Tendsto T l atTop)
include hc hq hG ht

lemma trace_bounds :
    ∃ C D B E : ℝ, 0 < C ∧ 0 < D ∧ 0 < B ∧ 0 < E ∧ ∀ᶠ i in l,
      Regular C D (trace c (T i) (G i)) ∧ Regular B E (trace c (T i) (dy (dy (G i)))) := by
  let A := 2*c.CQ+1
  have ha : 0 < A := by have := CQ_pos hc hq; unfold A; positivity
  let I := {i // Wave c.upper (G i) (T i) ∧ amp c (T i)*proj c.φplus (G i) (T i/2) ≤ A}
  have hh := shifted_higher hc ha (T:=fun i : I => T i.val) (W:=fun i => G i.val)
    (fun i => i.property.1) (fun i => i.property.2) 3
  obtain ⟨C,D,hC,hD,hd⟩ := regular hh.1.1
  obtain ⟨B,E,hB,hE,he⟩ := regular hh.2.2.2.2
  refine ⟨C,D,B,E,hC,hD,hB,hE,?_⟩
  filter_upwards [hG,(first_mode hc hq hG ht).eventually (ge_mem_nhds
    (show 2*c.CQ < A from lt_add_one _))] with i hw hi
  have h₁ := hd ⟨i,hw,hi⟩
  have h₂ := he ⟨i,hw,hi⟩
  simp only [shifted,dy_smul,dy_shift (hw.1.1.1.differentiable (by decide)),
    dy_shift (diff_dy hw.1.1.1),Pi.smul_apply,smul_eq_mul] at h₁ h₂
  unfold trace
  simpa only [shift,zero_add] using And.intro h₁ h₂

theorem trace_limit (s : ℝ) :
    Tendsto (fun i => trace c (T i) (G i) s) l (𝓝 ((2*c.CQ)*c.φplus s)) := by
  obtain ⟨C,D,_,_,hC,hD,_,_,he⟩ := trace_bounds hc hq hG ht
  refine by_modes hc hC hD (he.mono fun _ h => h.1) ?_ (fun ν φ hν hm => ?_) s
  · simp_rw [trace_proj]; exact first_mode hc hq hG ht
  simp_rw [trace_proj]
  exact other_mode hc hq hG ht hm hν

omit [l.IsCountablyGenerated] in
lemma accel_mode (hm : LineMode c.upper (ν^2) φ)
    (hh : Tendsto (fun i => amp c (T i)*proj φ (G i) (T i/2)) l (𝓝 a)) :
    Tendsto (fun i => ∫ s, trace c (T i) (dy (dy (G i))) s * φ s) l (𝓝 (ν^2*a)) := by
  have hd := (hh.const_mul (ν^2)).sub (scaled_source hc hq hG ht hm)
  rw [sub_zero] at hd
  apply hd.congr'
  filter_upwards [hG] with i hw
  rw [trace_proj,equation hc hm hw.1]
  ring

theorem accel_limit (s : ℝ) :
    Tendsto (fun i => trace c (T i) (dy (dy (G i))) s) l
      (𝓝 ((c.μ^2*(2*c.CQ))*c.φplus s)) := by
  obtain ⟨_,_,B,E,_,_,hB,hE,he⟩ := trace_bounds hc hq hG ht
  refine by_modes hc hB hE (he.mono fun _ h => h.2)
    (accel_mode hc hq hG ht hc.upper_mode.1 (first_mode hc hq hG ht))
    (fun ν φ hν hm => ?_) s
  simpa only [mul_zero] using accel_mode hc hq hG ht hm (other_mode hc hq hG ht hm hν)

end Tangential.Tail
