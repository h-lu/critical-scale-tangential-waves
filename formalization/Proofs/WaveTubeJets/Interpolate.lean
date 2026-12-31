module
public import Proofs.WaveTubeJets.Local
public import Proofs.PhaseDecay.Interpolation

/-! Arbitrary power smallness of all local derivatives from small values and bounded higher derivatives. -/
@[expose] public noncomputable section
namespace Tangential.WaveTubeJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall Wall.Layer Rates

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {ι : Type*} {m : Model ι} {F G : ι → Field} {i j k : ℕ} {C B R e : ℝ}
  {u v f : Field}

def step : Bool → Field → Field
  | true => dx
  | false => dy

def ray : Bool → Pt → ℝ → Pt
  | true,x,t => (x.1+t,x.2)
  | false,x,t => (x.1,x.2+t)

lemma derivative (hf : ContDiff ℝ ∞ f) (b : Bool) (x : Pt) (t : ℝ) :
    HasDerivAt (fun s => f (ray b x s)) (step b f (ray b x t)) t := by
  cases b
  · have he := (slice_y (hf.differentiable (by simp)) (x.1,x.2+t)).comp t
      ((hasDerivAt_id' t).const_add x.2)
    rw [mul_one] at he
    exact he
  have he := (slice_x (hf.differentiable (by simp)) (x.1+t,x.2)).comp t
    ((hasDerivAt_id' t).const_add x.1)
  rw [mul_one] at he
  exact he

lemma neighbor (hx : |x.2| ≤ R) (b : Bool) (ht : t ∈ Icc (0:ℝ) 1) :
    |(ray b x t).2| ≤ R+1 := by
  cases b
  · exact (abs_add_le x.2 t).trans (add_le_add hx (by rw [abs_of_nonneg ht.1]; exact ht.2))
  exact hx.trans (le_add_of_nonneg_right zero_le_one)

def Tiny (Q : ℝ → Field → Prop) (D : Field → Field) :=
  ∀ R : ℝ, 0 < R → Flat fun e h => ∀ f, Q h f → ∀ x : Pt, |x.2| ≤ R → |D f x| ≤ e

def LocalBound (Q : ℝ → Field → Prop) (D : Field → Field) :=
  ∀ R : ℝ, 0 < R → Estimate fun C h => ∀ f, Q h f → ∀ x : Pt, |x.2| ≤ R → |D f x| ≤ C

variable {Q : ℝ → Field → Prop} {D : Field → Field}

lemma upgrade (b : Bool) (hd : ∀ h f, Q h f → ContDiff ℝ ∞ (D f))
    (h₀ : Tiny Q D) (h₂ : LocalBound Q (fun f => step b (step b (D f)))) :
    Tiny Q (fun f => step b (D f)) := by
  intro R hR r hr
  obtain ⟨C,hC,hc⟩ := h₀ (R+1) (by positivity) (r+r) (by positivity)
  obtain ⟨B,hB,hb⟩ := h₂ (R+1) (by positivity)
  refine ⟨B*1+2*C/1,by positivity,Wall.small_iff.mpr ?_⟩
  filter_upwards [Wall.Jet.small_one,Wall.small_iff.mp hc,Wall.small_iff.mp hb]
    with h hh hv hu f hf x hx
  have hs : ContDiff ℝ ∞ (step b (D f)) := by
    cases b
    · exact dy_smooth (hd h f hf)
    exact dx_smooth (hd h f hf)
  have he := PhaseDecay.short (M:=B) (B:=C) one_pos
    (Real.rpow_pos_of_pos hh.1 r) (Real.rpow_le_one hh.1.le hh.2 hr.le)
    (fun t _ => derivative (hd h f hf) b x t)
    (fun t ht => ⟨_,derivative hs b x t,hu f hf _ (neighbor hx b ht)⟩)
    (fun t ht => by rw [sq,← Real.rpow_add hh.1]; exact hv f hf _ (neighbor hx b ht)) hB.le
  rwa [show ray b x 0 = x from by cases b <;> simp [ray]] at he

lemma interpolate (hs : ∀ h f, Q h f → ContDiff ℝ ∞ f) (h₀ : Tiny Q id)
    (hb : ∀ i j : ℕ, 0 < i+j → LocalBound Q (fun f => mixed f i j)) (i j : ℕ) :
    Tiny Q (fun f => mixed f i j) := by
  induction i with
  | zero =>
    induction j with
    | zero => simp only [mixed_zero]; exact h₀
    | succ j hj =>
      simp only [next_y]
      apply upgrade (D:=fun f => mixed f 0 j) false
        (fun h f hf => mixed_smooth (hs h f hf) _ _) hj
      simpa only [next_y] using! hb 0 (j+1+1) (by omega)
  | succ i hi =>
    simp only [next_x]
    apply upgrade (D:=fun f => mixed f i j) true
      (fun h f hf => mixed_smooth (hs h f hf) _ _) hi
    simpa only [next_x] using! hb (i+1+1) j (by omega)

end Tangential.WaveTubeJets
