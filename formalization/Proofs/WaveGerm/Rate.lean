module
public import Proofs.WaveGerm.Factor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Uniform power estimates on a parameter filter, with unrestricted phase. -/
@[expose] public noncomputable section
namespace Tangential.WaveGerm
open Set Filter Switching.Low
open scoped ContDiff Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {ι : Type} {s t a b r C : ℝ} {f u : ι → ℝ → E} {v : ι → ℝ → F} {i j n : ℕ}


structure Regime (ι : Type) where
  base : Filter ι
  scale : ι → ℝ
  pos : ∀ᶠ z in base, 0 < scale z
  tend : Tendsto scale base (𝓝 0)

namespace Regime
variable {d : Regime ι}

lemma unit (d : Regime ι) : ∀ᶠ z in d.base, d.scale z ∈ Ioc (0:ℝ) 1 :=
  d.pos.and (d.tend.eventually (ge_mem_nhds one_pos))

def Bound (d : Regime ι) (f : ι → ℝ → E) (r : ℝ) :=
  ∃ C > 0, ∀ᶠ z in d.base, ∀ t, ‖f z t‖ ≤ C * d.scale z ^ r

def Rate (d : Regime ι) (q : Bool) (f : ι → ℝ → E) : Prop :=
  if q then ∀ r, d.Bound f r else ∃ r, d.Bound f r

def Smooth (d : Regime ι) (f : ι → ℝ → E) := ∀ᶠ z in d.base, ContDiff ℝ ∞ (f z)

def Near (d : Regime ι) (f u : ι → ℝ → E) := ∀ᶠ z in d.base, ∀ t, f z t = u z t

def Vanish (d : Regime ι) (f : ι → ℝ → E) :=
  ∀ S ∈ 𝓝 (0:E), ∀ᶠ z in d.base, ∀ t, f z t ∈ S

omit [NormedSpace ℝ E] in
lemma Bound.weaken (hf : d.Bound f r) (hs : s ≤ r) : d.Bound f s := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h,d.unit] with z hz hp t
  exact (hz t).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2 hs) hC.le)

omit [NormedSpace ℝ E] in
lemma Bound.add (hf : d.Bound f r) (hu : d.Bound u r) :
    d.Bound (fun z t => f z t + u z t) r := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨B,hB,hu⟩ := hu
  refine ⟨C+B,add_pos hC hB,?_⟩
  filter_upwards [hf,hu] with z hz hz' t
  rw [add_mul]
  exact (norm_add_le ..).trans (add_le_add (hz t) (hz' t))

lemma Bound.pair (L : E →L[ℝ] F →L[ℝ] G) (hf : d.Bound f r) (hv : d.Bound v s) :
    d.Bound (fun z t => L (f z t) (v z t)) (r+s) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨B,hB,hv⟩ := hv
  refine ⟨(‖L‖+1)*C*B,by positivity,?_⟩
  filter_upwards [hf,hv,d.pos] with z hz hz' hp t
  rw [Real.rpow_add hp,show (‖L‖+1)*C*B*(d.scale z^r*d.scale z^s) =
    (‖L‖+1)*(C*d.scale z^r)*(B*d.scale z^s) by ring]
  exact ((L _).le_opNorm _).trans (mul_le_mul
    ((L.le_opNorm _).trans (mul_le_mul (by linarith) (hz t) (norm_nonneg _) (by positivity)))
    (hz' t) (norm_nonneg _) (by positivity))

omit [NormedSpace ℝ E] in
lemma Bound.vanish (h : d.Bound f 1) : d.Vanish f := by
  obtain ⟨C,hC,hf⟩ := h
  intro S hS
  obtain ⟨e,he,hb⟩ := Metric.mem_nhds_iff.mp hS
  have ht : Tendsto (fun z => C*d.scale z) d.base (𝓝 0) := by simpa using d.tend.const_mul C
  filter_upwards [hf,ht.eventually (gt_mem_nhds he)] with z hz hp t
  apply hb
  rw [Metric.mem_ball,dist_zero_right]
  exact (hz t).trans_lt (by rwa [Real.rpow_one])

variable {q p : Bool}

omit [NormedSpace ℝ E] in
lemma Rate.poly_iff : d.Rate false f ↔ ∃ r, d.Bound f r := by simp [Rate]
omit [NormedSpace ℝ E] in
lemma Rate.tiny_iff : d.Rate true f ↔ ∀ r, d.Bound f r := by simp [Rate]

omit [NormedSpace ℝ E] in
lemma Rate.add (hf : d.Rate q f) (hu : d.Rate q u) :
    d.Rate q (fun z t => f z t + u z t) := by
  cases q
  · obtain ⟨r,hr⟩ := poly_iff.mp hf
    obtain ⟨s,hs⟩ := poly_iff.mp hu
    exact poly_iff.mpr ⟨_,(hr.weaken (min_le_left r s)).add (hs.weaken (min_le_right ..))⟩
  exact tiny_iff.mpr fun r => (tiny_iff.mp hf r).add (tiny_iff.mp hu r)

omit [NormedSpace ℝ E] in
lemma Rate.exists (hf : d.Rate q f) : ∃ r, d.Bound f r := by
  cases q
  · exact poly_iff.mp hf
  exact ⟨0,tiny_iff.mp hf 0⟩

lemma Rate.pair (L : E →L[ℝ] F →L[ℝ] G) (hf : d.Rate q f) (hv : d.Rate p v) :
    d.Rate (q || p) (fun z t => L (f z t) (v z t)) := by
  obtain ⟨r,hr⟩ := hf.exists
  obtain ⟨s,hs⟩ := hv.exists
  cases q
  · cases p
    · exact poly_iff.mpr ⟨_,hr.pair L hs⟩
    exact tiny_iff.mpr fun t => by simpa using hr.pair L (tiny_iff.mp hv (t-r))
  exact tiny_iff.mpr fun t => by simpa using (tiny_iff.mp hf (t-s)).pair L hs

omit [NormedSpace ℝ E] in
lemma Rate.congr (hf : d.Rate q f) (he : d.Near f u) : d.Rate q u := by
  have ht (r) (hh : d.Bound f r) : d.Bound u r := by
    obtain ⟨C,hC,h⟩ := hh
    exact ⟨C,hC,(he.and h).mono fun z hz t => by rw [← hz.1 t]; exact hz.2 t⟩
  cases q
  · obtain ⟨r,h⟩ := hf.exists; exact poly_iff.mpr ⟨r,ht r h⟩
  exact tiny_iff.mpr fun r => ht r (tiny_iff.mp hf r)

end Regime

end Tangential.WaveGerm
