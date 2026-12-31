module
public import Proofs.Jet.Physical

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {δ e : ℝ} {F G : Family} {n : ℕ}

lemma Expands.shrink (h : Expands δ n F) (he : e ≤ δ) : Expands e n F := by
  induction n generalizing F with
  | zero =>
    obtain ⟨C,hC,k,hb⟩ := h.moderate
    exact ⟨C,hC,k,hb.mono (fun _ ht y z hz => ht y z (hz.trans he))⟩
  | succ n ih =>
    obtain ⟨f,hf,h⟩ := h
    exact ⟨f,hf,ih h⟩

def X (F : Family) : Family := fun h y => dx (F h y)
def Y (F : Family) : Family := fun h y => dy (F h y)
def L (F : Family) : Family := fun h y => lap (F h y)

def Reg (F : Family) : Prop := ∀ᶠ h in 𝓝[>] 0, ∀ y, ContDiff ℝ ∞ (F h y)

def Same (δ : ℝ) (F G : Family) : Prop :=
  ∀ᶠ h in 𝓝[>] 0, ∀ y z, h*‖z‖ < δ → F h y z = G h y z

structure Full (δ : ℝ) (F : Family) : Prop where
  reg : Reg F
  series : ∀ e, 0 < e → e < δ → ∀ n, Expands e n F

lemma Reg.x (h : Reg F) : Reg (X F) := h.mono fun _ ht y => dx_smooth (ht y)
lemma Reg.y (h : Reg F) : Reg (Y F) := h.mono fun _ ht y => dy_smooth (ht y)
lemma Reg.lap (h : Reg F) : Reg (L F) := h.mono fun _ ht y => Layer.Model.lap_reg (ht y)
lemma Reg.add (h : Reg F) (k : Reg G) : Reg (F+G) :=
  (h.and k).mono fun _ ht y => (ht.1 y).add (ht.2 y)
lemma Reg.sub (h : Reg F) (k : Reg G) : Reg (F-G) :=
  (h.and k).mono fun _ ht y => (ht.1 y).sub (ht.2 y)
lemma Reg.mul (h : Reg F) (k : Reg G) : Reg (F*G) :=
  (h.and k).mono fun _ ht y => (ht.1 y).mul (ht.2 y)
lemma Reg.neg (h : Reg F) : Reg (-F) := h.mono fun _ ht y => (ht y).neg

lemma Same.of_eq (h : ∀ᶠ t in 𝓝[>] 0, ∀ y, F t y = G t y) : Same δ F G :=
  h.mono fun _ ht y z _ => congrFun (ht y) z

lemma Same.local_eq (he : Same δ F G) :
    ∀ᶠ h in 𝓝[>] 0, ∀ y z, h*‖z‖ < δ → F h y =ᶠ[𝓝 z] G h y := by
  filter_upwards [he] with h he y z hz
  filter_upwards [(continuous_const.mul continuous_norm : Continuous (fun z : Pt => h*‖z‖))
    |>.continuousAt (x:=z) (gt_mem_nhds hz)] with w hw
  exact he _ _ hw

lemma Same.x (h : Same δ F G) : Same δ (X F) (X G) :=
  h.local_eq.mono fun _ ht y z hz => local_dx (ht y z hz)
lemma Same.y (h : Same δ F G) : Same δ (Y F) (Y G) :=
  h.local_eq.mono fun _ ht y z hz => local_dy (ht y z hz)

namespace Full

lemma add (h : Full δ F) (k : Full δ G) : Full δ (F+G) :=
  ⟨h.reg.add k.reg,fun e he ht n => (h.series e he ht n).add (k.series e he ht n)⟩
lemma sub (h : Full δ F) (k : Full δ G) : Full δ (F-G) :=
  ⟨h.reg.sub k.reg,fun e he ht n => (h.series e he ht n).sub (k.series e he ht n)⟩
lemma mul (h : Full δ F) (k : Full δ G) : Full δ (F*G) :=
  ⟨h.reg.mul k.reg,fun e he ht n => (h.series e he ht n).mul (k.series e he ht n)⟩
lemma neg (h : Full δ F) : Full δ (-F) :=
  ⟨h.reg.neg,fun e he ht n => (h.series e he ht n).neg⟩

lemma of_same (h : Full δ G) (hf : Reg F) (he : Same δ F G) : Full δ F := by
  refine ⟨hf,fun e hp hd n => (h.series e hp hd n).congr ?_⟩
  exact he.mono fun _ ht y z hz => (ht y z (hz.trans_lt hd)).symm

end Full

end Tangential.Wall.Jet
