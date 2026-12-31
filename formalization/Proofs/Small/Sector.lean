module
public import Proofs.Small.Reflection
public import Proofs.Small.Orthogonal

/-! Closed sectors fixed by the two reflections and a signed half
turn. Products, the angular operator and the principal inverse
preserve the indicated symmetries. -/
@[expose] public noncomputable section
namespace Tangential.Small
open Galerkin Real Certificate.Chart
variable {c : Cells} {b : Frame c tau} {x y : Space} {s t a : ℝ}

def sector (b : Frame c tau) (s : ℝ) : Submodule ℝ Space where
  carrier := {x | Grade s (b.B x)}
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq,map_add]
    exact Grade.add hu hv
  zero_mem' := by
    rw [Set.mem_ofPred_eq,map_zero]
    exact ⟨fun _ _ => rfl,fun _ _ => rfl,by ext; simp [shift]⟩
  smul_mem' r x hx := by
    rw [Set.mem_ofPred_eq,map_smul]
    exact Grade.smul hx r

lemma mem_sector : x ∈ sector b s ↔
    flipX b x = x ∧ b.act .reverse x = x ∧ b.act (.rotate π) x = s • x := by
  constructor
  · intro h
    change Grade s (b.B x) at h
    refine ⟨b.B_injective ?_,b.B_injective ?_,b.B_injective ?_⟩
    · exact (flip_B b x).trans (funext fun p => h.normal p.1 p.2)
    · refine (b.act_B .reverse x).trans ?_
      ext p
      simp only [Turn.field,stretch_apply,neg_one_mul,h.axial p.1 p.2]
    dsimp only
    rw [map_smul]
    exact (b.act_B (.rotate π) x).trans h.half
  rintro ⟨hx,hy,hz⟩
  have he := flip_B b x
  have hf := b.act_B .reverse x
  have hg := b.act_B (.rotate π) x
  rw [hx] at he
  rw [hy] at hf
  rw [hz,map_smul] at hg
  refine ⟨fun u v => congrFun he.symm (u,v),fun u v => ?_,hg.symm⟩
  simpa only [Turn.field,stretch_apply,neg_one_mul] using congrFun hf.symm (u,v)

lemma closed_sector (b : Frame c tau) (s : ℝ) : IsClosed (sector b s : Set Space) := by
  simp only [show (sector b s : Set Space) = {x | flipX b x = x} ∩
    ({x | b.act .reverse x = x} ∩ {x | b.act (.rotate π) x = s • x}) from Set.ext fun _ =>
    mem_sector]
  exact (isClosed_eq (flipX b).continuous continuous_id).inter
    ((isClosed_eq (b.act .reverse).continuous continuous_id).inter
      (isClosed_eq (b.act (.rotate π)).continuous (show Continuous (fun x : Space => s • x) by fun_prop)))

lemma K_mem (hx : x ∈ sector b s) : b.angularOp x ∈ sector b s := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_sector.mp hx
  rw [mem_sector,← flip_K,← b.act_angular,← b.act_angular,h₁,h₂,h₃,map_smul]
  exact ⟨rfl,rfl,rfl⟩

lemma mul_mem (hx : x ∈ sector b s) (hy : y ∈ sector b t) :
    b.prod x y ∈ sector b (s*t) := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_sector.mp hx
  obtain ⟨g₁,g₂,g₃⟩ := mem_sector.mp hy
  rw [mem_sector,← flip_prod,← b.act_prod,← b.act_prod,h₁,h₂,h₃,g₁,g₂,g₃,map_smul b.prod,
    _root_.smul_apply,map_smul,smul_smul]
  exact ⟨rfl,rfl,rfl⟩

lemma main_mem (a : ℝ) (hx : x ∈ sector b s) : mainOp b a x ∈ sector b s :=
  (sector b s).add_mem hx ((sector b s).smul_mem _ (K_mem hx))

lemma main_of_mem (ha : 1 ≤ a) (hx : mainOp b a x ∈ sector b s) : x ∈ sector b s := by
  rw [mem_sector,main_apply,map_add,map_smul,map_add,map_smul,map_add,map_smul,
    ← flip_K,← b.act_angular,← b.act_angular,← main_apply,← main_apply,
    ← main_apply,← main_apply,← map_smul (mainOp b a)] at hx
  exact mem_sector.mpr ⟨principal_inj b ha hx.1,principal_inj b ha hx.2.1,
    principal_inj b ha hx.2.2⟩

lemma X_mem (b : Frame c tau) (t : ℝ) : X b t ∈ sector b 1 := X_grade b t
lemma Y_mem (b : Frame c tau) (t : ℝ) : Y b t ∈ sector b (-1) := Y_grade b t

lemma mulX {u : ℝ} (hx : x ∈ sector b s) : b.prod (X b u) x ∈ sector b s := by
  simpa only [one_mul] using mul_mem (X_mem b u) hx
lemma mulY {u : ℝ} (hx : x ∈ sector b s) : b.prod (Y b u) x ∈ sector b (-s) := by
  simpa only [neg_one_mul] using mul_mem (Y_mem b u) hx

lemma curP_mem {u : ℝ} (hx : x ∈ sector b s) : curP b u x ∈ sector b s :=
  (sector b s).sub_mem (main_mem _ hx) ((sector b s).smul_mem _ (mulX hx))

end Tangential.Small
