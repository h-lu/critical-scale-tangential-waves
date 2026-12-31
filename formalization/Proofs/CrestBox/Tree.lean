module
public import Proofs.CrestBox.Machine

/-! A bounded-depth closed subdivision. The split can be shared between proof modules. -/
@[expose] public section
namespace Tangential.CrestBox
namespace Box

def check : Nat → Nat → Box → Bool
  | 0, _, q => q.good
  | n+1, i, q =>
    q.good || (check n ((i+1)%3) (q.lower i) && check n ((i+1)%3) (q.upper i))

end Box

theorem join (q : Box) (i n : Nat)
    (hl : Box.check n ((i+1)%3) (q.lower i) = true)
    (hr : Box.check n ((i+1)%3) (q.upper i) = true) :
    Box.check (n+1) i q = true := by
  rw [Box.check,hl,hr,Bool.and_true,Bool.or_true]

end Tangential.CrestBox
