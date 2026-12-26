module

public import Agree.DecodeCheck

/-!
# A table of strings of bytes

The kernel compares the two decoders on each different instruction of the binary once (`DecodeStrings00` and so on).
The table keeps these strings in a search tree (`DecodeTable`), so that the sweep over the code (`Agree/Sweep.lean`) only
has to look the bytes of an instruction up.
-/

@[expose] public section
namespace Agree.Decode

/-- Strings as numbers (`unkey`), in order. -/
inductive Tree
  | leaf (keys : List Nat)
  | node (least : Nat) (below above : Tree)

def Tree.All (P : Nat → Prop) : Tree → Prop
  | .leaf l => ∀ k ∈ l, P k
  | .node _ a b => a.All P ∧ b.All P

def among (k : Nat) : List Nat → Bool
  | [] => false
  | x :: l => match Nat.beq k x with
    | true => true
    | false => among k l

def Tree.has (k : Nat) : Tree → Bool
  | .leaf l => among k l
  | .node m a b => match Nat.ble m k with
    | true => b.has k
    | false => a.has k

theorem among_mem {k : Nat} : ∀ {l : List Nat}, among k l = true → k ∈ l
  | x :: l, h => by
    unfold among at h
    split at h
    · rename_i e; rw [Nat.eq_of_beq_eq_true e]; exact .head _
    · exact .tail _ (among_mem h)

theorem Tree.All.get {P : Nat → Prop} {k : Nat} : ∀ {t : Tree}, t.All P → t.has k = true → P k
  | .leaf _, h, e => h k (among_mem e)
  | .node _ _ _, h, e => by
    unfold Tree.has at e
    split at e
    · exact h.2.get e
    · exact h.1.get e

end Agree.Decode
