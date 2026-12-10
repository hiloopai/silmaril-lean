module

public import Silmaril.Proofs.Calculi.ForspMeta.Blocks

/-! # Match the dispatch thunk against the rules of the guest calculus -/

@[expose] public section
namespace Silmaril.Calculi.ForspMeta.Proofs
open Forsp

variable {S D P W : Type}

def answer (r : ListResult S D P W) : List (Val S D P W) := [.data (.result r)]

def input (n : Nat) (c : ListConfig S D P W) (self : Val S D P W) : List (Val S D P W) :=
  [.data (.num n), .data (.result (.more c)), self]

def expect (n : Nat) (self : Val S D P W) : ListResult S D P W → Exit S D P W
  | .more c => .call (self :: input n c self)
  | r => .ret (answer r)

variable [DecidableEq S] {g : Rules S W} {h : ListHandler S D P W}
variable {c : ListConfig S D P W} {r : ListResult S D P W}

private theorem symbol (n : Nat) (self : Val S D P W) (x rest i st k) :
    walk g h Program.loop (input (n + 1) ⟨.code (.pair (.sym x) rest i), st, k⟩ self) =
      let xs := [.data (.value (.sym x)), .data (.value rest),
        .data (.store st), .data (.frames k), .data (.num n), self]
      if decide (x = g.quote) then walk g h (.word .drop Program.quoted) xs
      else walk g h Program.resolve xs := rfl

private theorem find (x : S) (rest : Obj S D P) (st : ListStore S D P W)
    (xs : List (Val S D P W)) :
    walk g h Program.resolve (.data (.value (.sym x)) :: .data (.value rest) ::
      .data (.store st) :: xs) =
      let tail := .data (.store st) :: .data (.value rest) :: xs
      let found : Option (List (Val S D P W)) := match lookup x st.env with
        | none => some (.data (.bit false) :: .data (.value (.sym x)) :: tail)
        | some v => some (.data (.bit true) :: .data (.value v) :: tail)
      found.bind (walk g h (.branch
        (Program.seq [.rot, .swap, .force] Program.again)
        (Program.seq [.rot, .drop, .unbound] Program.fail))) := rfl

private theorem request (n : Nat) (self : Val S D P W) (p rest st k) :
    walk g h Program.loop (input (n + 1) ⟨.force (.prim p) rest, st, k⟩ self) =
      walk g h Program.reply [.data (.action (h p st).1), .data (.store (h p st).2),
        .data (.value rest), .data (.frames k), .data (.num n), self] := rfl

theorem dispatches (hs : Step g (graph h) c r) (n : Nat) (self : Val S D P W) :
    walk g h Program.loop (input (n + 1) c self) = some (expect n self r) := by
  cases hs with
  | done => rfl
  | ret => rfl
  | @improper body _ _ bad => cases body <;> first | contradiction | rfl
  | @thunk body _ _ _ _ ok => cases body <;> first | contradiction | rfl
  | @literal v _ _ _ _ ok => cases v <;> first | contradiction | rfl
  | call => rfl
  | @passive v _ _ _ ok => cases v <;> first | contradiction | rfl
  | quote | missingQuote => simp only [symbol, decide_true, ↓reduceIte]; rfl
  | @improperQuote tail _ _ _ bad =>
    simp only [symbol, decide_true, ↓reduceIte]
    cases tail <;> first | contradiction | rfl
  | resolve hx hv | unbound hx hv =>
    simp only [symbol, hx, decide_false, Bool.false_eq_true, ↓reduceIte, find, hv]
    rfl
  | next hp | force hp | compute hp | fail hp =>
    unfold graph at hp
    rw [request, hp]
    rfl

end Silmaril.Calculi.ForspMeta.Proofs
