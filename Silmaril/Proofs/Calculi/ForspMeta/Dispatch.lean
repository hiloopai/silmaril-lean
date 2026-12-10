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

variable [DecidableEq S] {g : Rules S W}

private theorem symbol (n : Nat) (self : Val S D P W) (x rest i st k) :
    walk g Program.loop (input (n + 1) ⟨.code (.pair (.sym x) rest i), st, k⟩ self) =
      let xs := [.data (.value (.sym x)), .data (.value rest),
        .data (.store st), .data (.frames k), .data (.num n), self]
      if decide (x = g.quote) then walk g (.word .drop Program.quoted) xs
      else walk g Program.resolve xs := rfl

private theorem find (x : S) (rest : Obj S D P) (st : ListStore S D P W)
    (xs : List (Val S D P W)) :
    walk g Program.resolve (.data (.value (.sym x)) :: .data (.value rest) ::
      .data (.store st) :: xs) =
      let tail := .data (.store st) :: .data (.value rest) :: xs
      let found : Option (List (Val S D P W)) := match lookup x st.env with
        | none => some (.data (.bit false) :: .data (.value (.sym x)) :: tail)
        | some v => some (.data (.bit true) :: .data (.value v) :: tail)
      match found with
      | some ys => walk g (.branch
          (Program.seq [.rot, .swap, .force] Program.again)
          (Program.seq [.rot, .drop, .unbound] Program.fail)) ys
      | none => .invalid := rfl

/-- One trip through the loop either exits deterministically or exposes
exactly the pending guest request, including its entire reply continuation. -/
theorem dispatches (c : ListConfig S D P W) (n : Nat) (self : Val S D P W) :
    walk g Program.loop (input (n + 1) c self) =
      match dispatch g c with
      | .transition r => expect n self r
      | .request p rest => .ask p c.store fun a => expect n self (resume rest c.kont a) := by
  obtain ⟨ctrl, st, k⟩ := c
  cases ctrl with
  | force v rest =>
    cases v with
    | prim p =>
      change Exit.ask p st _ = Exit.ask p st _
      congr 1
      funext a
      obtain ⟨action, s⟩ := a
      cases action <;> rfl
    | nil | sym | data | pair | closure => rfl
  | code code =>
    cases code with
    | nil => cases k <;> rfl
    | sym | data | prim | closure => rfl
    | pair cmd rest i =>
      cases cmd with
      | nil | pair | data | prim | closure => rfl
      | sym x =>
        rw [symbol]
        by_cases hx : x = g.quote
        · simp only [dispatch, hx, decide_true, ↓reduceIte]
          cases rest <;> rfl
        · cases hv : lookup x st.env <;>
            simp only [dispatch, hx, decide_false, Bool.false_eq_true, ↓reduceIte,
              EnvOps.lookup, find, hv] <;> rfl

end Silmaril.Calculi.ForspMeta.Proofs
