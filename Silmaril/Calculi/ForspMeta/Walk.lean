module

public import Silmaril.Calculi.ForspMeta.Spec

/-! # The open stack effect of a single interpreter block -/

@[expose] public section
namespace Silmaril.Calculi.ForspMeta
open Forsp

variable {S D P W : Type}

/-- A walk stops at calls and keeps every possible primitive reply open. -/
inductive Exit (S D P W : Type) where
  | ret (xs : List (Val S D P W))
  | call (xs : List (Val S D P W))
  | ask (p : P) (s : ListStore S D P W) (k : Reply S D P W → Exit S D P W)
  | invalid

variable [DecidableEq S] (g : Rules S W)

/-- Inspect a finite block without executing its callee or choosing a reply.
This certificate is independent of the operational driver. -/
def walk : Block → List (Val S D P W) → Exit S D P W
  | .ret, xs => .ret xs
  | .call, xs => .call xs
  | .word w b, xs =>
    match invocation (.word w) xs with
    | some (p, s, tail) => .ask p s fun a => walk b (replyStack a tail)
    | none =>
      match operate g (fun _ s => (.next, s)) w xs with
      | some ys => walk b ys
      | none => .invalid
  | .branch y n, xs => match xs with
    | .data (.bit b) :: tail => if b then walk y tail else walk n tail
    | _ => .invalid

def answer (r : ListResult S D P W) : List (Val S D P W) := [.data (.result r)]

/-- The stack at the loop head, top first. -/
def input (n : Nat) (c : ListConfig S D P W) (self : Val S D P W) : List (Val S D P W) :=
  [.data (.num n), .data (.result (.more c)), self]

/-- Stack at the end of one tick. Only a live guest requests a call. -/
def expect (n : Nat) (self : Val S D P W) : ListResult S D P W → Exit S D P W
  | .more c => .call (self :: input n c self)
  | r => .ret (answer r)

end Silmaril.Calculi.ForspMeta
