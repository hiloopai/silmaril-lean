module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex

/-! Single-context, instruction-aligned common-end CFG normalization.
See the adjacent README for the upstream projection and certification boundary. -/

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Normalize
open Vex
open Codec (Layout State)
open Vex.Raw (Block Stmt)

/-- Validate contiguous AMD64 instruction spans. -/
def scan : Nat → List Stmt → Option Nat
  | pc, [] => some pc
  | pc, .mark a n d :: rest =>
    if a = pc ∧ d = 0 ∧ 0 < n ∧ n ≤ 15 ∧ pc+n < 2^64 then scan (pc+n) rest else none
  | pc, _ :: rest => scan pc rest

def stop (b : Block) : Option Nat :=
  match b.statements with
  | .mark .. :: _ => scan b.address b.statements
  | _ => none

def before (cut : Nat) : Stmt → Bool
  | .mark a .. => a != cut
  | _ => true

def shorten (b : Block) (cut : Nat) : Block :=
  { b with statements := b.statements.takeWhile (before cut)
           next := .const 64 cut, jumpKind := "Ijk_Boring" }

/-- One round retains the greatest start per end and redirects longer nodes to it. -/
def pivot (bs : List Block) (b : Block) : Nat :=
  bs.foldl (fun a c => if stop c == stop b then max a c.address else a) b.address

def round (bs : List Block) : List Block :=
  bs.map fun b =>
    let cut := pivot bs b
    if cut = b.address then b else shorten b cut

def admissible (bs : List Block) : Bool :=
  decide (bs.map Block.address).Nodup && bs.all fun b =>
    match stop b with
    | none => false
    | some e => bs.all fun c =>
      if b.address < c.address ∧ c.address < e then
        stop c == some e && !(b.statements.all (before c.address))
      else true

def separated (bs : List Block) : Bool :=
  bs.all fun b => bs.all fun c =>
    b.address >= c.address || (stop b).getD 0 <= c.address

def rounds : Nat → List Block → List Block
  | 0, bs => bs
  | n+1, bs => rounds n (round bs)

def stable (bs : List Block) : Bool :=
  bs.all fun b => pivot bs b == b.address

/-- Structural acceptance alone does not certify execution. -/
def normalize (bs : List Block) : Option (List Block) :=
  let out := rounds bs.length bs
  if admissible bs && admissible out && (separated out && stable out) then some out else none

def step (m : Mode) (l : Layout) (bs : List Block) (pc : Nat) (g : Guest) (s : State) :
    Except Fault Flow :=
  match bs.find? (·.address == pc) with
  | none => .error (.badPC pc)
  | some b => execBlock m l b g s

/-- Local obligation, including early exits and faults. No recursive execution in the premise. -/
def Compatible (m : Mode) (l : Layout) (src dst : List Block) : Prop :=
  ∀ pc g s, step m l dst pc g s = step m l src pc g s ∨
    ∃ a h t, step m l dst pc g s = .ok (.next a h t) ∧
      step m l dst a h t = step m l src pc g s

def Certified (m : Mode) (l : Layout) : Nat → List Block → Prop
  | 0, _ => True
  | n+1, bs => Compatible m l bs (round bs) ∧ Certified m l n (round bs)
