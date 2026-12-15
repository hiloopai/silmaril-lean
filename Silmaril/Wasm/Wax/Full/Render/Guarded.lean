module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs

/-! Source-only fallback for a single function with nested guarded, stepped whiles.
No compiler or decompiler is needed to select the profile. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Render.Guarded

def reads (x : String) : Instr Loc → Bool
  | .mk (.get y) l h => decide (y = ⟨x, l⟩ ∧ h = {})
  | _ => false

def updates : Instr Loc → Bool
  | .mk (.set x (some ⟨.sub, _⟩) v) _ h => x.desc == "n" && reads "k" v && decide (h = {})
  | _ => false

/-- A source block contributes a name. An unlabelled while contributes none. -/
def frame? : Instr Loc → Option (Option String × List (Instr Loc))
  | .mk (.while_ none g (some s) ⟨bs, _⟩) _ h =>
    if reads "n" g && updates s && decide (h = {}) then some (none, bs) else none
  | .mk (.block (some x) ⟨[], []⟩ ⟨[.mk (.while_ none g (some s) ⟨bs, _⟩) _ h], _⟩) _ z =>
    if reads "n" g && updates s && decide (h = {} ∧ z = {}) then some (some x.desc, bs) else none
  | _ => none

private theorem smaller {i name bs} (e : frame? i = some (name, bs)) : sizeOf bs < sizeOf i := by
  unfold frame? at e; split at e <;> simp_all <;> omega

/-- Count absolute allocations across siblings and bound only depths actually used. -/
structure Text where
  words : List String
  locals : Nat := 0
  depth : Nat := 0

def Text.then_ (a b : Text) : Text :=
  ⟨a.words ++ b.words, a.locals + b.locals, max a.depth b.depth⟩

def label (n : Nat) := String.ofList ('X' :: List.replicate n 'X')

def copyK : List String := ["k", "=", "n", ";"]

def atom? (ns : List String) (depth : Nat → Nat) : Instr Loc → Option Text
  | .mk (.brIf x v) _ h => do
    guard (reads "k" v && decide (h = {}))
    let i ← ns.idxOf? x.desc
    return ⟨["br_if", "'", label (ns.length - 1 - i), "k", ";"], 0, depth i⟩
  | .mk (.set x none v) _ h =>
    if x.desc == "k" && reads "n" v && decide (h = {}) then some ⟨copyK, 0, 0⟩
    else if x.desc == "n" && reads "k" v && decide (h = {}) then some ⟨["n", "=", "k", ";"], 0, 0⟩
    else none
  | .mk (.let_ [(some x, some .i32)] (some v)) _ h =>
    if x.desc == "n" && reads "n" v && decide (h = {}) then some ⟨["let", "n", ":", "i32", "=", "n", ";"], 1, 0⟩
    else none
  | _ => none

/-- A named frame adds a block around the stepped while. -/
def delimiters (index : Option Nat) : List String × List String :=
  let loop := ["while", "n", ":", "(", "n", "-=", "k", ")", "{"]
  match index with
  | none => (loop, ["}"])
  | some n => (["'", label n, ":", "do", "{"] ++ loop, ["}", "}"])

def enclose (n : Nat) (x : Option String) (b : Text) : Text :=
  let sides := delimiters (x.map fun _ => n)
  { b with words := sides.1 ++ b.words ++ sides.2 }

/-- The conditional and back edge occupy depths zero and one. -/
def shift (depth : Nat → Nat) : Option String → Nat → Nat
  | none, i => depth i + 2
  | some _, 0 => 2
  | some _, i + 1 => depth i + 3

/-- Only the incoming tokens are traversed. The accumulator holds words in reverse order. -/
private def push (acc part : Text) : Text :=
  ⟨part.words.reverseAux acc.words, acc.locals + part.locals, max acc.depth part.depth⟩

private def collect? (ns : List String) (depth : Nat → Nat) (acc : Text) :
    List (Instr Loc) → Option Text
  | [] => some acc
  | i :: is => do
    let next ← match _e : frame? i with
      | none => (atom? ns depth i).map (push acc)
      | some (name, bs) =>
        let sides := delimiters (name.map fun _ => ns.length)
        let start := push acc ⟨sides.1, 0, 0⟩
        (collect? (name.toList ++ ns) (shift depth name) start bs).map fun inner =>
          push inner ⟨sides.2, 0, 0⟩
    collect? ns depth next is
termination_by is => sizeOf is
decreasing_by
  · simp_wf; omega
  · have := smaller _e; simp_wf; omega

/-- Render a body under the supplied name and depth environments. -/
@[no_expose] def body? (ns : List String) (depth : Nat → Nat) (bs : List (Instr Loc)) : Option Text := do
  let acc ← collect? ns depth ⟨[], 0, 0⟩ bs
  return { acc with words := acc.words.reverse }

/-- Render the root and restore token order once, directly onto the function suffix. -/
@[no_expose] def buildRoot? (name : Option String) (bs : List (Instr Loc)) (rest : List String) :
    Option Text := do
  let sides := delimiters (name.map fun _ => 0)
  let start : Text := ⟨sides.1.reverse, 0, 0⟩
  let acc ← collect? name.toList (fun i => 2 + 3 * i) start bs
  return { acc with words := acc.words.reverseAux (sides.2 ++ rest) }

def module? : Module Loc → Option String
  | [⟨.func f none (some ⟨[⟨(some n, .i32), _⟩, ⟨(some k, .i32), _⟩], []⟩)
        (none, [root, post]) [], _⟩] => do
    guard (f.desc == "f" && n.desc == "n" && k.desc == "k")
    let tail ← atom? [] (fun _ => 0) post
    guard (tail.words == copyK)
    let (name, bs) ← frame? root
    let body ← buildRoot? name bs (copyK ++ ["}"])
    guard (decide (2 + body.locals ≤ 2 ^ 32 ∧ body.depth < 2 ^ 32))
    let words := ["fn", "f", "(", "n", ":", "i32", ",", "k", ":", "i32", ")", "{"] ++ body.words
    return String.ofList (words.flatMap fun s => s.toList ++ [' '])
  | _ => none

end Silmaril.Wasm.Wax.Full.Render.Guarded
