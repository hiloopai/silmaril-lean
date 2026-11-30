module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.Product.Thms

/-! # Ordered Bit lists on admitted named dispatchers -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA (Flat FiniteCFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration.CFG.Dependent (Packet)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (ConfigurationEnumeration ReplyEnumeration)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Payload (Exits exit_type)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit numberedInterface requestTypes)
open Identity (layout)
open Syntax (Payload StatePrimitives)

attribute [local instance] requestTypes

universe v

/-- The projection is a unit payload followed by right-nested Bit slots. -/
def tupleType : Nat → Syntax.Ty
  | 0 => .unit
  | k + 1 => .product Bit (tupleType k)

abbrev resultType (k : Nat) : Syntax.Ty := .product .unit (tupleType k)

def fields {κ V K : Type 1} (registers : List V) : K → List (V × Silmaril.Ty κ) :=
  fun _ => registers.map fun r => (r, .coprod .unit .unit)

def zeros {Γ : List Syntax.Ty} : (k : Nat) → Syntax.Expr Γ (tupleType k)
  | 0 => .unit
  | k + 1 => .pair (bitExpr false) (zeros k)

def packet {k : Nat} (i : Tag) (a : Payload (resultType k)) : Packet (Exits (resultType k)) :=
  ⟨i, cast (congrArg Payload (exit_type i).symm) a⟩

def fallback (k : Nat) (i : Tag) : Packet (Exits (resultType k)) :=
  packet i ((Syntax.Expr.pair .unit (zeros (Γ := []) k)).eval Syntax.emptyBindings)

/-- A bound slot can be read only if its decoded Bit expression is known. -/
abbrev Available (A : Syntax.Ty) (n : Nat) := Fin n → Option (Syntax.Expr [A, Bit] Bit)

def Available.push {A : Syntax.Ty} {n : Nat} (available : Available A n) (bit : Bool) :
    Available A (n + 1) :=
  Fin.cases (some (bitExpr bit)) available

def available (A : Syntax.Ty) : Available A 4 := fun i =>
  if i = 1 then
    if h : A = Bit then some (cast (congrArg (Syntax.Expr [A, Bit]) h) (.var 0)) else none
  else none

inductive Reads {A : Syntax.Ty} {n : Nat} (avail : Available A n) : Nat → Type where
  | nil : Reads avail 0
  | cons {k : Nat} (i : Fin n) (expr : Syntax.Expr [A, Bit] Bit) (known : avail i = some expr)
      (rest : Reads avail k) : Reads avail (k + 1)

def Reads.code {Φ : Type} {A : Syntax.Ty} {n k : Nat} {avail : Available A n} :
    Reads avail k → LetCase.LocallyNameless.Tm Empty Φ n
  | .nil => .unit
  | .cons i _ _ rest => .pair (.bv i) rest.code

def Reads.output {A : Syntax.Ty} {n k : Nat} {avail : Available A n} :
    Reads avail k → Syntax.Expr [A, Bit] (tupleType k)
  | .nil => .unit
  | .cons _ expr _ rest => .pair expr rest.output

def readReads {Φ : Type} {A : Syntax.Ty} {n : Nat} (avail : Available A n) :
    (k : Nat) → LetCase.LocallyNameless.Tm Empty Φ n → Option (Reads avail k)
  | 0, .unit => some .nil
  | k + 1, .pair (.bv i) rest => do
    match known : avail i with
    | none => none
    | some expr => return .cons i expr known (← readReads avail k rest)
  | _, _ => none

/-- Literal let prefixes keep their written order. Returned positions are
read from the actual attached record, including repeated indices. -/
inductive Terminal {Φ : Type} {A : Syntax.Ty} (lit : Φ → Option Bool) (k : Nat) :
    {n : Nat} → Available A n → Type where
  | finish {n : Nat} {avail : Available A n} (i : Tag) (reads : Reads avail k) : Terminal lit k avail
  | write {n : Nat} {avail : Available A n} (op : Φ) (bit : Bool) (agrees : lit op = some bit)
      (rest : Terminal lit k (avail.push bit)) : Terminal lit k avail

def Terminal.code {Φ : Type} {A : Syntax.Ty} {lit : Φ → Option Bool} {k d n : Nat} {avail : Available A n} :
    Terminal lit k avail → Flat Φ (d + 2) n
  | .finish tag reads => .br (tag.natAdd d) (.pair .unit reads.code)
  | .write op _ _ rest => .let₁ (.op op .unit) rest.code

def Terminal.tag {Φ : Type} {A : Syntax.Ty} {lit : Φ → Option Bool} {k n : Nat} {avail : Available A n} :
    Terminal lit k avail → Tag
  | .finish tag _ => tag
  | .write _ _ _ rest => rest.tag

def Terminal.output {Φ : Type} {A : Syntax.Ty} {lit : Φ → Option Bool} {k n : Nat} {avail : Available A n} :
    Terminal lit k avail → Syntax.Expr [A, Bit] (resultType k)
  | .finish _ reads => .pair .unit reads.output
  | .write _ _ _ rest => rest.output

def readTerminal {Φ : Type} {A : Syntax.Ty} {d : Nat} (lit : Φ → Option Bool) (k : Nat) :
    {n : Nat} → (avail : Available A n) → Flat Φ (d + 2) n → Option (Terminal lit k avail)
  | _, avail, .br label (.pair .unit body) => do
    let tag ← PayloadRecognition.terminalTagAt label
    return .finish tag (← readReads avail k body)
  | _, avail, .let₁ (.op op .unit) rest => do
    match agrees : lit op with
    | none => none
    | some bit => return .write op bit agrees (← readTerminal lit k (avail.push bit) rest)
  | _, _, _ => none

inductive Row {Φ : Type} (R : List Syntax.Ty) (A : Syntax.Ty) (lit : Φ → Option Bool) (k : Nat) where
  | transfer (row : PacketDispatch.Row Φ R A) (supported : row.IsTransfer) (agrees : row.Agrees lit)
  | terminal (body : Terminal lit k (available A))

def Row.code {Φ : Type} {R : List Syntax.Ty} {A : Syntax.Ty} {lit : Φ → Option Bool} {k : Nat} :
    Row R A lit k → Flat Φ (R.length + 2) 2
  | .transfer row _ _ => row.code
  | .terminal body => .let₂ (.bv 0) body.code

def Row.control {Φ : Type} {R : List Syntax.Ty} {A : Syntax.Ty} {lit : Φ → Option Bool} {k : Nat} :
    Row R A lit k → PacketDispatch.NativeRow Φ R [A, Bit]
  | .transfer row _ _ => row.control
  | .terminal body => .guarded (.exit body.tag)

def readRow {Φ : Type} {R : List Syntax.Ty} (lit : Φ → Option Bool) (k : Nat)
    (i : Fin R.length) (code : Flat Φ (R.length + 2) 2) : Option (Row R (R.get i) lit k) :=
  let terminal := match code with
    | .let₂ (.bv _) rest => (readTerminal lit k (available (R.get i)) rest).map Row.terminal
    | _ => none
  terminal.orElse fun _ => do
    let r ← PacketDispatch.readRow lit i code
    if supported : r.val.IsTransfer then some (.transfer r.val supported r.property) else none

abbrev Profile {Φ : Type} (slots : List Bool) (lit : Φ → Option Bool) (k : Nat) :=
  (i : Fin (layout slots).length) → Row (layout slots) ((layout slots).get i) lit k

def readProfile {Φ : Type} {slots : List Bool} (lit : Φ → Option Bool) (k : Nat)
    (code : FiniteCFG Φ (layout slots).length 2 1) : Option (Profile slots lit k) :=
  let row i := readRow lit k i (code.block i)
  if ok : ∀ i, (row i).isSome = true then
    some fun i => (row i).get (ok i)
  else none

def Profile.expected {Φ : Type} {slots : List Bool} {lit : Φ → Option Bool} {k : Nat}
    (p : Profile slots lit k) : FiniteCFG Φ (layout slots).length 2 1 :=
  ⟨.br 0 (.pair (.bv 0) .unit), fun i => (p i).code⟩

/-- Only the terminal row reads this expression. At other rows the value
is unused by the native installer. -/
def Profile.output {Φ : Type} {slots : List Bool} {literals : Φ → Option Bool} {k : Nat}
    (p : Profile slots literals k) (i : Fin (layout slots).length) :
    Syntax.Expr [(layout slots).get i, Bit] (resultType k) :=
  match p i with
  | .terminal body => body.output
  | .transfer .. => .pair .unit (zeros k)

def Profile.returnPacket {Φ : Type} {slots : List Bool} {lit : Φ → Option Bool} {k : Nat}
    (p : Profile slots lit k) (caller : Payload Bit) (q : Packet (layout slots)) (tag : Tag) :
    Packet (Exits (resultType k)) :=
  packet tag ((p.output q.1).eval ((Syntax.emptyBindings.push caller).push q.2))

def Profile.machine {Φ : Type} {slots : List Bool} {lit : Φ → Option Bool} {k : Nat}
    (p : Profile slots lit k) : PacketDispatch.Machine Φ slots (resultType k) where
  row i := (p i).control
  returnPacket := p.returnPacket
  return_tag _ _ _ := rfl
  fallback := fallback k
  fallback_tag _ := rfl

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ} {slots : List Bool} {seed : V}
  {names : Fin ((layout slots).length + 2) ≃ K}

structure Checked (registers : List V) (source : CFG V K P.Instr) (literals : P.Instr → Option Bool) where
  admitted : Admission P (numberedInterface seed names) (fields registers) source
  profile : Profile slots literals registers.length
  readback : Recognize.NumberedReadback admitted profile.expected

/-- Check actual admission and exact numbered code, with the supplied register
list used by both live-out attachment and the public observer. -/
def admit? [DecidableEq κ] [DecidableEq P.Instr]
    (registers : List V) (source : CFG V K P.Instr) (literals : P.Instr → Option Bool) :
    Option (Checked (P := P) (seed := seed) (names := names) registers source literals) :=
  if count : source.blocks.length = (layout slots).length then do
    let a ← PacketLocal.admit (numberedInterface seed names) (fields registers) source
      (fun i => Identity.argumentType (Fin.cast count i))
    (Recognize.checkNumberedReadback a (readProfile literals registers.length) Profile.expected).map
      fun ⟨p, readback⟩ => ⟨a, p, readback⟩
  else none

noncomputable def observeNamed {Φ : Type} {σ : Type v} {d : Nat}
    (source : CFG V K Φ) (keys : Fin (d + 2) ≃ K) (registers : List V) (store : V → Value Runtime)
    (literals : Φ → Option Bool) (prim : StatePrimitives Φ σ) (s : σ) (selected : Tag → Bool) :=
  let A := resultType registers.length
  decorateOn prim selected (observeOn prim
    (LiveOut.observeRaw (LiveBit.rawWithLiterals literals)
      [keys ((0 : Tag).natAdd d), keys ((1 : Tag).natAdd d)] (fun _ => registers) source store)
    s (constructorDecoder A)) A

def compare? [DecidableEq P.Instr] {registers : List V} {source target : CFG V K P.Instr}
    {literals : P.Instr → Option Bool}
    (left : Option (Checked (P := P) (seed := seed) (names := names) registers source literals))
    (right : Option (Checked (P := P) (seed := seed) (names := names) registers target literals))
    (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature P.Instr))
    (caller : Payload Bit) (store store' : V → Value Runtime) (selected selected' : Tag → Bool) : Option Bool :=
  match left, right with
  | some lower, some upper =>
    if Silent.matchesCaller caller (store seed) && Silent.matchesCaller caller (store' seed) then
      some (lower.profile.machine.checkProduct configs caller upper.profile.machine replies selected selected')
    else none
  | _, _ => none

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
