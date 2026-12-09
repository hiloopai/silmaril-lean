module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Atomic.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Subtype.Defs

@[expose] public section

/-! # Wax full target validation: instruction types outside the certified core

The typing judgement `HasType C i s` for the instructions of the binary target
(`Target.BInstr`) that `Silmaril.Wasm.Module` cannot represent, and its checker
`instrType?`. The families covered are:

* wide arithmetic (`i64.add128`, `i64.sub128`, `i64.mul_wide_s/u`);
* threads (`atomic.fence` and every atomic memory access);
* stack switching (`cont.new`, `cont.bind`, `suspend`, `resume`, `resume_throw`,
  `resume_throw_ref`, `switch`, and `on` handler clauses).

The rules are those of `src/lib-wasm/validation.ml` of ocsigen/wax `v0.3.0` (commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`): the `Add128`…`Switch` cases of the
instruction checker, `lookup_cont_type`, `check_resume_table` and
`check_atomic_memarg`.

`s : Sig` is the instruction's type `[t₁*] → [t₂*]`: the operands it pops (bottom
first) and the results it pushes. Upstream pops operands against these types with
subtyping. Subsumption over an instruction sequence is the body validator's job, not
this judgement's.

The judgement is relative to a context `Ctx` that carries the module's defined types,
memories and tags, the enclosing labels, and two parameters:

* `sub`, the value subtyping relation. The rules use it only through `Ctx.subs`
  (pointwise subtyping), `Ctx.funcMatches` (function type matching) and `Ctx.equivs`
  (mutual subtyping). Every theorem here holds for every `sub`. `Validate.Module`'s
  `moduleCtx` sets it to the module's subtyping (`TypeEnv.valSub`: canonical rec-group
  equivalence, declared supertypes, exact types, `cont`/`nocont`).
* `exactAlloc`: whether custom descriptors are enabled. Upstream then types
  continuations allocated by `cont.new`/`cont.bind` as exact (`allocation_is_exact`).

The judgement is syntax-directed: an instruction in scope has at most one type
(`Thms`: `hasType_functional`). `instrType? C i = some s ↔ HasType C i s`
(`instrType?_eq_some_iff`). Instructions outside `InScope` have no rule here, and
`check` calls them out of scope, not invalid. In bodies they are typed by
`Validate.Plain` and `Validate.Body`.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- An instruction type `[t₁*] → [t₂*]`. -/
abbrev Sig := List BValType × List BValType

/-- The signature of a function type, without parameter names. -/
def sigOf (f : BFuncType) : Sig := (f.params.toList.map (·.2), f.results.toList)

/-- A validation context for the extension families. -/
structure Ctx where
  /-- The defined types, by type index (rec groups flattened). -/
  types : Array BSubType := #[]
  /-- The memories' limits, by memory index. -/
  memories : Array Limits := #[]
  /-- The type index of each tag's function type, by tag index. -/
  tags : Array Nat := #[]
  /-- The result types of the enclosing labels, innermost first. -/
  labels : List (List BValType) := []
  /-- Value subtyping. -/
  sub : BValType → BValType → Bool := fun a b => a == b
  /-- Custom descriptors are on: allocations are typed as exact references. -/
  exactAlloc : Bool := false
  /-- The canonical class of each defined type (`canonTable`). -/
  canon : Array (Nat × Nat) := #[]
  /-- The type index of each function, imports first. -/
  funcs : Array Nat := #[]
  /-- Whether a reference to each function is exact (defined functions and exact imports,
  under custom descriptors). -/
  funcExact : Array Bool := #[]
  /-- The tables' types. -/
  tables : Array (TableType Nat) := #[]
  /-- The globals' types. -/
  globals : Array BGlobalType := #[]
  /-- The element segments' reference types. -/
  elems : Array (RefType Nat) := #[]
  /-- The number of data segments. -/
  datas : Nat := 0
  /-- The current function's locals, parameters first. -/
  locals : Array BValType := #[]
  /-- The current function's results. -/
  returns : List BValType := []
  /-- The functions a `ref.func` in a body may name (declared outside function bodies). -/
  refs : List Nat := []

namespace Ctx

variable (C : Ctx)

/-- The type environment of the context. -/
def env : TypeEnv := ⟨C.types, C.canon⟩

/-- Pointwise subtyping of two result types (`result_subtype`). -/
def subs : List BValType → List BValType → Bool
  | [], [] => true
  | a :: as, b :: bs => C.sub a b && subs as bs
  | _, _ => false

/-- Mutual subtyping of two result types (`result_equivalent`). -/
def equivs (as bs : List BValType) : Bool := C.subs as bs && C.subs bs as

/-- `functype_matches`: `f <: g`, contravariant in parameters. -/
def funcMatches (f g : Sig) : Bool := C.subs g.1 f.1 && C.subs f.2 g.2

/-- The function type defined at index `x`. -/
def funcType? (x : Nat) : Option Sig :=
  match C.types[x]? with
  | some { typ := .func f, .. } => some (sigOf f)
  | _ => none

/-- `lookup_cont_type`: `x` defines `cont $y` and `y` is a function type; returns `y` and
its signature. -/
def contType? (x : Nat) : Option (Nat × Sig) :=
  match C.types[x]? with
  | some { typ := .cont y, .. } => (C.funcType? y).map (y, ·)
  | _ => none

/-- `cont_functype_of_heaptype`: the function type under a concrete continuation heap
type, exact or not. -/
def contOfHeap? : HeapType Nat → Option Sig
  | .type x | .exact x => (C.contType? x).map (·.2)
  | _ => none

/-- A tag's function type. -/
def tagType? (t : Nat) : Option Sig := C.tags[t]? >>= C.funcType?

/-- The heap type of an allocated continuation of type `x`. -/
def allocHeap (x : Nat) : HeapType Nat := if C.exactAlloc then .exact x else .type x

end Ctx

/-- A nullable reference to defined type `x`. -/
def refNullTo (x : Nat) : BValType := .ref ⟨true, .type x⟩

/-- `check_resume_table`, one clause: the handler is valid for a resumed continuation
with results `ts₂`. -/
inductive HandlerOk (C : Ctx) (ts₂ : List BValType) : OnClause Spelling.binary → Prop
  /-- `(on $tag $l)`: label `l` receives the tag's parameters, then a continuation
  `cont ([tag results] → ts₂)`. -/
  | onLabel {tag l : Nat} {g : Sig} {lts : List BValType} {r : RefType Nat} {k : Sig}
      (htag : C.tagType? tag = some g) (hlabel : C.labels[l]? = some lts)
      (hlen : lts.length = g.1.length + 1)
      (hparams : C.subs g.1 (lts.take g.1.length) = true)
      (hlast : lts.getLast? = some (.ref r)) (hcont : C.contOfHeap? r.typ = some k)
      (hmatch : C.funcMatches (g.2, ts₂) k = true) :
      HandlerOk C ts₂ (.onLabel tag l)
  /-- `(on $tag switch)`: the tag takes no parameters and its results are equivalent to
  `ts₂`. -/
  | onSwitch {tag : Nat} {g : Sig} (htag : C.tagType? tag = some g) (hnil : g.1 = [])
      (heq : C.equivs g.2 ts₂ = true) :
      HandlerOk C ts₂ (.onSwitch tag)

/-- The typing judgement of the instructions in scope. -/
inductive HasType (C : Ctx) : BInstr → Sig → Prop
  | add128 : HasType C .add128 ([.i64, .i64, .i64, .i64], [.i64, .i64])
  | sub128 : HasType C .sub128 ([.i64, .i64, .i64, .i64], [.i64, .i64])
  | mulWide (s : Signage) : HasType C (.mulWide s) ([.i64, .i64], [.i64, .i64])
  | atomicFence : HasType C .atomicFence ([], [])
  | atomic {mem : Nat} {op : AtomicOp} {m : MemArg} {l : Limits}
      (hmem : C.memories[mem]? = some l) (hop : AtomicExists op)
      (hm : AtomicMemArgOk l.addressType op m) :
      HasType C (.atomic mem op m) (addrVal l.addressType :: atomicOperands op, atomicResults op)
  | contNew {x y : Nat} {f : Sig} (hx : C.contType? x = some (y, f)) :
      HasType C (.contNew x) ([refNullTo y], [.ref ⟨false, C.allocHeap x⟩])
  /-- `cont.bind $x $y` binds the first `|px| - |py|` parameters of `x`. -/
  | contBind {x y x' y' : Nat} {f g : Sig}
      (hx : C.contType? x = some (x', f)) (hy : C.contType? y = some (y', g))
      (hlen : g.1.length ≤ f.1.length)
      (hmatch : C.funcMatches (f.1.drop (f.1.length - g.1.length), f.2) g = true) :
      HasType C (.contBind x y)
        (f.1.take (f.1.length - g.1.length) ++ [refNullTo x], [.ref ⟨false, C.allocHeap y⟩])
  | suspend {t : Nat} {g : Sig} (ht : C.tagType? t = some g) : HasType C (.suspend t) g
  | resume {x y : Nat} {f : Sig} {hs : List (OnClause Spelling.binary)}
      (hx : C.contType? x = some (y, f)) (hh : ∀ h ∈ hs, HandlerOk C f.2 h) :
      HasType C (.resume x hs) (f.1 ++ [refNullTo x], f.2)
  | resumeThrow {x y t : Nat} {f g : Sig} {hs : List (OnClause Spelling.binary)}
      (hx : C.contType? x = some (y, f)) (ht : C.tagType? t = some g)
      (hh : ∀ h ∈ hs, HandlerOk C f.2 h) :
      HasType C (.resumeThrow x t hs) (g.1 ++ [refNullTo x], f.2)
  | resumeThrowRef {x y : Nat} {f : Sig} {hs : List (OnClause Spelling.binary)}
      (hx : C.contType? x = some (y, f)) (hh : ∀ h ∈ hs, HandlerOk C f.2 h) :
      HasType C (.resumeThrowRef x hs) ([.ref ⟨true, .exn⟩, refNullTo x], f.2)
  /-- `switch $x $tag`: `x`'s last parameter is a continuation `inner`; the tag takes no
  parameters, and its results lie between `x`'s results and `inner`'s. -/
  | switch {x y t : Nat} {f g k : Sig} {r : RefType Nat}
      (hx : C.contType? x = some (y, f)) (hlast : f.1.getLast? = some (.ref r))
      (hinner : C.contOfHeap? r.typ = some k) (ht : C.tagType? t = some g)
      (hnil : g.1 = []) (h₁ : C.subs f.2 g.2 = true) (h₂ : C.subs g.2 k.2 = true) :
      HasType C (.switch x t) (f.1.dropLast ++ [refNullTo x], k.1)

/-- The instructions this judgement covers. -/
def InScope : BInstr → Prop
  | .add128 | .sub128 | .mulWide _ | .atomicFence | .atomic _ _ _
  | .contNew _ | .contBind _ _ | .suspend _ | .resume _ _ | .resumeThrow _ _ _
  | .resumeThrowRef _ _ | .switch _ _ => True
  | _ => False

/-- Decide `InScope`. -/
def inScope : BInstr → Bool
  | .add128 | .sub128 | .mulWide _ | .atomicFence | .atomic _ _ _
  | .contNew _ | .contBind _ _ | .suspend _ | .resume _ _ | .resumeThrow _ _ _
  | .resumeThrowRef _ _ | .switch _ _ => true
  | _ => false

/-- Check one handler clause. -/
def checkHandler (C : Ctx) (ts₂ : List BValType) : OnClause Spelling.binary → Bool
  | .onLabel tag l =>
    match C.tagType? tag, C.labels[l]? with
    | some g, some lts =>
      lts.length == g.1.length + 1 && C.subs g.1 (lts.take g.1.length) &&
        match lts.getLast? with
        | some (.ref r) =>
          match C.contOfHeap? r.typ with
          | some k => C.funcMatches (g.2, ts₂) k
          | none => false
        | _ => false
    | _, _ => false
  | .onSwitch tag =>
    match C.tagType? tag with
    | some g => g.1.isEmpty && C.equivs g.2 ts₂
    | none => false

/-- The type of an instruction in scope, or `none` if it is out of scope or invalid. -/
def instrType? (C : Ctx) : BInstr → Option Sig
  | .add128 | .sub128 => some ([.i64, .i64, .i64, .i64], [.i64, .i64])
  | .mulWide _ => some ([.i64, .i64], [.i64, .i64])
  | .atomicFence => some ([], [])
  | .atomic mem op m =>
    match C.memories[mem]? with
    | some l =>
      if AtomicExists op ∧ AtomicMemArgOk l.addressType op m then
        some (addrVal l.addressType :: atomicOperands op, atomicResults op)
      else none
    | none => none
  | .contNew x =>
    match C.contType? x with
    | some (y, _) => some ([refNullTo y], [.ref ⟨false, C.allocHeap x⟩])
    | none => none
  | .contBind x y =>
    match C.contType? x, C.contType? y with
    | some (_, f), some (_, g) =>
      if g.1.length ≤ f.1.length ∧
          C.funcMatches (f.1.drop (f.1.length - g.1.length), f.2) g = true then
        some (f.1.take (f.1.length - g.1.length) ++ [refNullTo x],
          [.ref ⟨false, C.allocHeap y⟩])
      else none
    | _, _ => none
  | .suspend t => C.tagType? t
  | .resume x hs =>
    match C.contType? x with
    | some (_, f) => if hs.all (checkHandler C f.2) then some (f.1 ++ [refNullTo x], f.2) else none
    | none => none
  | .resumeThrow x t hs =>
    match C.contType? x, C.tagType? t with
    | some (_, f), some g =>
      if hs.all (checkHandler C f.2) then some (g.1 ++ [refNullTo x], f.2) else none
    | _, _ => none
  | .resumeThrowRef x hs =>
    match C.contType? x with
    | some (_, f) =>
      if hs.all (checkHandler C f.2) then some ([.ref ⟨true, .exn⟩, refNullTo x], f.2)
      else none
    | none => none
  | .switch x t =>
    match C.contType? x, C.tagType? t with
    | some (_, f), some g =>
      match f.1.getLast? with
      | some (.ref r) =>
        match C.contOfHeap? r.typ with
        | some k =>
          if g.1 = [] ∧ C.subs f.2 g.2 = true ∧ C.subs g.2 k.2 = true then
            some (f.1.dropLast ++ [refNullTo x], k.1)
          else none
        | none => none
      | _ => none
    | _, _ => none
  | _ => none

/-- The outcome of checking one instruction. -/
inductive Verdict where
  | ok (s : Sig)
  /-- In scope, and no rule applies. -/
  | invalid
  /-- Not covered by this judgement (certified core, or a later increment). -/
  | outOfScope
  deriving Repr, DecidableEq

/-- Check one instruction. -/
def check (C : Ctx) (i : BInstr) : Verdict :=
  if inScope i then (match instrType? C i with | some s => .ok s | none => .invalid)
  else .outOfScope

end Silmaril.Wasm.Wax.Full.Validate
