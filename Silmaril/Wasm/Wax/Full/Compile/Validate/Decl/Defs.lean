module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Body.Defs

@[expose] public section

/-! # Wax full target validation: declarative instruction typing

An inductive typing judgement for target instruction sequences, independent of the
executable checker (`Validate.Body`). It follows the declarative rules of WebAssembly 3.0
(`3.3-validation.instructions`): an instruction has a type `[t₁*] → [t₂*]`, and sequences
compose with a frame and with subsumption.

* `InstrT C ι i a b ι'`: instruction `i` consumes operands `a` and produces `b` (both
  bottom first). `ι` and `ι'` record which locals are initialized before and after (the
  3.0 local-initialization effect).
* `SeqT C ι is a b ι'`: the sequence `is` takes a stack `a` to `b`. Each instruction acts
  on the top of the stack (frame `pre`), after subsumption of its operands (`C.subs`).

How the rules are sourced:

* **Typing tables.** The judgement does not mention `checkSeq`, `checkInstr`, `St`,
  `Opd`, or the polymorphic-stack algorithm. Fixed-type instructions take their type from
  the rule tables already shared with the checker:
  - the inductive `HasType`, for extension instructions;
  - `plainType?`, for ordinary instructions.

  Both tables are per-instruction definitions, not an algorithm.
* **Stack-dependent and polymorphic instructions** have their own rules, with type
  variables, as in the specification:
  - stack-dependent: `drop`, `select`, `ref.is_null`, `ref.as_non_null`, the extern/any
    conversions, `ref.get_desc`;
  - branches: `br_if`, `br_on_*`;
  - stack-polymorphic: `unreachable`, `br`, `br_table`, `return*`, `throw*`.
* **Structured control** (`block`, `loop`, `if`, `try_table`, legacy `try`) is typed by
  rules on block bodies (`SeqOk`, which allows output subsumption).

`Decl.Thms` relates this judgement to the checker. It states which fragments are covered
by soundness and by completeness, and under which conditions.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

abbrev Init := Array Bool

/-- Matching for subsumption: the reflexive closure of `C.sub`. Subtyping is reflexive
in the specification, so the judgement does not depend on `C.sub` being reflexive. -/
def Ctx.Matches (C : Ctx) (u t : BValType) : Prop := u = t ∨ C.sub u t = true

/-- Pointwise matching of two operand lists. -/
def Ctx.MatchesL (C : Ctx) : List BValType → List BValType → Prop
  | [], [] => True
  | u :: us, t :: ts => C.Matches u t ∧ C.MatchesL us ts
  | _, _ => False

/-- The block type `bt`, as a function type (no `BM`). -/
def Ctx.blockSig? (C : Ctx) : Option (BlockType Spelling.binary) → Option Sig
  | none => some ([], [])
  | some (.valType t) => if C.valOk t then some ([], [t]) else none
  | some (.typeUse x) => C.funcType? x

/-- A `catch` clause of `try_table`, declaratively. -/
inductive CatchT (C : Ctx) : Catch Spelling.binary → Prop
  | catch {t l ps L} (ht : C.tagType? t = some (ps, [])) (hl : C.labels[l]? = some L)
      (hm : C.subs ps L = true) : CatchT C (.catch t l)
  | catchRef {t l ps L} (ht : C.tagType? t = some (ps, [])) (hl : C.labels[l]? = some L)
      (hm : C.subs (ps ++ [.ref ⟨false, .exn⟩]) L = true) : CatchT C (.catchRef t l)
  | catchAll {l L} (hl : C.labels[l]? = some L) (hm : C.subs [] L = true) : CatchT C (.catchAll l)
  | catchAllRef {l L} (hl : C.labels[l]? = some L)
      (hm : C.subs [.ref ⟨false, .exn⟩] L = true) : CatchT C (.catchAllRef l)

mutual

/-- Instruction typing. -/
inductive InstrT : Ctx → Init → BInstr → List BValType → List BValType → Init → Prop
  -- Fixed-type instructions.
  | ext {C : Ctx} {ι i a b} (h : HasType C i (a, b)) : InstrT C ι i a b ι
  | plain {C : Ctx} {ι i a b} (hs : plainScope i = true) (h : plainType? C i = some (a, b)) :
      InstrT C ι i a b ι
  -- Stack-dependent instructions, with type variables.
  | nop {C : Ctx} {ι} : InstrT C ι .nop [] [] ι
  | drop {C : Ctx} {ι} (t : BValType) : InstrT C ι .drop [t] [] ι
  | select {C : Ctx} {ι} (t : BValType) (hn : isNumVec t = true) :
      InstrT C ι (.select none) [t, t, .i32] [t] ι
  | selectT {C : Ctx} {ι} (t : BValType) (hv : C.valOk t = true) :
      InstrT C ι (.select (some [t])) [t, t, .i32] [t] ι
  | localGet {C : Ctx} {ι x t} (h : C.locals[x]? = some t) (hi : defaultable t = true ∨ ι[x]? = some true) :
      InstrT C ι (.localGet x) [] [t] ι
  | localSet {C : Ctx} {ι x t} (h : C.locals[x]? = some t) :
      InstrT C ι (.localSet x) [t] [] (ι.setIfInBounds x true)
  | localTee {C : Ctx} {ι x t} (h : C.locals[x]? = some t) :
      InstrT C ι (.localTee x) [t] [t] (ι.setIfInBounds x true)
  | refIsNull {C : Ctx} {ι} (r : RefType Nat) : InstrT C ι .refIsNull [.ref r] [.i32] ι
  | refAsNonNull {C : Ctx} {ι} (r : RefType Nat) :
      InstrT C ι .refAsNonNull [.ref r] [.ref ⟨false, r.typ⟩] ι
  -- The conversions keep the operand's nullability: `[(ref null? ht)] → [(ref null? extern)]`
  -- for `ht` in the `any` hierarchy (and dually).
  | externConvertAny {C : Ctx} {ι} (r : RefType Nat)
      (h : C.sub (.ref r) (.ref ⟨true, .any⟩) = true) :
      InstrT C ι .externConvertAny [.ref r] [.ref ⟨r.nullable, .extern⟩] ι
  | anyConvertExtern {C : Ctx} {ι} (r : RefType Nat)
      (h : C.sub (.ref r) (.ref ⟨true, .extern⟩) = true) :
      InstrT C ι .anyConvertExtern [.ref r] [.ref ⟨r.nullable, .any⟩] ι
  | refGetDesc {C : Ctx} {ι x d} (exact : Bool)
      (h : ∃ fs fin sup b, C.types[x]? = some ⟨.struct fs, sup, fin, some d, b⟩) :
      InstrT C ι (.refGetDesc x) [.ref ⟨true, if exact then .exact x else .type x⟩]
        [.ref ⟨false, if exact then .exact d else .type d⟩] ι
  | brIf {C : Ctx} {ι l L} (hl : C.labels[l]? = some L) : InstrT C ι (.brIf l) (L ++ [.i32]) L ι
  | brOnNull {C : Ctx} {ι l L} (hl : C.labels[l]? = some L) (r : RefType Nat) :
      InstrT C ι (.brOnNull l) (L ++ [.ref r]) (L ++ [.ref ⟨false, r.typ⟩]) ι
  | brOnNonNull {C : Ctx} {ι l L t} (hl : C.labels[l]? = some (L ++ [t]))
      (r : RefType Nat) (hr : C.sub (.ref ⟨false, r.typ⟩) t = true) :
      InstrT C ι (.brOnNonNull l) (L ++ [.ref r]) L ι
  | brOnCast {C : Ctx} {ι l L t r₁ r₂} (hl : C.labels[l]? = some (L ++ [t])) (hc : C.castOk r₁ r₂ = true)
      (hr : C.sub (.ref r₂) t = true) :
      InstrT C ι (.brOnCast l r₁ r₂) (L ++ [.ref r₁]) (L ++ [.ref (Ctx.diff r₁ r₂)]) ι
  | brOnCastFail {C : Ctx} {ι l L t r₁ r₂} (hl : C.labels[l]? = some (L ++ [t]))
      (hc : C.castOk r₁ r₂ = true) (hr : C.sub (.ref (Ctx.diff r₁ r₂)) t = true) :
      InstrT C ι (.brOnCastFail l r₁ r₂) (L ++ [.ref r₁]) (L ++ [.ref r₂]) ι
  | refCastDescEq {C : Ctx} {ι r t d} (ht : C.castTop? r = some t) (hd : C.descOperand r.typ = .ok d) :
      InstrT C ι (.refCastDescEq r) [.ref ⟨true, t⟩, d] [.ref r] ι
  | brOnCastDescEq {C : Ctx} {ι l L t r₁ r₂ d} (hl : C.labels[l]? = some (L ++ [t]))
      (hc : C.castOk r₁ r₂ = true) (hr : C.sub (.ref r₂) t = true)
      (hd : C.descOperand r₂.typ = .ok d) :
      InstrT C ι (.brOnCastDescEq l r₁ r₂) (L ++ [.ref r₁, d]) (L ++ [.ref (Ctx.diff r₁ r₂)]) ι
  | brOnCastDescEqFail {C : Ctx} {ι l L t r₁ r₂ d} (hl : C.labels[l]? = some (L ++ [t]))
      (hc : C.castOk r₁ r₂ = true) (hr : C.sub (.ref (Ctx.diff r₁ r₂)) t = true)
      (hd : C.descOperand r₂.typ = .ok d) :
      InstrT C ι (.brOnCastDescEqFail l r₁ r₂) (L ++ [.ref r₁, d]) (L ++ [.ref r₂]) ι
  -- Stack-polymorphic instructions: any `a` below, any `b` above.
  | unreachable {C : Ctx} {ι} (a b : List BValType) : InstrT C ι .unreachable a b ι
  | br {C : Ctx} {ι l L} (hl : C.labels[l]? = some L) (a b : List BValType) :
      InstrT C ι (.br l) (a ++ L) b ι
  | brTable {C : Ctx} {ι ls d L} (hl : ∀ l ∈ d :: ls, ∃ L', C.labels[l]? = some L' ∧ C.subs L L' = true)
      (a b : List BValType) : InstrT C ι (.brTable ls d) (a ++ L ++ [.i32]) b ι
  | «return» {C : Ctx} {ι} (a b : List BValType) : InstrT C ι .return (a ++ C.returns) b ι
  | returnCall {C : Ctx} {ι f ps rs} (hf : C.funcSig? f = some (ps, rs)) (hr : C.subs rs C.returns = true)
      (a b : List BValType) : InstrT C ι (.returnCall f) (a ++ ps) b ι
  | returnCallRef {C : Ctx} {ι x ps rs} (hf : C.funcType? x = some (ps, rs))
      (hr : C.subs rs C.returns = true) (a b : List BValType) :
      InstrT C ι (.returnCallRef x) (a ++ ps ++ [refNullTo x]) b ι
  | returnCallIndirect {C : Ctx} {ι tb tu tt ps rs} (ht : C.tables[tb]? = some tt)
      (hft : C.sub (.ref tt.reftype) (.ref ⟨true, .func⟩) = true)
      (hf : C.funcType? tu = some (ps, rs)) (hr : C.subs rs C.returns = true)
      (a b : List BValType) :
      InstrT C ι (.returnCallIndirect tb tu) (a ++ ps ++ [addrVal tt.limits.addressType]) b ι
  | throw {C : Ctx} {ι t ps} (ht : C.tagType? t = some (ps, [])) (a b : List BValType) :
      InstrT C ι (.throw t) (a ++ ps) b ι
  | throwRef {C : Ctx} {ι} (a b : List BValType) : InstrT C ι .throwRef (a ++ [.ref ⟨true, .exn⟩]) b ι
  -- Structured control: locals initialized inside a block are forgotten at its end.
  | block {C : Ctx} {ι bt body ps rs ι'} (hb : C.blockSig? bt = some (ps, rs))
      (h : SeqOk (C.withLabel rs) ι body ps rs ι') : InstrT C ι (.block () bt body) ps rs ι
  | loop {C : Ctx} {ι bt body ps rs ι'} (hb : C.blockSig? bt = some (ps, rs))
      (h : SeqOk (C.withLabel ps) ι body ps rs ι') : InstrT C ι (.loop () bt body) ps rs ι
  | «if» {C : Ctx} {ι bt t e ps rs ι₁ ι₂} (hb : C.blockSig? bt = some (ps, rs))
      (ht : SeqOk (C.withLabel rs) ι t ps rs ι₁) (he : SeqOk (C.withLabel rs) ι e ps rs ι₂) :
      InstrT C ι (.if () bt t e) (ps ++ [.i32]) rs ι
  | tryTable {C : Ctx} {ι bt cs body ps rs ι'} (hb : C.blockSig? bt = some (ps, rs))
      (hc : ∀ c ∈ cs, CatchT C c) (h : SeqOk (C.withLabel rs) ι body ps rs ι') :
      InstrT C ι (.tryTable () bt cs body) ps rs ι
  | «try» {C : Ctx} {ι bt body cs ca ps rs ι'} (hb : C.blockSig? bt = some (ps, rs))
      (h : SeqOk (C.withLabel rs) ι body ps rs ι')
      (hc : CatchesT C rs ι cs)
      (ha : CatchAllT C rs ι ca) :
      InstrT C ι (.try () bt body cs ca) ps rs ι
  | hinted {C : Ctx} {ι i a b ι' hs} (h : InstrT C ι i a b ι') : InstrT C ι (.hinted hs i) a b ι'

/-- Sequence typing: frame and operand subsumption at every instruction. -/
inductive SeqT : Ctx → Init → List BInstr → List BValType → List BValType → Init → Prop
  | nil {C : Ctx} {ι t} : SeqT C ι [] t t ι
  | cons {C : Ctx} {ι ι' ι'' i is pre a a' b c} (hi : InstrT C ι i a b ι') (hs : C.MatchesL a' a)
      (hr : SeqT C ι' is (pre ++ b) c ι'') : SeqT C ι (i :: is) (pre ++ a') c ι''

/-- A block body: a sequence followed by subsumption of its results. -/
inductive SeqOk : Ctx → Init → List BInstr → List BValType → List BValType → Init → Prop
  | intro {C : Ctx} {ι is a c c' ι'} (h : SeqT C ι is a c' ι') (hs : C.MatchesL c' c) :
      SeqOk C ι is a c ι'

/-- Legacy `catch` handlers: each starts with its tag's parameters. -/
inductive CatchesT : Ctx → List BValType → Init → List (Nat × List BInstr) → Prop
  | nil {C rs ι} : CatchesT C rs ι []
  | cons {C rs ι t h cs ps ι'} (ht : C.tagType? t = some (ps, []))
      (hh : SeqOk (C.withLabel rs) ι h ps rs ι') (hr : CatchesT C rs ι cs) :
      CatchesT C rs ι ((t, h) :: cs)

/-- The legacy `catch_all` handler, if any: it starts from an empty stack. -/
inductive CatchAllT : Ctx → List BValType → Init → Option (List BInstr) → Prop
  | none {C rs ι} : CatchAllT C rs ι none
  | some {C rs ι h ι'} (hh : SeqOk (C.withLabel rs) ι h [] rs ι') : CatchAllT C rs ι (some h)

end

/-- A function body is typed: from no operands to the results, with the parameters
initialized and the results as the outermost label. -/
def BodyT (C : Ctx) (nParams : Nat) (body : List BInstr) : Prop :=
  ∃ ι', SeqOk { C with labels := [C.returns] } (Array.ofFn (n := C.locals.size) (·.1 < nParams))
    body [] C.returns ι'

/-! ## Relating checker states to declarative stacks -/

/-- A declarative stack (bottom first) as checker operands (top first). -/
def vals (xs : List BValType) : List Opd := xs.reverse.map .val

/-- The checker state of a reachable stack `xs` with locals `ι`. -/
def stOf (xs : List BValType) (ι : Init) : St := ⟨vals xs, false, ι⟩

/-- The fragment where the checker is complete for `SeqT` (`Decl.Thms`): fixed-type
instructions, `nop`, `drop`, `local.*` and `br_if`. -/
def fragF0 (i : BInstr) : Bool :=
  inScope i || plainScope i ||
  match i with
  | .nop | .drop | .localGet _ | .localSet _ | .localTee _ | .brIf _ => true
  | _ => false

/-- The straight-line fragment where checker acceptance is proved sound: `fragF0` plus the
stack-dependent `select`, `ref.is_null` and `ref.as_non_null`. -/
def fragF1 (i : BInstr) : Bool :=
  fragF0 i ||
  match i with
  | .select _ | .refIsNull | .refAsNonNull => true
  | _ => false

mutual
/-- `fragF1` closed under `block`, `loop`, `if` and `try_table`: structured code without
unreachable code. -/
def fragF2 : BInstr → Bool
  | .block _ _ b | .loop _ _ b => fragF2L b
  | .if _ _ t e => fragF2L t && fragF2L e
  | .tryTable _ _ _ b => fragF2L b
  | i => fragF1 i

def fragF2L : List BInstr → Bool
  | [] => true
  | i :: is => fragF2 i && fragF2L is
end

/-! ## Conditions on the subtyping relation -/

/-- The properties of `C.sub` under which the checker returns principal results
(`Decl.Thms`: `checkSeq_principal`). They hold for the subtyping of a module context
(`Decl.Module`). -/
structure Ctx.SubLaws (C : Ctx) : Prop where
  refl : ∀ t, C.sub t t = true
  trans : ∀ a b c, C.sub a b = true → C.sub b c = true → C.sub a c = true
  /-- Removing nullability is monotone. -/
  nonNull : ∀ r s : RefType Nat, C.sub (.ref r) (.ref s) = true →
    C.sub (.ref ⟨false, r.typ⟩) (.ref ⟨false, s.typ⟩) = true
  /-- Only references are below a reference type. -/
  refKind : ∀ u (r : RefType Nat), C.sub u (.ref r) = true → ∃ r', u = .ref r'
  /-- Numeric and vector types have no proper subtypes. -/
  numInv : ∀ u t, isNumVec t = true → C.sub u t = true → u = t

/-! ## Witnesses for the conditions of `Decl.Thms` -/

/-- A context whose `sub` relates nothing, not even a type to itself. -/
def irreflCtx : Ctx := { locals := #[.i32], sub := fun _ _ => false }

def irreflSeq : List BInstr := [.const (.i32 0), .localSet 0]

/-- A reflexive `sub` with `(ref null eq) <: (ref null any)`. -/
def eqAnyCtx : Ctx :=
  { sub := fun u t => u == t || (u == .ref ⟨true, .eq⟩ && t == .ref ⟨true, .any⟩) }

end Silmaril.Wasm.Wax.Full.Validate
