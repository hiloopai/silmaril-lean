module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Decl.Defs

@[expose] public section

/-! # Declarative typing with the bottom types of unreachable code

WebAssembly 3.0 types unreachable code with a bottom value type `bot`, below every value
type, and a bottom reference type, below every reference type. After `unreachable`,
`br`, `return` or `throw`, the declarative rules may choose these types. So
`unreachable; select; ref.is_null` is valid: `select` at type `bot` gives `bot`, and
`bot` is below every reference type. `SeqT` (`Decl`) has no bottom types and rejects it.
The checker, like the specification's algorithm and upstream, accepts it.

This judgement adds the bottom types. Operand types are `Opd`: `val t`, `bot`, or
`botRef`. Here `Opd` is the declarative syntax of the specification's bottom types, not
the checker's state.

* `OMatches C o t`: operand type `o` matches value type `t`.
* `InstrB C ι i a b ι'`: instruction `i` takes operand types `a` to `b`, bottom first.
  - `lift`: every `InstrT` rule, with each operand matched.
  - `poly`: a stack-polymorphic `InstrT` rule may produce any operand types.
  - Three rules propagate bottom operands: `select` (`bot` in, `bot` or the other type
    out), `ref.as_non_null` (bottom in, `botRef` out) and `br_on_null` (bottom in,
    `botRef` out).
  - Structured rules over `SeqOkB` bodies.
* `SeqB`: composition with a frame.
* `SeqOkB`: a body whose final operand types match the results.

`DeclBot.Thms` proves that the checker is sound for it on the fragment `fragF3`. That
fragment is `fragF2` plus unreachable code, the stack-polymorphic instructions
`unreachable`, `br`, `br_table`, `return`, `return_call*`, `throw` and `throw_ref`,
`br_on_null`, `br_on_non_null`, `br_on_cast*`, `br_on_cast_desc_eq*`, `ref.cast_desc_eq`,
`ref.get_desc`, the extern/any conversions, `try_table` and legacy `try` (closed under
nesting).
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- Operand type `o` matches value type `t`. -/
def Ctx.OMatches (C : Ctx) : Opd → BValType → Prop
  | .val u, t => C.Matches u t
  | .bot, _ => True
  | .botRef, t => ∃ r, t = .ref r

def Ctx.OMatchesL (C : Ctx) : List Opd → List BValType → Prop
  | [], [] => True
  | o :: os, t :: ts => C.OMatches o t ∧ C.OMatchesL os ts
  | _, _ => False

/-- Instructions with nested bodies (or a wrapper), typed by their own rules here. -/
def structured : BInstr → Bool
  | .block .. | .loop .. | .if .. | .tryTable .. | .try .. | .hinted .. => true
  | _ => false

/-- The stack-polymorphic instructions. -/
def stackPoly : BInstr → Bool
  | .unreachable | .br _ | .brTable .. | .return | .returnCall _ | .returnCallRef _
  | .returnCallIndirect .. | .throw _ | .throwRef => true
  | _ => false

/-- A numeric or vector operand type, or `bot`. -/
def numVecOrBot : Opd → Bool
  | .val t => isNumVec t
  | .bot => true
  | .botRef => false

mutual

inductive InstrB : Ctx → Init → BInstr → List Opd → List Opd → Init → Prop
  | lift {C : Ctx} {ι i a b ι' a'} (h : InstrT C ι i a b ι') (hm : C.OMatchesL a' a)
      (hs : structured i = false) :
      InstrB C ι i a' (b.map .val) ι'
  | poly {C : Ctx} {ι i a b ι' a'} (h : InstrT C ι i a b ι') (hp : stackPoly i = true)
      (hm : C.OMatchesL a' a) (b' : List Opd) : InstrB C ι i a' b' ι'
  /-- `select` with a bottom operand: the result is the other operand (or `bot`). -/
  | selectBot {C : Ctx} {ι} (o₁ o₂ c : Opd) (h₁ : numVecOrBot o₁ = true)
      (h₂ : numVecOrBot o₂ = true) (hc : C.OMatches c .i32) (hb : o₁ = .bot ∨ o₂ = .bot) :
      InstrB C ι (.select none) [o₂, o₁, c] [if o₁ = .bot then o₂ else o₁] ι
  | refAsNonNullBot {C : Ctx} {ι} (o : Opd) (ho : o = .bot ∨ o = .botRef) :
      InstrB C ι .refAsNonNull [o] [.botRef] ι
  /-- `br_table` over operand types that match every label (with `bot`, labels of
  different types can share an operand). -/
  | brTable {C : Ctx} {ι ls d a'} (hl : ∀ l ∈ d :: ls, ∃ L, C.labels[l]? = some L ∧ C.OMatchesL a' L)
      (c : Opd) (hc : C.OMatches c .i32) (pre b' : List Opd) :
      InstrB C ι (.brTable ls d) (pre ++ a' ++ [c]) b' ι
  /-- `try_table`: the catch clauses are checked against the enclosing labels. -/
  | tryTable {C : Ctx} {ι bt cs body ps rs ι' a'} (hb : C.blockSig? bt = some (ps, rs))
      (hc : ∀ c ∈ cs, CatchT C c) (hm : C.OMatchesL a' ps)
      (h : SeqOkB (C.withLabel rs) ι body (ps.map .val) rs ι') :
      InstrB C ι (.tryTable () bt cs body) a' (rs.map .val) ι
  /-- Legacy `try`: the body, each `catch` (starting from its tag's parameters) and the
  `catch_all` (starting empty) produce the results. -/
  | «try» {C : Ctx} {ι bt body cs ca ps rs ι' a'} (hb : C.blockSig? bt = some (ps, rs))
      (hm : C.OMatchesL a' ps) (h : SeqOkB (C.withLabel rs) ι body (ps.map .val) rs ι')
      (hc : CatchesB C rs ι cs) (ha : CatchAllB C rs ι ca) :
      InstrB C ι (.try () bt body cs ca) a' (rs.map .val) ι
  /-- `br_on_non_null` with a bottom operand: the label's last type is a reference type,
  which the bottom reference matches. -/
  | brOnNonNullBot {C : Ctx} {ι l L t a'} (hl : C.labels[l]? = some (L ++ [t]))
      (ht : ∃ r, t = .ref r) (hm : C.OMatchesL a' L) (o : Opd) (ho : o = .bot ∨ o = .botRef) :
      InstrB C ι (.brOnNonNull l) (a' ++ [o]) (L.map .val) ι
  /-- The conversions on a bottom operand give a non-null reference. -/
  | externConvertAnyBot {C : Ctx} {ι} (o : Opd) (ho : o = .bot ∨ o = .botRef) :
      InstrB C ι .externConvertAny [o] [.val (.ref ⟨false, .extern⟩)] ι
  | anyConvertExternBot {C : Ctx} {ι} (o : Opd) (ho : o = .bot ∨ o = .botRef) :
      InstrB C ι .anyConvertExtern [o] [.val (.ref ⟨false, .any⟩)] ι
  | brOnNullBot {C : Ctx} {ι l L a'} (hl : C.labels[l]? = some L) (hm : C.OMatchesL a' L)
      (o : Opd) (ho : o = .bot ∨ o = .botRef) :
      InstrB C ι (.brOnNull l) (a' ++ [o]) (L.map .val ++ [.botRef]) ι
  | block {C : Ctx} {ι bt body ps rs ι' a'} (hb : C.blockSig? bt = some (ps, rs))
      (hm : C.OMatchesL a' ps) (h : SeqOkB (C.withLabel rs) ι body (ps.map .val) rs ι') :
      InstrB C ι (.block () bt body) a' (rs.map .val) ι
  | loop {C : Ctx} {ι bt body ps rs ι' a'} (hb : C.blockSig? bt = some (ps, rs))
      (hm : C.OMatchesL a' ps) (h : SeqOkB (C.withLabel ps) ι body (ps.map .val) rs ι') :
      InstrB C ι (.loop () bt body) a' (rs.map .val) ι
  | «if» {C : Ctx} {ι bt t e ps rs ι₁ ι₂ a'} (hb : C.blockSig? bt = some (ps, rs))
      (hm : C.OMatchesL a' (ps ++ [.i32]))
      (ht : SeqOkB (C.withLabel rs) ι t (ps.map .val) rs ι₁)
      (he : SeqOkB (C.withLabel rs) ι e (ps.map .val) rs ι₂) :
      InstrB C ι (.if () bt t e) a' (rs.map .val) ι

inductive SeqB : Ctx → Init → List BInstr → List Opd → List Opd → Init → Prop
  | nil {C : Ctx} {ι t} : SeqB C ι [] t t ι
  | cons {C : Ctx} {ι ι' ι'' i is pre a b c} (hi : InstrB C ι i a b ι')
      (hr : SeqB C ι' is (pre ++ b) c ι'') : SeqB C ι (i :: is) (pre ++ a) c ι''

inductive SeqOkB : Ctx → Init → List BInstr → List Opd → List BValType → Init → Prop
  | intro {C : Ctx} {ι is a c rs ι'} (h : SeqB C ι is a c ι') (hm : C.OMatchesL c rs) :
      SeqOkB C ι is a rs ι'

/-- Legacy `catch` handlers, each from its exception tag's parameters. -/
inductive CatchesB : Ctx → List BValType → Init → List (Nat × List BInstr) → Prop
  | nil {C rs ι} : CatchesB C rs ι []
  | cons {C rs ι t h cs ps ι'} (ht : C.tagType? t = some (ps, []))
      (hh : SeqOkB (C.withLabel rs) ι h (ps.map .val) rs ι') (hr : CatchesB C rs ι cs) :
      CatchesB C rs ι ((t, h) :: cs)

/-- The legacy `catch_all` handler, from an empty stack. -/
inductive CatchAllB : Ctx → List BValType → Init → Option (List BInstr) → Prop
  | none {C rs ι} : CatchAllB C rs ι none
  | some {C rs ι h ι'} (hh : SeqOkB (C.withLabel rs) ι h [] rs ι') : CatchAllB C rs ι (some h)

end

/-- A function body, with the bottom types. -/
def BodyB (C : Ctx) (nParams : Nat) (body : List BInstr) : Prop :=
  ∃ ι', SeqOkB { C with labels := [C.returns] } (Array.ofFn (n := C.locals.size) (·.1 < nParams))
    body [] C.returns ι'

/-- `fragF2` with unreachable code: adds the stack-polymorphic instructions and
`br_on_null`, closed under `block`, `loop` and `if`. -/
def fragF3Flat (i : BInstr) : Bool :=
  fragF1 i || match i with
    | .unreachable | .br _ | .brTable .. | .return | .returnCall _ | .returnCallRef _
    | .returnCallIndirect .. | .throw _ | .throwRef | .brOnNull _ | .brOnNonNull _
    | .brOnCast .. | .brOnCastFail .. | .externConvertAny | .anyConvertExtern | .refGetDesc _
    | .refCastDescEq _ | .brOnCastDescEq .. | .brOnCastDescEqFail .. => true
    | _ => false

mutual
def fragF3 : BInstr → Bool
  | .block _ _ b | .loop _ _ b => fragF3L b
  | .if _ _ t e => fragF3L t && fragF3L e
  | .tryTable _ _ _ b => fragF3L b
  | .try _ _ b cs ca => fragF3L b && fragF3C cs && fragF3O ca
  | i => fragF3Flat i

def fragF3L : List BInstr → Bool
  | [] => true
  | i :: is => fragF3 i && fragF3L is

def fragF3C : List (Nat × List BInstr) → Bool
  | [] => true
  | (_, h) :: cs => fragF3L h && fragF3C cs

def fragF3O : Option (List BInstr) → Bool
  | none => true
  | some h => fragF3L h
end

/-- A `hinted` wrapper (advisory metadata kept inside a body). -/
def isHintedNode : BInstr → Bool
  | .hinted .. => true
  | _ => false

/-- `unreachable; select; ref.is_null`: valid with the bottom types, not in `SeqT`. -/
def botSelectSeq : List BInstr := [.unreachable, .select none, .refIsNull]

end Silmaril.Wasm.Wax.Full.Validate
