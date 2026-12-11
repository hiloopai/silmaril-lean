module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Observations
public import Silmaril.Logic.Lem.Directives.Linker.Combinators

/-! # The actual five-method Ord dictionary and the native argument orders -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Arithmetic
open Core
open Standard.VerifiedTargets (unfoldTerm)
open Classes.Dictionary (pack project)
open Indreln.Binders (global)
open Scalar (Comparison)

def Domain.prefix (k : Domain) (alt : Bool) :=
  match k with
  | .naturals => if alt then "natural" else "nat"
  | .integers => if alt then "int" else "integer"
  | .rationals => "rational"
  | .int32 => "int32"
  | .int64 => "int64"

abbrev srcTy (k : Domain) (alt : Bool) := (Kind.num k).source alt
abbrev ordTy (a : Ty 0) := a.arr (a.arr Collections.ordering)

def position : Comparison → Fin 4
  | .lt => 0 | .le => 1 | .gt => 2 | .ge => 3

def relation : Fin 4 → Comparison := ![.lt,.le,.gt,.ge]

def direction (isa : Bool) : Comparison → Comparison × Bool
  | .gt => if isa then (.lt,true) else (.gt,false)
  | .ge => if isa then (.le,true) else (.ge,false)
  | r => (r,false)

variable {t ss} (d : Standard.Linked t ss) (k : Domain) (alt : Bool)

def testKey (r : Comparison) : Elaboration.Key := ["Num", k.prefix alt ++ r.suffix]

/-- Only Isabelle's fixed-width greater-than methods are ordinary
definitions. Check their bodies against the reversed primitive. -/
def sourceDirection (t : Surface.Target) (k : Domain) (r : Comparison) :=
  if k.fixed then direction (t == .isabelle) r else (r,false)

structure Method (r : Comparison) where
  sym : d.development.world.frag.Const ⟨0, comparison (srcTy k alt)⟩
  found : d.development.world.lookup (testKey k alt (sourceDirection t k r).1) = some ⟨_, sym⟩
  job : Agreement.provided d (testKey k alt (sourceDirection t k r).1)

def method? (r : Comparison) : Option (Method d k alt r) := do
  let key := testKey k alt (sourceDirection t k r).1
  let x ← Shallow.value? d.development key ⟨0, comparison (srcTy k alt)⟩
  if e : x.key = key ∧ Agreement.provided d key then
    return ⟨x.symbol, (congrArg _ e.1.symm).trans x.found, e.2⟩
  else none

structure Dictionary where
  compare : Closed d.development.world.frag (ordTy (srcTy k alt))
  methods : (r : Comparison) → Method d k alt r

def dictionary? : Option (Dictionary d k alt) := do
  let x ← Shallow.value? d.development ["Num", k.prefix alt ++ "Compare"] ⟨0, ordTy (srcTy k alt)⟩
  let a ← method? d k alt .lt
  let b ← method? d k alt .le
  let c ← method? d k alt .gt
  let e ← method? d k alt .ge
  return ⟨global x.symbol, fun r => match r with
    | .lt => a | .le => b | .gt => c | .ge => e⟩

variable {d k alt}

def Method.term {r} (m : Method d k alt r) : Closed d.development.world.frag (comparison (srcTy k alt)) :=
  if (sourceDirection t k r).2 then .app (Directives.Linker.Examples.flip _ _ _) (global m.sym)
  else global m.sym

def fieldTypes (a : Ty 0) : Fin 5 → Ty 0 := Fin.cases (ordTy a) (fun _ => comparison a)

def Dictionary.fields (L : Dictionary d k alt) :
    (i : Fin 5) → Closed d.development.world.frag (fieldTypes (srcTy k alt) i) :=
  Fin.cases L.compare (fun i => (L.methods (relation i)).term)

def Dictionary.op (L : Dictionary d k alt) (r : Comparison) :
    Closed d.development.world.frag (comparison (srcTy k alt)) :=
  project d.development.world.data (pack d.development.world.data L.fields) (position r).succ

/-- Keep named primitives so anonymous interpretations with function values
need no equality test. Expand instance packs and the inline comparator. -/
def retain (t : Surface.Target) (name : Elaboration.Key) : Bool :=
  let n := name.getLastD ""
  !(n.startsWith "#instance" || n.endsWith "Compare" ||
    (t == .isabelle && name.head? == some "Num" && ["int32Greater","int32GreaterEqual","int64Greater","int64GreaterEqual"].contains n))

def matches? {a} (x y : Closed d.development.world.frag a) :=
  Directives.Linker.compareBodiesWith (s := ⟨0, a⟩) d.development.world.symbolEq
    (unfoldTerm d.development.files.extension (retain t) x)
    (unfoldTerm d.development.files.extension (retain t) y)

def sourceNeg (neg : Bool) (u : Closed d.development.world.frag .bool) : Closed d.development.world.frag .bool :=
  if neg then .app (.app (.app ((Data.cond .bool).map d.development.world.data) u) (.bool false)) (.bool true) else u

def nativeNeg (neg : Bool) (u : Closed F .bool) : Closed F .bool :=
  if neg then .app (head .neg) u else u

def sourceBody? (d : Standard.Linked t ss) : (neg : Bool) → (v : Closed d.development.world.frag .bool) →
    Option {w : Closed d.development.world.frag .bool // v = sourceNeg (d := d) neg w}
  | false, u => some ⟨u,rfl⟩
  | true, .app (.app (.app (a := .bool) op w) (.bool false)) (.bool true) => do
    let f : Closed d.development.world.frag _ := (Data.cond .bool).map d.development.world.data
    let h ← Directives.Linker.sameSyntaxWith d.development.world.symbolEq op.erase f.erase
    return ⟨w, congrArg (fun a => Term.app (.app (.app a w) (.bool false)) (.bool true))
      (Term.erase_injective h.down)⟩
  | true, _ => none

def nativeBody? : (neg : Bool) → (u : Closed F .bool) →
    Option {w : Closed F .bool // u = nativeNeg neg w}
  | false, u => some ⟨u,rfl⟩
  | true, .app (a := .bool) f x => (same? f (head .neg)).map fun e =>
    ⟨x, congrArg (fun a => Term.app a x) e.down⟩
  | true, _ => none

variable (d) {key} (q : Shallow.NamedClaim d.development key) (u : Closed F .bool)

structure Ordered where
  on : t = .hol ∨ t = .isabelle
  kind : Domain
  alternate : Bool
  test : Comparison
  neg : Bool
  dict : Dictionary d kind alternate
  src : Closed d.development.world.frag .bool
  split : Directives.Linker.beta q.claim.term = sourceNeg (d := d) neg src
  operands : Operands (srcTy kind alternate) src
  source : (matches? (d := d) operands.op (dict.op test)).isSome
  body : Closed F .bool
  args : Operands (Kind.num kind).ty body
  wrapper : u = nativeNeg neg body
  op : args.op = head (.test kind (direction (t == .isabelle) test).1)
  left : (Kind.num kind).view alternate d.prepared.types (Source.eval d operands.lhs) =
    eval (if (direction (t == .isabelle) test).2 then args.rhs else args.lhs)
  right : (Kind.num kind).view alternate d.prepared.types (Source.eval d operands.rhs) =
    eval (if (direction (t == .isabelle) test).2 then args.lhs else args.rhs)

def orderedAt? (on : t = .hol ∨ t = .isabelle) (neg : Bool) (k : Domain) (alt : Bool)
    (r : Comparison) : Option (Ordered d q u) := do
  let source := Directives.Linker.beta q.claim.term
  let ⟨v, split⟩ ← sourceBody? d neg source
  let x ← operands? (srcTy k alt) v
  let ⟨w, wrap⟩ ← nativeBody? neg u
  let a ← operands? (Kind.num k).ty w
  let dir := direction (t == .isabelle) r
  let f ← same? a.op (head (.test k dir.1))
  let left : (Kind.num k).carrier := eval (if dir.2 then a.rhs else a.lhs)
  let right : (Kind.num k).carrier := eval (if dir.2 then a.lhs else a.rhs)
  let l : (Kind.num k).carrier := (Kind.num k).view alt d.prepared.types (Source.eval d x.lhs)
  let h : (Kind.num k).carrier := (Kind.num k).view alt d.prepared.types (Source.eval d x.rhs)
  if eq : l = left ∧ h = right then
    let L ← dictionary? d k alt
    if ok : (matches? (d := d) x.op (L.op r)).isSome then
      return ⟨on, k, alt, r, neg, L, v, split, x, ok, w, a, wrap, f.down, eq.1, eq.2⟩
    else none
  else none

def ordered? : Option (Ordered d q u) := do
  if supported : Adapter.prover t then
    have on : t = .hol ∨ t = .isabelle := by
      cases t <;> first | exact Or.inl rfl | exact Or.inr rfl | cases supported
    [false,true].findSome? fun neg => domains.findSome? fun k =>
      [false,true].findSome? fun alt => tests.findSome? (orderedAt? d q u on neg k alt)
  else none

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Arithmetic
