module

public import Silmaril.Formats.JsonQuery.Defs
public import Silmaril.Formats.JsonQuery.Category.Defs
public import Mathlib.Data.Finset.Dedup

/-!
# `jq` results on finite sets of path observations (`JsonQuery.JqPathSupport`)

A **path observation** of a document is the answer of every singular read path
(`JsonPathProfile.ReadPath`, including end-relative steps `$[#-d]` / `$[-d]`) on it:

* `.ok (some v)`: the path reaches `v`; a present JSON `null` is `.ok (some (.scalar none))`;
* `.ok none`: a **miss** (absent key, index out of range, or wrong container kind);
* `.error e`: an **invalid lookup** (a duplicate matching key).

`Prog` is an explicit, static `jq` fragment whose outputs are determined by finitely many
path observations: one typed path read (`.a[0][-1]`), literals, comma `p, q`, array
collection `[p]`, and object projection `{k₁: r₁, …, kₙ: rₙ}` with literal keys and
single-read values. It is not a claim about `jq` in general.

* `Prog.schedule` is the ordered read schedule, with repetitions; `Prog.support` is its
  finite set (`Finset`). Outputs follow the schedule, never an enumeration of the set,
  so output order and multiplicity do not depend on how the set is ordered.
* `Prog.outputs ω` assembles the outputs from **one joint observation** `ω` of a single
  document, so values read at different paths stay correlated (collected into the same
  array or object). Failures name the first failing read in schedule order and keep
  miss (`ReadFailure.miss`) apart from invalid lookup (`ReadFailure.invalid`).
* `Prog.toExpr` is the `jq` expression the program denotes.

Theorems (`JqPathSupport.Thms`): observation extensionality on the support, factorization
through the support, reach characterization of success, agreement with `Jq.eval` on
scalar-Unicode documents, and commuting squares under decoding and along the categories
of `JsonQuery.Category` (`liftVariant`, `liftFormat`).
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.JqPathSupport

open CategoryTheory
open JsonPathProfile (ReadPath)

/-! ## Documents and path observations -/

/-- Documents: exact RFC 8259 wire ASTs (member order, duplicates, UTF-16 keys, decimals). -/
abbrev Doc : Type := JsonWire.Ast JsonWire.Decimal

/-- One path observation: value, miss (`.ok none`) or invalid lookup (`.error _`). -/
abbrev Obs : Type := JsonPathProfile.Lookup JsonWire.Decimal

/-- A joint observation of every read path on one document. -/
abbrev Observation : Type := ReadPath → Obs

/-- The path observation of a document. -/
def observe (doc : Doc) : Observation := JsonPathProfile.resolve doc

/-- Why a scheduled read produced no value. -/
inductive ReadFailure where
  /-- The read path resolved to `.ok none`: nothing is there. -/
  | miss (path : ReadPath)
  /-- The read path resolved to `.error error`: the lookup itself is invalid. -/
  | invalid (path : ReadPath) (error : JsonWire.Path.LookupError)
  deriving DecidableEq, Repr

/-- Outputs of a program on an observation: an ordered value list, or the first failure. -/
abbrev Out : Type := Except ReadFailure (List Doc)

/-- Read one observation; a present `null` is a value, not a miss. -/
def readObs (path : ReadPath) : Obs → Except ReadFailure Doc
  | .ok (some v) => .ok v
  | .ok none => .error (.miss path)
  | .error e => .error (.invalid path e)

/-- Read a list of paths in order, stopping at the first failure. -/
def readAll (ω : Observation) : List ReadPath → Except ReadFailure (List Doc)
  | [] => .ok []
  | p :: ps => do
    let v ← readObs p (ω p)
    let vs ← readAll ω ps
    pure (v :: vs)

/-- Read the values of literal-keyed fields in order, stopping at the first failure. -/
def readFields (ω : Observation) : List (String × ReadPath) →
    Except ReadFailure (List (String × Doc))
  | [] => .ok []
  | (k, p) :: rest => do
    let v ← readObs p (ω p)
    let vs ← readFields ω rest
    pure ((k, v) :: vs)

/-- The object members `jq` builds for `{k₁: v₁, …}`: left to right, later keys overwrite. -/
def projectMembers (kvs : List (String × Doc)) : List (String × Doc) :=
  kvs.foldl (fun acc kv => Jq.setAssoc acc kv.1 kv.2) []

/-! ## The static fragment -/

/-- A static `jq` program whose outputs are determined by finitely many path reads. -/
inductive Prog where
  /-- One typed path read, `.k[i][-d]…` (`readPathToJqExpr`). -/
  | read (path : ReadPath)
  /-- A literal; it reads nothing. -/
  | lit (value : Jq.Literal)
  /-- `lhs, rhs`: the outputs of `lhs`, then those of `rhs`. -/
  | comma (lhs rhs : Prog)
  /-- `[body]`: one array of all outputs of `body`. -/
  | collect (body : Prog)
  /-- `{k₁: r₁, …, kₙ: rₙ}` with literal keys and one path read per value. -/
  | project (fields : List (String × ReadPath))

namespace Prog

/-- The `jq` expression a program denotes. -/
def toExpr : Prog → Jq.Expr
  | .read p => readPathToJqExpr p
  | .lit l => .lit l
  | .comma a b => .comma a.toExpr b.toExpr
  | .collect a => .array (some a.toExpr)
  | .project fs => .object (fs.map fun kp => ⟨.lit kp.1, readPathToJqExpr kp.2⟩)

/-- The read schedule: every read in output order, with repetitions. -/
def schedule : Prog → List ReadPath
  | .read p => [p]
  | .lit _ => []
  | .comma a b => a.schedule ++ b.schedule
  | .collect a => a.schedule
  | .project fs => fs.map Prod.snd

/-- The finite support: the set of paths the program reads. -/
def support (P : Prog) : Finset ReadPath := P.schedule.toFinset

/-- Outputs assembled from one joint observation. -/
def outputs (ω : Observation) : Prog → Out
  | .read p => (readObs p (ω p)).map fun v => [v]
  | .lit l => .ok [Jq.evalLiteral l]
  | .comma a b => do
    let xs ← a.outputs ω
    let ys ← b.outputs ω
    pure (xs ++ ys)
  | .collect a => do
    let xs ← a.outputs ω
    pure [Jq.JsonCarrier.mkArray xs]
  | .project fs => do
    let kvs ← readFields ω fs
    pure [Jq.JsonCarrier.mkObject (projectMembers kvs)]

/-- Outputs from an observation of the support only (paths outside it are never read). -/
def outputsOn (P : Prog) (ω : P.support → Obs) : Out :=
  P.outputs fun p => if h : p ∈ P.support then ω ⟨p, h⟩ else .ok none

/-- Well-formedness for agreement: every scheduled read reaches a value (possibly `null`). -/
def AllReach (P : Prog) (doc : Doc) : Prop :=
  ∀ p ∈ P.schedule, ∃ v, JsonPathProfile.resolve doc p = .ok (some v)

/-- Programs that only read and concatenate: their outputs are the schedule's values. -/
def IsReadStream : Prog → Prop
  | .read _ => True
  | .comma a b => a.IsReadStream ∧ b.IsReadStream
  | _ => False

end Prog

/-! ## Byte-level `jq` and the path-observation categories -/

/-- Decode RFC 8259 bytes and evaluate a program's `jq` expression. -/
def jqOnWireBytes (P : Prog) (bytes : Bytes) (env : Jq.Env Doc := Jq.Env.empty) :
    Except JsonDocError (Jq.Outcome Doc) :=
  (parseWireBytes bytes).map (Jq.eval env P.toExpr)

/-- The path-observation variant of wire ASTs. -/
abbrev pathVariant : JsonVariant ReadPath Obs := ⟨Doc, JsonPathProfile.resolve⟩

/-- RFC 8259 bytes decoded to wire ASTs and observed along read paths. -/
abbrev wireFormat : JsonFormat ReadPath Obs :=
  ⟨Bytes, pathVariant, fun b => (parseWireBytes b).toOption⟩

universe v w

/-- Any path-observation variant answers every program of the fragment. -/
def liftVariant (X : JsonVariant.{0, 0, v} ReadPath Obs) : JsonVariant.{0, 0, v} Prog Out :=
  ⟨X.Ast, fun a P => P.outputs (X.denote a)⟩

/-- A path-observation morphism preserves every program's outputs. -/
def liftVariantHom {X Y : JsonVariant.{0, 0, v} ReadPath Obs} (f : X ⟶ Y) :
    liftVariant X ⟶ liftVariant Y :=
  ⟨f.onAst, fun a P => congrArg (Prog.outputs · P) (funext (f.denote_onAst a))⟩

/-- Lifting path observations to program outputs is a functor. -/
def liftVariantFunctor : JsonVariant.{0, 0, v} ReadPath Obs ⥤ JsonVariant.{0, 0, v} Prog Out where
  obj := liftVariant
  map := liftVariantHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A path-observation format answers every program on its inputs. -/
def liftFormat (F : JsonFormat.{0, 0, v, w} ReadPath Obs) : JsonFormat.{0, 0, v, w} Prog Out :=
  ⟨F.Bytes, liftVariant F.variant, F.decode⟩

/-- Format morphisms lift with the same bytes and decoding square. -/
def liftFormatHom {F G : JsonFormat.{0, 0, v, w} ReadPath Obs} (f : F ⟶ G) :
    liftFormat F ⟶ liftFormat G :=
  ⟨f.onBytes, liftVariantHom f.onVariant, f.decode_onBytes⟩

/-- Lifting formats is a functor over `liftVariantFunctor`. -/
def liftFormatFunctor :
    JsonFormat.{0, 0, v, w} ReadPath Obs ⥤ JsonFormat.{0, 0, v, w} Prog Out where
  obj := liftFormat
  map := liftFormatHom
  map_id _ := rfl
  map_comp _ _ := rfl

end Silmaril.Formats.JsonQuery.JqPathSupport
