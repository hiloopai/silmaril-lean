module

public import Silmaril.Cerberus.Bmc.ConcreteSelection.Defs
public import Silmaril.Cerberus.Bmc.InitializedCandidate.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedGuardReadout

open Core CoreAdapter CoreVariadic Core.Dynamics Preexec
open ConcreteSelection (TypedPure Evaluates)

variable {a : Type}

/-- Supplied integer observation at the left action of a named motif. This
has no RF or memory semantics. -/
abbrev ReadResults := Path → Int

/-- Optional read observations indexed by the actual sequence site. Only
selected named motifs consult this map. -/
abbrev ReadCells := Path → Option Int

def ReadResults.cells (results : ReadResults) : ReadCells := fun q => some (results (child q 0))

/-- Scope for the right child, with no termination premise. A named motif
matches the supplied result; wildcard sequences keep the parent scope. -/
def sequenceEnv (results : ReadCells) (p : Path) (env : Env) (pat : Pattern Sym) : Option Env :=
  match pat with
  | .mk _ (.base (none, _)) => some env
  | .mk _ (.base (some _, .loaded .integer)) =>
    (results p).bind (fun z => DirectScalarCandidate.bindResult pat z env)
  | _ => none

mutual
/-- Emit selected actions in source order with a caller-chosen row representation. Read only the pure predicates and
let RHSs reached on the selected paths. This is lexical readout, not Core
stepping: there is no pure-result evaluation, action execution or joining. -/
inductive CollectsWith (file : Program) (fuel : Nat) (results : ReadCells)
    {Row : Type} (emit : Env → Occurrence Codec.wireModel a → Row) :
    Env → Path → E Codec.wireModel a → List Row → Prop where
  | pure {env : Env} {p : Path} {ann : List Annot} {pe : TypedPure} :
      CollectsWith file fuel results emit env p (.mk ann (.pure pe)) []
  | action {env : Env} {p : Path} {ann : List Annot} {act : PolarizedAction Codec.wireModel a BaseType Sym} :
      CollectsWith file fuel results emit env p (.mk ann (.action act)) [emit env (p, act)]
  | branch {env : Env} {p : Path} {ann : List Annot} {cond : TypedPure} {x y : E Codec.wireModel a}
      {b : Bool} {ids : List Row} :
      Evaluates file fuel env cond b →
      CollectsWith file fuel results emit env (child p (if b then 0 else 1)) (if b then x else y) ids →
      CollectsWith file fuel results emit env p (.mk ann (.if_ cond x y)) ids
  | let_ {env : Env} {p : Path} {ann pann : List Annot} {s : Sym} {rhs : TypedPure}
      {x : E Codec.wireModel a} {b : Bool} {bs : Bindings} {ids : List Row} :
      Evaluates file fuel env rhs b → matchPattern (.mk pann (.base (some s, .boolean))) (boolean b) = some bs →
      CollectsWith file fuel results emit (extendEnv bs env) (child p 0) x ids →
      CollectsWith file fuel results emit env p (.mk ann (.let_ (.mk pann (.base (some s, .boolean))) rhs x)) ids
  | weak {env body : Env} {p : Path} {ann : List Annot} {pat : Pattern Sym} {x y : E Codec.wireModel a}
      {xs ys : List Row} :
      sequenceEnv results p env pat = some body → CollectsWith file fuel results emit env (child p 0) x xs →
      CollectsWith file fuel results emit body (child p 1) y ys →
      CollectsWith file fuel results emit env p (.mk ann (.wseq pat x y)) (xs ++ ys)
  | strong {env body : Env} {p : Path} {ann : List Annot} {pat : Pattern Sym} {x y : E Codec.wireModel a}
      {xs ys : List Row} :
      sequenceEnv results p env pat = some body → CollectsWith file fuel results emit env (child p 0) x xs →
      CollectsWith file fuel results emit body (child p 1) y ys →
      CollectsWith file fuel results emit env p (.mk ann (.sseq pat x y)) (xs ++ ys)
  | bound {env : Env} {p : Path} {ann : List Annot} {x : E Codec.wireModel a} {ids : List Row} :
      CollectsWith file fuel results emit env (child p 0) x ids → CollectsWith file fuel results emit env p (.mk ann (.bound x)) ids
  | par {env : Env} {p : Path} {ann : List Annot} {xs : List (E Codec.wireModel a)} {ids : List Row} :
      CollectsWithArms file fuel results emit env p 0 xs ids → CollectsWith file fuel results emit env p (.mk ann (.par xs)) ids

/-- Each parallel arm starts in the same lexical parent environment. -/
inductive CollectsWithArms (file : Program) (fuel : Nat) (results : ReadCells)
    {Row : Type} (emit : Env → Occurrence Codec.wireModel a → Row) :
    Env → Path → Nat → List (E Codec.wireModel a) → List Row → Prop where
  | nil {env : Env} {p : Path} {i : Nat} : CollectsWithArms file fuel results emit env p i [] []
  | cons {env : Env} {p : Path} {i : Nat} {x : E Codec.wireModel a} {xs : List (E Codec.wireModel a)}
      {l r : List Row} :
      CollectsWith file fuel results emit env (child p i) x l → CollectsWithArms file fuel results emit env p (i + 1) xs r →
      CollectsWithArms file fuel results emit env p i (x :: xs) (l ++ r)
end

/-- Selected action IDs (the original readout). -/
abbrev Collects (file : Program) (fuel : Nat) (results : ReadCells) :=
  CollectsWith (a := a) file fuel results (fun _ o => pathId o.1)

abbrev CollectsArms (file : Program) (fuel : Nat) (results : ReadCells) :=
  CollectsWithArms (a := a) file fuel results (fun _ o => pathId o.1)

/-- The initialized carrier's ordinary active IDs in source order. The
parameter initializer is separate from the Core body readout. -/
def ordinaryIds {σ : Type} {param : ScalarParamInit.Parameter} {input : ScalarParamInit.ScalarInputs param}
    {keys : CoreDirectData.InputKeys} {e : E Codec.wireModel a}
    (p : InitializedCandidate.Profile σ param input keys e) (v : σ) : List ActionId :=
  (p.metadata.preexec.actions.filter (fun a => a.guard v)).map Preexec.Action.id

/-- The partial observation need only be present at selected named motifs.
The right-action ID identifies selection, not report visibility. -/
def Ready (results : ReadCells) (sites : List (DirectScalarCandidate.SeqSite Codec.wireModel a))
    (ids : List ActionId) : Prop :=
  ∀ q pann s x y, (q, .mk pann (.base (some s, .loaded .integer)), x, y) ∈ sites →
    pathId (child q 1) ∈ ids → ∃ z, results q = some z

end Silmaril.Cerberus.Bmc.InitializedGuardReadout
