module

public import Silmaril.Cerberus.Bmc.CoreOccurrenceIds.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreDirectData

open Core CoreAdapter CorePreexec Preexec ScopedBody

variable {M : MemoryModel} {a : Type}

abbrev InputKeys := Digest × Nat → Bool
abbrev TypedExpr (M : MemoryModel) (a : Type) := Expr M a BaseType Sym

/-- A direct normalized C load, not a subexpression or evaluated memory read. -/
def loadShape : TypedExpr M a → Option (IntegerBaseType × Sym)
  | .mk _ (.action (.mk _ (.mk _ _ (.load
      (.mk _ .ctype (.val (.ctype (.mk _ (.basic (.integer (.signed rank)))))))
      (.mk _ (.object .pointer) (.sym ptr)) _)))) => some (rank, ptr)
  | _ => none

/-- A direct normalized C store with a symbolic loaded-integer RHS. -/
def storeShape : TypedExpr M a → Option (IntegerBaseType × Sym × Sym)
  | .mk _ (.action (.mk _ (.mk _ _ (.store _
      (.mk _ .ctype (.val (.ctype (.mk _ (.basic (.integer (.signed rank)))))))
      (.mk _ (.object .pointer) (.sym ptr)) (.mk _ (.loaded .integer) (.sym value)) _)))) =>
      some (rank, ptr, value)
  | _ => none

/-- Marked keys are assumed to have empty incoming source taint. No binder
can write to a marked key (including across a source traversal of both arms). -/
def Link (inputs : InputKeys) (s : Sym) (x y : TypedExpr M a) : Prop :=
  match loadShape x, storeShape y with
  | some (r, rp), some (w, wp, value) =>
      r = w ∧ value.key = s.key ∧ inputs rp.key = true ∧ inputs wp.key = true ∧ inputs s.key = false
  | _, _ => False

instance (inputs : InputKeys) (s : Sym) (x y : TypedExpr M a) : Decidable (Link inputs s x y) := by
  unfold Link
  split <;> infer_instance

abbrev Taints := Digest × Nat → List ActionId

/-- A source taint snapshot need only be empty at the specified input keys. -/
def Clean (inputs : InputKeys) (env : Taints) : Prop :=
  ∀ k, inputs k = true → env k = []

/-- Models the singleton result taint of `Load0` copied into a named base pattern. -/
def bindLoad (env : Taints) (s : Sym) (src : ActionId) : Taints :=
  fun k => if k = s.key then [src] else env k

/-- Local source taint rules: the load reads its address taint before binding;
then the store reads address and value taints in the updated table. -/
def sourcePair (env : Taints) (s : Sym) (x y : TypedExpr M a) (src dst : ActionId) :
    Option DependencyCandidates :=
  match loadShape x, storeShape y with
  | some (_, rp), some (_, wp, value) =>
    let next := bindLoad env s src
    some ⟨(env rp.key).map (·, src) ++ (next wp.key).map (·, dst), (next value.key).map (·, dst), []⟩
  | _, _ => none

def literalBool : Pexpr M BaseType Sym → Option Bool
  | .mk _ .boolean (.val .true) => some true
  | .mk _ .boolean (.val .false) => some false
  | _ => none

def seqNode (mode : SeqMode) (p : Pattern Sym) (x y : TypedExpr M a) : ExprNode M a BaseType Sym :=
  match mode with
  | .weak => .wseq p x y
  | .strong => .sseq p x y

/-- Independent candidate rules for this fragment. The named sequence adds a
single pre-filter edge from the load result to its direct use as a store
value. Literal branches concatenate both arms, without inspecting activity. -/
inductive Derives (inputs : InputKeys) : Path → TypedExpr M a → Scope Unit → Edges → Prop where
  | pure {p : Path} {ann pann : List Annot} :
      Derives inputs p (.mk ann (.pure (.mk pann .unit (.val .unit)))) .terminal []
  | seq {p : Path} {ann pann : List Annot} {s : Sym} {x y : TypedExpr M a}
      {src dst : ActionId} (mode : SeqMode) : Link inputs s x y →
      CoreOccurrenceIds.idOf (child p 0) = some src → CoreOccurrenceIds.idOf (child p 1) = some dst →
      Derives inputs p (.mk ann (seqNode mode (.mk pann (.base (some s, .loaded .integer))) x y))
        (.binary none .terminal .terminal) [(src, dst)]
  | branch {p : Path} {ann : List Annot} {c : Pexpr M BaseType Sym}
      {x y : TypedExpr M a} {t : Bool} {l r : Scope Unit} {xs ys : Edges} :
      literalBool c = some t → Derives inputs (child p 0) x l xs → Derives inputs (child p 1) y r ys →
      Derives inputs p (.mk ann (.if_ c x y)) (.binary (some (fun _ => t)) l r) (xs ++ ys)
  | bound {p : Path} {ann : List Annot} {x : TypedExpr M a} {t : Scope Unit} {xs : Edges} :
      Derives inputs (child p 0) x t xs → Derives inputs p (.mk ann (.bound x)) (.unary t) xs

def certifyPair (inputs : InputKeys) (p : Path) (ann pann : List Annot) (s : Sym)
    (mode : SeqMode) (x y : TypedExpr M a) :
    Option {out : Scope Unit × Edges //
      Derives inputs p (.mk ann (seqNode mode (.mk pann (.base (some s, .loaded .integer))) x y)) out.1 out.2} :=
  if h : Link inputs s x y then
    match hl : CoreOccurrenceIds.idOf (child p 0), hr : CoreOccurrenceIds.idOf (child p 1) with
    | some src, some dst => some ⟨⟨.binary none .terminal .terminal, [(src, dst)]⟩, .seq mode h hl hr⟩
    | _, _ => none
  else none

/-- Check the entire body, including inactive branches. The original adapter
never has to evaluate a sequence result or a store operand. -/
def certify (inputs : InputKeys) (p : Path) (e : TypedExpr M a) :
    Option {out : Scope Unit × Edges // Derives inputs p e out.1 out.2} :=
  match e with
  | .mk ann node =>
    match node with
    | .pure pe =>
      match pe with
      | .mk _ .unit (.val .unit) => some ⟨⟨.terminal, []⟩, .pure⟩
      | _ => none
    | .wseq pat x y =>
      match pat with
      | .mk pann (.base (some s, .loaded .integer)) => certifyPair inputs p ann pann s .weak x y
      | _ => none
    | .sseq pat x y =>
      match pat with
      | .mk pann (.base (some s, .loaded .integer)) => certifyPair inputs p ann pann s .strong x y
      | _ => none
    | .if_ c x y =>
      match h : literalBool c with
      | none => none
      | some t => do
        let l ← certify inputs (child p 0) x
        let r ← certify inputs (child p 1) y
        return ⟨⟨.binary (some (fun _ => t)) l.val.1 r.val.1, l.val.2 ++ r.val.2⟩, .branch h l.property r.property⟩
    | .bound x => do
      let o ← certify inputs (child p 0) x
      return ⟨⟨.unary o.val.1, o.val.2⟩, .bound o.property⟩
    | _ => none
termination_by structural e

/-- No externally supplied candidates: only the direct data fragment contributes. -/
def candidates (data : Edges) : DependencyCandidates := ⟨[], data, []⟩

/-- Append source candidate lists in traversal order. -/
def appendDeps (x y : DependencyCandidates) : DependencyCandidates :=
  ⟨x.addr ++ y.addr, x.data ++ y.data, x.ctrl ++ y.ctrl⟩

/-- Source-rule traversal of the narrow fragment, independent of `Link` and
of the checker. The left branch updates the table seen by the right branch,
as in the pinned static traversal; literal guards contribute no control edges. -/
def sourceWalk (env : Taints) (p : Path) (e : TypedExpr M a) : Option (Taints × DependencyCandidates) :=
  let pair := fun pat x y => do
    let .mk _ (.base (some s, _)) := pat | none
    let src ← CoreOccurrenceIds.idOf (child p 0)
    let dst ← CoreOccurrenceIds.idOf (child p 1)
    let deps ← sourcePair env s x y src dst
    return (bindLoad env s src, deps)
  match e with
  | .mk _ node =>
    match node with
    | .pure _ => some (env, candidates [])
    | .wseq pat x y | .sseq pat x y => pair pat x y
    | .if_ c x y => do
      let _ ← literalBool c
      let (next, l) ← sourceWalk env (child p 0) x
      let (last, r) ← sourceWalk next (child p 1) y
      return (last, appendDeps l r)
    | .bound x => sourceWalk env (child p 0) x
    | _ => none
termination_by structural e

def derive (inputs : InputKeys) (p : Path) (e : TypedExpr M a) : Option (Scope Unit × Edges) :=
  (certify inputs p e).map Subtype.val

/-- Use only certified guards and derived candidates. The existing body adapter
sees the original syntax, and its ordinary `po` filter remains unchanged. -/
def generate (inputs : InputKeys) (e : TypedExpr M a) : Option (Preexecution Unit) := do
  let (scope, data) ← derive inputs [] e
  let rows ← CoreActionMetadata.collect CoreOccurrenceIds.idOf (CoreActionMetadata.occurrences [] e)
  (CoreAdapter.lowerPreexec (scope.facts (fun p _ => CoreActionMetadata.Entries.leafAt rows p)) e (candidates data)).toOption

end Silmaril.Cerberus.Bmc.CoreDirectData
