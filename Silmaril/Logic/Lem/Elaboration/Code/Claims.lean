module

public import Silmaril.Logic.Lem.Elaboration.Code.Annotations
public import Silmaril.Logic.Lem.Elaboration.Resolve.Check

/-! # Closing source claims over ordinary type parameters and universal binders -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

abbrev claimSymbols : Fragment := ⟨fun s => Key × Option (SourceInputs s)⟩

/-- Keep canonical identities, using the plain source scheme of a
dictionary-taking symbol when its declaring component recognizes it.
This view supplies types only. No term or model is imported from it. -/
def World.claimSignatures (w : World) (ns : Namespace) : World where
  frag := claimSymbols
  data := fun _ _ => ([], none)
  lists := fun _ _ => ([], none)
  lookup k := do
    let ⟨s, _⟩ ← w.lookup k
    let plain := w.rules.bind fun r => r.sourceScheme ns k s
    if let some ⟨sig, args⟩ := plain then return ⟨sig, k, some args⟩
    return ⟨s, k, none⟩
  model := fun s _ δ => (s.body.denote δ).point

/-- Transparent grouping around a logical claim preserves its binders and
matrix. Do not cross any other operator, including negation. -/
def leadingUniversal : Surface.ExprNode → Option (List (Surface.Binder Surface.Expr) × Surface.Expr)
  | .quant true bs body => some (bs, body)
  | .paren ⟨_, e⟩ | .block ⟨_, e⟩ => leadingUniversal e
  | _ => none

/-- Only unrestricted names can move from the syntax to the sentence context. -/
def universalNames (bs : List (Surface.Binder Surface.Expr)) : Option (List String) :=
  bs.mapM fun b => match b with
    | .name x => some x.val
    | .list .. | .set .. => none

structure Domains (d : Nat) where
  params : List String
  ctx : Ctx params.length d

/-- Reserve the first metavariables for the binders, in source order. Solve
the Boolean constraint together with all global instances. Only residuals
visible in binder domains may become parameters. -/
def inferDomains {F : Fragment} {d} (u : Inference.Expr F d) : Option (Domains d) := do
  let g := Inference.generate (n := 0) (fun i => .var i.val) d u
  let μ ← Inference.solve (g.problem (some .bool))
  let xs := ((List.range d).flatMap fun i => (μ i).vars).eraseDups
  guard (!xs.isEmpty && (Inference.Result.mk g μ).residuals.all (xs.contains ·))
  let ps := xs.map fun i => "#" ++ toString i
  -- A singleton context reduces to a native function space even under a
  -- variable environment index, without unfolding the solver at that index.
  let Γ := fun (i : Fin d) => Inference.Pattern.decode Fin.elim0
    (Inference.Pattern.quantify xs) (μ (if d == 1 then 0 else i.val))
  return ⟨ps, (show xs.length = ps.length by simp [ps]) ▸ Γ⟩

/-- Only the type instances of source-facing symbols cross this boundary. -/
def inputProposals {n : Nat} : {d : Nat} → Linked claimSymbols n d → List (String × Ty n)
  | _, .global r => (r.sym.2.map fun propose => propose r.args).getD []
  | _, .app f x => inputProposals f ++ inputProposals x
  | _, .lam _ e => inputProposals e
  | _, _ => []

def hasProposals : {d : Nat} → Inference.Expr claimSymbols d → Bool
  | _, .global c => c.2.isSome
  | _, .app f x => hasProposals f || hasProposals x
  | _, .lam e => hasProposals e
  | _, _ => false

def matrixInputs {n d : Nat} (Γ : Ctx n d) (u : Inference.Expr claimSymbols d) :
    List (String × Ty n) :=
  if !hasProposals u then [] else
  match Inference.infer Γ u (some .bool) with
  | some p => if p.residuals.isEmpty then inputProposals (p.link Ty.param fun _ => .bool) else []
  | none => []

def inputNames {n : Nat} (extra : List (String × Ty n)) (ls : List String) :=
  extra.map Prod.fst ++ ls

def inputCtx {n : Nat} {ls : List String} (Γ : Ctx n ls.length) :
    (extra : List (String × Ty n)) → Ctx n (inputNames extra ls).length
  | [] => Γ
  | (_, a) :: xs => (inputCtx Γ xs).push a

def dictionaryInput (name : String) : Bool := "#dictionary:".toList.isPrefixOf name.toList

/-- Private names are outside the source identifier grammar. Reject
collisions, including two dictionary types proposed at the same key. -/
def validInputs {n : Nat} (extra : List (String × Ty n)) (ls : List String) : Bool :=
  extra.all (fun x => dictionaryInput x.1) && decide (inputNames extra ls).Nodup

/-- Fresh types for a Boolean operand. Distinct occurrences must have
disjoint names, even when they use the same source binder spelling. -/
structure ClauseInputs where
  params : List String
  types : List (Ty params.length)
  extra : {n : Nat} → (Fin params.length → Ty n) → List (String × Ty n)

def ClauseInputs.names (c : ClauseInputs) (span : Surface.Span) : List String :=
  c.params.map fun p => "#claim:" ++ toString span.start.offset ++ ":" ++ p

/-- Look up every parameter before embedding local types in the whole
claim. Missing entries cannot silently specialize a polymorphic domain. -/
def ClauseInputs.indices (c : ClauseInputs) (span : Surface.Span) (ps : List String) :
    Option (Fin c.params.length → Ty ps.length) := do
  let id := fun i : Fin c.params.length => (c.names span)[i.val]'(by simp [names])
  if h : ∀ i : Fin c.params.length, id i ∈ ps then
    let σ := fun i : Fin c.params.length =>
      Ty.param (⟨ps.idxOf (id i), List.idxOf_lt_length_iff.mpr (h i)⟩ : Fin ps.length)
    return σ
  else none

def ClauseInputs.embed (c : ClauseInputs) (span : Surface.Span) (ps : List String) :
    Option (List (Ty ps.length)) := do
  let σ ← c.indices span ps
  return c.types.map (Ty.subst σ)

/-- For binder proposals only, a numeral has a fresh unknown type.
No symbol or literal from this view enters the checked matrix. -/
def matrixHint (w : World) (ns : Namespace) (ls : List String) :
    Nat → Surface.Expr → Option (Inference.Expr claimSymbols ls.length)
  | 0, _ => none
  | k+1, e =>
    let go := matrixHint w ns ls k
    match e.val with
    | .lit (.num ..) => some (.global (s := ⟨1, .param 0⟩) ([], none))
    | .quant all (.name x :: bs) body => do
      guard (ns.constructorAt [x.val]).isNone
      let rest := if bs.isEmpty then body else ⟨e.span, .quant all bs body⟩
      let u ← matrixHint w ns (x.val :: ls) k rest
      -- Anonymous type constraint for one quantifier over the new local.
      -- Retain the entire body, including its dictionary requirements.
      let q : Scheme := ⟨1, .arr (.arr (.param 0) .bool) .bool⟩
      return .app (.global (s := q) ([], none)) (.lam u)
    | .app f x => do return .app (← go f) (← go x)
    | .binop l op r => go ⟨e.span, operatorApp l op r⟩
    | .paren x | .block x => go x
    | _ => (resolveExpr (w.claimSignatures ns) ns (k+1) ls e).map Subtype.val

/-- Propose domains for a closed universal operand. Its quantifier
stays in the matrix and still requires the ordinary quantifier adapter. -/
def universalInputs (w : World) (ns : Namespace) (fuel : Nat) (src : Surface.Expr) :
    Option ClauseInputs := do
  let .quant true bs body := src.val | none
  let ls ← universalNames bs
  guard (ls.Nodup ∧ ∀ x ∈ ls, ns.constructorAt [x] = none)
  let u ← matrixHint w ns ls fuel body
  let ds ← inferDomains u
  return ⟨ds.params, List.ofFn ds.ctx, fun σ => matrixInputs (fun i => (ds.ctx i).subst σ) u⟩

/-- Generalize a nullary argument only when the result is determined
and every residual occurs in the argument type. Constructor predicates
use the expected Boolean result. An empty list can also occur under a
scalar observation, for example `length []`. -/
def nullaryInput (w : World) (ns : Namespace) (fuel : Nat) (src : Surface.Expr) :
    Option ClauseInputs := do
  let .app _ x := src.val | none
  let hint ← match x.val with
    | .ident path => do
      guard (ns.constructorAt (components path)).isSome
      pure (some Ty.bool)
    | .list [] => pure none
    | _ => none
  let u ← resolveExpr (w.claimSignatures ns) ns fuel [] src
  let p ← Inference.infer (n := 0) Fin.elim0 u.val hint
  let xs := p.residuals
  guard (!xs.isEmpty && p.type.vars.isEmpty)
  let .app _ (.global r) := p.link Fin.elim0 (Inference.Pattern.quantify xs) | none
  let ps := xs.map fun i => "#" ++ toString i
  let a := (show xs.length = ps.length by simp [ps]) ▸ r.type
  guard (Signature.UsesParams ⟨ps, a⟩)
  let b := Inference.Pattern.decode Fin.elim0 (fun _ => .bool) p.type
  return ⟨ps, [a, b], fun _ => []⟩

/-- A scalar observation compared with a numeral. Do not cross arbitrary
non-Boolean operators or introduce parameters in open scopes. -/
def observedInput (w : World) (ns : Namespace) (fuel : Nat) (l r : Surface.Expr) :
    Option (Surface.Span × ClauseInputs) := do
  guard (l.val matches .app _ ⟨_, .list []⟩)
  guard (r.val matches .lit (.num ..))
  return (l.span, ← nullaryInput w ns fuel l)

/-- Descend through registered Boolean binary operators without assuming
their meaning. A scalar comparison can introduce a free list payload. -/
def clauses (w : World) (ns : Namespace) (fuel : Nat) :
    Surface.ExprNode → Surface.Span → List (Surface.Span × ClauseInputs)
  | .paren ⟨s, e⟩, _ | .block ⟨s, e⟩, _ => clauses w ns fuel e s
  | .binop ⟨s, l⟩ op ⟨t, r⟩, _ =>
    let k := (ns.resolve op.span [op.val]).toOption
    let sig := k.bind fun x => (w.lookup x.val).map Sigma.fst
    if sig = some ⟨0, .arr .bool (.arr .bool .bool)⟩ then
      clauses w ns fuel l s ++ clauses w ns fuel r t
    else (observedInput w ns fuel ⟨s, l⟩ ⟨t, r⟩ <|>
      observedInput w ns fuel ⟨t, r⟩ ⟨s, l⟩).toList
  | e, s =>
    let src := (⟨s, e⟩ : Surface.Expr)
    let inputs := universalInputs w ns fuel src <|> nullaryInput w ns fuel src
    (inputs.map fun c => (s, c)).toList

def clauseNames (cs : List (Surface.Span × ClauseInputs)) :=
  cs.flatMap fun (s, c) => c.names s

def clauseExtras (cs : List (Surface.Span × ClauseInputs)) (ps : List String) :=
  (cs.flatMap fun (s, c) => ((c.indices s ps).map c.extra).getD []).eraseDups

/-- Only use nested binder proposals in a closed claim scope. -/
def claimBinderTypes (w : World) (ns : Namespace) (ps ls : List String) (src : Surface.Expr) :
    Option (List (Option (Ty ps.length))) := do
  guard (ps.any (fun p => "#claim:".toList.isPrefixOf p.toList) && ls.all dictionaryInput)
  let c ← universalInputs w ns (4 * src.span.stop.offset + 1) src
  return (← c.embed src.span ps).map some

/-- Evidence for the exact source syntax represented by an open Boolean
matrix. Existentials and restrictions are never erased. -/
inductive Closes (w : World) (ns : Namespace) :
    Surface.ExprNode → (ls : List String) → Domains ls.length → Surface.ExprNode → Prop where
  | rigid {e} : Closes w ns e [] ⟨annotationParams e, Fin.elim0⟩ e
  | compound {e s fuel cs ps extra} : clauses w ns fuel e s = cs →
      clauseNames cs = ps → ps.Nodup → clauseExtras cs ps = extra → validInputs extra [] →
      Closes w ns e (inputNames extra []) ⟨ps, inputCtx (ls := []) Fin.elim0 extra⟩ e
  | universal {e bs ls ds body u extra} : leadingUniversal e = some (bs, body) →
      universalNames bs = some ls → ls.Nodup →
      (∀ x ∈ ls, ns.constructorAt [x] = none) → Resolved (w.claimSignatures ns) ns ls body.val u →
      inferDomains u = some ds → (matrixInputs ds.ctx u).eraseDups = extra → validInputs extra ls →
      Closes w ns e (inputNames extra ls) ⟨ds.params, inputCtx ds.ctx extra⟩ body.val

inductive ClaimBody (w : World) (ns : Namespace) (e : Surface.ExprNode) where
  | concrete (t : Checked w ns [] [] Fin.elim0 e .bool)
  | schema (ls : List String) (ds : Domains ls.length) (matrix : Surface.ExprNode)
      (closes : Closes w ns e ls ds matrix) (t : Checked w ns ds.params ls ds.ctx matrix .bool)

variable {w : World} {ns : Namespace} {e : Surface.ExprNode}

def ClaimBody.params : ClaimBody w ns e → List String
  | .concrete _ => []
  | .schema _ ds .. => ds.params

def ClaimBody.locals : ClaimBody w ns e → List String
  | .concrete _ => []
  | .schema ls .. => ls

end Silmaril.Logic.Lem.Elaboration
