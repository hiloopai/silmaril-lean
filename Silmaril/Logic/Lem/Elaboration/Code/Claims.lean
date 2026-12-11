module

public import Silmaril.Logic.Lem.Core.Curried.Defs
public import Silmaril.Logic.Lem.Elaboration.Code.Annotations
public import Silmaril.Logic.Lem.Elaboration.Code.Phantom
public import Silmaril.Logic.Lem.Sugar.Sets.Head

/-! # Closing source claims over ordinary type parameters and universal binders -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

abbrev claimSymbols : Fragment := ⟨fun s => Key × Option (ClaimInputs s)⟩

/-- Keep canonical identities, using the plain source scheme of a
dictionary-taking symbol when its declaring component recognizes it.
This view supplies types only. No term or model is imported from it. -/
def World.claimSignatures (w : World) (ns : Namespace) : World where
  frag := claimSymbols
  data := fun _ _ => ([], none)
  lists := fun _ _ => ([], none)
  lookup k := do
    let ⟨s, _⟩ ← w.lookup k
    let plain := match h : w.rules with
      | none => none
      | some r => r.claimScheme (w.notesFor h) w.frame ns k s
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
def inputProposals {n : Nat} : {d : Nat} → Linked claimSymbols n d → Option (List (String × Ty n))
  | _, .global r => (r.sym.2.map fun propose => propose r.args).getD (some [])
  | _, .app f x => do return (← inputProposals f) ++ (← inputProposals x)
  | _, .lam _ e => inputProposals e
  | _, _ => some []

def hasProposals : {d : Nat} → Inference.Expr claimSymbols d → Bool
  | _, .global c => c.2.isSome
  | _, .app f x => hasProposals f || hasProposals x
  | _, .lam e => hasProposals e
  | _, _ => false

def matrixInputs {n d : Nat} (Γ : Ctx n d) (u : Inference.Expr claimSymbols d) :
    Option (List (String × Ty n)) := do
  unless hasProposals u do return []
  let p ← Inference.infer Γ u (some .bool)
  guard p.residuals.isEmpty
  inputProposals (p.link Ty.param fun _ => .bool)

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
  extra : {n : Nat} → (Fin params.length → Ty n) → Option (List (String × Ty n))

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

/-- A single product domain keeps the two components of a monomorphic
pattern let in one substitution. The last binder has index zero. -/
abbrev pairLetType : Scheme :=
  ⟨3, .arr (.prod (.param 0) (.param 1))
    (.arr (.arr (.param 0) (.arr (.param 1) (.param 2))) (.param 2))⟩

/-- The Core product must determine a unique source grouping. -/
def pairLetInputs : ClaimInputs pairLetType :=
  fun σ => if TupleShape.clear (.prod (σ 0) (σ 1)) then some [] else none

def pairLetHint {d : Nat} (rhs : Inference.Expr claimSymbols d) (body : Inference.Expr claimSymbols (d + 2)) :
    Inference.Expr claimSymbols d :=
  .app (.app (.global (s := pairLetType) ([], some @pairLetInputs)) rhs) (.lam (.lam body))

/-- Anonymous constraints for an enumerated nominal set. Every element
has the same type. No operation is installed in the source or runtime. -/
def setHint {d} : List (Inference.Expr claimSymbols d) → Inference.Expr claimSymbols d
  | [] => .global (s := ⟨1, Sugar.Sets.ty (.param 0)⟩) ([], none)
  | x :: xs =>
    let set := Sugar.Sets.ty (.param (0 : Fin 1))
    .app (.app (.global (s := ⟨1, .arr (.param 0) (.arr set set)⟩) ([], none)) x) (setHint xs)

/-- For binder proposals only, a numeral has a fresh unknown type.
No symbol or literal from this view enters the checked matrix. -/
def matrixHint (w : World) (ns : Namespace) (ls : List String) :
    Nat → Surface.Expr → Option (Inference.Expr claimSymbols ls.length)
  | 0, _ => none
  | k+1, e =>
    let go := matrixHint w ns ls k
    match e.val with
    | .lit (.num ..) => some (.global (s := ⟨1, .param 0⟩) ([], none))
    | .typed x ty => do
      let a ← (lowerTypeIn ns [] (k+1) ty).toOption
      -- Constrain the operand as well as the result. Keep any dictionary
      -- requirements in the operand, including beneath this ascription.
      return .app (.global (s := ⟨0, .arr a.val a.val⟩) ([], none)) (← go x)
    | .tuple (x :: y :: xs) => do
      let parts ← (x :: y :: xs).mapM go
      let last ← parts.getLast?
      return parts.dropLast.foldr (fun u v =>
        .app (.app (.global ((w.claimSignatures ns).data _ .pair)) u) v) last
    | .lambda (p :: ps) body => do
      let (x, none) ← simple p | none
      guard (distinct (p :: ps) ∧ ns.constructorAt [x.val] = none)
      return .lam (← matrixHint w ns (x.val :: ls) k (curry ps body))
    | .set xs => do
      guard (ns.typeAt ["set"] == some Sugar.Sets.head)
      return setHint (← xs.mapM go)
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
    | .letIn ⟨.value ⟨_, .tuple [p, q]⟩, none, rhs⟩ body => do
      let (x, none) ← simple p | none
      let (y, none) ← simple q | none
      guard (x.val != y.val && (ns.constructorAt [x.val]).isNone && (ns.constructorAt [y.val]).isNone)
      return pairLetHint (← go rhs) (← matrixHint w ns (y.val :: x.val :: ls) k body)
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
  let ρ : Nat → Ty ps.length := (show xs.length = ps.length by simp [ps]) ▸ Inference.Pattern.quantify xs
  return ⟨ps, [a, b], fun σ =>
    if hasProposals u.val then inputProposals (p.link Fin.elim0 fun i => (ρ i).subst σ) else some []⟩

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

def clauseExtras (cs : List (Surface.Span × ClauseInputs)) (ps : List String) :
    Option (List (String × Ty ps.length)) := do
  let extras ← cs.mapM fun (s, c) => (c.indices s ps).bind c.extra
  return extras.flatten.eraseDups

/-- Only use nested binder proposals in a closed claim scope. -/
def claimBinderTypes (w : World) (ns : Namespace) (ps ls : List String) (src : Surface.Expr) :
    Option (List (Option (Ty ps.length))) := do
  guard (ps.any (fun p => "#claim:".toList.isPrefixOf p.toList) && ls.all dictionaryInput)
  let c ← universalInputs w ns (4 * src.span.stop.offset + 1) src
  return (← c.embed src.span ps).map some

/-- Strip only the leading unrestricted universal. Compound connectives,
existentials and restrictions retain their own scope. -/
inductive MatrixScope (ns : Namespace) (e : Surface.ExprNode) :
    List String → Surface.ExprNode → Prop where
  | closed : MatrixScope ns e [] e
  | universal {bs body ls} : leadingUniversal e = some (bs, body) →
      universalNames bs = some ls → ls.Nodup → (∀ x ∈ ls, ns.constructorAt [x] = none) →
      MatrixScope ns e ls body.val

/-- A candidate must independently typecheck in the source signature
view. The caller still has to account for every residual parameter. -/
structure BooleanMatrix (w : World) (ns : Namespace) (ls : List String) (e : Surface.ExprNode) where
  domains : Domains ls.length
  matrix : Linked claimSymbols domains.params.length ls.length
  resolved : Resolved (w.claimSignatures ns) ns ls e (Inference.forget matrix)
  typed : HasType claimSymbols domains.ctx matrix .bool

/-- Solve the shared binder and Boolean constraints. Retain a typed
matrix with exactly the original symbol occurrences. -/
def solveBoolean {d : Nat} (tag : String) (u : Inference.Expr claimSymbols d) :
    Option (Σ ds : Domains d, {m : Linked claimSymbols ds.params.length d //
      Inference.forget m = u ∧ HasType claimSymbols ds.ctx m .bool}) := do
  let locals : Fin d → Inference.Pattern 0 := fun i => .var i.val
  let g := Inference.generate locals d u
  let μ ← Inference.solve (g.problem (some .bool))
  let xs := (Inference.Result.mk g μ).residuals
  guard (!xs.isEmpty)
  let ps := xs.map fun i => tag ++ toString i
  let φ : Nat → Ty ps.length := (show xs.length = ps.length by simp [ps]) ▸ Inference.Pattern.quantify xs
  let ρ := fun i => Inference.Pattern.decode Fin.elim0 φ (μ i)
  let Γ : Ctx ps.length d := fun i => ρ i.val
  let m : Linked claimSymbols ps.length d := g.link ρ
  have hm : Inference.forget m = u := Inference.generate_forget locals d u ρ
  if ht : (m.check Γ .bool).isSome then
    return ⟨⟨ps, Γ⟩, m, hm, check_isSome_iff.mp ht⟩
  else none

def solveMatrix {w : World} {ns : Namespace} {ls : List String} {e : Surface.ExprNode}
    (tag : String) (u : {u // Resolved (w.claimSignatures ns) ns ls e u}) :
    Option (BooleanMatrix w ns ls e) := do
  let ⟨ds, m, hm, ht⟩ ← solveBoolean tag u.val
  return ⟨ds, m, hm.symm ▸ u.property, ht⟩

/-- A carrier visible in both operands may have a free parameter even
when the result is Boolean and no universal binder mentions it. -/
structure Comparison (w : World) (ns : Namespace) (ls : List String) (e : Surface.ExprNode) where
  domains : Domains ls.length
  carrier : Ty domains.params.length
  matrix : Linked claimSymbols domains.params.length ls.length
  resolved : Resolved (w.claimSignatures ns) ns ls e (Inference.forget matrix)
  typed : HasType claimSymbols domains.ctx matrix .bool
  operator : ∃ r x y, matrix = .app (.app (.global r) x) y ∧
    r.sym.2.isSome ∧ r.type = carrier.arr (carrier.arr .bool)
  clear : TupleShape.clear carrier
  visible : Signature.UsesParams ⟨domains.params, Ty.arrows domains.ctx carrier⟩

/-- Both standalone and connected comparisons require unambiguous grouping. -/
def comparisonCarrier {n} (r : Ref claimSymbols n) :
    Option {a : Ty n // r.sym.2.isSome ∧ r.type = a.arr (a.arr .bool) ∧ TupleShape.clear a} := do
  let .arr a _ := r.type | none
  if h : r.sym.2.isSome ∧ r.type = a.arr (a.arr .bool) ∧ TupleShape.clear a then
    return ⟨a, h⟩
  else none

/-- Retain the joint substitution through the operator and both operands.
A hidden global argument occurring in neither domain cannot generalize. -/
def inferComparison (w : World) (ns : Namespace) (fuel : Nat) (ls : List String) (e : Surface.Expr) :
    Option (Comparison w ns ls e.val) := do
  let u ← resolveExpr (w.claimSignatures ns) ns fuel ls e
  let .app (.app (.global f) _) _ := u.val | none
  guard f.2.isSome
  let c ← solveMatrix "#comparison:" u
  match form : c.matrix with
  | .app (.app (.global r) x) y =>
    let ⟨a, cls, ty, clear⟩ ← comparisonCarrier r
    if ok : Signature.UsesParams ⟨c.domains.params, Ty.arrows c.domains.ctx a⟩ then
      return ⟨c.domains, a, c.matrix, c.resolved, c.typed, ⟨r, x, y, form, cls, ty⟩, clear, ok⟩
    else none
  | _ => none

/-- Each comparison has its own carrier. The internal applications take
Boolean arguments and retain the original operator without interpreting it. -/
inductive ComparisonTree {n d} : Linked claimSymbols n d → Ty n → Type where
  | test {r : Ref claimSymbols n} {x y} (a : Ty n) :
      r.sym.2.isSome → r.type = a.arr (a.arr .bool) → TupleShape.clear a →
      ComparisonTree (.app (.app (.global r) x) y) .bool
  | op {r : Ref claimSymbols n} {b} : r.scheme.arity = 0 → r.type = b →
      ComparisonTree (.global r) b
  | apply {f x b} : ComparisonTree f (.arr .bool b) → ComparisonTree x .bool →
      ComparisonTree (.app f x) b

namespace ComparisonTree

variable {n d : Nat}

/-- The list counts occurrences, including repeated uses of one class. -/
def tests {m : Linked claimSymbols n d} {b : Ty n} : ComparisonTree m b → List (Key × Ty n)
  | .test (r := r) a .. => [(r.sym.1, a)]
  | .op .. => []
  | .apply f x => f.tests ++ x.tests

def carriers {m : Linked claimSymbols n d} {b : Ty n} (t : ComparisonTree m b) : List (Ty n) :=
  t.tests.map Prod.snd

/-- Independent operand judgments in one shared binder context. -/
def Operands (Γ : Ctx n d) {m : Linked claimSymbols n d} {b : Ty n} : ComparisonTree m b → Prop
  | .test (x := x) (y := y) a .. => HasType claimSymbols Γ x a ∧ HasType claimSymbols Γ y a
  | .op .. => True
  | .apply f x => f.Operands Γ ∧ x.Operands Γ

def single? : (m : Linked claimSymbols n d) → (b : Ty n) → Option (ComparisonTree m b)
  | .app (.app (.global r) x) y, .bool => do
    let ⟨a, cls, ty, clear⟩ ← comparisonCarrier r
    return .test (x := x) (y := y) a cls ty clear
  | _, _ => none

def read : (m : Linked claimSymbols n d) → (b : Ty n) → Option (ComparisonTree m b)
  | .app f x, b => single? (.app f x) b <|> do
    return .apply (← read f (.arr .bool b)) (← read x .bool)
  | .global r, b =>
    if h : r.scheme.arity = 0 ∧ r.type = b then some (.op h.1 h.2) else none
  | _, _ => none

end ComparisonTree

/-- Ordinary resolution extended with constraints for nominal set
literals in applications. These synthetic signatures have no runtime
interpretation. The original set syntax still needs a lowering rule. -/
inductive ComparisonSource (w : World) (ns : Namespace) (ls : List String) :
    Surface.ExprNode → Inference.Expr claimSymbols ls.length → Prop where
  | ordinary {e u} : Resolved (w.claimSignatures ns) ns ls e u → ComparisonSource w ns ls e u
  | empty : ns.typeAt ["set"] = some Sugar.Sets.head → ComparisonSource w ns ls (.set []) (setHint [])
  | insert {x xs u us} : ComparisonSource w ns ls x.val u → ComparisonSource w ns ls (.set xs) (setHint us) →
      ComparisonSource w ns ls (.set (x :: xs)) (setHint (u :: us))
  | app {f x u v} : ComparisonSource w ns ls f.val u → ComparisonSource w ns ls x.val v →
      ComparisonSource w ns ls (.app f x) (.app u v)
  | binop {l op r u} : ComparisonSource w ns ls (operatorApp l op r) u →
      ComparisonSource w ns ls (.binop l op r) u
  | paren {x u} : ComparisonSource w ns ls x.val u → ComparisonSource w ns ls (.paren x) u
  | block {x u} : ComparisonSource w ns ls x.val u → ComparisonSource w ns ls (.block x) u

def comparisonSet {w ns ls} (go : (x : Surface.Expr) → Option {u // ComparisonSource w ns ls x.val u}) :
    (xs : List Surface.Expr) → Option {us // ComparisonSource w ns ls (.set xs) (setHint us)}
  | [] => if h : ns.typeAt ["set"] = some Sugar.Sets.head then some ⟨[], .empty h⟩ else none
  | x :: xs => do
    let a ← go x
    let b ← comparisonSet go xs
    return ⟨a.val :: b.val, .insert a.property b.property⟩

def resolveComparison (w : World) (ns : Namespace) (ls : List String) :
    Nat → (e : Surface.Expr) → Option {u // ComparisonSource w ns ls e.val u}
  | 0, _ => none
  | k+1, ⟨span, e⟩ =>
    let go := resolveComparison w ns ls k
    match e with
    | .app f x => do
      let a ← go f
      let b ← go x
      return ⟨.app a.val b.val, .app a.property b.property⟩
    | .binop l op r => (go ⟨span, operatorApp l op r⟩).map fun u => ⟨u.val, .binop u.property⟩
    | .paren x => (go x).map fun u => ⟨u.val, .paren u.property⟩
    | .block x => (go x).map fun u => ⟨u.val, .block u.property⟩
    | .set xs => (comparisonSet go xs).map fun u => ⟨setHint u.val, u.property⟩
    | e => (resolveExpr (w.claimSignatures ns) ns (k+1) ls ⟨span, e⟩).map fun u => ⟨u.val, .ordinary u.property⟩

/-- Generalize only the parameters visible in the leading domains or
in the compared carriers. Unrelated hidden instances cannot generalize. -/
structure Comparisons (w : World) (ns : Namespace) (ls : List String) (e : Surface.ExprNode) where
  domains : Domains ls.length
  matrix : Linked claimSymbols domains.params.length ls.length
  resolved : ComparisonSource w ns ls e (Inference.forget matrix)
  typed : HasType claimSymbols domains.ctx matrix .bool
  tree : ComparisonTree matrix .bool
  compares : tree.carriers ≠ []
  visible : Signature.UsesParams ⟨domains.params, Ty.arrows domains.ctx (tree.carriers.foldr Ty.arr .bool)⟩

def inferComparisons (w : World) (ns : Namespace) (fuel : Nat) (ls : List String) (e : Surface.Expr) :
    Option (Comparisons w ns ls e.val) := do
  let u ← resolveComparison w ns ls fuel e
  guard (hasProposals u.val)
  let ⟨ds, m, hm, ht⟩ ← solveBoolean "#comparison:" u.val
  let t ← ComparisonTree.read m .bool
  if ok : t.carriers ≠ [] ∧
      Signature.UsesParams ⟨ds.params, Ty.arrows ds.ctx (t.carriers.foldr Ty.arr .bool)⟩ then
    return ⟨ds, m, hm.symm ▸ u.property, ht, t, ok.1, ok.2⟩
  else none

/-- A predicate consumes a qualified value, possibly under unary
Boolean operators. The carrier is the actual instance of that value. -/
inductive Inspects {n d : Nat} : Linked claimSymbols n d → Key → Ty n → Prop where
  | arg (f) (r : Ref claimSymbols n) : r.sym.1 ≠ [] → r.sym.2.isSome →
      Inspects (.app f (.global r)) r.sym.1 r.type
  | outer (op : Ref claimSymbols n) {u k a} : op.type = .arr .bool .bool →
      Inspects u k a → Inspects (.app (.global op) u) k a

def inspected {n d : Nat} : (m : Linked claimSymbols n d) →
    Option {p : Key × Ty n // Inspects m p.1 p.2}
  | .app f (.global r) =>
      if h : r.sym.1 ≠ [] ∧ r.sym.2.isSome then some ⟨(r.sym.1, r.type), .arg f r h.1 h.2⟩ else none
  | .app (.global op) u =>
      if h : op.type = .arr .bool .bool then do
        let ⟨(k, a), hu⟩ ← inspected u
        return ⟨(k, a), .outer op h hu⟩
      else none
  | _ => none

/-- Additional free parameters must occur in the qualified operand
itself. Use this rule only where grouping is determined. -/
structure QualifiedPredicate (w : World) (ns : Namespace) (ls : List String) (e : Surface.ExprNode)
    extends BooleanMatrix w ns ls e where
  operand : Key
  carrier : Ty domains.params.length
  arg : Inspects matrix operand carrier
  clear : TupleShape.clear carrier
  visible : Signature.UsesParams ⟨domains.params, Ty.arrows domains.ctx carrier⟩

def inferQualifiedPredicate (w : World) (ns : Namespace) (fuel : Nat) (ls : List String) (e : Surface.Expr) :
    Option (QualifiedPredicate w ns ls e.val) := do
  let u ← resolveExpr (w.claimSignatures ns) ns fuel ls e
  guard (hasProposals u.val)
  let c ← solveMatrix "#predicate:" u
  let ⟨(k, a), h⟩ ← inspected c.matrix
  if ok : TupleShape.clear a ∧ Signature.UsesParams ⟨c.domains.params, Ty.arrows c.domains.ctx a⟩ then
    return ⟨c, k, a, h, ok.1, ok.2⟩
  else none

/-- Evidence for the exact source syntax represented by an open Boolean
matrix. Existentials and restrictions are never erased. -/
inductive Closes (w : World) (ns : Namespace) :
    Surface.ExprNode → (ls : List String) → Domains ls.length → Surface.ExprNode → Prop where
  | comparison {e ls body} (c : Comparison w ns ls body) {extra : List (String × Ty c.domains.params.length)} :
      MatrixScope ns e ls body → (inputProposals c.matrix).map List.eraseDups = some extra →
      validInputs extra ls →
      Closes w ns e (inputNames extra ls) ⟨c.domains.params, inputCtx c.domains.ctx extra⟩ body
  | comparisons {e ls body} (c : Comparisons w ns ls body) {extra : List (String × Ty c.domains.params.length)} :
      MatrixScope ns e ls body → (inputProposals c.matrix).map List.eraseDups = some extra →
      validInputs extra ls →
      Closes w ns e (inputNames extra ls) ⟨c.domains.params, inputCtx c.domains.ctx extra⟩ body
  | predicate {e ls body} (c : QualifiedPredicate w ns ls body) {extra : List (String × Ty c.domains.params.length)} :
      MatrixScope ns e ls body → (inputProposals c.matrix).map List.eraseDups = some extra →
      validInputs extra ls →
      Closes w ns e (inputNames extra ls) ⟨c.domains.params, inputCtx c.domains.ctx extra⟩ body
  | phantom {e ps} (t : Checked w ns ps [] Fin.elim0 e .bool) :
      Phantom.Forwarded w ns e ps t.term.erase → Closes w ns e [] ⟨ps, Fin.elim0⟩ e
  | rigid {e} : Closes w ns e [] ⟨annotationParams e, Fin.elim0⟩ e
  | compound {e s fuel cs ps extra} : clauses w ns fuel e s = cs →
      clauseNames cs = ps → ps.Nodup → clauseExtras cs ps = some extra → validInputs extra [] →
      Closes w ns e (inputNames extra []) ⟨ps, inputCtx (ls := []) Fin.elim0 extra⟩ e
  | universal {e bs ls ds body u extra} : leadingUniversal e = some (bs, body) →
      universalNames bs = some ls → ls.Nodup →
      (∀ x ∈ ls, ns.constructorAt [x] = none) → Resolved (w.claimSignatures ns) ns ls body.val u →
      inferDomains u = some ds → (matrixInputs ds.ctx u).map List.eraseDups = some extra → validInputs extra ls →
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

/-- Free de Bruijn occurrence, shifting under each lambda. -/
def readsInput {F : Fragment} {n : Nat} : {d : Nat} → Linked F n d → Nat → Bool
  | _, .var j, i => i == j.val
  | _, .lam _ t, i => readsInput t (i + 1)
  | _, .app f x, i => readsInput f i || readsInput x i
  | _, _, _ => false

def ClaimBody.usesInputs : ClaimBody w ns e → Bool
  | .concrete _ => true
  | .schema ls _ _ _ t =>
    ls.zipIdx.all fun (x, i) => !dictionaryInput x || readsInput t.term.erase i

end Silmaril.Logic.Lem.Elaboration
