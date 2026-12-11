module

public import Silmaril.Logic.Lem.Directives.Defs
public import Silmaril.Logic.Lem.Elaboration.Expression.Defs

/-! # Validate directive operands before installing target-specific effects -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives
open Surface
open Elaboration (Key components Check reject)

def simpleAscii (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isAlpha && cs.all fun a => a.isAlphanum || a == '_'

def resolve (env : Resolver) (k : Component) (p : Path) : Check BindingInfo :=
  match env k (components p) with
  | some i => .ok i
  | none => reject p.root.span s!"unknown {repr k} {repr (components p)}"

def isTerm : Component → Bool
  | .function | .field => true
  | .ty | .mod => false

/-- Infix syntax may not bind arguments. Each literal %e in a special
format consumes one expression, independently of the number of formals. -/
def formatOK (params : Nat) : TermRep → Bool
  | .operator .. => params == 0
  | .special fmt xs => !fmt.isEmpty && (fmt.splitOn "%e").length == xs.length + 1
  | .undefined | .replacement _ => true

def operandsOK (k : Component) (arity : Nat) (xs : List Name) (rhs : TermRep) : Prop :=
  isTerm k ∧ xs.length ≤ arity ∧ (xs.map (·.val)).Nodup ∧ formatOK xs.length rhs

instance (k : Component) (a : Nat) (xs : List Name) (rhs : TermRep) :
    Decidable (operandsOK k a xs rhs) := by unfold operandsOK; infer_instance

def variablePattern (x : Name) : Pattern := ⟨x.span, .app ⟨x, []⟩ []⟩

/-- Type and length variables occupy distinct namespaces. -/
def paramKey : Param → String ⊕ String
  | .ty x => .inl x.val
  | .length x => .inr x.val

def lengthBound (ps : List (String ⊕ String)) : LengthNode → Bool
  | .var x => ps.contains (.inr x)
  | .const _ => true
  | .paren x => lengthBound ps x.val
  | .times x y | .plus x y => lengthBound ps x.val && lengthBound ps y.val

private theorem size_val (x : Located TypeNode) : sizeOf x.val < sizeOf x := by
  cases x; simp_wf; omega

def typeBound (ps : List (String ⊕ String)) : TypeNode → Bool
  | .wild => false
  | .var x => ps.contains (.inl x)
  | .length x => lengthBound ps x.val
  | .app _ xs | .backend _ xs | .tuple xs => xs.all fun x => typeBound ps x.val
  | .paren x => typeBound ps x.val
  | .arrow x y => typeBound ps x.val && typeBound ps y.val
decreasing_by
  all_goals simp_wf
  all_goals first
    | have hm := List.sizeOf_lt_of_mem ‹x ∈ xs›; have hv := size_val x; omega
    | have hv := size_val x; omega
    | have hv := size_val y; omega

/-- Lem permits a bare backend type constructor with no formals even
when the source constructor is parameterized. -/
def typeOperandsOK (arity : Nat) (ps : List Param) (rhs : Ty) : Bool :=
  let keys := ps.map paramKey
  (ps.length == arity || (ps.isEmpty && (rhs.val matches .backend _ []))) &&
    decide keys.Nodup && typeBound keys rhs.val

/-- Check name resolution and operand shape even at unrequested targets.
Only set_flag is ignored by the reference type checker. -/
def directive (env : Resolver) (current : Key) (span : Span) (d : Directive) :
    Check (Option Update) := do
  let emit := fun kind key effect =>
    some (Update.mk span ⟨kind, key⟩ (targets.filter fun t => installs t d) effect)
  match d with
  | .flag .. => return none
  | .renameModule _ x => return emit .mod current (.inl (.rename x.val))
  | .rename _ k p x =>
    let i ← resolve env k p
    return emit k i.key (.inl (.rename x.val))
  | .asciiRep ts k p name =>
    let i ← resolve env k p
    unless isTerm k && simpleAscii name do reject span "invalid ASCII name or component"
    return emit k i.key (.inl (.ascii name (ts == .all)))
  | .compileMessage _ p text =>
    let i ← resolve env .function p
    return emit .function i.key (.inl (.message text))
  | .termination _ p auto =>
    let i ← resolve env .function p
    return emit .function i.key (.inl (.termination auto))
  | .termRep _ k p xs rhs =>
    let i ← resolve env k p
    if operandsOK k i.arity xs rhs then
      return emit k i.key (.inr (.term ⟨.targetRep, false, xs.map variablePattern, rhs⟩))
    else reject span "invalid term component, formals, infix arguments or special format"
  | .typeRep _ p ps rhs =>
    let i ← resolve env .ty p
    unless typeOperandsOK i.arity ps rhs do reject span "invalid type representation parameters"
    return emit .ty i.key (.inr (.typeRep ps rhs))
  | .sorts _ p sorts =>
    let i ← resolve env .ty p
    if sorts.length > i.arity then reject span "too many target sorts"
    return emit .ty i.key (.inr (.sorts sorts))
  | .patternMatch _ exhaustive p ps cs elim =>
    let i ← resolve env .ty p
    if ps.length != i.arity || !(decide (ps.map paramKey).Nodup) then
      reject span "invalid pattern family parameters"
    let ctors ← cs.mapM fun c => BindingInfo.key <$> resolve env .function c
    unless ctors.Nodup do reject span "repeated constructor identity"
    let caseFn ← elim.mapM (resolve env .function)
    if let some f := caseFn then
      if f.arity != cs.length + (if exhaustive then 1 else 2) then
        reject span "wrong eliminator arity"
    return emit .ty i.key (.inr (.family ⟨exhaustive, ps, ctors, caseFn.map (·.key)⟩))

end Silmaril.Logic.Lem.Directives
