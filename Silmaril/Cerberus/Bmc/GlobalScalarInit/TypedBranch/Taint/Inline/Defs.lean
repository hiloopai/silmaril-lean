module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Inline

open Core CoreAdapter
open TypedProfile (Pure)

abbrev Key := Digest × Nat
abbrev Sub := Key → Option Pure
abbrev Rename := Path → Sym → Option Sym

/-- The occurrence interface separates the effect path, pure path (including
inline bodies), and binder path within the callee. Unlike function-key
memoization, repeated calls can receive distinct SSA binders. -/
abbrev OccurrenceRename := Path → Path → Rename

@[expose] def set (σ : Sub) (old : Sym) (x : Pure) : Sub := fun k =>
  if k = old.key then some x else σ k

@[expose] def pattern (rename : Rename) : Nat → Path → Sub → Pattern Sym → Option (Pattern Sym × Sub)
  | 0, _, _, _ => none
  | n+1, p, σ, .mk a pat => do
    match pat with
    | .base (some x,t) =>
      if (σ x.key).isSome then none else pure ()
      let y ← rename p x
      return (.mk a (.base (some y,t)),set σ x (.mk [] t (.sym y)))
    | .base (none,t) => return (.mk a (.base (none,t)),σ)
    | .ctor c ps =>
      let (out,ρ) ← ps.zipIdx.foldlM (fun (out,ρ) (pat,i) => do
        let (pat,ρ) ← pattern rename n (child p i) ρ pat
        return (out ++ [pat],ρ)) ([],σ)
      return (.mk a (.ctor c out),ρ)

/-- Rebuild the callee body in the taint-relevant grammar. A formal
reference takes the actual argument node, as in the pin's substitution;
its surrounding occurrence annotation/type are retained. Patterns in
separate cases are renamed from the same incoming lexical environment.
Nonlocal references are admitted only through the supplied environment. -/
@[expose] def subst {bty : Type} (tag : bty → BaseType) (rename : Rename) :
    Nat → Path → Sub → Pexpr Codec.wireModel bty Sym → Option Pure
  | 0, _, _, _ => none
  | n+1, p, σ, .mk ann ty node => do
    let go := fun i => subst tag rename n (child p i) σ
    let args := fun xs => xs.zipIdx.mapM (fun (x,i) => go i x)
    let out : Option (PexprNode Codec.wireModel BaseType Sym) := match node with
      | .sym x => (σ x.key).map fun (.mk _ _ v) => v
      | .val v => some (.val v)
      | .undef l u => some (.undef l u)
      | .error msg pe => do return .error msg (← go 0 pe)
      | .impl c => some (.impl c)
      | .ctor c ps => do return .ctor c (← args ps)
      | .memop op ps => do return .memop op (← args ps)
      | .call f ps => do return .call f (← args ps)
      | .op op l r => do return .op op (← go 0 l) (← go 1 r)
      | .if_ c l r => do return .if_ (← go 0 c) (← go 1 l) (← go 2 r)
      | .not x => do return .not (← go 0 x)
      | .convInt t x => do return .convInt t (← go 0 x)
      | .isUnsigned x => do return .isUnsigned (← go 0 x)
      | .isSigned x => do return .isSigned (← go 0 x)
      | .isInteger x => do return .isInteger (← go 0 x)
      | .isScalar x => do return .isScalar (← go 0 x)
      | .areCompatible x y => do return .areCompatible (← go 0 x) (← go 1 y)
      | .wrapI t op x y => do return .wrapI t op (← go 0 x) (← go 1 y)
      | .catchExceptionalCondition t op x y => do return .catchExceptionalCondition t op (← go 0 x) (← go 1 y)
      | .let_ pat x y => do
        let lhs ← go 0 x
        let (pat,ρ) ← pattern rename n (child p 2) σ pat
        return .let_ pat lhs (← subst tag rename n (child p 1) ρ y)
      | .case_ x cs => do
        let scrut ← go 0 x
        let arms ← cs.zipIdx.mapM (fun ((pat,rhs),i) => do
          let path := child p (i+1)
          let (pat,ρ) ← pattern rename n (child path 0) σ pat
          return (pat,← subst tag rename n (child path 1) ρ rhs))
        return .case_ scrut arms
      | _ => none
    return .mk ann (tag ty) (← out)

@[expose] def applyBody {bty : Type} (tag : bty → BaseType) (rename : Rename) (fuel : Nat)
    (formals : List (Sym × BaseType)) (actual : List Pure) (body : Pexpr Codec.wireModel bty Sym) : Option Pure :=
  if formals.length = actual.length ∧ (formals.map (fun p => p.1.key)).Nodup then
    let σ := (formals.zip actual).foldr (fun ((s,_),x) ρ => set ρ s x) (fun _ => none)
    subst tag rename fuel [] σ body
  else none

private def atomicActual : Pure → Bool
  | .mk _ _ (.sym _) | .mk _ _ (.val _) => true
  | _ => false

/-- Reconstruct one inline entry on demand. The checked typed standard
library is preferred. The explicit runtime input supplies transitive
standard/implementation bodies absent from the narrow typed profile;
its erased pure type annotations are irrelevant to the taint traversal.
Atomic arguments exclude any nested call or binding during the pin's
initial argument traversal.
The caller supplies renamed actuals and fresh binder names, and excludes
the pin's call-depth error branch. No returned taint is an input. -/
def expand (typed : TypedFile) (runtime : File Codec.wireModel Unit Unit)
    (rename : OccurrenceRename) (underDepth : Path → Path → Bool) (fuel : Nat)
    (effect occurrence : Path) (pe : Pure) : Option Pure := do
  if !underDepth effect occurrence then none else pure ()
  let r := rename effect occurrence
  match pe with
  | .mk _ _ (.call (.sym f) args) =>
    if !args.all atomicActual then none else pure ()
    match typed.stdlib.lookup f with
    | some (.function _ ps body) => applyBody id r fuel ps args body
    | none =>
      let some (.function _ ps body) := runtime.stdlib.lookup f | none
      applyBody (fun _ => .unit) r fuel ps args body
    | _ => none
  | .mk _ _ (.call (.impl f) args) =>
    if !args.all atomicActual then none else pure ()
    let some (.function _ ps body) := runtime.impl.lookup f | none
    applyBody (fun _ => .unit) r fuel ps args body
  | _ => none

/-- A scoped permission table need only agree at this exact call site. -/
theorem expand_congr (typed : TypedFile) (runtime : File Codec.wireModel Unit Unit)
    (rename : OccurrenceRename) (a b : Path → Path → Bool) (fuel : Nat)
    (e o : Path) (pe : Pure) (h : a e o = b e o) :
    expand typed runtime rename a fuel e o pe = expand typed runtime rename b fuel e o pe := by
  unfold expand
  rw [h]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Inline
