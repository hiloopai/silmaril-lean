module

public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Check
public import Silmaril.Logic.Lem.Directives.Linker.Agreement
import Silmaril.Proofs.Logic.Lem.Pattern.Linker.Expression

/-! # Local bindings with a proved match on the checked initializer -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker
open Core Elaboration

/-- Certify the actual typed nil/cons operations, including their type
arguments. Source length is only a hint. Opaque symbols can decline. -/
def listLength? {I : TypeModel} {F : Fragment} {M : @Model I F} {n d : Nat}
    {Γ : Ctx n d} {a : Ty n} (L : Includes M Lists.model) (cmp : F.SymbolEq) :
    (k : Nat) → (u : Term F Γ (.list a)) → Option (PLift (HasLength M u k))
  | 0, u => do
    let ⟨eq⟩ ← Directives.Linker.sameSyntaxWith cmp u.erase ((Lists.nil (Γ := Γ) a).map L.hom).erase
    return ⟨by intro δ ρ; rw [Term.erase_injective eq, Includes.eval, Lists.eval_nil]; rfl⟩
  | k + 1, .app (a := c) (.app (a := b) f _) xs => do
    if hb : b = a then
      if hc : c = .list a then
        let ⟨eq⟩ ← Directives.Linker.sameSyntaxWith cmp f.erase ((Lists.cons (Γ := Γ) a).map L.hom).erase
        let ⟨rest⟩ ← listLength? L cmp k (hc ▸ xs)
        return ⟨by
          cases hb; cases hc; intro δ ρ
          rw [Term.erase_injective eq, Term.eval, Term.eval, Includes.eval, Lists.eval_cons]
          exact congrArg Nat.succ (rest δ ρ)⟩
      else none
    else none
  | _ + 1, _ => none

variable {w : World} {ns : Namespace} {ps : List String} {obs : @Observations w.types}
  {l : Locals ps.length} {a b r : Ty ps.length}

/-- A checked interpretation of the initializer's actual head, with the
meaning of the introduction in the resolved pattern. -/
abbrev Maker (w : World) :=
  ∀ (ns : Namespace) (ps : List String) (l : Locals ps.length) (span : Surface.Span) (path : Surface.Path)
    (b a : Ty ps.length) (make : Closed w.frag (.arr b a)),
    letI := w.types
    Option {t : Term w.frag l.ctx (.arr b a) //
      Justified w ns (child (ps := ps) l ⟨span, .ident path⟩ t) ∧ ∀ δ ρ, t.eval w.runtime δ ρ = make.value w.runtime δ}

variable (R : @Resolver w.types obs _ w.runtime ps.length)

/-- Use the known payload directly. This proof checks the whole guard,
including the inner pattern, at every type and value assignment. -/
def guardedRow (maker : Maker w) (go : Recur w ns ps) (src : Surface.Expr) :
    (c : @Clause w.types obs _ _ w.runtime l a r) →
    letI := w.types
    Option {v : Term w.frag l.ctx a × Term w.frag l.ctx r //
      Justified w ns (child (ps := ps) l src v.1) ∧ ∀ δ ρ,
        (c.pat.test R.data v.1).eval w.runtime δ ρ = true ∧
        First δ ρ (v.1.eval w.runtime δ ρ) [c] 0 (v.2.eval w.runtime δ ρ)} :=
  letI := w.types
  letI := obs
  fun c => match src, c with
  | ⟨span, .app ⟨loc, .ident path⟩ arg⟩, ⟨.via (b := payload) (s := .ctor make) view pat, lin, body⟩ => do
    if hit : pat.irrefutable = true then
      let ⟨fn, hf, law⟩ ← maker ns ps l loc path _ a make
      let x ← (go _ (scope l).val arg (some payload) >>= requireType arg.span payload).toOption
      let y := (scope l).property.inward x.term
      let u := Term.app fn y
      let t := pat.feed y (pat.close l body)
      have ok : Justified w ns (child (ps := ps) l ⟨span, .app ⟨loc, .ident path⟩ arg⟩ u) := by
        unfold Justified child u y
        rw [Proofs.outward_app, SameScope.out_in]
        exact .app hf x.lowers
      return ⟨(u, t), ok, by exact Proofs.unary_hit R view pat lin body fn y law hit⟩
    else none
  | _, _ => none

def literalLength? : Surface.ExprNode → Option Nat
  | .list xs => some xs.length
  | .paren ⟨_, e⟩ | .typed ⟨_, e⟩ _ | .block ⟨_, e⟩ => literalLength? e
  | _ => none
termination_by structural node => node

/-- Certify all resolved tests from the length of this exact term.
Used by both local and file-level pattern bindings. -/
def listGuard? (src : Surface.Expr) (u : Term w.frag l.ctx (.list a))
    (p : @Pat w.types obs _ _ w.runtime (.list a)) :
    letI := w.types
    letI := obs
    Option (PLift (∃ k tests, HasLength w.runtime u k ∧ p.cube = some tests ∧ tests ⊆ listSpine k)) := do
  let _ := w.types
  let _ := obs
  let k ← literalLength? src.val
  if enabled : w.rules.isSome then
    let ⟨length⟩ ← listLength? ⟨w.lists, w.listsLaw enabled⟩ w.symbolEq k u
    match cube : p.cube with
    | some tests =>
      if spine : tests ⊆ listSpine k then return ⟨k, tests, length, cube, spine⟩ else none
    | none => none
  else none

def listRow (src : Surface.Expr) (u : Term w.frag l.ctx a)
    (c : @Clause w.types obs _ _ w.runtime l a r) :
    letI := w.types
    Option {t : Term w.frag l.ctx r // ∀ δ ρ, (c.pat.test R.data u).eval w.runtime δ ρ = true ∧
      First δ ρ (u.eval w.runtime δ ρ) [c] 0 (t.eval w.runtime δ ρ)} :=
  letI := w.types
  letI := obs
  match a, c, u with
  | .list _, c, u => do
    let ⟨ok⟩ ← listGuard? (ps := ps) (l := l) src u c.pat
    return ⟨c.pat.feed u (c.pat.close l c.body), by
      obtain ⟨_, _, length, cube, spine⟩ := ok
      exact list_hit R c u length cube spine⟩
  | _, _, _ => none

def checkLetWith (go : Recur w ns ps) (l : Locals ps.length) (keys : Option (Keys.Context w ns ps))
    (maker : Maker w) (bind : Surface.Binding Surface.Expr) (rhs : Surface.Expr)
    (span : Surface.Span) (hint : Option (Ty ps.length)) : Check (ResultStep R ns l (.letIn bind rhs)) :=
  letI := w.types
  letI := obs
  let v := Expression.localBinding R bind
  let rows : Expression.Rows := [(v.1, rhs)]
  withInput R go l keys v.2 rows span hint fun a r u ok choose => do
    let arities ← TupleArity.check span rows.arities
    match resolved : R.armsWith l a r (fun p => Expression.expect (lower (choose p)) r) rows with
    | .error err => .error err
    | .ok [c] =>
      let checked := resolved_checkedWith choose resolved
      if full : covered [c] = true then
        let m := Expression.RowMatrix.mk [c] resolved (covered_sound full) arities.down
        return ⟨r, m.atInput u, _, denotes_input (.letIn ..) u m, List.forall_mem_cons.mpr ⟨ok, checked⟩⟩
      if let some ⟨out, hit⟩ := listRow R v.2 u c then
        let spec := denotes_guardedLet u out c (aligned_of_resolved resolved) arities.down hit
        return ⟨r, out, _, spec, List.forall_mem_cons.mpr ⟨ok, checked⟩⟩
      let some ⟨(input, out), hi, hit⟩ := guardedRow R maker go v.2 c
        | reject span "pattern coverage unproved"
      let spec := denotes_guardedLet input out c (aligned_of_resolved resolved) arities.down hit
      return ⟨r, out, _, spec, List.forall_mem_cons.mpr ⟨hi, checked⟩⟩
    | .ok _ => reject span "expected one local binding"

def checkWithMaker (go : Recur w ns ps) (l : Locals ps.length) (keys : Option (Keys.Context w ns ps))
    (span : Surface.Span) (hint : Option (Ty ps.length)) (maker : Option (Maker w)) :
    (e : Surface.ExprNode) → Check (ResultStep R ns l e)
  | .letIn b rhs =>
    match maker with
    | some f => checkLetWith R go l keys f b rhs span hint
    | none => checkNodeWith R go l keys span hint (.letIn b rhs)
  | e => checkNodeWith R go l keys span hint e

end Silmaril.Logic.Lem.Pattern.Linker
