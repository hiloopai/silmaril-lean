module

public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Check

/-! # Eliminate a unary constructor let only with a proved introduction -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker
open Core Elaboration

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

theorem SameScope.outward_app {F : Fragment} {ls Γ} (s : SameScope l ls Γ)
    (f : Term F l.ctx (.arr b a)) (x : Term F l.ctx b) :
    s.outward (.app f x) = .app (s.outward f) (s.outward x) :=
  let castApp (v : Telescope ps.length) (h : (⟨_, l.ctx⟩ : Telescope ps.length) = v) :
    cast (congrArg (fun z : Telescope _ => Term F z.2 a) h) (Term.app f x) =
      .app (cast (congrArg (fun z : Telescope _ => Term F z.2 (.arr b a)) h) f)
           (cast (congrArg (fun z : Telescope _ => Term F z.2 b) h) x) := by cases h; rfl
  castApp _ s.types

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
        rw [SameScope.outward_app, SameScope.out_in]
        exact .app hf x.lowers
      return ⟨(u,t), ok, fun δ ρ => by
        obtain ⟨σ, h⟩ := pat.matches_of_irrefutable δ (y.eval w.runtime δ ρ) ρ hit
        have matched : (Pat.via view pat).Matches δ (u.eval w.runtime δ ρ) l ρ σ :=
          ⟨_, congrFun (law δ ρ) _, h⟩
        exact ⟨((Pat.via view pat).test_iff R.data δ u ρ ρ).mpr ⟨σ, matched⟩,
          (pat.eval_feed δ y body ρ σ h).symm ▸ .hit matched⟩⟩
    else none
  | _, _ => none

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
