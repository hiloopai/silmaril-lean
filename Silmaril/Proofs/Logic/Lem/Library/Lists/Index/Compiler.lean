module

public import Silmaril.Proofs.Logic.Lem.Library.Lists.Index.Alignment
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Defs
import all Init.Data.Repr

/-! Check structural descent at the canonical spelling of the option type. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Index.Proofs
open Core Elaboration Structural Recursion.Spine
open Recursion (one)
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section
attribute [local irreducible] project Index.origin
variable (isa : Bool)

abbrev fn (r : Ty 1) := elt.list.arr (Ty.nat.arr r)

abbrev rowAt (r : Ty 1) := (one elt.list).push (fn r)

abbrev ctxAt (r : Ty 1) := (((rowAt r).push elt).push elt.list).push Ty.nat

def atHead {F} {r : Ty 1} (k : Term F (rowAt r) (.arr elt (fn r))) :
    Term F ((stepCtx elt).push (fn r)) (fn r) :=
  let ren := ((Directives.Inline.shift Fin.elim0 elt).push elt.list).push (fn r)
  Directives.Inline.apply (Indreln.Binders.rename ren k) (.var 2)

def form {F} {r : Ty 1} (n : Term F (one (fn r)) (fn r)) (k : Term F (rowAt r) (.arr elt (fn r))) :
    Arms F elt (fn r) :=
  ⟨.here _, bindSelf n, bindSelf (atHead k)⟩

theorem formed : arms isa = form (base isa) (step isa) := by cases isa <;> lem_rfl

def partAt (r : Ty 1) (h : r = result) (b : Bool) :
    Term (world isa).frag (ctxAt r) (if b then .nat else .bool) :=
  let x := if b then (subparts isa).2 else (subparts isa).1
  let a : Ty 1 := if b then .nat else .bool
  (Shallow.success ((go isa ["a"] ["n", "l", "x", "index", "xs"] (ctxAt r) x (some a)).bind
    (requireType (ps := ["a"]) x.span a)) (by subst r; cases b <;> cases isa <;> lem_rfl)).val.term

def baseAt (r : Ty 1) (h : r = result) : Term (world isa).frag (one (fn r)) (fn r) :=
  .lam (.lam ((nothingRef isa).term ((nothing_type isa).trans h.symm)))

def stepAt (r : Ty 1) (h : r = result) : Term (world isa).frag (rowAt r) (.arr elt (fn r)) :=
  let test := partAt isa r h false
  let dec := partAt isa r h true
  let pos := Term.app ((justRef isa).term ((just_type isa).trans (congrArg elt.arr h.symm))) (.var (Γ := ctxAt r) 2)
  let neg : Term (world isa).frag (ctxAt r) r := .app (.app (.var 3) (.var 4)) dec
  let body := Term.app (.app (.app ((Data.cond r).map (world isa).data) test) pos) neg
  .lam (.lam (.lam body))

/-- The two success tests of the source plan compiler. -/
def tests {n F} {a t : Ty n} (pos : Focus a t) (z : Term F (one t) t)
    (u : Term F ((stepCtx a).push t) t) : Bool :=
  (Recursion.Reify.oldTerm (G := decl t) Fin.elim0 t (bindSelf z).erase).isSome &&
    (Local.project pos (context F a t) Local.Slots.initial u).any (fun c => c.mode.isNone)

theorem of_tests {v s b} (p : Plan v s b)
    (ok : tests p.pos p.base (p.pos.restore p.split.reuses p.atHead)) :
    p.compile.isSome := by
  obtain ⟨hz, hu⟩ := Bool.and_eq_true_iff.mp ok
  unfold Plan.compile
  change (Recursion.Reify.oldTerm (G := decl _) _ _ p.arms.nil.erase).isSome = true at hz
  obtain ⟨z, he⟩ := Option.isSome_iff_exists.mp hz
  rw [he]
  cases e : Local.project p.pos (context _ _ _) Local.Slots.initial (p.pos.restore p.split.reuses p.atHead) with
  | none => simp [e] at hu
  | some c =>
    obtain ⟨c, mode, proof⟩ := c
    cases mode with
    | none => simp [e]
    | some _ => simp [e] at hu

def checkAt (r : Ty 1) (h : r = result) :=
  tests (.here _) (baseAt isa r h) (atHead (stepAt isa r h))

theorem compiles : (Index.origin isa).toPlan.compile.isSome := by
  apply of_tests
  have eq : tests (Index.origin isa).pos (Index.origin isa).base
      ((Index.origin isa).pos.restore (Index.origin isa).split.reuses (Index.origin isa).atHead) =
      tests (.here _) (base isa) (atHead (step isa)) := by cases isa <;> lem_rfl
  rw [eq, base_eq, step_eq, yes_eq]
  change checkAt isa result rfl = true
  have gen (r : Ty 1) (e : r = result) : checkAt isa r e = checkAt isa result rfl := by cases e; rfl
  rw [← gen ctorTy (by decide +kernel)]
  cases isa <;> lem_rfl

end
end Silmaril.Logic.Lem.Library.Lists.Index.Proofs
