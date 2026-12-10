module

import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.Lem.Development.Examples.Linked.Defs
meta import Lean.Elab.Tactic

namespace Silmaril.Logic.Lem.Development.Examples.Linked.Proofs

open Core
open Elaboration (single Single build parseSources)
open Open (base imports imported input table)

private abbrev flag : Scheme := ⟨0, .bool⟩
private def rhs : Elaboration.Body imports.frag flag :=
  .app (.global (Ref.mk (F := imports.frag) Open.unary (Sum.inr Single.fresh) Fin.elim0)) (.bool false)

private def env : Signature :=
  ⟨imports.extend ["B", "x"] flag rhs, imported.define (Elaboration.define rhs)⟩

private def p : Elaboration.ClosedBool env.frag := rhs.map Hom.left
private def q : Elaboration.ClosedBool env.frag := .global (Ref.mk (F := env.frag) flag (Sum.inr Single.fresh) Fin.elim0)

private theorem law : Lem.ToHOL.equation q p ∈ env.contract.laws := by
  right
  refine ⟨flag, Single.fresh, ?_⟩
  have e : (Ty.param : Fin 0 → Ty 0) = Fin.elim0 := funext fun i => i.elim0
  unfold definition Indreln.Binders.global
  simp only [e]
  rfl

private def witness (b : Bool) : env.Model := by
  let M := join (runtime base) (table b)
  have h : M ∈ imported.admitted := Open.imported_models.symm ▸ Set.mem_range_self b
  exact ⟨Directives.Inline.extend (Elaboration.define rhs) M, (define_iff _ _ _).mpr ⟨h, rfl⟩⟩

private abbrev Pair := (S : Signature) × Option (Sentence S.frag) × Option (Sentence S.frag)

private def proved (a : Pair) :=
  ∃ x y, a.2.1 = some x ∧ a.2.2 = some y ∧
    (plain.room a.1).Entails {x} y ∧ (∃ M : a.1.Model, x.holds M.val) ∧ ¬ (plain.room a.1).Entails ∅ y

private theorem results : proved ⟨env, some p.close, some q.close⟩ :=
  ⟨_, _, rfl, rfl, Sequents.of_equation q p law, ⟨witness true, fun _ _ => rfl⟩,
    fun h => Bool.false_ne_true (h (witness false) (fun _ he => he.elim) Fin.elim0 (fun i => i.elim0))⟩

private theorem transfer {fs} (d : Elaboration.Build .hol registry imports fs)
    (eq : (⟨linked d pinned imported, named d ["B", "p"], named d ["B", "q"]⟩ : Pair) =
      ⟨env, some p.close, some q.close⟩) : Claims d :=
  (iff_of_eq (congrArg proved eq)).mpr results

private theorem ok_get {α : Type _} (s : Elaboration.Check α) (h : s.toOption.isSome) :
    s = .ok (s.toOption.get h) := by
  cases s with
  | error => cases h
  | ok => rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
public theorem verified : ∃ fs d, parseSources sources = .ok fs ∧
    build .hol registry imports fs.length fs = .ok d ∧ Claims d := by
  have parsed : parseSources sources = parseSources sources := rfl
  conv at parsed => rhs; cbv
  refine ⟨_, _, parsed, ok_get _ (by decide +kernel), transfer _ ?_⟩
  -- Kernel conversion checks the actual signature and both name lookups.
  run_tac Lean.Elab.Tactic.liftMetaTactic1 fun g => do
    let some (_, _, rhs) := (← g.getType).eq? | throwError "expected equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)
    return none

end Silmaril.Logic.Lem.Development.Examples.Linked.Proofs
