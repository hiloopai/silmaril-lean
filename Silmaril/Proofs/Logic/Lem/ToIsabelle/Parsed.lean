module

import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.Lem.ToIsabelle.Parsed.Defs
meta import Lean.Elab.Tactic

namespace Silmaril.Logic.Lem.ToIsabelle.Parsed.Proofs

open Core Elaboration Isabelle

private theorem ok_get {α : Type _} (s : Check α) (h : s.toOption.isSome) :
    s = .ok (s.toOption.get h) := by
  cases s with
  | error => cases h
  | ok => rfl

private def find (w : World) : Option (w.frag.Const scheme) := do
  let ⟨s, c⟩ ← w.lookup ["A", "echo"]
  if h : s = scheme then some (h ▸ c) else none

private theorem transfer {fs} (parsed : parseSources sources = .ok fs)
    {b : Development .isabelle fs} (linked : linkFiles .isabelle fs = .ok b)
    (hf : (find b.world).isSome) {p : Claim b.world} (hp : b.claim? ["Use", "yes"] = some p)
    (kind : p.kind = .lemma)
    (lookup : b.world.lookup ["A", "echo"] = some ⟨scheme, (find b.world).get hf⟩)
    (eq : p.term = result ((find b.world).get hf))
    (identity : ∀ (T : TypeModel) (δ : TyEnv 0),
      @b.world.model T scheme ((find b.world).get hf) δ = fun x => x) :
    ∃ d, linkSources .isabelle sources = .ok d ∧ Verified d := by
  let c := (find b.world).get hf
  refine ⟨_, linkSources_ok parsed linked, c, p, lookup, hp, kind, eq, ?_⟩
  intro T
  have hv (δ : TyEnv 0) :
      Pure.Valid (Isabelle.HOL.expand ((frame (applyX c)).model (@b.world.model T) δ)) (law c) := by
    apply ((xFits c).valid_equation_iff _ δ (fits (applyX c))).mpr
    intro xs
    exact (congrFun (identity T (fun i => @Ty.denote _ T δ (Fin.elim0 i))) (xs 0)).symm
  have h : @Claim.value _ T p = true := by
    apply claim_of_derives T p (eq.symm ▸ resultFits c) (E := {law c})
    · simp only [eq]; exact (certificate c).derives
    · rintro δ _ rfl; exact hv δ
  exact ⟨hv, h, (claim_valid_iff T p).mpr h⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
public theorem verified : ∃ d, linkSources .isabelle sources = .ok d ∧ Verified d := by
  have parsed : parseSources sources = parseSources sources := rfl
  conv at parsed => rhs; cbv
  refine transfer parsed (ok_get _ (by decide +kernel)) (by decide +kernel)
    (Option.some_get (by decide +kernel)).symm ?_ ?_ ?_ ?_
  -- Only ask the kernel to reduce the concrete linked program.
  all_goals
    intros
    run_tac Lean.Elab.Tactic.liftMetaTactic1 fun g => do
      let some (_, _, rhs) := (← Lean.Meta.whnf (← g.getType)).eq? | throwError "expected equality"
      g.assign (← Lean.Meta.mkEqRefl rhs)
      return none

end Silmaril.Logic.Lem.ToIsabelle.Parsed.Proofs
