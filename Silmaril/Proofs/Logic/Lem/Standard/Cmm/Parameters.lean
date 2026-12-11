module

public import Silmaril.Logic.Lem.Standard.Cmm.Parameters.Defs
public import Silmaril.Logic.Lem.Standard.Thms

public section
namespace Silmaril.Logic.Lem.Standard.Cmm.Parameters.Proofs
open Core Elaboration Pattern.Linker Recursion.Nominal

private theorem transport (v : World) {s : Scheme} (c : v.frag.Const s) (u : Body v.frag s)
    (δ : TyEnv s.arity) {D E : TypeModel} (d : v.types = D) (e : v.types = E)
    (h : v.runtimeAt d s c δ = @Term.value _ D _ _ (v.runtimeAt d) u δ) :
    v.runtimeAt e s c δ = @Term.value _ E _ _ (v.runtimeAt e) u δ := by
  subst D; subst E; exact h

theorem denotes {P : Pattern.Linker.Profile} {q : Rules} {D : TypeModel} {fs k}
    {b : DevelopmentWith (Pattern.Partial.Parameter.rules P q) D fs} (site : Formal b k)
    (only : GovernedExpr P q site.node) : site.Denotes P := by
  obtain ⟨sig, w, body, f, c, _, _, _, low, key, eq, _⟩ := b.defines site.job
  obtain ⟨v, g, u, cs, same, step, children⟩ :=
    Pattern.Partial.Parameter.origin only b.files.extension.rules_eq site.structured low
  refine ⟨sig, v, g, u, c, cs, key, ?_, step, children⟩
  intro δ
  have atW : b.world.runtimeAt f.types_eq _ c δ =
      @Term.value _ w.types _ _ (b.world.runtimeAt f.types_eq) (body.map f.hom) δ := by
    simpa only [Term.value, Term.eval_map, f.runtime_reduct] using eq δ
  have atV := transport b.world c _ δ f.types_eq g.types_eq atW
  rw [same] at atV
  simpa only [Term.value, Term.eval_map, g.runtime_reduct] using atV

theorem hol {p : Prepared .hol} {e} (he : needsStep e) : GovernedExpr p.patterns (policy p) e := by
  have tr : GovernedExpr p.patterns (Traversal.rules p.groups .hol) e := ⟨id, False.elim⟩
  have rep : GovernedExpr p.patterns Cmm.rules e := ⟨id, False.elim⟩
  have sets : GovernedExpr p.patterns Directives.Cmm.rules e := ⟨id, False.elim⟩
  exact tr.union (rep.union (sets.union (p.governsPatterns he) rfl) rfl) rfl

theorem isabelle {p : Prepared .isabelle} {e} (he : needsStep e) :
    GovernedExpr p.patterns ((Traversal.rules p.groups .isabelle).union p.rules rfl) e := by
  have tr : GovernedExpr p.patterns (Traversal.rules p.groups .isabelle) e := ⟨id, False.elim⟩
  exact tr.union (p.governsPatterns he) rfl

end Silmaril.Logic.Lem.Standard.Cmm.Parameters.Proofs
