module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Syntax.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Link.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Mapped.Syntax

/-! # Mapped source trees, finite derivations and installed checkers -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped
open Core Reconstruction.Expression Silmaril.Semantics
variable {w : Elaboration.World}

section
variable {m : Nat} {σ : Signature 0 m} {c : Context w [] σ}
  {ls : List String} {Γ : Ctx 0 ls.length} {e : Surface.ExprNode}
  {h : Meaning c} (law : Laws (c := c) h) (ρ : @Env 0 _ w.types Fin.elim0 Γ)

theorem Clause.conclusion_emit {types r} (a : Clause c types r) : a.conclusion.emit = a.head :=
  (Syntax.atom_iff.mp a.linked).choose_spec

/-- Every test of recursive facts has this truth condition, even before
imposing laws on the interpretations of ordinary expressions. -/
theorem Body.tree_iff (p : Body c ls Γ e) (L : Library w c.visible) (X : Fact w.types σ Fin.elim0 → Bool) :
    letI := w.types
    (p.tree L).denote w.runtime Fin.elim0 (interpret (c := c) h X) ρ = true ↔
      p.enabled h ρ = true ∧ ∀ f ∈ p.children h ρ, X f = true :=
  Proofs.tree_iff ρ p L X

include law

theorem Each.Reading.facts_eq {u : Each c ls Γ e} (a : u.Reading) :
    a.facts h ρ = (Body.each u).demands ρ :=
  Proofs.facts_eq law ρ a

/-- Applies even to a test unrelated to the least family. -/
theorem Each.Reading.run_eq {u : Each c ls Γ e} (a : u.Reading)
    (L : Library w c.visible) (test : Fact w.types σ Fin.elim0 → Bool) :
    (a.facts h ρ).all test = u.run ρ L test := by
  rw [a.facts_eq law, Each.run_eq]

theorem Body.holds_children (p : Body c ls Γ e) (L : Library w c.visible) (X : Relations w.types σ Fin.elim0) :
    p.holds ρ L X ↔ p.enabled h ρ = true ∧ ∀ f ∈ p.children h ρ, f.holds X :=
  Proofs.holds_children law ρ p L X

/-- Agreement with the two actual List symbols in the earlier world,
on every candidate interpretation of the new relations. -/
theorem Body.tree_holds (p : Body c ls Γ e) (L : Library w c.visible) (X : Relations w.types σ Fin.elim0) :
    letI := w.types
    (p.tree L).denote w.runtime Fin.elim0 (interpret (c := c) h (truth X)) ρ = true ↔ p.holds ρ L X := by
  rw [p.tree_iff, p.holds_children law]
  simp only [truth, decide_eq_true_eq]

theorem Clause.conclusion_eq {types r} (a : Clause c types r) (v : @Env 0 _ w.types Fin.elim0 a.locals) :
    a.conclusion.fact w.runtime Fin.elim0 h v = a.head.fact w.runtime Fin.elim0 v :=
  Proofs.conclusion law a v

end

variable {E : Environment} {s : Elaboration.Scope} {rs : List Surface.Relation} {rules : List Surface.Rule}

namespace Group
variable (g : Group E w s rs rules) {h : Meaning g.ctx} (law : Laws (c := g.ctx) h)
include law

theorem ground_closed_iff (X : Relations w.types g.sig Fin.elim0) :
    SOS.Closed (g.ground h) (fun f => f.holds X) ↔ g.Closed X :=
  Proofs.source_closed g law X

theorem derives_iff (i : Fin rs.length) (xs : Args w.types g.sig Fin.elim0 i) :
    SOS.Derives (g.ground h) ⟨i, xs⟩ ↔ xs ∈ g.denotes i :=
  Proofs.derives g law i xs

theorem certificate_iff (eqs : Generation.EqualArgs w.types g.sig Fin.elim0)
    (i : Fin rs.length) (xs : Args w.types g.sig Fin.elim0 i) :
    SOS.Derives (g.ground h) ⟨i, xs⟩ ↔ ∃ v, Generation.Mapped.verify w.runtime g.demands eqs v = some xs :=
  (g.derives_iff law i xs).trans (Generation.Mapped.verify_iff _ _ eqs g.all_conjunctive xs).symm

end Group

variable {g : Scoped w s rs rules} {Q : Adapter.Full w.types} {C : g.Codecs} {v : Elaboration.Frame}
  {h : Meaning g.ctx} (law : Laws (c := g.ctx) h)

include law in
/-- The registered predicate, on its actual arguments in the final runtime. -/
theorem Represents.predicate_derives (rep : Represents g Q C v) (i : Fin rs.length) :
    letI := w.types
    ∃ (ht : v.types = w.types) (x : v.frag.Const ⟨0, predicateTypes g.sig i⟩),
      v.lookup (s.key (memberNames rs i)) = some ⟨_, x⟩ ∧
      ∀ xs : Args w.types g.sig Fin.elim0 i,
        Binders.applyPred (g.sig i).types (v.runtimeAt ht _ x Fin.elim0) xs = true ↔
          SOS.Derives (g.ground h) ⟨i, xs⟩ :=
  Proofs.predicate_derives law rep i

include law in
/-- Range of the actual named checker, including after later imports. -/
theorem Represents.checker_derives (rep : Represents g Q C v) (i : Fin rs.length) (hc : (rs.get i).check.isSome) :
    ∃ (ht : v.types = w.types) (x : v.frag.Const ⟨0, g.checkerType i⟩),
      v.lookup (s.key ((rs.get i).check.get hc).val) = some ⟨_, x⟩ ∧
      ∀ xs : Args w.types g.sig Fin.elim0 i,
        (∃ a, (C.results.maybeAt Fin.elim0 _).symm (v.runtimeAt ht _ x Fin.elim0 a) =
          some (Adapter.bundle C.results Fin.elim0 (g.sig i).types xs)) ↔ SOS.Derives (g.ground h) ⟨i, xs⟩ := by
  obtain ⟨ht, x, key, exactCheck⟩ := rep.checker_exact i hc
  exact ⟨ht, x, key, fun xs => (exactCheck xs).trans (g.derives_iff law i xs).symm⟩

end Silmaril.Logic.Lem.Indreln.Source.Mapped
