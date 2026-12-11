module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Check
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Mapped

/-! # Least interpretation of the checked source, including mapped calls -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped

open Core

variable {w : Elaboration.World} {m : Nat} {σ : Signature 0 m}
  {c : Context w [] σ} {ls : List String} {Γ : Ctx 0 ls.length} {e : Surface.ExprNode}

theorem Each.run_eq (u : Each c ls Γ e) (L : Library w c.visible) (ρ : @Env 0 _ w.types Fin.elim0 Γ)
    (test : Fact w.types σ Fin.elim0 → Bool) :
    u.run ρ L test = ((Body.each u).demands ρ).all test :=
  Proofs.each u L ρ test

theorem Body.conjunctive (p : Body c ls Γ e) : Generation.conjunctive p.direct = true :=
  Proofs.conjunctive p

theorem Body.holds_iff (p : Body c ls Γ e) (L : Library w c.visible) (ρ : @Env 0 _ w.types Fin.elim0 Γ)
    (X : Relations w.types σ Fin.elim0) :
    p.holds ρ L X ↔ p.direct.holds w.runtime Fin.elim0 X ρ ∧ ∀ f ∈ p.demands ρ, f.holds X :=
  Proofs.split p L ρ X

namespace Group

variable {E : Environment} {s : Elaboration.Scope} {rs : List Surface.Relation} {rules : List Surface.Rule}
  (g : Group E w s rs rules)

theorem all_conjunctive : ∀ r ∈ g.block.rules, Generation.conjunctive r.premise = true := by
  intro r hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact (g.clauses i).body.conjunctive

theorem closed_iff (X : Relations w.types g.sig Fin.elim0) :
    g.Closed X ↔ Generation.Mapped.Closed w.runtime g.demands X :=
  Proofs.closed_iff g X

abbrev denotes := Generation.Mapped.denotes w.runtime g.demands

theorem least : IsLeast {X | g.Closed X} g.denotes :=
  let h := Generation.Mapped.least w.runtime g.demands
  ⟨(g.closed_iff _).mpr h.1, fun _ ok => h.2 ((g.closed_iff _).mp ok)⟩

theorem sequential_iff (level : Fin rs.length → Nat) (ord : g.Ordered level)
    (X : Relations w.types g.sig Fin.elim0) : g.Sequential level X ↔ X = g.denotes :=
  Proofs.sequential_iff g level ord g.least X

variable (eqs : Generation.EqualArgs w.types g.sig Fin.elim0)
  {i : Fin rs.length} (xs : Args w.types g.sig Fin.elim0 i)

/-- Derivability by the original source clauses is equivalent to successful
verification of some finite certificate. No decision about absent tuples. -/
theorem verify_iff :
    (∃ v, Generation.Mapped.verify w.runtime g.demands eqs v = some xs) ↔
      ∀ X, g.Closed X → xs ∈ X i :=
  (Generation.Mapped.verify_iff w.runtime g.demands eqs g.all_conjunctive xs).trans
    ⟨fun h _ hX => g.least.2 hX _ h, fun h => h _ g.least.1⟩

/-- Mathematical checker on exactly the fields in the generated source
layout. The least family supplies the omitted tests. -/
theorem check_iff (v : Generation.Witness w.types Fin.elim0 g.block i) :
    Generation.Mapped.check w.runtime g.demands eqs (truth g.denotes) v = some xs ↔
      ∃ cert, Generation.Mapped.forget g.demands cert = v ∧
        Generation.Mapped.verify w.runtime g.demands eqs cert = some xs :=
  Generation.Mapped.check_iff w.runtime g.demands eqs (truth g.denotes) g.all_conjunctive
    (fun _ _ _ _ => @decide_eq_true_iff _ (Classical.propDecidable _)) v xs

end Group
end Silmaril.Logic.Lem.Indreln.Source.Mapped
