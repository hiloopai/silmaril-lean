module

public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Library.Collections.Client.Defs
public import Silmaril.Logic.Lem.Library.Collections.Ordered.Defs

/-! Recover both branches of the union at an interpreted specification. -/

namespace Silmaril.Logic.Lem.Library.Collections.Ordered.Proofs
open Core Elaboration

variable (p : Standard.Prepared .hol) (arb : Arbitrary)

public theorem unchanged {o : Op} (ne : o ≠ .ordered) :
    supply p arb o = p.collections o := by
  have h : extra p.carriers arb o = none := by unfold extra; split <;> simp_all
  simp [supply, Supply.supplement, h]

public theorem ordered : supply p arb .ordered = some (value p.carriers arb) := by
  have absent : p.collections .ordered = none := by
    cases e : p.collections? with
    | some m => exact p.collections_foreign e rfl
    | none => rw [p.collections_none e]; rfl
  exact Supply.supplement_missing _ _ absent (by decide)

public theorem installed {inputs} (b : DevelopmentWith (policy p arb) p.types inputs)
    {s l x ascii ty} {o : Op}
    (job : Job.install s ⟨l, .spec x ascii ty⟩ o.publication ∈ b.files.jobs)
    (key : s.key x.val = o.slot.key) :
    ∃ cs f, Origin .hol s cs o (.spec x ascii ty) ∧
      supply p arb o = some f ∧ Realized o f b.world.frame := by
  obtain ⟨w, i, tail, _⟩ := b.installed job
  have hr := (i.extension.comp tail).rules_eq.symm.trans b.files.extension.rules_eq
  obtain ⟨_, reg, h⟩ := i.justified
  cases Option.some.inj (reg.symm.trans hr)
  have prior (law : Declaration p.collections .hol w.frame s ⟨l, .spec x ascii ty⟩ o.publication i.world.frame) :
      ∃ cs f, Origin .hol s cs o (.spec x ascii ty) ∧
        supply p arb o = some f ∧ Realized o f b.world.frame := by
    obtain ⟨cs, f, src, found, yes⟩ := named law key
    exact ⟨cs, f, src, Supply.supplement_preserves _ _ found, yes.map tail⟩
  rcases h with (extended | std) | ⟨cs, no | std, _⟩
  · obtain ⟨cs, f, src, found, yes⟩ := named extended key
    exact ⟨cs, f, src, found, yes.map tail⟩
  · exact prior (p.collectionSpec key (.inl std))
  · exact no.elim
  · exact prior (p.collectionSpec key (.inr ⟨cs, std⟩))

public theorem imported {inputs} (b : DevelopmentWith (policy p arb) p.types inputs)
    (has : b.files.jobs.any (Client.installs .ordered)) :
    Realized .ordered (value p.carriers arb) b.world.frame := by
  obtain ⟨j, atJob, found⟩ := List.any_eq_true.mp has
  unfold Client.installs at found
  split at found
  · obtain ⟨hk, rfl⟩ := of_decide_eq_true found
    obtain ⟨_, f, _, supplied, yes⟩ := installed p arb b atJob hk
    exact Option.some.inj (supplied.symm.trans (ordered p arb)) ▸ yes
  · cases found

end Silmaril.Logic.Lem.Library.Collections.Ordered.Proofs
