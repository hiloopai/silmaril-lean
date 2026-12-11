module

public import Silmaril.Logic.Lem.Standard.Cmm.Printer
public import Silmaril.Logic.Lem.Standard.Cmm.Laws

public section
namespace Silmaril.Logic.Lem.Standard.Cmm.Proofs
open Core Elaboration Library.Collections.Client

private theorem notSpec {t s tree name x ascii ty}
    (h : Recursion.Nominal.Traversal.Site t s tree name (.spec x ascii ty)) : False := by cases h

theorem imports (p : Prepared .hol) {r fs} (b : DevelopmentWith r p.types fs)
    (decl : r.declaration = (policy p).declaration)
    (step : r.declarationStep = (policy p).declarationStep) : Schemas.Imports p b := by
  intro o _ has
  obtain ⟨j, mem, found⟩ := List.any_eq_true.mp has
  unfold installs at found
  split at found
  · obtain ⟨hk, rfl⟩ := of_decide_eq_true found
    obtain ⟨w, i, tail, _⟩ := b.installed mem
    have hr := (i.extension.comp tail).rules_eq.symm.trans b.files.extension.rules_eq
    obtain ⟨_, reg, proven⟩ := i.justified
    cases Option.some.inj (reg.symm.trans hr)
    rw [decl, step] at proven
    rcases proven with (⟨tr, _⟩ | ⟨_, no, _⟩ | ⟨_, _, no, _⟩ | std) | ⟨cs, no | no | no | std, _⟩
    · exact (notSpec tr.site).elim
    · cases no
    · cases no
    · obtain ⟨_, f, _, eq, ok⟩ := Library.Collections.named (p.collectionSpec hk (.inl std)) hk
      exact ⟨f, eq, ok.map tail⟩
    · exact no.elim
    · exact no.elim
    · exact no.elim
    · obtain ⟨_, f, _, eq, ok⟩ := Library.Collections.named (p.collectionSpec hk (.inr ⟨cs, std⟩)) hk
      exact ⟨f, eq, ok.map tail⟩
  · cases found

variable {t : Surface.Target} {p : Prepared t} {rules : Rules} {fs}
    {b : DevelopmentWith rules p.types fs} (ok : Schemas.Imports p b)
include ok

theorem realized (o : Library.Collections.Op) (ne : o ≠ .ordered)
    (hit : b.files.jobs.any (installs o)) (f : o.Value p.types) (supplied : p.collections o = some f) :
    Library.Collections.Realized o f b.world.frame := by
  obtain ⟨_, eq, yes⟩ := ok o ne hit
  exact Option.some.inj (eq.symm.trans supplied) ▸ yes

theorem ops (available : p.collections?.isSome)
    (mem : b.files.jobs.any (installs .member)) (union : b.files.jobs.any (installs .union))
    (sub : b.files.jobs.any (installs .subset)) : Operations b.world p.carriers := by
  refine ⟨realized ok .member (by decide) mem _ (p.collections_preserves rfl),
    realized ok .union (by decide) union _ (p.collections_preserves rfl),
    realized ok .subset (by decide) sub _ ?_⟩
  rw [p.collections_eq (Option.some_get available).symm]
  rfl

theorem finite (available : p.collections?.isSome) (hit : b.files.jobs.any (installs .finite)) :
    Library.Collections.Realized .finite p.carriers.finite b.world.frame := by
  apply realized ok .finite (by decide) hit
  rw [p.collections_eq (Option.some_get available).symm]
  rfl

end Silmaril.Logic.Lem.Standard.Cmm.Proofs
