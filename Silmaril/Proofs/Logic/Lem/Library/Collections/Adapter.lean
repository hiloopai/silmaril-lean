module

public import Silmaril.Logic.Lem.Library.Collections.Adapter.Defs
public import Silmaril.Logic.Lem.Elaboration.Defs

public section
namespace Silmaril.Logic.Lem.Library.Collections.Proofs
open Core Elaboration

private theorem recover (o : Op) : catalog.find? (fun x => x.slot.key == o.slot.key) = some o := by
  cases o <;> decide +kernel

theorem key_injective {o q : Op} (h : o.slot.key = q.slot.key) : o = q := by
  have ho := recover o
  rw [h, recover q] at ho
  exact Option.some.inj ho.symm

variable {D : TypeModel} {t : Surface.Target} {lib : Supply D}

theorem named {w v : Frame} {s span x ascii ty p o}
    (h : Declaration lib t w s ⟨span, .spec x ascii ty⟩ p v) (key : s.key x.val = o.slot.key) :
    ∃ cs f, Origin t s cs o (.spec x ascii ty) ∧ lib o = some f ∧ Realized o f v := by
  cases h with
  | op cls w hr q ok ext src fresh law =>
    have id : q = o := by
      cases src with
      | spec _ _ hk => exact key_injective (hk.symm.trans key)
    subst q
    exact ⟨_, _, src, (Option.some_get ok).symm, law.map (.note _ _)⟩

theorem installedOver {r : Rules} {inputs} (ht : t = r.target)
    (b : DevelopmentWith ((rules lib t).union r ht) D inputs)
    {s span x ascii ty o}
    (job : Job.install s ⟨span, .spec x ascii ty⟩ o.publication ∈ b.files.jobs)
    (key : s.key x.val = o.slot.key)
    (other : ∀ w v, ¬ r.declaration w s ⟨span, .spec x ascii ty⟩ o.publication v)
    (step : ∀ w v cs, ¬ r.declarationStep w s ⟨span, .spec x ascii ty⟩ o.publication v cs) :
    ∃ cs f, Origin t s cs o (.spec x ascii ty) ∧ lib o = some f ∧ Realized o f b.world.frame := by
  obtain ⟨w, i, tail, _⟩ := b.installed job
  have hr := (i.extension.comp tail).rules_eq.symm.trans b.files.extension.rules_eq
  obtain ⟨_, reg, h⟩ := i.justified
  cases Option.some.inj (reg.symm.trans hr)
  rcases h with (yes | no) | ⟨cs, no | no, _⟩
  · obtain ⟨cs, f, src, found, law⟩ := named yes key
    exact ⟨cs, f, src, found, law.map tail⟩
  · exact (other _ _ no).elim
  · exact no.elim
  · exact (step _ _ cs no).elim

end Silmaril.Logic.Lem.Library.Collections.Proofs
