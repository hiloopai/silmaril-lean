module

public import Silmaril.Logic.Lem.Library.Collections.Adapter.Defs
public import Silmaril.Logic.Lem.Shallow.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Adapter

/-! # Recover an installed operation after arbitrary conservative linker extensions -/

public section
namespace Silmaril.Logic.Lem.Library.Collections
open Core Elaboration

variable {D : TypeModel} {t : Surface.Target} {lib : Supply D}

/-- A qualified key determines the operation. -/
theorem key_injective {o q : Op} (h : o.slot.key = q.slot.key) : o = q :=
  Proofs.key_injective h

/-- Registration retains the original directive without defining a new
value or changing any earlier operation. -/
theorem Declaration.family_preserves {w v : Frame} {s span ts ex id ps cs elim p}
    (law : Declaration lib t w s ⟨span, .directive (.patternMatch ts ex id ps cs elim)⟩ p v) :
    v = w ∧ p = Patterns.publication ∧ ex = false ∧ Patterns.checked t w s = true := by
  cases law with
  | family h ok _ => cases ex <;> simp_all [Patterns.family]
  | op _ _ _ _ _ _ src => cases src

/-- The selected spelling is an obligation on the checked opaque
carrier. HOL4 finite-map representation still requires finite domain. -/
theorem Declaration.mapType_preserves {w v : Frame} {s span dst id args rhs p}
    (law : Declaration lib t w s ⟨span, .directive (.typeRep dst id args rhs)⟩ p v) :
    v = w ∧ Maps w.types ∧ p = mapSite := by
  cases law with
  | mapType _ _ _ _ _ _ maps _ => exact ⟨rfl, maps, rfl⟩
  | op _ _ _ _ _ _ src => cases src

/-- No definition, including an ordinary source equation, is replaced. -/
theorem Declaration.printer_preserves {w v : Frame} {s span dst id xs rhs p}
    (law : Declaration lib t w s ⟨span, .directive (.termRep dst .function id xs rhs)⟩ p v) :
    v = w ∧ ∃ k e pr, s.visible.Resolves (components id) k ∧ printer? t k = some pr ∧
      printerSlot? k = some e ∧ matchesSite t s id xs rhs e pr = true ∧
      (w.lookup k).map Sigma.fst = some e.selected.lower ∧ p = Lists.publication k := by
  cases law with
  | printer _ hk hp he _ shape found _ => exact ⟨rfl, _, _, _, hk, hp, he, shape, found, rfl⟩
  | op _ _ _ _ _ _ src => cases src

/-- The component rule fixes both the source and the runtime interpretation. -/
theorem named {w v : Frame} {s span x ascii ty p o}
    (h : Declaration lib t w s ⟨span, .spec x ascii ty⟩ p v) (key : s.key x.val = o.slot.key) :
    ∃ cs f, Origin t s cs o (.spec x ascii ty) ∧ lib o = some f ∧ Realized o f v :=
  Proofs.named h key

/-- For a combined linker, exclude competing rules at this specification
and publication only. The tail of the development is unrestricted. -/
theorem installedOver {r : Rules} {inputs} (ht : t = r.target)
    (b : DevelopmentWith ((rules lib t).union r ht) D inputs)
    {s span x ascii ty o}
    (job : Job.install s ⟨span, .spec x ascii ty⟩ o.publication ∈ b.files.jobs)
    (key : s.key x.val = o.slot.key)
    (other : ∀ w v, ¬ r.declaration w s ⟨span, .spec x ascii ty⟩ o.publication v)
    (step : ∀ w v cs, ¬ r.declarationStep w s ⟨span, .spec x ascii ty⟩ o.publication v cs) :
    ∃ cs f, Origin t s cs o (.spec x ascii ty) ∧ lib o = some f ∧ Realized o f b.world.frame :=
  Proofs.installedOver ht b job key other step

theorem Realized.shallow {o : Op} {f : o.Value D} {r inputs path} {b : DevelopmentWith r D inputs}
    (h : Realized o f b.world.frame) (u : Shallow.Value b path o.profile.lower) (key : u.key = o.slot.key)
    (δ : TyEnv o.profile.plain.arity) (ds : Env δ (o.profile.domains Ty.param)) :
    Curried.uncurry δ _ _ (u.apply δ) ds = f δ := by
  obtain ⟨_, c, found, law⟩ := h
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (u.found.symm.trans ((congrArg b.world.lookup key).trans found)))).2
  exact (congrArg (fun g => Curried.uncurry δ _ _ g ds) (law δ)).trans (lift_apply o f δ ds)

end Silmaril.Logic.Lem.Library.Collections
