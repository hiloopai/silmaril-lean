module

public import Silmaril.Logic.Isabelle.HOL.Native.Optional.Thms
import Mathlib.Tactic.DSimpPercent

/-! # Quantification over the option datatype and its deep representation -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.HOL.Native.Optional

open HOLLight
open HOLLight.Shallow (Quote)
open HOLLight.Shallow.Quote (app bvar disj equal ex lam)

universe u
variable (A : Carrier.{u})

/-- Coordinates for Isabelle's option datatype. Every value has one of
the two constructors, including when the payload is a function. -/
abbrev carrier : Carrier.{u} := ⟨Option A.val, ⟨none⟩⟩

/-- The deep implementation uses predicates. Relativize binders to
the empty predicate and singletons. -/
noncomputable def domain (p : A → Carrier.bool.{u}) : Carrier.bool.{u} :=
  Carrier.disj (Carrier.eq (.arr A .bool) p (rep A none))
    (Carrier.ex A fun x => Carrier.eq (.arr A .bool) p (rep A (some x)))

def domainQuote {sig : Signature} {Γ : List Ty} {a : Ty} (ha : a.WellFormed sig.tyOps) :
    Quote.{u} sig Γ (.arr (predTy a) .bool) (fun M ρ _ _ => domain (Value M ρ a)) :=
  dsimp% only [lam, disj, equal, ex, app]
    let hp : (predTy a).WellFormed sig.tyOps := ⟨ha, trivial⟩
    let empty := equal (bvar (Γ := predTy a :: Γ) 0 rfl hp) (noneQuote ha)
    let singleton := equal (bvar (Γ := a :: predTy a :: Γ) 1 rfl hp) (app (justQuote ha) (bvar 0 rfl ha))
    lam hp (disj empty (ex (lam ha singleton)))

theorem domain_iff (p : A → Carrier.bool.{u}) :
    Carrier.Truth (domain A p) ↔ ∃ o : Option A.val, p = rep A o := by
  simp only [domain, Carrier.truth_disj, Carrier.truth_ex, Carrier.truth_eq, Option.exists]

variable (q : (A → Carrier.bool.{u}) → Carrier.bool.{u})

theorem all_eq :
    Carrier.all (.arr A .bool) (fun p => Carrier.imp (domain A p) (q p)) =
      Carrier.all (carrier A) (q ∘ rep A) := by
  apply Carrier.bool_ext
  simp only [Carrier.truth_all, Carrier.truth_imp, domain_iff, Function.comp_apply]
  exact ⟨fun h o => h _ ⟨o, rfl⟩, fun h _ ⟨o, he⟩ => he.symm ▸ h o⟩

theorem ex_eq :
    Carrier.ex (.arr A .bool) (fun p => Carrier.conj (domain A p) (q p)) =
      Carrier.ex (carrier A) (q ∘ rep A) := by
  apply Carrier.bool_ext
  simp only [Carrier.truth_ex, Carrier.truth_conj, domain_iff, Function.comp_apply]
  exact ⟨fun ⟨_, ⟨o, he⟩, hp⟩ => ⟨o, he ▸ hp⟩, fun ⟨o, hp⟩ => ⟨_, ⟨o, rfl⟩, hp⟩⟩

end Silmaril.Logic.Isabelle.HOL.Native.Optional
