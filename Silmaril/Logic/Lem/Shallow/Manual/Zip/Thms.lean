module

public import Silmaril.Logic.Lem.Shallow.Manual.Zip.Defs
import Silmaril.Proofs.Logic.Lem.Shallow.Manual.Zip

/-! # Exactly when the manual's round trip succeeds -/

public section
namespace Silmaril.Logic.Lem.Shallow.Manual.Zip
open Core

variable (isa : Bool) (δ : TyEnv 2)

theorem linked_ok : Standard.linkSources (target isa) _ (some Standard.fullPredicates) = .ok (linked isa) :=
  sources.standardWith_ok _

theorem zip_linked : zip isa δ = List.zip := Proofs.zip_linked isa δ

theorem unzip_linked (xs) : unzip isa δ xs = xs.unzip := Proofs.unzip_linked isa δ xs

theorem recover_iff (xs ys) : unzip isa δ (zip isa δ xs ys) = (xs, ys) ↔ xs.length = ys.length :=
  Proofs.recover_iff isa δ xs ys

/-- The comparison uses structural equality on the pair at every assignment.
The two dictionaries may be arbitrary. -/
theorem comparison (ρ : @Env _ _ (model isa).types δ ctx) :
    result isa δ ρ = some (Manual.cmp ⟨List (δ 0).carrier × List (δ 1).carrier, ([], [])⟩
      (unzip isa δ (zip isa δ (ρ 2) (ρ 3))) (ρ 2, ρ 3)) :=
  Proofs.comparison isa δ ρ

theorem true_iff (ρ : @Env _ _ (model isa).types δ ctx) :
    result isa δ ρ = some true ↔ (ρ 2).length = (ρ 3).length :=
  Proofs.true_iff isa δ ρ

/-- Boolean lists `[true]` and `[]` with ordinary Boolean dictionaries
refute the universally quantified Lem lemma under either selection. -/
theorem refuted : ¬ (goal isa).Holds := Proofs.refuted isa

attribute [local irreducible] linked goal

theorem refuted_after {w : Elaboration.World} (e : Elaboration.Extension (linked isa).development.world w) :
    ¬ ((goal isa).claim.map e).sentence.holds (Development.runtime w) :=
  fun h => refuted isa ((Development.obligation_origin (goal isa).claim).mpr
    ((Development.obligation_origin ((goal isa).claim.map e)).mp h))

open Development in
theorem hol4_invalid (V : HOL4.FromLem.Family.Supply) :
    ¬ ((hol4 V).I.obj (adapted (linked false).development)).Entails ∅
      (HOL4.FromLem.Family.sentence V (goal false).claim.sentence) :=
  fun h => refuted false ((obligation_target_iff (goal false) ((toHOL4 V).ρ.app _)
    (hol4_expansive V _)).mpr h)

open Development in
theorem isabelle_invalid : ¬ (isabelle.I.obj (adapted (linked true).development)).Entails ∅
    (ToIsabelle.translate (goal true).claim.sentence) :=
  fun h => refuted true ((obligation_target_iff (goal true) (toIsabelle.ρ.app _)
    (isabelle_expansive _)).mpr h)

end Silmaril.Logic.Lem.Shallow.Manual.Zip
