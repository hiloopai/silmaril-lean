module

public import Silmaril.Logic.Lem.Library.Strings.SetDisplay.Defs
public import Silmaril.Logic.HOL4.FromLem.Family.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Equations
import Silmaril.Proofs.Logic.Lem.Library.Strings.SetDisplay

/-! # How set enumeration affects Lem display on both prover selections -/

public section
namespace Silmaril.Logic.Lem.Library.Strings.SetDisplay
open Core Collections HOL4.FromLem
attribute [local irreducible] prep linked display client
variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)
variable (δ : TyEnv 1) (d : Bool) (g : (δ 0).carrier → Bytes) (s : Input δ)

/-- The caller supplies the element formatter. The empty SetType
dictionary has no methods in either selection. -/
theorem display_eq : (display t on).apply δ d g s = format g (enum δ s) :=
  Proofs.display_eq t on δ d g s

theorem finite (fin : (carriers.elts δ (.param 0) s).Finite) :
    Sets.Enumerates (carriers.elts δ (.param 0) s) (enum δ s) :=
  carriers.toList_spec δ s ((Standard.collectionDefaults D .toList).get rfl) fin

/-- The client resolves the original instance for sets. -/
theorem client_eq : (client t on).apply δ = formatted δ :=
  Proofs.client_eq t on δ

/-- Both linked models use the same mathematical enumeration. A native
printer can select a different enumeration. -/
theorem agreement : (client .hol (.inl rfl)).apply δ = (client .isabelle (.inr rfl)).apply δ :=
  (client_eq .hol _ δ).trans (client_eq .isabelle _ δ).symm

variable (test : Term (world t on).frag Fin.elim0 (.arr clientScheme.body .bool))

theorem hol4_iff (V : Family.Supply) :
    letI := D
    Family.family.holds (model t on) (Family.sentence V (observe t on test)) ↔
      ∀ (δ : TyEnv 1) (ρ : Env δ Fin.elim0), test.eval (model t on).terms δ ρ (formatted δ) = true :=
  (Family.sat_iff ..).trans (Proofs.observe_iff t on test)

theorem isabelle_iff :
    letI := D
    (ToIsabelle.translate (observe t on test)).holds (ToIsabelle.expand (model t on)) ↔
      ∀ (δ : TyEnv 1) (ρ : Env δ Fin.elim0), test.eval (model t on).terms δ ρ (formatted δ) = true := by
  rw [ToIsabelle.satisfaction, ToIsabelle.restrict_expand]
  exact Proofs.observe_iff t on test

/-- Exact condition for matching another printer's enumeration of the same set. -/
theorem agrees_iff {s : Set Bytes} {xs : List Bytes}
    (e : Sets.Enumerates s xs) (hs : ∀ x ∈ s, 34 ∉ x) :
    printSet t on s = format (fun x => 34 :: (x ++ [34])) xs ↔ items s = xs :=
  Proofs.agrees_iff t on e hs

/-- Equality is reflected by the finite set display if each string is quote-free. -/
theorem printSet_inj {s u : Set Bytes} (fs : s.Finite) (fu : u.Finite)
    (hs : ∀ x ∈ s, 34 ∉ x) (hu : ∀ y ∈ u, 34 ∉ y) :
    printSet t on s = printSet t on u ↔ s = u :=
  Proofs.printSet_inj t on fs fu hs hu

/-- Every two-element set of strings has the same display as a singleton. -/
theorem printSet_collision {s : Set Bytes} (fin : s.Finite) (size : s.ncard = 2) :
    ∃ z, s ≠ {z} ∧ printSet t on s = printSet t on {z} :=
  Proofs.printSet_collision t on fin size

end Silmaril.Logic.Lem.Library.Strings.SetDisplay
