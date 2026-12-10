module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Peano.Source
import Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Peano
import Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.PeanoSource

public section

/-! # Native induction and primitive recursion on a generated datatype -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Peano

variable {O : TypeOps} (B : Library O) (fresh : O head = none)

theorem parsed : parseGroup = some ⟨_, group⟩ :=
  Proofs.Logic.HOL4.FromLem.Datatype.Peano.parsed

theorem generated : GeneratedHere B fresh :=
  Proofs.Logic.HOL4.FromLem.Datatype.Peano.generated B fresh

theorem available : ∃ (O : TypeOps) (B : Library O), B.Separated ∧ O head = none := by
  obtain ⟨O, B, sep, _, free⟩ := exists_library_fresh 0
  exact ⟨O, B, sep, free head (by decide)⟩

theorem link_injective : Function.Injective (link B fresh).name :=
  Proofs.Logic.HOL4.FromLem.Datatype.Peano.link_injective B fresh

variable {B fresh} (X : Model (sig B fresh)) (R : Ty (pin B fresh).ops 0)

theorem holds_iff : Holds X ↔
    Function.Injective (next X) ∧ (∀ x, next X x ≠ start X) ∧
    ∀ P : Carrier X → Prop, P (start X) → (∀ n, P n → P (next X n)) → ∀ n, P n :=
  Proofs.Logic.HOL4.FromLem.Datatype.Peano.holds_iff X

theorem iso (ok : Holds X) :
    ∃ e : Nat ≃ Carrier X, e 0 = start X ∧ ∀ n, e (n + 1) = next X (e n) :=
  Proofs.Logic.HOL4.FromLem.Datatype.Peano.iso X ok

theorem unique (ok : Holds X) {D : Type} (a : D) (f : Carrier X → D → D) :
    ∃! h, Equations X a f h :=
  Proofs.Logic.HOL4.FromLem.Datatype.Peano.unique X ok a f

theorem recursion_iff : (recursion B fresh R).closed X = true ↔
    ∀ (a : Value X.families R) f, ∃ h, Equations X a f h :=
  Proofs.Logic.HOL4.FromLem.Datatype.Peano.recursion_iff X R

theorem selected (ok : Holds X) (a : Value X.families R) (f : Carrier X → Value X.families R → Value X.families R) :
    Equations X a f ((recursor B fresh R).closed X a f) :=
  Proofs.Logic.HOL4.FromLem.Datatype.Peano.selected X R ok a f

/-- Use the group datatype interpretation instead of a Nat representation.
This also applies to the bindings returned by the fresh-declaration checker. -/
theorem group_laws {T : Lem.Core.TypeModel} (h : group.Realizes T)
    (b : Bindings group Fin.elim0 plan (pin B fresh).library (sig B fresh))
    (ok : Implements b h X Fin.elim0) : Holds X :=
  Proofs.Logic.HOL4.FromLem.Datatype.Peano.group_laws X h b ok

theorem peano_laws (h : Agrees (link B fresh) Lem.Indreln.Examples.Peano.model X) : Holds X :=
  Proofs.Logic.HOL4.FromLem.Datatype.Peano.peano_laws X h

variable (B fresh)

/-- The admitted datatype itself has a model of the three deep laws. -/
theorem group_realized (sep : B.Separated) (I : Lem.Core.TypeModel)
    (g : Generated.Introduction group Fin.elim0 (pin B fresh).library "indreln2" [] [] plan (.empty _))
    (e : g.target = sig B fresh) :
    let b : Bindings group Fin.elim0 plan (pin B fresh).library (sig B fresh) := e ▸ g.bindings
    ∃ X : Model (sig B fresh), @Standard _ (g.checked.install I) (pin B fresh).library X.families ∧
      Implements b (g.checked.realizes I) X Fin.elim0 ∧ Holds X := by
  intro b; obtain ⟨X, std, a⟩ := Datatype.realized b g.checked I ((pin B fresh).separated sep)
  have ok := implements_of_agrees b (g.checked.realizes I) X Fin.elim0 a
  exact ⟨X, std, ok, group_laws X _ b ok⟩

/-- Construct the exact carrier and interpretation used by the Lem
relation blocks. No recursion or constructor laws are assumed. -/
theorem realized (sep : B.Separated) :
    ∃ X : Model (sig B fresh), @Standard _ Lem.Indreln.Examples.Peano.types (pin B fresh).library X.families ∧
      Agrees (link B fresh) Lem.Indreln.Examples.Peano.model X ∧ Holds X := by
  obtain ⟨H, std⟩ := realize_types ((pin B fresh).separated sep) Lem.Indreln.Examples.Peano.types
  obtain ⟨X, e, ok⟩ := realize std (link_injective B fresh) Lem.Indreln.Examples.Peano.model
  exact ⟨X, e.symm ▸ std, ok, peano_laws X ok⟩

/-- The HOL4 recursion sentence follows in every full model of the
three datatype laws, including representations different from Nat. -/
theorem recursion_entails : (room (sig B fresh)).Entails (laws B fresh) (recursion B fresh R) :=
  fun ⟨X⟩ h => (recursion_iff X R).2 fun a f => (unique X h a f).exists

theorem recursion_lower : (kernelRoom (pin B fresh).ops).Entails
    (Term.lower '' laws B fresh) (recursion B fresh R).lower :=
  (entails_lower_iff _ _).1 (recursion_entails B fresh R)

end Silmaril.Logic.HOL4.FromLem.Datatype.Peano
