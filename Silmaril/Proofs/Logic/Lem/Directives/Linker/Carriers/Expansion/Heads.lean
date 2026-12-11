module

public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Types

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Proofs
open Core
variable {n : Nat} {D : TypeModel} {heads : List TypeCtor}

private theorem skip (newer rest : List (Binding D heads)) {c : TypeCtor}
    (miss : ∀ b ∈ newer, b.head ≠ c) (ν : Fin c.numArity → Nat) :
    table (newer ++ rest) c ν = table rest c ν := by
  induction newer with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, table, dite_eq_right (miss b (.head _))]
    exact ih (fun x mem => miss x (.tail _ mem))

theorem selected (newer older : List (Binding D heads)) (b : Binding D heads)
    (first : ∀ x ∈ newer, x.head ≠ b.head) (ν : Fin b.head.numArity → Nat) (args : Fin b.head.arity → Ty n) :
    let r := table (newer ++ b :: older)
    type r (.named b.head ν args) = (type (table older) b.rhs).subst (fun i => type r (args i)) := by
  simp only [type, skip newer _ first, table, ↓reduceDIte]

theorem unlisted (bs : List (Binding D heads)) (c : TypeCtor) (miss : ∀ b ∈ bs, b.head ≠ c)
    (ν : Fin c.numArity → Nat) (args : Fin c.arity → Ty n) :
    type (table bs) (.named c ν args) = .named c ν (fun i => type (table bs) (args i)) := by
  have e := skip bs [] miss ν
  rw [List.append_nil] at e
  simp only [type, e, table, Ty.subst, mappedArgs_eq]

end Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Proofs
