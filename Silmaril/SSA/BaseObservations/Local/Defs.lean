module

public import Silmaril.SSA.HeapLocal.Frame.Thms
public import Silmaril.SSA.LocalOutcomes.Typing.Thms

/-! Neel Krishnaswami's M12 and the total heap monad.
See NOTICES/KrishnaswamiSSA and theory §6.4. -/

@[expose] public section

namespace SSA.BaseObservations.Local

open Nom SepAlg Silmaril.SSA.HeapSlice Silmaril.SSA.HeapLocal

/-- The result together with its owned output heap, in the slice over heaps. -/
abbrev result (A X : Type) [DecidableEq A] [Nominal A X] :=
  param X (base A (Heap A))

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {S : ActSig}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

/-- The canonical global realiser keeps a copy of the owned output heap.
The SSA machine observes the returned value and the whole final heap.
Use the same private names on both sides, chosen anew for each frame. -/
def Represents (M : Machine A S (Heap A)) (c : Tree S.R X) (h : Heap A)
    (a : T false (result A X)) : Prop :=
  a.heap = h ∧ ∀ g w, Join h g w → ∃ (B : Finset A) (x : X) (u v : Heap A), Disjoint B (supp g) ∧
    a.run = Out.ok B (x, u) ∧ Join u g v ∧
    (realise a).val w = Out.ok B (v, (x, u)) ∧ M.out c w = some {some (Res.mk B (x, v))}

end SSA.BaseObservations.Local
