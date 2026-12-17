module

public import Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Defs
import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Visibility.Heap

/-! # What a functional ghost observation can reveal

Independent proofs for **Neel Krishnaswami**'s *ssa-v2*, base §§4.10–4.11.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
namespace SSA.BasePreservation.Visibility
open Nom Ref SSA.Std SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {D : Finset N} {w u v : Heap N}
  {Γ : Ctx sig} {A : sig.Ty} {P : Assn (model N) (A :: Γ)}
  {γ : (model N).env Γ} {a : (model N).ty A}

/-- The condition is preserved by joining and taking separated parts. -/
theorem NoIncoming.join (h : Join u v w) : NoIncoming D w ↔ NoIncoming D u ∧ NoIncoming D v :=
  Proofs.join h

/-- A functional witness cannot identify any address in a component without incoming pointers
or parameter names, even if the component contains a cycle. -/
theorem functional (hf : (P.fam γ).Functional) (hp : w ∈ P.sat (γ, a))
    (hg : Disjoint (supp (𝔸 := N) γ) D) (hw : NoIncoming D w) :
    Disjoint (supp (𝔸 := N) a) D :=
  Proofs.functional hf hp hg hw

/-- Every name in the witness is a parameter name or reachable from one by stored pointers. -/
theorem reachable (hf : (P.fam γ).Functional) (hp : w ∈ P.sat (γ, a)) {b : N}
    (hb : b ∈ supp (𝔸 := N) a) : Reachable (supp γ) w b :=
  Proofs.reachable hf hp hb

end SSA.BasePreservation.Visibility
