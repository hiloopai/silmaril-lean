module

public import Silmaril.SSA.Krishnaswami.Thread.Obs.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Obs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Obs.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

section LParts

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

/-- The lift of a product of sets of parts is the product of the lifts. -/
theorem liftP_star (P P' : Set (Part 𝔸 W Fml)) :
    liftP (star P P') = star (liftP P) (liftP P') :=
  proof_liftP_star P P'

/-- The lift of a product of sets of states is the product of the lifts. -/
theorem liftS_star (P P' : Set W) :
    (liftS (star P P') : Set (LPart 𝔸 W Fml)) = star (liftS P) (liftS P') :=
  proof_liftS_star P P'

variable {X : Type u}

omit [NomSepAlg 𝔸 W] in
@[simp] theorem mem_liftQ {Q : Set (X × W)} {y : X × LPart 𝔸 W Fml} :
    y ∈ liftQ Q ↔ (y.1, y.2.1.1) ∈ Q ∧ y.2.1.2 = emp ∧ y.2.2 = Obs.none := Iff.rfl

omit [NomSepAlg 𝔸 W] in
/-- The states of a postcondition with no token are the lift of the states of the postcondition. -/
theorem liftQ_fiber (Q : Set (X × W)) (x : X) :
    {q : LPart 𝔸 W Fml | (x, q) ∈ liftQ Q} = liftS {h | (x, h) ∈ Q} := rfl

omit [NomSepAlg 𝔸 W] in
theorem liftQ_mono {Q Q' : Set (X × W)} (h : Q ⊆ Q') :
    (liftQ Q : Set (X × LPart 𝔸 W Fml)) ⊆ liftQ Q' := fun _ hy => ⟨h hy.1, hy.2⟩

/-- A support of a postcondition supports its lift. -/
theorem supports_liftQ [MulAction (FinPerm 𝔸) X] {s : Set 𝔸} {Q : Set (X × W)}
    (h : Supports s Q) : Supports s (liftQ Q : Set (X × LPart 𝔸 W Fml)) :=
  supports_set fun π hπ _ hy =>
    ⟨h.smul_mem hπ hy.1, (congrArg (π • ·) hy.2.1).trans (NomSepAlg.smul_emp π), hy.2.2⟩

end LParts

end SSA
