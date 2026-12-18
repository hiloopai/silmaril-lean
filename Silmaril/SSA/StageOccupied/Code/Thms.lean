module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.Proofs.SSA.StageOccupied.Code

/-! Excluding just two table-creating nodes of Neel Krishnaswami's thread trees. -/

public section
universe u
namespace SSA.Pool.StageOccupied
variable {𝔸 Fml X Y : Type u} {S : ActSig.{u}}

namespace NoCreate
variable {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}

theorem unfold (h : NoCreate (Tree.node a κ)) :
    a.1 ≠ .inr .fork ∧ a.1 ≠ .inr .newlock ∧ ∀ v, NoCreate (κ v) :=
  Proofs.NoCreate.unfold h

theorem ret (v : X) : NoCreate (Tree.ret v : Tree (thrSigF 𝔸 Fml S).R X) :=
  Proofs.NoCreate.ret v

theorem bot : NoCreate (⊥ : Tree (thrSigF 𝔸 Fml S).R X) :=
  Proofs.NoCreate.bot

theorem bind {t : Tree (thrSigF 𝔸 Fml S).R X} {f : X → Tree (thrSigF 𝔸 Fml S).R Y}
    (src : NoCreate t) (dst : ∀ v, NoCreate (f v)) : NoCreate (Tree.bind t f) :=
  Proofs.NoCreate.bind src dst

theorem rounds {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
    (body : ∀ v, NoCreate (c v)) (n : ℕ) (v : X) : NoCreate (Tree.rounds c n v) :=
  Proofs.NoCreate.rounds body n v

end NoCreate
end SSA.Pool.StageOccupied
