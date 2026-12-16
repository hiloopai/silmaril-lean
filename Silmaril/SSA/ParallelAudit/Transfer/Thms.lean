module

public import Silmaril.SSA.Krishnaswami.Par.Known.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Comm.Thms
import Silmaril.Proofs.SSA.ParallelAudit.Transfer

/-! New proofs of the fresh-name test in **Neel Krishnaswami**'s
*ssa-v2*, `lab-assertions-par.md` §8.8, using his two-step exchange
and machine with known names. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]

/-- Carrying the knowledge through a fresh action gives exactly the
nominal outcomes of choosing fresh for the enlarged state. -/
theorem keepSet_newSet (w : W) (k : Kn 𝔸) :
    keepSet (newSet w) k = newSet (𝔸 := 𝔸) (w, k) :=
  Machine.ParallelProofs.keepSet_newSet w k

namespace Machine

variable {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W}
  {Srt : Type u} {El : Srt → Type u} [∀ s, Nominal 𝔸 (El s)]

/-- In every frame of a part carrying knowledge, exchanging a fresh
name with the independent transfer preserves both replies in fixed
slots. This compares restricted outcomes even if the transfer blocks. -/
theorem new_take_known (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s : Srt} (F : Fam 𝔸 (El s) W) :
    let S' := knownSig 𝔸 S El W
    let a := newA 𝔸 S' El (W × Kn 𝔸)
    let b : (ghostSig 𝔸 S' El (W × Kn 𝔸)).Act := ⟨.inl (.inr (.take s)), F⟩
    ((M.withKnown El).withGhost El).Agree
      (two a b fun x y => (x, y)) (two b a fun y x => (x, y)) (kn Set.univ) :=
  ParallelProofs.new_take_known hE hI hW F

end Machine
end SSA
