module

public import Silmaril.SSA.Krishnaswami.Nom.Restriction.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Nom.Restriction.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/Restriction.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type*} [Nominal 𝔸 X]

namespace ResRel

theorem symm {p q : Finset 𝔸 × X} (h : ResRel p q) : ResRel q p :=
  proof_symm h

theorem trans {p q r : Finset 𝔸 × X} (h : ResRel p q) (h' : ResRel q r) : ResRel p r :=
  proof_trans h h'

end ResRel

/-- The setoid of representatives. -/
def resSetoid (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸] (X : Type*) [Nominal 𝔸 X] :
    Setoid (Finset 𝔸 × X) :=
  ⟨ResRel, ResRel.refl, ResRel.symm, ResRel.trans⟩

/-- `N X`: elements of `X` with finitely many names made private. -/
def Res (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸] (X : Type*) [Nominal 𝔸 X] : Type _ :=
  Quotient (resSetoid 𝔸 X)

namespace Res

/-- `νB. x` -/
def mk (B : Finset 𝔸) (x : X) : Res 𝔸 X := Quotient.mk (resSetoid 𝔸 X) (B, x)

theorem mk_eq_mk {B B' : Finset 𝔸} {x x' : X} : mk B x = mk B' x' ↔ ResRel (B, x) (B', x') :=
  ⟨fun h => Quotient.exact (s := resSetoid 𝔸 X) h, fun h => Quotient.sound (s := resSetoid 𝔸 X) h⟩

theorem ind {motive : Res 𝔸 X → Prop} (h : ∀ B x, motive (mk B x)) (o : Res 𝔸 X) : motive o :=
  Quotient.inductionOn (s := resSetoid 𝔸 X) o fun p => h p.1 p.2

end Res

end SSA.Nom
