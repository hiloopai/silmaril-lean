module

public import Silmaril.SSA.RoundNames.Observation.Defs

/-! Finite read tests of Neel Krishnaswami’s shared SC table. -/

@[expose] public section
namespace SSA.Pool.RoundNames
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- An outside test can take a free lock or collect a stopped thread. -/
inductive Port where
  | lock
  | thread

/-- The corresponding table action. -/
def Port.take (port : Port) (a : 𝔸) (r : Part 𝔸 W Fml) : Lbl 𝔸 W Fml :=
  match port with
  | .lock => .acquire a r
  | .thread => .join a r

/-- A finite, nonempty chain of takes revealing the name. Earlier
takes can reveal the capability needed by a later one. -/
inductive Access (sem : Fml → Set (Part 𝔸 W Fml)) (w : 𝔸) :
    Tbl 𝔸 W Fml → Part 𝔸 W Fml → Prop where
  | hit {T g T' g' a r} (port : Port) :
      TAct sem T g (port.take a r) T' g' → w ∈ supp r → Access sem w T g
  | more {T g T' g' a r} (port : Port) :
      TAct sem T g (port.take a r) T' g' → Access sem w T' g' → Access sem w T g

/-- Just the finite coverage test at one start, over named observers
with the same initial part. No matching of the thread schedules is required. -/
def CoversAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (D : Finset 𝔸) (σ τ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) : Prop :=
  ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (q q' : E.Q),
    E.Named D → Supports (↑D : Set 𝔸) q → E.part q = g →
    Covers M sem E D σ q q' → Covers M sem E D τ q q'

end SSA.Pool.RoundNames
