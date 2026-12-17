module

public import Silmaril.SSA.RoundNames.Flow.Defs
public import Silmaril.SSA.PoolTraces.History.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
public import Silmaril.SSA.Krishnaswami.Std.Model.Thms

/-! Public histories of Neel Krishnaswami's pool. A test may know
the name already. What matters is whether it sent a resource with it
to the table before receiving such a resource. -/

@[expose] public section
namespace SSA.Pool.RoundNames
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

open PoolTraces.History

/-- Where a name could have come from before an external observation. -/
def Supplied {E : Env 𝔸 W Fml X} (w : 𝔸) (T : Tbl 𝔸 W Fml)
    (word : List (Event E)) : Prop :=
  Stored w T ∨ ∃ e ∈ word, w ∈ deposited e.label

/-- Every visible receipt of the name has an initial or *strictly*
earlier source. Pool steps do not occur in the public word. -/
def PriorSource {E : Env 𝔸 W Fml X} (w : 𝔸) (T : Tbl 𝔸 W Fml)
    (word : List (Event E)) : Prop :=
  ∀ pre e post, word = pre ++ e :: post → w ∈ e.label.given → Supplied w T pre

end SSA.Pool.RoundNames
