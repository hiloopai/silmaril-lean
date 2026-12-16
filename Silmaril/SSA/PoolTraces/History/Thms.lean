module

public import Silmaril.SSA.PoolTraces.History.Defs
import Silmaril.Proofs.SSA.PoolTraces.History

/-! Exact finite traces for Neel Krishnaswami's *ssa-v2*, concurrent model §5.10.
An event retains both endpoints and the names made by the environment. -/

public section

namespace SSA.Pool.PoolTraces.History

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}
  {D : Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Every finite path reads a word, and forgetting the word gives a path. -/
theorem reach_iff {s t : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} :
    (sys M sem E).Reach s t ↔ ∃ w, Along M sem E w s t :=
  Proofs.reach_iff

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- All finite observations can require the very same word of visible events. -/
theorem shows_iff : ShowsLeS M sem Sp D c c' p ↔ Shows M sem Sp D c c' p :=
  Proofs.shows_iff

/-- Refinement is literal finite inclusion, named infinite inclusion and safety. -/
theorem le_iff : LeS M sem Sp D c c' p ↔ Ordered M sem Sp D c c' p :=
  ⟨fun h => ⟨h.safe, h.safe', shows_iff.1 h.shows⟩,
   fun h => ⟨h.1, h.2.1, shows_iff.2 h.2.2⟩⟩

/-- Equivalence is mutual refinement with these trace tests. -/
theorem equiv_iff : EquivS M sem Sp D c c' p ↔
    Ordered M sem Sp D c c' p ∧ Ordered M sem Sp D c' c p :=
  and_congr le_iff le_iff

end SSA.Pool.PoolTraces.History
