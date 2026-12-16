module

public import Silmaril.SSA.ConcurrentMorphisms.Pools.Defs
import Silmaril.Proofs.SSA.ConcurrentMorphisms.Pools

/-! Substituting implementations into typed concurrent clients. -/

public section

namespace SSA.ConcurrentMorphisms

open Nom SepAlg Machine Ref.ImplementationMaps
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S H : ActSig} {W Fml : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {ty : Pool.HoleTy 𝔸 W Fml H} {C A : Code H S}
  {P : H.Act → Set W} {Q : (a : H.Act) → Set (H.R a × W)}

/-- A sequential triple with a postcondition supported by the argument
provides the thread safety premise when actions are persistent. -/
theorem has_of_triple (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a)
    (hc : Natural (𝔸 := 𝔸) C) (hq : ∀ a, Supports (↑(supp (𝔸 := 𝔸) a) : Set 𝔸) (Q a))
    (ht : ∀ a, M.Triple (C a) (P a) (Q a)) :
    Pool.Fill.Has M sem (heapType P Q) ∅ (filling C) :=
  Proofs.has_of_triple hw hm hc hq ht

/-- Turn per-action step checks into the first-segment order at every typed hole. -/
theorem Implements.tRef (r : Implements M ty C A)
    (hw : NomSepAlg.W1 𝔸 W) (he : M.Equivariant) (hi : M.NoInvent)
    (hc : Natural (𝔸 := 𝔸) C) (ha : Natural (𝔸 := 𝔸) A)
    (tc : Pool.Fill.Has M sem ty ∅ (filling C)) (ta : Pool.Fill.Has M sem ty ∅ (filling A)) :
    Pool.Fill.TRef M sem ty ∅ (filling C) (filling A) :=
  Proofs.tRef r hw he hi hc ha tc ta

/-- The order on closed clients includes fault freedom of both schedulers
and inclusion of outcomes. See `Pool.Holed.le_of_tRef` for open clients. -/
theorem Implements.ctxLe [Nonempty Fml] (r : Implements M ty C A)
    (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
    (hf : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hc : Natural (𝔸 := 𝔸) C) (ha : Natural (𝔸 := 𝔸) A)
    (tc : Pool.Fill.Has M sem ty ∅ (filling C)) (ta : Pool.Fill.Has M sem ty ∅ (filling A)) :
    Pool.Fill.CtxLe M sem ty ∅ (filling C) (filling A) :=
  (r.tRef hw he hi hc ha tc ta).ctxLe hw hm he hi hf

section Atomic

variable {C : Code S S} {P : S.Act → Set W} {Q : (a : S.Act) → Set (S.R a × W)}

/-- The path check already proves total correctness of both programs. -/
theorem Splits.total (r : Splits M C P Q)
    (hq : ∀ a, Supports (↑(supp (𝔸 := 𝔸) a) : Set 𝔸) (Q a)) (a : S.Act) :
    M.TripleTotal (C a) (P a) (Q a) ∧ M.TripleTotal (Tree.op a) (P a) (Q a) :=
  Proofs.total r hq a

/-- The deterministic path criterion discharges both safety premises and
the simulation in *both* directions at every typed use of the action. -/
theorem Splits.tEq (r : Splits M C P Q)
    (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
    (hc : Natural (𝔸 := 𝔸) C) (hq : ∀ a, Supports (↑(supp (𝔸 := 𝔸) a) : Set 𝔸) (Q a)) :
    Pool.Fill.TEq M sem (heapType P Q) ∅ (filling C) (filling Tree.op) :=
  Proofs.tEq r hw hm he hi hc hq

/-- All closed typed clients have equal scheduler outcomes. -/
theorem Splits.ctxEq [Nonempty Fml] (r : Splits M C P Q)
    (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
    (hf : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hc : Natural (𝔸 := 𝔸) C) (hq : ∀ a, Supports (↑(supp (𝔸 := 𝔸) a) : Set 𝔸) (Q a)) :
    Pool.Fill.CtxEq M sem (heapType P Q) ∅ (filling C) (filling Tree.op) :=
  (r.tEq hw hm he hi hc hq).ctxEq hw hm he hi hf

end Atomic

end SSA.ConcurrentMorphisms
