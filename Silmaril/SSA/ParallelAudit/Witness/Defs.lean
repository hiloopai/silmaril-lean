module

public import Silmaril.SSA.ParallelAudit.Tests.Thms

/-! Tests with a bound witness in **Neel Krishnaswami**'s
`lab-assertions-threads.md` §10.5. -/

@[expose] public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 W Fml A : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] [Nominal 𝔸 A]
  {S H : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

/-- Pass a witness at each call without changing the allowed replies. -/
abbrev witnessHoles (H : ActSig.{u}) (A : Type u) : ActSig.{u} where
  Kind := H.Kind
  Arg k := H.Arg k × A
  Ret := H.Ret

/-- The precondition can depend on the witness. The postcondition does not. -/
def HoleTy.withWitness (ty : HoleTy 𝔸 W Fml H)
    (P : A → (k : H.Kind) → H.Arg k → Set (Part 𝔸 W Fml)) :
    HoleTy 𝔸 W Fml (witnessHoles H A) :=
  ⟨fun k z => P z.2 k z.1, fun k z => ty.post k z.1⟩

/-- Weakening of a witness-independent filling. -/
def Fill.ignoreWitness (r : Fill 𝔸 S Fml H) : Fill 𝔸 S Fml (witnessHoles H A) :=
  fun k z => r k z.1

end SSA.Pool
