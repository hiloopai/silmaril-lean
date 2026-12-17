module

public import Silmaril.SSA.CASWorldBridge.Defs
import Silmaril.Proofs.SSA.CASWorldBridge.Product

public section
namespace SSA.CASWorldBridge

open Nom SepAlg RAV Pool
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W B F X : Type} [NomSepAlg A W] [NomSepAlg A B] [Nominal A F] [Nominal A X]
  {M : Machine A S W} {R : Over M B}
  {sem : F → Set (Part A W F)} {t : A} {g : Part A W F} {D E : Finset A}
  {s : St A S X} {V : Views A} {m : B} {σ : Cfg A S W F X} {τ : Tok A F}

/-- Lift the finite product inside the given memory, retaining every token. -/
theorem split_product {I : Type} [DecidableEq I] (R : Over M B)
    {u : Finset I} {f : I → Part A W F} {z : Part A B F}
    (h : BigJoin f u (R.eraseP z)) :
    ∃ p : I → Part A B F, BigJoin p u z ∧ ∀ i ∈ u, R.eraseP (p i) = f i :=
  Proofs.split_product R h

/-- Reindex the SC pool and lift it to the native slots, without safety or name bounds. -/
theorem decompose (hc : Corr t D s σ) (hf : FitsAt sem σ g (R.erase m, τ)) :
    ∃ p, Decomposition R t g s σ (m, τ) p :=
  Proofs.decompose hc hf

end SSA.CASWorldBridge
