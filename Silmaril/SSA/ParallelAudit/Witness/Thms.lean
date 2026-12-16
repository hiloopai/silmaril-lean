module

public import Silmaril.SSA.ParallelAudit.Witness.Defs
import Silmaril.Proofs.SSA.ParallelAudit.Witness

/-! New proof of the observable existential case of
**Neel Krishnaswami**'s `lab-assertions-threads.md` §10.5. -/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 W Fml A : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] [Nominal 𝔸 A]
  {S H : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {ty : HoleTy 𝔸 W Fml H} {s : Finset 𝔸} {r t : Fill 𝔸 S Fml H}
  (P : A → (k : H.Kind) → H.Arg k → Set (Part 𝔸 W Fml))
  (test : (k : H.Kind) → H.Arg k → Tree (thrSigF 𝔸 Fml S).R A)

/-- Discharge the witness argument by consulting the same equivariant
test at every hole. The selected value must have known names. The
premise is one closed equality at the extended contract, uniform in
the witness. The fillings and the postcondition ignore that argument. -/
theorem Fill.ctxEq_observed_exists [Nonempty Fml] [Nonempty A]
    (hs : ∀ k, FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (test k))
    (ready : ∀ k z D p, supp z ⊆ D → supp p ⊆ D → p ∈ (ty.unionPre P).pre k z →
      ∃ a, supp a ⊆ D ∧ p ∈ P a k z ∧ M.SafeD sem (fun _ => {(a, p)}) (fun _ => ∅) D (test k z) p ∧
        Pool.Equiv M sem D (test k z) (Tree.ret a) p)
    (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (he : Fill.CtxEq M sem (ty.withWitness P) s r.ignoreWitness t.ignoreWitness) :
    Fill.CtxEq M sem (ty.unionPre P) s r t :=
  ParallelProofs.ctxEq_observed_exists P test hs ready hW hM hE hI hsem he

end SSA.Pool
