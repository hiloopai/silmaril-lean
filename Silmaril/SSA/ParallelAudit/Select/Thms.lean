module

public import Silmaril.SSA.ParallelAudit.Tests.Thms
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms
import Silmaril.Proofs.SSA.ParallelAudit.Select

/-! **Neel Krishnaswami**, *ssa-v2*, `lab-assertions-threads.md` §10.5.
Dispatch a mixed call on an invisible test, then change the two
branches separately, retaining the full pinned grammar. -/

public section

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 W Fml : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  {S H : ActSig} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {ty : HoleTy 𝔸 W Fml H} {r t : Fill 𝔸 S Fml H}
  (P : Bool → (k : H.Kind) → H.Arg k → Set (Part 𝔸 W Fml))
  (test : (k : H.Kind) → H.Arg k → Tree (thrSigF 𝔸 Fml S).R Bool)

/-- Binary disjunction for closed equalities of equivariant fillings.
At each admitted input, the equivariant test safely selects a valid branch
on the unchanged part and is open-equivalent to returning that bit.
The two fillings need only *closed* equivalence on each branch. -/
theorem Fill.ctxEq_observed_union [Nonempty Fml]
    (hs : ∀ k, FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (test k))
    (ready : ∀ k z D p, supp z ⊆ D → supp p ⊆ D → p ∈ (ty.unionPre P).pre k z →
      ∃ b, p ∈ P b k z ∧ M.SafeD sem (fun _ => {(b, p)}) (fun _ => ∅) D (test k z) p ∧
        Pool.Equiv M sem D (test k z) (Tree.ret b) p)
    (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (he : ∀ i, Fill.CtxEq M sem {ty with pre := P i} ∅ r t) :
    Fill.CtxEq M sem (ty.unionPre P) ∅ r t :=
  ParallelProofs.ctxEq_observed_union P test hs ready hW hM hE hI hsem he

end SSA.Pool
