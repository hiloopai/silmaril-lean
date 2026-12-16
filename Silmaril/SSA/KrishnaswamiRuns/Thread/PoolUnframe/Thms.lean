module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUnframe.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRuns.Thread.PoolUnframe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnframe.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-- **Lemma 1, for a step, the other direction.**  Let the thread `t` have, with the part `p`, what one
unfolding of safety asks, for a relation `R` after the step, in a pool that fits `g · f`.  A step of
`t` with the part `p · f`, beside the environment with `g`, is a step of `t` with the part `p`, beside
the environment with `g · f`.  The part after is the part after with `f`, and `R` holds of the tree
and the part after.  The thread is not at `stop` or at `ret`.

For `R` safety itself this is `Step.unframe_via_ok`.  For the relation that always holds, the hypothesis
is what a thread with no fault has, of its part (`PoolFault.lean`). -/
theorem Step.unframe_of {σ τ' : Cfg 𝔸 S W Fml X} {g gf f p pf z : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {B N : Finset 𝔸} {R : SafeRelD 𝔸 S W Fml X}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} (h : Step M sem (σ.setThr t c pf) g t B N τ')
    (ht : σ.pool.val t = some (c, p)) (hpf : Join p f pf) (hgf : Join g f gf)
    (hF : FitsAt sem σ gf z) (hs : M.SafeDFRev sem R Q Sp D c p) (hd : Disjoint B D)
    (hret : ∀ x, c ≠ Tree.ret x) (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) :
    ∃ σ' c' p' pf', Step M sem σ gf t B N σ' ∧ σ'.pool.val t = some (c', p') ∧ Join p' f pf' ∧
      τ' = σ'.setThr t c' pf' ∧ R Q Sp (D ∪ N) c' p' :=
  Step.proof_unframe_of h ht hpf hgf hF hs hd hret hstop

/-- **Lemma 1, for a step, the other direction**, for a thread that is safe: `t` is safe with its
part after. -/
theorem Step.unframe_via_ok {σ τ' : Cfg 𝔸 S W Fml X} {g gf f p pf z : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {B N : Finset 𝔸}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} (h : Step M sem (σ.setThr t c pf) g t B N τ')
    (ht : σ.pool.val t = some (c, p)) (hpf : Join p f pf) (hgf : Join g f gf)
    (hF : FitsAt sem σ gf z) (hs : M.SafeDRev sem Q Sp D c p) (hd : Disjoint B D)
    (hret : ∀ x, c ≠ Tree.ret x) (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) :
    ∃ σ' c' p' pf', Step M sem σ gf t B N σ' ∧ σ'.pool.val t = some (c', p') ∧ Join p' f pf' ∧
      τ' = σ'.setThr t c' pf' ∧ M.SafeDRev sem Q Sp (D ∪ N) c' p' :=
  h.unframe_of ht hpf hgf hF hs.unfold hd hret hstop

end Pool

end SSA
