module

public import Silmaril.SSA.Krishnaswami.Thread.PoolUnframe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSafe.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolUnframe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnframe.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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

/-- **Lemma 1, for a step, the other direction.**  Let the thread `t` be safe with the part `p`, in a
pool that fits `g · f`.  A step of `t` with the part `p · f`, beside the environment with `g`, is a step
of `t` with the part `p`, beside the environment with `g · f`.  The part after is the part after with
`f`, and `t` is safe with its part after.  The thread is not at `stop` or at `ret`. -/
theorem Step.unframeRev {σ τ' : Cfg 𝔸 S W Fml X} {g gf f p pf z : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {B N : Finset 𝔸}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} (h : Step M sem (σ.setThr t c pf) g t B N τ')
    (ht : σ.pool.val t = some (c, p)) (hpf : Join p f pf) (hgf : Join g f gf)
    (hF : FitsAt sem σ gf z) (hs : M.SafeDRev sem Q Sp D c p) (hd : Disjoint B D)
    (hret : ∀ x, c ≠ Tree.ret x) (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) :
    ∃ σ' c' p' pf', Step M sem σ gf t B N σ' ∧ σ'.pool.val t = some (c', p') ∧ Join p' f pf' ∧
      τ' = σ'.setThr t c' pf' ∧ M.SafeDRev sem Q Sp (D ∪ N) c' p' :=
  Step.proof_unframeRev h ht hpf hgf hF hs hd hret hstop

/-- A step of a thread that is safe with its part leaves it safe with its part.  The thread is
not at `stop` or at `ret`. -/
theorem Step.safe_selfRev {σ σ' : Cfg 𝔸 S W Fml X} {g p z : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {B N : Finset 𝔸}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} (h : Step M sem σ g t B N σ') (ht : σ.pool.val t = some (c, p))
    (hF : FitsAt sem σ g z) (hs : M.SafeDRev sem Q Sp D c p) (hd : Disjoint B D)
    (hret : ∀ x, c ≠ Tree.ret x) (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 W Fml} (ht' : σ'.pool.val t = some (c', p')) :
    M.SafeDRev sem Q Sp (D ∪ N) c' p' :=
  Step.proof_safe_selfRev h ht hF hs hd hret hstop ht'

end Pool

end SSA
