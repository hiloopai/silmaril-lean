module

public import Silmaril.SSA.Krishnaswami.Thread.PoolCarry.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolUnframe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnframe.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The frame, for a step: the other direction (lab-assertions-monad.md 4.6, Lemma 1)

"Each step from `p_t · f` is the step from `p_t`, and keeps `f`."  `Thread/PoolFrame.lean` has that a step
with `p`, beside `g · f`, is a step with `p · f`, beside `g`.  Here is the converse, for a thread that is
safe with `p`: a `fork[P, Q]`, a `newlock[R]` and a `release` give up the same part from `p · f` as from `p`,
since the formula is precise.

* `Step.unframe`: a step of the thread `t` with the part `p · f`, beside `g`, is a step of `t` with the
  part `p`, beside `g · f`, and the part after is the part after with `f`.  The thread is again safe
  with its part.  The thread is not at `stop` or at `ret`.
* `Step.safe_self`: a step of a thread that is safe with its part leaves it safe with its part.
* `Step.ret_inv`: the step of a thread at `ret`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- To put a thread as it is changes nothing. -/
theorem Cfg.setThr_self {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : σ.pool.val t = some (c, p)) : σ.setThr t c p = σ :=
  Cfg.proof_setThr_self h

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The step of a thread at `ret`: the result and the part go to the outbox. -/
theorem Step.ret_inv {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    {x : X} {p : Part 𝔸 W Fml} (h : Step M sem σ g t B N σ')
    (ht : σ.pool.val t = some (Tree.ret x, p)) :
    B = ∅ ∧ N = ∅ ∧ σ' = (σ.dropThr t).putOut t x p :=
  Step.proof_ret_inv h ht

/-- **Lemma 1, for a step, the other direction.**  Let the thread `t` be safe with the part `p`, in a
pool that fits `g · f`.  A step of `t` with the part `p · f`, beside the environment with `g`, is a step
of `t` with the part `p`, beside the environment with `g · f`.  The part after is the part after with
`f`, and `t` is safe with its part after.  The thread is not at `stop` or at `ret`. -/
theorem Step.unframe {σ τ' : Cfg 𝔸 S W Fml X} {g gf f p pf z : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {B N : Finset 𝔸}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} (h : Step M sem (σ.setThr t c pf) g t B N τ')
    (ht : σ.pool.val t = some (c, p)) (hpf : Join p f pf) (hgf : Join g f gf)
    (hF : FitsAt sem σ gf z) (hs : M.SafeD sem Q Sp D c p) (hd : Disjoint B D)
    (hret : ∀ x, c ≠ Tree.ret x) (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) :
    ∃ σ' c' p' pf', Step M sem σ gf t B N σ' ∧ σ'.pool.val t = some (c', p') ∧ Join p' f pf' ∧
      τ' = σ'.setThr t c' pf' ∧ M.SafeD sem Q Sp (D ∪ N) c' p' :=
  Step.proof_unframe h ht hpf hgf hF hs hd hret hstop

/-- A step of a thread that is safe with its part leaves it safe with its part.  The thread is
not at `stop` or at `ret`. -/
theorem Step.safe_self {σ σ' : Cfg 𝔸 S W Fml X} {g p z : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {B N : Finset 𝔸}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} (h : Step M sem σ g t B N σ') (ht : σ.pool.val t = some (c, p))
    (hF : FitsAt sem σ g z) (hs : M.SafeD sem Q Sp D c p) (hd : Disjoint B D)
    (hret : ∀ x, c ≠ Tree.ret x) (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 W Fml} (ht' : σ'.pool.val t = some (c', p')) :
    M.SafeD sem Q Sp (D ∪ N) c' p' :=
  Step.proof_safe_self h ht hF hs hd hret hstop ht'

end Pool

end SSA
