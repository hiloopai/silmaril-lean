module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSafe.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolFrame

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFrame.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The frame, for a step (lab-assertions-monad.md 4.6, Lemma 1)

"Each step from `p_t · f` is the step from `p_t`, and keeps `f`."  Here is one direction, for one
step: a step of the thread `t` with the part `p`, beside the environment with `g · f`, is a step of
`t` with the part `p · f`, beside the environment with `g`.  The part after is the part after with
`f`.

* `TAct.frame`: a node done with `p` is the same node done with `p · f`, if the part after
  composes with `f`.
* `FitsAt.join_env`: in a pool that fits `g · f`, the part of a thread composes with `f`.
* `Step.frame`: the step, if the part of `t` after it composes with `f`.  The thread is not at
  `stop` or at `ret`.
* `Step.frame_of_fits`: the step, from a pool that fits.

Not here: the other direction, which needs that the thread is safe with `p`; the steps of the
other threads; and runs.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-- To put a cell at a name, then one at another, then one at the first again, is to leave out
the first. -/
theorem FMap.insert_insert_mid {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] (m : FMap 𝔸 β) (t a : 𝔸)
    (b b' b'' : β) : ((m.insert t b).insert a b').insert t b'' = (m.insert a b').insert t b'' :=
  FMap.proof_insert_insert_mid m t a b b' b''

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- A node done with the part `p` is the same node done with `p · f`, if the part after composes
with `f`. -/
theorem TAct.frame {T T' : Tbl 𝔸 W Fml} {p p' f pf pf' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hpf : Join p f pf) (hpf' : Join p' f pf') :
    TAct sem T pf l T' pf' :=
  TAct.proof_frame h hpf hpf'

/-- In a pool that fits `g · f`, the part of a thread composes with `f`. -/
theorem FitsAt.join_env {σ : Cfg 𝔸 S W Fml X} {g f gf z : Part 𝔸 W Fml} (hF : FitsAt sem σ gf z)
    (hgf : Join g f gf) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) : ∃ pf, Join p f pf :=
  FitsAt.proof_join_env hF hgf ht

/-- The whole of a pool is the same with `f` in the part of a thread as with `f` in the part of the
environment. -/
theorem Cfg.bigJoin_frame {σ : Cfg 𝔸 S W Fml X} {g f gf p pf z : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} (ht : σ.pool.val t = some (c, p)) (hpf : Join p f pf)
    (hgf : Join g f gf) (hz : BigJoin (σ.part gf) σ.slots z)
    (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    BigJoin ((σ.setThr t c' pf).part g) (σ.setThr t c' pf).slots z :=
  Cfg.proof_bigJoin_frame ht hpf hgf hz c'

namespace Cfg

variable (σ : Cfg 𝔸 S W Fml X)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The pool after a node of `t`, with `f` in the part of `t` before or after. -/
theorem frame_eq (T' : Tbl 𝔸 W Fml) (t : 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X)
    (pf p' pf' : Part 𝔸 W Fml) :
    ((σ.withTbl T').setThr t c' p').setThr t c' pf' =
      ((σ.setThr t c pf).withTbl T').setThr t c' pf' :=
  proof_frame_eq σ T' t c c' pf p' pf'

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The pool after a `fork` of `t`, with `f` in the part of `t` before or after. -/
theorem frame_eq_fork (T' : Tbl 𝔸 W Fml) (t a : 𝔸) (c c' cc : Tree (thrSigF 𝔸 Fml S).R X)
    (pf pc p' pf' : Part 𝔸 W Fml) :
    (((σ.setThr a cc pc).withTbl T').setThr t c' p').setThr t c' pf' =
      (((σ.setThr t c pf).setThr a cc pc).withTbl T').setThr t c' pf' :=
  proof_frame_eq_fork σ T' t a c c' cc pf pc p' pf'

end Cfg

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **Lemma 1, for a step.**  A step of the thread `t` with the part `p`, beside the environment
with `g · f`, is a step of `t` with the part `p · f`, beside the environment with `g`.  The thread is
not at `stop` or at `ret`, and its part after the step composes with `f`. -/
theorem Step.frame {σ σ' : Cfg 𝔸 S W Fml X} {g gf f p pf : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {B N : Finset 𝔸} (h : Step M sem σ gf t B N σ')
    (ht : σ.pool.val t = some (c, p)) (hpf : Join p f pf) (hgf : Join g f gf)
    (hret : ∀ x, c ≠ Tree.ret x) (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hdef : ∀ c' p', σ'.pool.val t = some (c', p') → ∃ pf', Join p' f pf') :
    ∃ c' p' pf', σ'.pool.val t = some (c', p') ∧ Join p' f pf' ∧
      Step M sem (σ.setThr t c pf) g t B N (σ'.setThr t c' pf') :=
  Step.proof_frame h ht hpf hgf hret hstop hdef

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **Lemma 1, for a step**, from a pool that fits. -/
theorem Step.frame_of_fits {σ σ' : Cfg 𝔸 S W Fml X} {g gf f p pf : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {B N : Finset 𝔸} (h : Step M sem σ gf t B N σ')
    (hF : Fits sem σ gf) (ht : σ.pool.val t = some (c, p)) (hpf : Join p f pf)
    (hgf : Join g f gf) (hret : ∀ x, c ≠ Tree.ret x)
    (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) :
    ∃ c' p' pf', σ'.pool.val t = some (c', p') ∧ Join p' f pf' ∧
      Step M sem (σ.setThr t c pf) g t B N (σ'.setThr t c' pf') := by
  obtain ⟨z', hF'⟩ := h.fits hF
  exact h.frame ht hpf hgf hret hstop fun _ _ ht' => hF'.join_env hgf ht'

end Pool

end SSA
