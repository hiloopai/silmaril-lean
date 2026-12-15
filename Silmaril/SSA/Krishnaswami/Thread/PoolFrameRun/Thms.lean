module

public import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolFrameRun

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFrameRun.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

/-- The part `f` goes from the slot `i` to the slot `j`, or back: the product is the same. -/
theorem bigJoin_shift_iff {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {F G : ι → L}
    {s : Finset ι} {i j : ι} {p pf f g gf x : L} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hFi : F i = pf) (hFj : F j = g) (hGi : G i = p) (hGj : G j = gf)
    (hFG : ∀ k, k ≠ i → k ≠ j → F k = G k) (hpf : Join p f pf) (hgf : Join g f gf) :
    BigJoin F s x ↔ BigJoin G s x :=
  proof_bigJoin_shift_iff hi hj hij hFi hFj hGi hGj hFG hpf hgf

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## Pools: the order of the changes -/

namespace Cfg

variable (σ : Cfg 𝔸 S W Fml X)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem dropThr_setThr {s t : 𝔸} (h : t ≠ s) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : (σ.setThr t c p).dropThr s = (σ.dropThr s).setThr t c p :=
  proof_dropThr_setThr σ h c p

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem putOut_comm {s t : 𝔸} (h : s ≠ t) (x y : X) (p p' : Part 𝔸 W Fml) :
    (σ.putOut s x p).putOut t y p' = (σ.putOut t y p').putOut s x p :=
  proof_putOut_comm σ h x y p p'

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem dropOut_putOut {s t : 𝔸} (h : t ≠ s) (x : X) (p : Part 𝔸 W Fml) :
    (σ.putOut t x p).dropOut s = (σ.dropOut s).putOut t x p :=
  proof_dropOut_putOut σ h x p

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem dropOut_putOut_self (t : 𝔸) (x : X) (p : Part 𝔸 W Fml) :
    (σ.putOut t x p).dropOut t = σ.dropOut t :=
  proof_dropOut_putOut_self σ t x p

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A thread at `ret`, with `f` in its part, returns: the result has `f` in its part. -/
theorem ret_frame_eq (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (x : X) (p pf : Part 𝔸 W Fml) :
    ((σ.setThr t c pf).dropThr t).putOut t x pf = ((σ.dropThr t).putOut t x p).putOut t x pf :=
  proof_ret_frame_eq σ t c x p pf

theorem one_setThr (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p pf : Part 𝔸 W Fml) (o : Option Fml) :
    (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).setThr t c pf = Cfg.one T t c pf o :=
  proof_one_setThr T t c p pf o

variable {σ}

/-- The product with `f` in the part of the thread `t`, and with `f` in the part of the
environment. -/
theorem prod_thr_iff {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p pf f g gf e : Part 𝔸 W Fml}
    {s : Finset (Slot 𝔸)} (ht : σ.pool.val t = some (c, p)) (hpf : Join p f pf)
    (hgf : Join g f gf) (hts : Slot.thr t ∈ s) (hes : Slot.env ∈ s) :
    BigJoin ((σ.setThr t c pf).part g) s e ↔ BigJoin (σ.part gf) s e :=
  proof_prod_thr_iff ht hpf hgf hts hes

/-- The product with `f` in the part of the result of `t`, and with `f` in the part of the
environment. -/
theorem prod_out_iff {t : 𝔸} {x : X} {p pf f g gf e : Part 𝔸 W Fml}
    {s : Finset (Slot 𝔸)} (ht : σ.out.val t = some (x, p)) (hpf : Join p f pf)
    (hgf : Join g f gf) (hts : Slot.out t ∈ s) (hes : Slot.env ∈ s) :
    BigJoin ((σ.putOut t x pf).part g) s e ↔ BigJoin (σ.part gf) s e :=
  proof_prod_out_iff ht hpf hgf hts hes

end Cfg

/-- A pool with `f` in the part of `t` fits `g` just when the pool without fits `g · f`. -/
theorem fitsAt_thr_iff {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf f g gf z : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) (hpf : Join p f pf)
    (hgf : Join g f gf) : FitsAt sem (σ.setThr t c pf) g z ↔ FitsAt sem σ gf z :=
  proof_fitsAt_thr_iff ht hpf hgf

/-- A pool with `f` in the part of the result of `t` fits `g` just when the pool without fits
`g · f`. -/
theorem fitsAt_out_iff {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {x : X}
    {p pf f g gf z : Part 𝔸 W Fml} (ht : σ.out.val t = some (x, p)) (hpf : Join p f pf)
    (hgf : Join g f gf) : FitsAt sem (σ.putOut t x pf) g z ↔ FitsAt sem σ gf z :=
  proof_fitsAt_out_iff ht hpf hgf

/-- In a pool that fits `g`, a part of a thread composes with `g`. -/
theorem FitsAt.join_of_thr {σ : Cfg 𝔸 S W Fml X} {g z p f pf : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, pf))
    (hpf : Join p f pf) : ∃ gf, Join g f gf :=
  FitsAt.proof_join_of_thr hF ht hpf

/-- In a pool that fits `g`, a part of a result composes with `g`. -/
theorem FitsAt.join_of_out {σ : Cfg 𝔸 S W Fml X} {g z p f pf : Part 𝔸 W Fml} {t : 𝔸}
    {x : X} (hF : FitsAt sem σ g z) (ht : σ.out.val t = some (x, pf))
    (hpf : Join p f pf) : ∃ gf, Join g f gf :=
  FitsAt.proof_join_of_out hF ht hpf

/-! ## Moves: what a label asks -/

theorem Move.quiet_inv {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    (h : Move sem σ g .quiet σ' g') : σ' = σ ∧ g'.2 = g.2 :=
  Move.proof_quiet_inv h

theorem Move.node_inv {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : Move sem σ g (.node l) σ' g') :
    ∃ T', EAct sem σ.toTbl g l T' g' ∧ Disjoint l.new (σ.pool.dom ∪ σ.out.dom) ∧
      σ' = σ.withTbl T' :=
  Move.proof_node_inv h

theorem Move.cont_inv {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {s : 𝔸} {y : X}
    {r : Part 𝔸 W Fml} {o : Option Fml} (h : Move sem σ g (.cont s y r o) σ' g') :
    σ.out.val s = some (y, r) ∧ o = σ.tok.val s ∧
      (∃ r', Join r (σ.tokPart s) r' ∧ Join g r' g') ∧ σ' = (σ.dropOut s).dropTok s :=
  Move.proof_cont_inv h

/-- A move beside a pool with `f` in the part of `t` is the move beside the pool without. -/
theorem Move.thr_down {σ τ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem (σ.setThr t c pf) g l τ' g') (ht : σ.pool.val t = some (c, p)) :
    ∃ σ', Move sem σ g l σ' g' ∧ τ' = σ'.setThr t c pf ∧ σ'.pool.val t = some (c, p) :=
  Move.proof_thr_down h ht

/-- A move beside a pool is the move beside the pool with `f` in the part of `t`. -/
theorem Move.thr_up {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X} (h : Move sem σ g l σ' g')
    (ht : σ.pool.val t = some (c, p)) (pf : Part 𝔸 W Fml) :
    Move sem (σ.setThr t c pf) g l (σ'.setThr t c pf) g' ∧ σ'.pool.val t = some (c, p) :=
  Move.proof_thr_up h ht pf

/-- A move beside a pool with `f` in the part of the result of `t`, which does not take that
result, is the move beside the pool without. -/
theorem Move.out_down {σ τ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {x : X}
    {p pf g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem (σ.putOut t x pf) g l τ' g') (ht : σ.out.val t = some (x, p))
    (hl : ∀ y r o, l ≠ .cont t y r o) :
    ∃ σ', Move sem σ g l σ' g' ∧ τ' = σ'.putOut t x pf ∧ σ'.out.val t = some (x, p) :=
  Move.proof_out_down h ht hl

/-- A move beside a pool, which does not take the result of `t`, is the move beside the pool with
`f` in the part of that result. -/
theorem Move.out_up {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {x : X}
    {p g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X} (h : Move sem σ g l σ' g')
    (ht : σ.out.val t = some (x, p)) (pf : Part 𝔸 W Fml) (hl : ∀ y r o, l ≠ .cont t y r o) :
    Move sem (σ.putOut t x pf) g l (σ'.putOut t x pf) g' ∧ σ'.out.val t = some (x, p) :=
  Move.proof_out_up h ht pf hl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem carries_thr (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p pf : Part 𝔸 W Fml) :
    Carries (RThr (S := S) t c p pf) (· ≠ t) :=
  proof_carries_thr t c p pf

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem carries_out (t : 𝔸) (x : X) (p pf : Part 𝔸 W Fml) :
    Carries (ROut (S := S) t x p pf) (· ≠ t) :=
  proof_carries_out t x p pf

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of another thread, in a pool with `f` in the part of `t`, is its step in the pool
without, beside the environment with `f`. -/
theorem Step.thr_down {σ τ' : Cfg 𝔸 S W Fml X} {t s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf f g gf : Part 𝔸 W Fml} {B N : Finset 𝔸}
    (h : Step M sem (σ.setThr t c pf) g s B N τ') (ht : σ.pool.val t = some (c, p))
    (hpf : Join p f pf) (hgf : Join g f gf) (hst : s ≠ t) :
    ∃ σ', Step M sem σ gf s B N σ' ∧ τ' = σ'.setThr t c pf ∧ σ'.pool.val t = some (c, p) :=
  Step.proof_thr_down h ht hpf hgf hst

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of another thread, beside the environment with `f`, is its step in the pool with `f` in
the part of `t`. -/
theorem Step.thr_up {σ σ' : Cfg 𝔸 S W Fml X} {t s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf f g gf : Part 𝔸 W Fml} {B N : Finset 𝔸}
    (h : Step M sem σ gf s B N σ') (ht : σ.pool.val t = some (c, p))
    (hpf : Join p f pf) (hgf : Join g f gf) (hst : s ≠ t) :
    Step M sem (σ.setThr t c pf) g s B N (σ'.setThr t c pf) ∧ σ'.pool.val t = some (c, p) :=
  Step.proof_thr_up h ht hpf hgf hst

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of a thread, in a pool with `f` in the part of the result of `t`, is its step in the
pool without, beside the environment with `f`. -/
theorem Step.out_down {σ τ' : Cfg 𝔸 S W Fml X} {t s : 𝔸} {x : X}
    {p pf f g gf : Part 𝔸 W Fml} {B N : Finset 𝔸}
    (h : Step M sem (σ.putOut t x pf) g s B N τ') (ht : σ.out.val t = some (x, p))
    (hpf : Join p f pf) (hgf : Join g f gf) (hst : s ≠ t) :
    ∃ σ', Step M sem σ gf s B N σ' ∧ τ' = σ'.putOut t x pf ∧ σ'.out.val t = some (x, p) :=
  Step.proof_out_down h ht hpf hgf hst

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of a thread, beside the environment with `f`, is its step in the pool with `f` in the
part of the result of `t`. -/
theorem Step.out_up {σ σ' : Cfg 𝔸 S W Fml X} {t s : 𝔸} {x : X}
    {p pf f g gf : Part 𝔸 W Fml} {B N : Finset 𝔸}
    (h : Step M sem σ gf s B N σ') (ht : σ.out.val t = some (x, p))
    (hpf : Join p f pf) (hgf : Join g f gf) (hst : s ≠ t) :
    Step M sem (σ.putOut t x pf) g s B N (σ'.putOut t x pf) ∧ σ'.out.val t = some (x, p) :=
  Step.proof_out_up h ht hpf hgf hst

/-- **The environment with a frame has names**, if `E` has, and the names known have the id of
the thread and the names of the frame. -/
theorem Env.Named.framed (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {t : 𝔸} {f : Part 𝔸 W Fml}
    (hN : E.Named G) (ht : t ∈ G) (hf : supp f ⊆ G) : (E.framed sem t f).Named G :=
  Env.Named.proof_framed hW hsem hN ht hf

section Sims

variable {E : Env 𝔸 W Fml X} {t : 𝔸} {f : Part 𝔸 W Fml}

theorem FrRel.atBot_iff {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : FrRel M sem E t f u v) : u.2.1.AtBot ↔ v.2.1.AtBot :=
  FrRel.proof_atBot_iff h

/-- **(P1), a step or a move, down.**  A pool beside `E`, with `f` in the part of `t`, is simulated by
the pool without, beside `E` with `f`. -/
theorem frame_sim :
    Sys.Sim (sys M sem E) (sys M sem (E.framed sem t f)) (FrRel M sem E t f) :=
  proof_frame_sim

/-- **(P1), a step or a move, up.**  A pool beside `E` with `f` is simulated by the pool with `f` in the
part of `t`, beside `E`. -/
theorem unframe_sim :
    Sys.Sim (sys M sem (E.framed sem t f)) (sys M sem E) (fun v u => FrRel M sem E t f u v) :=
  proof_unframe_sim

/-! ## Runs -/

/-- The pool of one thread with `f` in its part, and the pool without, beside `E` with `f`. -/
theorem FrRel.one {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hs : SafeRet M sem D c p)
    (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf) :
    FrRel M sem E t f (D, Cfg.one T t c pf o, q) (D, Cfg.one T t c p o, (q, some gf)) :=
  FrRel.proof_one hs hpf hgf

/-- **(P1), for runs, down.**  A run of the pool of `t` with the part `p · f`, beside `E`, is a run of
the pool of `t` with the part `p`, beside `E` with `f`: with `f` in the part of the environment until
`t` returns, and then in the part that it returns. -/
theorem frame_reach {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hs : SafeRet M sem D c p)
    (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf) {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach (D, Cfg.one T t c pf o, q) u') :
    ∃ v', (sys M sem (E.framed sem t f)).Reach (D, Cfg.one T t c p o, (q, some gf)) v' ∧
      FrRel M sem E t f u' v' :=
  proof_frame_reach hs hpf hgf h

/-- **(P1), for runs, up.**  A run of the pool of `t` with the part `p`, beside `E` with `f`, is a run of
the pool of `t` with the part `p · f`, beside `E`. -/
theorem unframe_reach {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hs : SafeRet M sem D c p)
    (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf)
    {v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : (sys M sem (E.framed sem t f)).Reach (D, Cfg.one T t c p o, (q, some gf)) v') :
    ∃ u', (sys M sem E).Reach (D, Cfg.one T t c pf o, q) u' ∧ FrRel M sem E t f u' v' :=
  proof_unframe_reach hs hpf hgf h

end Sims

/-! ## The order -/

/-- A thread that is safe and does not stop is so with a frame. -/
theorem SafeRet.frame {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (h : SafeRet M sem D c p) (hpf : Join p f pf) : SafeRet M sem D c pf :=
  SafeRet.proof_frame h hpf

/-- **(P1), for the order (D10).**  `c ≤ c'` at `p` implies `c ≤ c'` at `p · f`. -/
theorem Le.frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (h : Le M sem D c c' p) (hpf : Join p f pf) : Le M sem D c c' pf :=
  Le.proof_frame hW hsem h hpf

/-- `c ≃ c'` at `p` implies `c ≃ c'` at `p · f`. -/
theorem Equiv.frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (h : Equiv M sem D c c' p) (hpf : Join p f pf) : Equiv M sem D c c' pf :=
  ⟨Le.frame hW hsem h.1 hpf, Le.frame hW hsem h.2 hpf⟩

end Pool

end SSA
