module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyAbsorb.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolSloppyAbsorb

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyAbsorb.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem carries_tree (s : 𝔸) (e e' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    Carries (RTree (S := S) s e e' p) (· ≠ s) :=
  proof_carries_tree s e e' p

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A step of a thread is its step in the pool with another tree for another thread.** -/
theorem Step.setTree {σ σ' : Cfg 𝔸 S W Fml X} {s t : 𝔸}
    {e : Tree (thrSigF 𝔸 Fml S).R X} {p g : Part 𝔸 W Fml} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hs : σ.pool.val s = some (e, p)) (hts : t ≠ s)
    (e' : Tree (thrSigF 𝔸 Fml S).R X) :
    Step M sem (σ.setThr s e' p) g t B N (σ'.setThr s e' p) ∧ σ'.pool.val s = some (e, p) :=
  Step.proof_setTree h hs hts e'

/-- An exchange keeps the run tokens. -/
theorem Exch.tok_eq {K : KMap 𝔸} {t : 𝔸} {σ σ₀ : Cfg 𝔸 S W Fml X} (hx : Exch M sem K t σ σ₀) :
    σ₀.tok = σ.tok :=
  Exch.proof_tok_eq hx

section Absorb

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

variable {D : Finset 𝔸} {σ σ₀ σ' : Cfg 𝔸 S W Fml X} {b b' : Option ℕ} {K K' : KMap 𝔸}
  {q : E.Q} {s t : 𝔸} {e e' : Tree (thrSigF 𝔸 Fml S).R X} {p z : Part 𝔸 W Fml}
  {B N : Finset 𝔸} {acc : Bool}

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- The thread `s` exchanges and steps: in the second pool it exchanges with the chain in front,
and the pools after are the same. -/
theorem Pend.front (hs : σ.pool.val s = some (e, p)) (he : IsThr e) (he' : IsThr e')
    (hch : Chain M sem (σ.stopPost sem s) (K'.get s) p e' e)
    (hsafe : M.SafeDRev sem (fun _ => Set.univ) (σ.stopPost sem s) (K'.get s) e p)
    (hK : ∀ t, K.get t ⊆ K'.get t)
    (hx : Exch M sem K s σ σ₀) (hF : FitsAt sem σ₀ (E.part q) z)
    (hst : Step M sem σ₀ (E.part q) s B N σ') (hd : Disjoint B (D ∪ supp z.1))
    (hb : BudStep (AtThr σ s ∧ ¬ F q) b b') (hacc : acc = true → F q) :
    ∃ x', (gsys M sem E F).move (D, σ.setThr s e' p, (b, K', q)) acc x' ∧
      KLe E (D ∪ N ∪ supp z.1, σ', (b', K.add s B, q)) x' :=
  Pend.proof_front hs he he' hch hsafe hK hx hF hst hd hb hacc

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Another thread exchanges and steps: it does so in the second pool. -/
theorem Pend.back (hsD : s ∈ D) (hs : σ.pool.val s = some (e, p)) (he : IsThr e)
    (he' : IsThr e') (hch : Chain M sem (σ.stopPost sem s) (K'.get s) p e' e)
    (hsafe : M.SafeDRev sem (fun _ => Set.univ) (σ.stopPost sem s) (K'.get s) e p)
    (hK : ∀ t, K.get t ⊆ K'.get t) (hts : t ≠ s)
    (hx : Exch M sem K t σ σ₀) (hF : FitsAt sem σ₀ (E.part q) z)
    (hst : Step M sem σ₀ (E.part q) t B N σ') (hd : Disjoint B (D ∪ supp z.1))
    (hb : BudStep (AtThr σ t ∧ ¬ F q) b b') (hacc : acc = true → F q) :
    ∃ x', (gsys M sem E F).move (D, σ.setThr s e' p, (b, K', q)) acc x' ∧
      Pend M sem E (D ∪ N ∪ supp z.1, σ', (b', K.add t B, q)) x' :=
  Pend.proof_back hsD hs he he' hch hsafe hK hts hx hF hst hd hb hacc

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- **A link in front of the exchanges of a thread.**  The pool with exchanges in which a thread
at a thread node has a tree is simulated by the pool in which it has a tree with a chain to the
first; a pool is simulated by the pool with more names for the threads. -/
theorem absorb_sim :
    Sys.Sim (gsys M sem E F) (gsys M sem E F) (fun y x => KLe E y x ∨ Pend M sem E y x) :=
  proof_absorb_sim

end Absorb

end Pool

end SSA
