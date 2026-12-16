module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolAheadSim.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolAheadSim

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolAheadSim.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X} {t a : 𝔸}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The relation is kept by what the other threads do. -/
theorem ahR_carriesD16 {Q : Fml} {pq : Part 𝔸 W Fml} {c₀ c : Tree (thrSigF 𝔸 Fml S).R X}
    {p p' : Part 𝔸 W Fml} :
    CarriesTh (AhRD16 (S := S) (X := X) sem a t Q pq c₀ c p p') (fun s => s ≠ t ∧ s ≠ a) a none :=
  proof_ahR_carriesD16

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pool ahead fits where the pool behind does, with the same state of the model and the same
run tokens. -/
theorem AhRD16.fitsAt {Q : Fml} {pq : Part 𝔸 W Fml} {c₀ c : Tree (thrSigF 𝔸 Fml S).R X}
    {p p₀ p' : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X} (h : AhRD16 sem a t Q pq c₀ c p p' σ τ)
    (hj : Join p₀ (hdl W a Q) p) (hj' : Join p₀ pq p') {g z : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z) :
    ∃ z', FitsAt sem τ g z' ∧ z'.1 = z.1 ∧ z'.2.2.2 = z.2.2.2 :=
  AhRD16.proof_fitsAt h hj hj' hF

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A pool that is behind by a `join` or a `detach`, with any other threads, is simulated by the pool
ahead.**  A step of another thread is its step on the table without `a`; a move is a move; and the
node is no step of the pool ahead.  The step of the thread `t` at `c₀` is that node. -/
theorem ahead_isimD16 {Q : Fml} {pq : Part 𝔸 W Fml} {c₀ c : Tree (thrSigF 𝔸 Fml S).R X}
    {p p₀ p' : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Q) p) (hj' : Join p₀ pq p')
    (hstp : ∀ {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {B N : Finset 𝔸},
      Step M sem σ g t B N σ' → σ.pool.val t = some (c₀, p) → Behind sem a Q pq σ.toTbl →
        σ' = (σ.withTbl (σ.toTbl.thDel a)).setThr t c p')
    (hbot : (⊥ : Tree (thrSigF 𝔸 Fml S).R X) ≠ c₀) :
    (sys M sem E).ISim (sys M sem E) (AheadRelD16 (S := S) sem E t a Q pq c₀ c p p') :=
  proof_ahead_isimD16 hj hj' hstp hbot

/-! ## The step of the thread that is behind -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The step of a thread at `detach a; c`. -/
theorem Step.detachN_eq {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {B N : Finset 𝔸} {Q : Fml}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Q) p)
    (hs : Step M sem σ g t B N σ') (ht : σ.pool.val t = some (detachN a c, p)) :
    σ' = (σ.withTbl (σ.toTbl.thDel a)).setThr t c p₀ :=
  Step.proof_detachN_eq hj hs ht

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The step of a thread at `join a; c`, when `a` has stopped with `pq`. -/
theorem Step.joinN_eq {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {B N : Finset 𝔸} {Q : Fml}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ p' pq : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Q) p)
    (hj' : Join p₀ pq p') (hs : Step M sem σ g t B N σ')
    (ht : σ.pool.val t = some (joinN a c, p)) (ha : σ.th.val a = some (Q, .stopped pq)) :
    σ' = (σ.withTbl (σ.toTbl.thDel a)).setThr t c p' :=
  Step.proof_joinN_eq hj hj' hs ht ha

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A pool that is behind by a `detach` is simulated by the pool ahead.** -/
theorem ahead_isim_detach {Q : Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ : Part 𝔸 W Fml}
    (hj : Join p₀ (hdl W a Q) p) :
    (sys M sem E).ISim (sys M sem E)
      (AheadRelD16 (S := S) sem E t a Q emp (detachN a c) c p p₀) :=
  ahead_isimD16 hj (join_emp p₀) (fun h ht _ => Step.detachN_eq hj h ht) (Tree.bot_ne_node _ _)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A pool that is behind by a `join` of a thread that has stopped is simulated by the pool
ahead.** -/
theorem ahead_isim_join {Q : Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ p' pq : Part 𝔸 W Fml}
    (hj : Join p₀ (hdl W a Q) p) (hj' : Join p₀ pq p') :
    (sys M sem E).ISim (sys M sem E)
      (AheadRelD16 (S := S) sem E t a Q pq (joinN a c) c p p') :=
  proof_ahead_isim_join hj hj'

end Pool

end SSA
