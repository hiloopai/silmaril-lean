module

public import Silmaril.SSA.LazyTarget.Defs
public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazy.Defs
import Silmaril.Proofs.SSA.LazyTarget.Construction
import Silmaril.Proofs.SSA.LazyTarget.Run

/- Independent Silmaril proof (2026-12-17) for the initial target of (S6) in
   Neel Krishnaswami's ssa-v2, notes/concurrent/refinement.md §4.15.
   SC/Thread/PoolLazyBack at 4648594c6300d96144a76f874f32d20dd76526cc.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4648594c.SC.Pool.Entry

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (stripTok stripTok_empty markHeld_empty LibSt)
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W Fml X Y Z : Type u}

variable [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {σ : Cfg 𝔸 S W Fml Z} {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- With an empty ghost, construct the initial target of the backward
relation for any predicted list. The source table and the fitting whole
are unchanged. The old liberal observer takes the source peers. -/
theorem target (fz : Z → Y) (D : Finset 𝔸) {bs : List (𝔸 × 𝔸)} {z : Part 𝔸 W Fml}
    (hx : AtEntry x) (hσ : σ.out = FMap.empty) (hf : FitsAt sem σ x.shown z)
    (hold : BigJoin (x.env.pool.part (E.part x.env.env)) x.env.pool.slots x.env.prod)
    (hd : Disjoint x.env.pool.pool.dom σ.pool.dom)
    (ha : ∀ s c r, σ.pool.val s = some (c, r) → Disjoint (tkn r) x.env.priv)
    (hj : Disjoint σ.tok.dom x.env.priv) (hr : Disjoint (tkn σ.rest) x.env.priv)
    (hm : PrAt bs x) :
    let U := (bs.map Prod.snd).toFinset
    let τ := (bdPerm bs • x.pool).withTbl σ.toTbl
    ∃ y, LzBackT M sem E fz bs ⟨∅⟩ D σ x.shown x (D ∪ U) τ y ∧
      FitsAt sem τ (stripTok y.priv y.prod) z ∧ y.free = x.env.free ∪ (U \ D) :=
  Proofs.target fz D hx hσ hf hold hd ha hj hr hm

variable [Nominal 𝔸 Z]
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {o : LibSt 𝔸 S W Fml Y E.Q}
  {sn B N : Finset 𝔸} {t : 𝔸} {v : Z} {p : Part 𝔸 W Fml} {k : Option Fml}
  {acc : Bool} {q : (Env.lazyOf M sem E G Rs).Q}

/-- From the start over a liberal observer, any first continuation gives an
ordinary rest state. The old observer is unchanged. The initial support
avoids the new stand-ins. The label contributes all names of the transferred
resources, and none of those can be a stand-in. -/
theorem resume
    (perm : (Env.lazyOf M sem E G Rs).move
      (.inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o sn))
      B N (.cont t v p k) acc q) (hs : Supports (↑sn : Set 𝔸) (stripTok o.priv o.prod))
    (fresh : Disjoint sn B) :
    q = .inl (lzOf q) ∧ (lzOf q).env = o ∧ sn ∪ N ⊆ (lzOf q).seen ∧ AtEntry (lzOf q) :=
  Proofs.resume perm hs fresh

/-- A system move from the lazy start that changes the outbox must take
a result. Its made names are fresh for the initial known set. -/
theorem of_move {σ₀ : Cfg 𝔸 S W Fml Z} {D₀ D : Finset 𝔸}
    (move : (sys M sem (Env.lazyOf M sem E G Rs)).move
      (D₀, σ₀, .inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o sn))
      acc (D, σ, q)) (out : σ₀.out ≠ σ.out)
    (hs : Supports (↑sn : Set 𝔸) (stripTok o.priv o.prod)) (sub : sn ⊆ D₀) :
    q = .inl (lzOf q) ∧ (lzOf q).env = o ∧ AtEntry (lzOf q) :=
  Proofs.of_move move out hs sub

/-- When the initial observer remembers all the known names, the successor
remembers the entire new domain. A later prediction cannot target that domain. -/
theorem of_known {σ₀ : Cfg 𝔸 S W Fml Z} {D₀ D : Finset 𝔸}
    (move : (sys M sem (Env.lazyOf M sem E G Rs)).move
      (D₀, σ₀, .inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o D₀))
      acc (D, σ, q)) (out : σ₀.out ≠ σ.out)
    (known : Known (Env.lazyOf M sem E G Rs) D₀ σ₀
      (.inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o D₀))) :
    q = .inl (lzOf q) ∧ (lzOf q).env = o ∧ D ⊆ (lzOf q).seen ∧ AtEntry (lzOf q) :=
  Proofs.of_known move out known

variable {D : Finset 𝔸}
  {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}

/-- Choose the final list from the run, then construct a target for it.
The first transition supplies the fitting whole. No requirement on marks,
action safety, or the source invariant is needed for the construction. -/
theorem target_of_seq (fz : Z → Y) (h0 : f 0 = ((D, σ, .inl x), ⟨∅⟩))
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hx : AtEntry x)
    (hold : BigJoin (x.env.pool.part (E.part x.env.env)) x.env.pool.slots x.env.prod)
    (hd : Disjoint x.env.pool.pool.dom σ.pool.dom)
    (ha : ∀ s c r, σ.pool.val s = some (c, r) → Disjoint (tkn r) x.env.priv)
    (hj : Disjoint σ.tok.dom x.env.priv) (hr : Disjoint (tkn σ.rest) x.env.priv) :
    ∃ bs : List (𝔸 × 𝔸), (∃ n, ∀ j, n ≤ j → (lzOf (f j).1.2.2).bound = bs) ∧
      (∀ i, PrAt bs (lzOf (f i).1.2.2)) ∧
      let U := (bs.map Prod.snd).toFinset
      let τ := (bdPerm bs • x.pool).withTbl σ.toTbl
      ∃ y z, LzBackT M sem E fz bs ⟨∅⟩ D σ x.shown x (D ∪ U) τ y ∧
        FitsAt sem σ x.shown z ∧ FitsAt sem τ (stripTok y.priv y.prod) z ∧
        y.free = x.env.free ∪ (U \ D) :=
  Proofs.target_of_seq fz h0 htr hout hx hold hd ha hj hr

/-- From a known first handoff with the whole initial domain remembered,
all future targets are new for the post-handoff domain. With the source
invariant at entry, only two extra run-token exclusions are needed to
obtain the author's *full* relation at that index. -/
theorem related_of_known (fz : Z → Y) {own : W → Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml Z} {D₀ : Finset 𝔸}
    (move : (sys M sem (Env.lazyOf M sem E G Rs)).move
      (D₀, σ₀, .inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o D₀))
      acc (D, σ, q)) (out : σ₀.out ≠ σ.out)
    (known : Known (Env.lazyOf M sem E G Rs) D₀ σ₀
      (.inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o D₀)))
    (h0 : f 0 = ((D, σ, q), ⟨∅⟩))
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (inv : BackInvAt M sem E own G Rs (f 0))
    (ht : Disjoint σ.tok.dom o.priv) (hr : Disjoint σ.rest.2.2.2.dom o.priv) :
    ∃ bs, (∀ i, PrAt bs (lzOf (f i).1.2.2)) ∧
      let U := (bs.map Prod.snd).toFinset
      Disjoint U D ∧ ∃ y, y.free = o.free ∪ U ∧
        LzBack M sem E fz own G bs ⟨∅⟩ D σ ((Env.lazyOf M sem E G Rs).part q)
          (lzOf q) (D ∪ U) ((bdPerm bs • (lzOf q).pool).withTbl σ.toTbl) y :=
  Proofs.related_of_known fz move out known h0 htr hout inv ht hr

end SSA.V4648594c.SC.Pool.Entry
