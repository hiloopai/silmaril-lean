module

import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBackRun.Thms
import Silmaril.SSA.LazyTarget.Thms

/-! Independent clients for Neel Krishnaswami's backward relation at 4648594c.
The second client starts with the entire known set in the observer history.
See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V4648594c.SC.Pool.Entry.Clients

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok)
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y Z : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] {σ : Cfg 𝔸 S W Fml Z} {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {M : Machine 𝔸 S W} {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {o : LibSt 𝔸 S W Fml Y E.Q} {acc : Bool} {q : (Env.lazyOf M sem E G Rs).Q}
  {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}

/-- At a liberal start there are no old private keys or old threads.
Arbitrary peers can move to it without any invariant or separation premises. -/
theorem fromLiberalStart (fz : Z → Y) {σ₀ : Cfg 𝔸 S W Fml Z} {D₀ D sn : Finset 𝔸}
    {q₀ : E.Q}
    (move : (sys M sem (Env.lazyOf M sem E G Rs)).move
      (D₀, σ₀, .inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y
        (E.part q₀) (LibSt.start S Y (E.part q₀) q₀) sn)) acc (D, σ, q))
    (out : σ₀.out ≠ σ.out) (hs : Supports (↑sn : Set 𝔸) (E.part q₀)) (sub : sn ⊆ D₀)
    (h0 : f 0 = ((D, σ, q), ⟨∅⟩))
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) :
    ∃ bs, (∀ i, PrAt bs (lzOf (f i).1.2.2)) ∧
      let U := (bs.map Prod.snd).toFinset
      ∃ y, y.free = U \ D ∧
        LzBackT M sem E fz bs ⟨∅⟩ D σ ((Env.lazyOf M sem E G Rs).part q)
          (lzOf q) (D ∪ U) ((bdPerm bs • (lzOf q).pool).withTbl σ.toTbl) y := by
  let a := LibSt.start S Y (E.part q₀) q₀
  have ep : stripTok a.priv a.prod = E.part q₀ := SSA.SC.Pool.stripTok_empty _
  change (sys M sem (Env.lazyOf M sem E G Rs)).move
    (D₀, σ₀, .inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (E.part q₀) a sn)) acc (D, σ, q) at move
  rw [← ep] at move hs
  obtain ⟨eq, ea, hx⟩ := Entry.of_move move out hs sub
  have ini : f 0 = ((D, σ, .inl (lzOf q)), ⟨∅⟩) := h0.trans (by rw [← eq])
  have prod : BigJoin (a.pool.part (E.part q₀)) a.pool.slots (E.part q₀) := by
    have slots : a.pool.slots = {.rest, .env} := by simp [a, LibSt.start, Cfg.slots, Tbl.nil]
    rw [slots]
    exact BigJoin.insert (by simp) (BigJoin.singleton (a.pool.part (E.part q₀)) .env)
      (join_comm (join_emp _))
  have empty : (lzOf q).env.priv = ∅ := by rw [ea]; rfl
  obtain ⟨bs, _, hp, y, z, hy, _, _, hf⟩ :=
    Entry.target_of_seq fz ini htr hout hx (by erw [ea]; exact prod)
      (by erw [ea]; exact Finset.disjoint_empty_left _) (by erw [empty]; simp)
      (by erw [empty]; simp) (by erw [empty]; simp)
  have showPart : (Env.lazyOf M sem E G Rs).part q = (lzOf q).shown := by rw [eq]; rfl
  erw [ea] at hf
  refine ⟨bs, hp, y, ?_, by rwa [showPart]⟩
  simpa [a, LibSt.start] using hf

/-- From a known first handoff with the whole initial domain remembered,
all future targets are new for the post-handoff domain. Here only live threads hold run tokens,
no such id is private to the old observer, and the rest slot has no run tokens. -/
theorem relatedAfterKnown (fz : Z → Y) {own : W → Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml Z} {D₀ D : Finset 𝔸}
    (move : (sys M sem (Env.lazyOf M sem E G Rs)).move
      (D₀, σ₀, .inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o D₀))
      acc (D, σ, q)) (out : σ₀.out ≠ σ.out)
    (known : Known (Env.lazyOf M sem E G Rs) D₀ σ₀
      (.inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o D₀)))
    (h0 : f 0 = ((D, σ, q), ⟨∅⟩))
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (inv : BackInvAt M sem E own G Rs (f 0))
    (live : σ.tok.dom ⊆ σ.pool.dom) (apart : Disjoint σ.pool.dom o.priv)
    (hr : σ.rest.2.2.2.dom = ∅) :
    ∃ bs, (∀ i, PrAt bs (lzOf (f i).1.2.2)) ∧
      let U := (bs.map Prod.snd).toFinset
      Disjoint U D ∧ ∃ y, y.free = o.free ∪ U ∧
        LzBack M sem E fz own G bs ⟨∅⟩ D σ ((Env.lazyOf M sem E G Rs).part q)
          (lzOf q) (D ∪ U) ((bdPerm bs • (lzOf q).pool).withTbl σ.toTbl) y :=
  Entry.related_of_known fz move out known h0 htr hout inv (apart.mono_left live) (by simp [hr])

end SSA.V4648594c.SC.Pool.Entry.Clients
