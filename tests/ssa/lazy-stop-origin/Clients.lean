module

import Silmaril.SSA.LazyStopOrigin.Standard.Thms
import Silmaril.SSA.LazyTarget.Thms

/-! Independent applications to Neel Krishnaswami's observer and backward
relation at 4648594c. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V4648594c.SC.Pool.StopClients

open _root_.SSA.Pool _root_.SSA.Pool.StopOrigin Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {Y Z : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {E : SSA.Pool.Env 𝔸 (Heap 𝔸) (Std.Fml 𝔸) Y} [MulAction (FinPerm 𝔸) E.Q]
  {M : Machine 𝔸 S (Heap 𝔸)} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 (Heap 𝔸) (Std.Fml 𝔸) → Tree (thrSigF 𝔸 (Std.Fml 𝔸) S).R Y → Prop}
  {o : LibSt 𝔸 S (Heap 𝔸) (Std.Fml 𝔸) Y E.Q}
  {q : (Env.lazyOf M Std.Fml.sem E G Rs).Q}
  {T : Tbl 𝔸 (Heap 𝔸) (Std.Fml 𝔸)} {t : 𝔸} {c : Tree (thrSigF 𝔸 (Std.Fml 𝔸) S).R Z}
  {p : Part 𝔸 (Heap 𝔸) (Std.Fml 𝔸)} {k : Option (Std.Fml 𝔸)} {D : Finset 𝔸}

/-- The standard stop check inside the author's actual two-layer observer.
There is no support bound on the tree or restriction on the initial table. -/
theorem twoLayers {sn : Finset 𝔸}
    (atRest : q = .inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o sn))
    (hs : Start (Env.lazyOf M Std.Fml.sem E G Rs) D T t p k q)
    (fit : Fits Std.Fml.sem (Cfg.one T t c p k) ((Env.lazyOf M Std.Fml.sem E G Rs).part q)) :
    RunAgreement (sys M Std.Fml.sem (Env.lazyOf M Std.Fml.sem E G Rs))
      (sys M Std.Fml.sem (guarded M Std.Fml.sem (SSA.SC.Pool.Env.liberal M Std.Fml.sem E fun _ => False)
        G (fun v => LibSt.free v) Rs fun _ => False)) (D, Cfg.one T t c p k, q) := by
  apply at_start (Std.tokNamed 𝔸) hs fit
  rw [atRest]
  rfl

/-- The same table, part, token and observer state also satisfy Start
for the checked observer. This direction needs no fit or private-key premise. -/
theorem checkedStart (hs : Start (Env.lazyOf M Std.Fml.sem E G Rs) D T t p k q) :
    Start (guarded M Std.Fml.sem (SSA.SC.Pool.Env.liberal M Std.Fml.sem E fun _ => False)
      G (fun v => LibSt.free v) Rs fun _ => False) D T t p k q :=
  ⟨named hs.env, hs.id, hs.tbl, hs.part, hs.tok, hs.state⟩

variable {σ₀ σ : Cfg 𝔸 S (Heap 𝔸) (Std.Fml 𝔸) Z} {acc : Bool}
  {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S (Heap 𝔸) (Std.Fml 𝔸) Z × (Env.lazyOf M Std.Fml.sem E G Rs).Q) × BkGh 𝔸}

/-- The prefix may use any observer. Only the pool reached at entry matters.
Live-ID separation is the new note's libPrivThr. Neither run-token
exclusion of Entry.related_of_known is an assumption here. -/
theorem reachableEntry (fz : Z → Y) {own : Heap 𝔸 → Finset 𝔸} {D₀ I J : Finset 𝔸}
    {A : SSA.Pool.Env 𝔸 (Heap 𝔸) (Std.Fml 𝔸) Z} {v v' : A.Q}
    (prefixRun : (sys M Std.Fml.sem A).Reach (I, Cfg.one T t c p k, v) (J, σ, v'))
    (apart : Disjoint σ.pool.dom o.priv)
    (move : (sys M Std.Fml.sem (Env.lazyOf M Std.Fml.sem E G Rs)).move
      (D₀, σ₀, .inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o D₀))
      acc (D, σ, q)) (out : σ₀.out ≠ σ.out)
    (known : Known (Env.lazyOf M Std.Fml.sem E G Rs) D₀ σ₀
      (.inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o D₀)))
    (h0 : f 0 = ((D, σ, q), ⟨∅⟩))
    (htr : ∀ i, (bkSys M Std.Fml.sem (Env.lazyOf M Std.Fml.sem E G Rs)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty)
    (inv : BackInvAt M Std.Fml.sem E own G Rs (f 0)) :
    ∃ bs, (∀ i, PrAt bs (lzOf (f i).1.2.2)) ∧
      let U := (bs.map Prod.snd).toFinset
      Disjoint U D ∧ ∃ y, y.free = o.free ∪ U ∧
        LzBack M Std.Fml.sem E fz own G bs ⟨∅⟩ D σ ((Env.lazyOf M Std.Fml.sem E G Rs).part q)
          (lzOf q) (D ∪ U) ((bdPerm bs • (lzOf q).pool).withTbl σ.toTbl) y := by
  have empty := hout 0
  rw [h0] at empty
  obtain ⟨ht, hr⟩ := entry_keys prefixRun empty apart
  exact Entry.related_of_known fz move out known h0 htr hout inv ht hr

end SSA.V4648594c.SC.Pool.StopClients
