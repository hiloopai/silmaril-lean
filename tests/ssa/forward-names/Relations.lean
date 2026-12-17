module

import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwd.Defs
import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwd.Defs

/-! Independent comparisons of Neel Krishnaswami's historical relations.
These statements describe states. They make no assertion about transitions. -/

namespace SSA.ForwardNames

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
  (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
  (own : W → Finset 𝔸) (G : Finset 𝔸)
  (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
  (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y)
  (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
  (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
  (r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q)
  (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q)

theorem keys_iff :
    V086d6bf5.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l ↔
    V0ec8184a.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l ∧
    Disjoint (l.2.1.pool.dom ∪ l.2.1.out.dom ∪ l.2.1.lk.dom ∪ l.2.1.th.dom ∪
      x.pool.pool.dom ∪ x.pool.out.dom ∪ x.priv) x.env.free ∧
    (∀ i ∈ l.2.1.slots, Disjoint (tkn (l.2.1.part (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) i)) x.env.free) ∧
    Disjoint (tkn ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) x.priv := by
  constructor
  · intro h
    exact ⟨{ h with }, h.keyFree, h.slotFree, h.privTk⟩
  · rintro ⟨h, hk, hs, hp⟩
    fail_if_success exact h
    exact { h with keyFree := hk, slotFree := hs, privTk := hp }

theorem seen_iff :
    V96c4f21a.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l ↔
    V086d6bf5.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l ∧
    x.env.free ⊆ x.seen ∧ Disjoint x.env.free x.wait ∧
    (r.2.2.1.pool ≠ FMap.empty → Disjoint gh.Pc x.env.free) := by
  constructor
  · intro h
    exact ⟨{ h with }, h.freeSeen, h.freeWait, h.pcFreeL⟩
  · rintro ⟨h, hs, hw, hc⟩
    fail_if_success exact h
    exact { h with freeSeen := hs, freeWait := hw, pcFreeL := hc }

end SSA.ForwardNames
