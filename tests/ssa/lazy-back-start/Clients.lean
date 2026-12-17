module

import Silmaril.SSA.KrishnaswamiLazyBackOk.Thms
import Silmaril.SSA.KrishnaswamiLazyBackStart.Thms

/-! Independent clients of Neel Krishnaswami's fifteenth pass on the SC
backward simulation. See NOTICES/KrishnaswamiSSA. -/

universe u

namespace SSA.V2e3b0cdc.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V292a0645.SC.Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}

/-- Retain the invariant and the chosen list when projecting the target run. -/
theorem knownRun (H : BackHyp M sem E fz own G) (entry : BackStart M sem E own G Rs D σ x)
    (inf : (sys M sem (Env.lazyOf M sem E G Rs)).Inf (D, σ, Sum.inl x))
    (out : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs)).Reach (D, σ, Sum.inl x) v →
      v.2.1.out = FMap.empty)
    (safe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs)).Reach (D, σ, Sum.inl x) v →
      SafeActs M v.2.1) :
    BackInvAt M sem E own G Rs ((D, σ, Sum.inl x), ⟨∅⟩) ∧
      ∃ bs D' σ' x', PrAt bs x ∧ LzBackT M sem E fz bs ⟨∅⟩ D σ x.shown x D' σ' x' ∧
        Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) D' σ' x' ∧
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D', σ', x') := by
  obtain ⟨bs, σ', x', hp, hr, hk, _, hi⟩ := back_inf_start H entry inf out safe
  exact ⟨entry.inv H, bs, _, σ', x', hp, hr, hk, hi⟩

variable {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q}

/-- A marked move before the first continuation stays before it and is
available to the resumed liberal observer at any chosen continuation. -/
theorem markedPre (d : Z → Tree (thrSigF 𝔸 Fml S).R Y)
    (h : (sys M sem (Env.lazyOf M sem E G Rs)).move (D, σ, Sum.inl (LzSt.start S Y g o sn)) true v) :
    ∃ (g' : Part 𝔸 W Fml) (o' : LibSt 𝔸 S W Fml Y E.Q) (sn' : Finset 𝔸),
      v.2.2 = Sum.inl (LzSt.start S Y g' o' sn') ∧ sn ⊆ sn' ∧
      (sys M sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).resume M sem d fun _ => False)).move
        (D, σ, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o)) true
        (v.1, v.2.1, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g', o')) := by
  rcases lazy_pre_move d h with hm | ⟨_, _, _, _, _, _, bad, _⟩
  · exact hm
  · cases bad

/-- The first continuation supplies the empty private set and binding
list. The other entry obligations still need proofs. -/
theorem firstContinuation {B N : Finset 𝔸} {s : 𝔸} {z : Z} {r : Part 𝔸 W Fml} {tk : Option Fml}
    (h : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) G Rs
      (LzSt.start S Y g o sn) B N (.cont s z r tk) x) :
    N = B ∧ x.wait = B ∧ x.priv = ∅ ∧ x.bound = [] := by
  obtain ⟨hn, _, _, _, _, hw, hp, hb, _⟩ := LzThr.cont_start h
  exact ⟨hn, hw, hp, hb⟩

/-- Even with the proposed law supplied, a marked move cannot be
matched by the unmarked-step alternative alone. -/
theorem joinMarked (ok : LibJoinOk M sem E G)
    {π : FinPerm 𝔸} {a a' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {b : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {m : Cfg 𝔸 S W Fml Y}
    (rel : LibJoin M sem E G π a b m)
    (h : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move a true a') :
    ∃ π' b' m', (sys M sem E).move b true b' ∧ LibJoin M sem E G π' a' b' m' := by
  obtain ⟨π', b', m', hh, hr⟩ := (ok π a a' b m rel).2.1 true h
  rcases hh with ⟨bad, _⟩ | hm
  · cases bad
  · exact ⟨π', b', m', hm, hr⟩

end SSA.V2e3b0cdc.SC.Pool.Clients
