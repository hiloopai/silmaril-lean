module

import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLazyFwdStart.Thms
import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyFwdStart.Thms

/-! Independent comparison of Neel Krishnaswami's two successive forward
relations where the table slots are absent. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.Ve4af7af9.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open V710257e1.SC.Pool
open scoped ProdAlg

universe u

variable {𝔸 W Fml Y Z Zr : Type u} {S : ActSig.{u}} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]

private theorem tableProduct {σ : Cfg 𝔸 S W Fml Z} (h : σ.toTbl = Tbl.nil) (g : Part 𝔸 W Fml) :
    BigJoin (σ.part g) (σ.slots.filter fun i => slotTblEnv i) g := by
  have lk := congrArg Tbl.lk h
  have th := congrArg Tbl.th h
  have slots : (σ.slots.filter fun i => slotTblEnv i) = {.env} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton]
    cases i <;> simp [slotTblEnv, lk, th, Tbl.nil]
  rw [slots]
  exact BigJoin.singleton _ _

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸} {F : E.Q → Prop}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Vc314fd3e.SC.Pool.Env.goOn M sem E F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

/-- With empty round tables, the two heap comparisons coincide. If there is
no private lock copy, neither version needs the changed release test. -/
theorem empty_tables (real : (θ • r.2.1).toTbl = Tbl.nil) (lazy : l.2.1.toTbl = Tbl.nil)
    (noCopy : x.pool.lk.dom ⊆ x.priv) :
    Vc314fd3e.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l ↔
      FwdAt M sem E own G Rs F τz d θ pre gh x r l := by
  have right := tableProduct real (θ • r.2.2.2.1)
  have left := tableProduct lazy x.shown
  constructor
  · intro h
    refine { h with dirty := fun a R p e hp => Or.inl (h.dirty a R p e hp), heap := ?_ }
    intro er el hr hl
    rw [hr.func right, hl.func left]
    exact h.heap
  · intro h
    refine { h with heap := h.heap _ _ right left, dirty := ?_ }
    intro a R p e hp
    exact (hp (noCopy (FMap.mem_dom_of_eq_some e))).elim

omit [Infinite 𝔸] [Nominal 𝔸 Zr] in
/-- A held copy outside the private keys counts as an outside take.
A held entry at a private key does not. -/
theorem acquire_held {a : 𝔸} {R : Fml} {p : Part 𝔸 W Fml}
    (h : (bdPerm pre • x.pool).lk.val a = some (R, .held)) :
    TakesOut pre x (.node (.acquire a p) : MvLbl 𝔸 W Fml Zr) ↔ a ∉ x.priv := by
  constructor
  · exact fun test => (test _ h).1
  · intro publicKey e he
    obtain rfl := Option.some.inj (he.symm.trans h)
    exact ⟨publicKey, rfl⟩

end SSA.Ve4af7af9.SC.Pool.Clients
