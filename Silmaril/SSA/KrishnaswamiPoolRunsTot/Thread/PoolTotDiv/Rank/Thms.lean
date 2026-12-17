module

public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Rank

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotDiv.lean
   Revision 3a3081d7765744e3923f6407a11dfff9a05bec73.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-pool-total.md. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

/-- Classify an internal step by the safe continuations it leaves in the pool. -/
theorem Step.safeDTF {tot : Prop} {R : SafeRelDT 𝔸 S W Fml X} {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {D₀ : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (h : Step M sem σ g t B N σ') (hF : M.SafeDTFRev tot sem lvl R Q Sp D₀ c p m O)
    (ht : σ.pool.val t = some (c, p)) (hfit : FitsAt sem σ g z) (hd : Disjoint B D₀) :
    σ'.pool = σ.pool.erase t ∨
    (∃ c' p' D₁ m' O', D₁ ⊆ D₀ ∪ N ∧ σ'.pool = σ.pool.insert t (c', p') ∧
      R Q Sp D₁ c' p' m' O') ∨
    ∃ a cc pc c' p' Qc Sc mc, a ∉ σ.pool.dom ∧ insert a D₀ ⊆ D₀ ∪ N ∧
      σ'.pool = (σ.pool.insert a (cc, pc)).insert t (c', p') ∧
      R Qc Sc (insert a D₀) cc pc mc ∅ ∧ R Q Sp (insert a D₀) c' p' m O :=
  Step.proof_td_safeDTF h hF ht hfit hd

variable {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {Rk : 𝔸 → Ordinal.{u}}

/-- An internal step strictly decreases the multiset of live ranks. -/
theorem GoodTot.step {g z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (hG : GoodTot M sem lvl D σ Rk) (hfit : FitsAt sem σ g z) (h : Step M sem σ g t B N σ')
    (hd : Disjoint B D) :
    ∃ Rk' : 𝔸 → Ordinal.{u}, GoodTot M sem lvl (D ∪ N) σ' Rk' ∧
      Relation.CutExpand (· < ·) (σ'.pool.dom.val.map Rk') (σ.pool.dom.val.map Rk) :=
  GoodTot.proof_td_step hG hfit h hd

/-- A ranked pool cannot contain bottom or take infinitely many internal steps. -/
theorem GoodTot.not_div {E : Env 𝔸 W Fml X} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hG : GoodTot M sem lvl u.1 u.2.1 Rk) : ¬ (sys M sem E).Div u :=
  GoodTot.proof_td_not_div hG

/-- A finite run, including observer moves, ends in a ranked pool. -/
theorem GoodTot.reach {E : Env 𝔸 W Fml X} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach u u') (hG : GoodTot M sem lvl u.1 u.2.1 Rk) :
    ∃ Rk' : 𝔸 → Ordinal.{u}, GoodTot M sem lvl u'.1 u'.2.1 Rk' :=
  GoodTot.proof_td_reach hr hG

/-- Initialize the multiset from a single thread. -/
theorem GoodTot.one {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {α : Ordinal.{u}}
    (h : TotAt M sem lvl D c p α) (T : Tbl 𝔸 W Fml) (t : 𝔸) (o : Option Fml) :
    GoodTot M sem lvl D (Cfg.one T t c p o) fun _ => α :=
  GoodTot.proof_td_one h T t o

/-- A total thread cannot diverge autonomously at a larger reservation. -/
theorem _root_.SSA.Machine.SafeDTotRev.not_div {E : Env 𝔸 W Fml X} {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hs : M.SafeDTotRev True sem lvl Q Sp D c p m O) {D₁ : Finset 𝔸} (hD : D ⊆ D₁)
    (T : Tbl 𝔸 W Fml) (t : 𝔸) (o : Option Fml) (q : E.Q) :
    ¬ (sys M sem E).Div (D₁, Cfg.one T t c p o, q) :=
  _root_.SSA.Machine.SafeDTotRev.proof_td_not_div hs hD T t o q

/-- No finite prefix of a total thread ends in autonomous divergence, at any observer state. -/
theorem _root_.SSA.Machine.SafeDTotRev.not_divAt {E : Env 𝔸 W Fml X} {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hs : M.SafeDTotRev True sem lvl Q Sp D c p m O) {D₁ : Finset 𝔸} (hD : D ⊆ D₁)
    (T : Tbl 𝔸 W Fml) (t : 𝔸) (o : Option Fml) (q q' : E.Q) :
    ¬ DivAt M sem E D₁ (Cfg.one T t c p o) q q' :=
  _root_.SSA.Machine.SafeDTotRev.proof_td_not_divAt hs hD T t o q q'

end Pool

end SSA

namespace SSA.SC.Pool.Step
export _root_.SSA.Pool.Step (safeDTF)
end SSA.SC.Pool.Step

namespace SSA.SC.Pool.GoodTot
export _root_.SSA.Pool.GoodTot (step not_div reach one)
end SSA.SC.Pool.GoodTot

namespace SSA.Machine.SafeDTot
export _root_.SSA.Machine.SafeDTotRev (not_div not_divAt)
end SSA.Machine.SafeDTot
