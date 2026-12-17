module

public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTotClInv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTotClInv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotClInv.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {Rk : 𝔸 → Ordinal.{u}}

theorem ClAt.mono {o : Option Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {α : Ordinal.{u}} (h : ClAt M sem lvl D o c p α) (hD : D ⊆ D') :
    ClAt M sem lvl D' o c p α :=
  ClAt.proof_mono h hD

/-- The invariant, knowing more. -/
theorem GoodCl.mono (hG : GoodCl M sem lvl D σ Rk) (hD : D ⊆ D') : GoodCl M sem lvl D' σ Rk :=
  GoodCl.proof_mono hG hD

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- A thread may stop as `ThrPost` has it, by its run token. -/
theorem ThrPost.stopOk {o : Option Fml} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    {m : WithTop ℕ} (h : ThrPost sem lvl o Q Sp m) :
    StopOk sem (fun D' => {r | ∃ O', r ∈ Sp O' D'}) o :=
  ThrPost.proof_stopOk h

/-- A thread at a stage is valid on runs, for any result, and it may stop as it does. -/
theorem ClAt.validRuns {o : Option Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {α : Ordinal.{u}} (h : ClAt M sem lvl D o c p α) :
    ∃ (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D₀ : Finset 𝔸), D₀ ⊆ D ∧ StopOk sem Sp o ∧
      ValidRuns M sem (fun _ => Set.univ) Sp D₀ c p :=
  ClAt.proof_validRuns h

/-- **The thread `t` goes on**, with another tree and part, at a stage below; the run tokens, the
outbox and the rest are the same, the table has no new thread running, and what its free locks
keep and its stopped threads left has no held cell.  With the same part and table it is the
replacement of the clause (below). -/
theorem GoodCl.goOn {t : 𝔸} {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 W Fml}
    {β : Ordinal.{u}} (hG : GoodCl M sem lvl D σ Rk) (htm : t ∈ σ.pool.dom) (hD : D ⊆ D')
    (hpool : σ'.pool = σ.pool.insert t (c', p')) (htok : σ'.tok = σ.tok) (hout : σ'.out = σ.out)
    (hrest : σ'.rest = σ.rest) (hβ : β < Rk t)
    (hc : ClAt M sem lvl D' (σ.tok.val t) c' p' β)
    (hrun : ∀ a Q, σ'.th.val a = some (Q, .running) → σ.th.val a = some (Q, .running))
    (hfree : ∀ ℓ R r, σ'.lk.val ℓ = some (R, .free r) → NoHeld r)
    (hstopped : ∀ a Q r, σ'.th.val a = some (Q, .stopped r) → NoHeld r) :
    GoodCl M sem lvl D' σ' (Function.update Rk t β) ∧
      Relation.CutExpand (· < ·) (σ'.pool.dom.val.map (Function.update Rk t β))
        (σ.pool.dom.val.map Rk) :=
  GoodCl.proof_goOn hG htm hD hpool htok hout hrest hβ hc hrun hfree hstopped

/-- **The thread `t` leaves the pool.**  The run tokens of the others are the same, the table has
no new thread running and does not have `t` running, and there is no held cell in what its free
locks keep, in what its stopped threads left, in the parts of the results and in the rest. -/
theorem GoodCl.leave {t : 𝔸} (hG : GoodCl M sem lvl D σ Rk) (htm : t ∈ σ.pool.dom) (hD : D ⊆ D')
    (hpool : σ'.pool = σ.pool.erase t) (htok : ∀ s, s ≠ t → σ'.tok.val s = σ.tok.val s)
    (hrun : ∀ a Q, σ'.th.val a = some (Q, .running) →
      σ.th.val a = some (Q, .running) ∧ a ≠ t)
    (hfree : ∀ ℓ R r, σ'.lk.val ℓ = some (R, .free r) → NoHeld r)
    (hstopped : ∀ a Q r, σ'.th.val a = some (Q, .stopped r) → NoHeld r)
    (hout : ∀ s x r, σ'.out.val s = some (x, r) → NoHeld r) (hrest : NoHeld σ'.rest) :
    GoodCl M sem lvl D' σ' Rk ∧
      Relation.CutExpand (· < ·) (σ'.pool.dom.val.map Rk) (σ.pool.dom.val.map Rk) :=
  GoodCl.proof_leave hG htm hD hpool htok hrun hfree hstopped hout hrest

/-- **A step of a thread that has one unfolding of the total relation keeps the invariant**, at
other stages, and the multiset of the stages goes down.  The thread `t` has the unfolding, with
(T⇓) at a stage `β` below its own for what comes after; the other threads are at their stages,
by (step) or by (below). -/
theorem GoodCl.step {g z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {D₀ : Finset 𝔸} {m : WithTop ℕ} {O : Finset ℕ} {β : Ordinal.{u}}
    (hG : GoodCl M sem lvl D σ Rk) (hfit : FitsAt sem σ g z) (h : Step M sem σ g t B N σ')
    (hd : Disjoint B D) (ht : σ.pool.val t = some (c, p)) (hD₀ : D₀ ⊆ D) (hβ : β < Rk t)
    (hF : M.SafeDTFRev True sem lvl (TotClO M sem lvl β) Q Sp D₀ c p m O)
    (hI : HeldInv lvl p O) (hP : ThrPost sem lvl (σ.tok.val t) Q Sp m) :
    ∃ Rk' : 𝔸 → Ordinal.{u}, GoodCl M sem lvl (D ∪ N) σ' Rk' ∧
      Relation.CutExpand (· < ·) (σ'.pool.dom.val.map Rk') (σ.pool.dom.val.map Rk) :=
  GoodCl.proof_step hG hfit h hd ht hD₀ hβ hF hI hP

/-- The pool of one thread with the empty table has the invariant, if the thread is at a stage. -/
theorem GoodCl.one {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {o : Option Fml} {α : Ordinal.{u}} (h : ClAt M sem lvl D o c p α) :
    GoodCl M sem lvl D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t c p o) fun _ => α :=
  GoodCl.proof_one h

end SC.Pool

end SSA
