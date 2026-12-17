module

public import Silmaril.SSA.KrishnaswamiRAEndRuns.RA.Forward.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRAEndRuns.RA.Forward

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Forward.lean
   Revision ccc6d3b1faa9648dbc227b94780c371d2d76cc27. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Pool _root_.SSA.SC.Pool

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

/-- An ended thread can leave the logical pool without a machine step. -/
theorem RInvRuns.leave {c : St 𝔸 S X × Views 𝔸} {m : Mem} (hI : RInvRuns R sem t₀ g D c m σ) {t : 𝔸}
    {tc : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (tc, p))
    (he : Ended (Tree.forget tc)) :
    ∃ D' σ', RInvRuns R sem t₀ g D' c m σ' ∧ σ'.pool = σ.pool.erase t ∧
      GStep M sem g D σ ∅ D' σ' :=
  RInvRuns.proof_leave hI ht he

/-- The per-thread version of `RInvRuns.leave`. -/
theorem _root_.SSA.Vccc6d3b1.RAV.RInv.leave
    {c : St 𝔸 S X × Views 𝔸} {m : Mem} (hI : RInv R sem t₀ g D c m σ) {t : 𝔸}
    {tc : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (tc, p))
    (he : Ended (Tree.forget tc)) :
    ∃ D' σ', RInv R sem t₀ g D' c m σ' ∧ σ'.pool = σ.pool.erase t ∧
      GoodKept M sem g D σ D' σ' := by
  obtain ⟨D', σ', hI', hp, hg⟩ := hI.toRuns.leave ht he
  exact ⟨D', σ', hI'.toInv (hI.rel.good.gstep hg), hp, .of_gstep hg⟩

/-- Follow one fresh RA scheduler step by an SC run beside the same frame. -/
theorem RInvRuns.forward {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (hI : RInvRuns R sem t₀ g D c m σ) (hs : RPoolStep R.MR c m B c' m') (hd : Disjoint B D) :
    ∃ D' σ', RInvRuns R sem t₀ g D' c' m' σ' ∧ PoolFollows M sem g t₀ D σ D' σ' :=
  RInvRuns.proof_forward hI hs hd

/-- The per-thread version of `RInvRuns.forward`. -/
theorem _root_.SSA.Vccc6d3b1.RAV.RInv.forward
    {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (hI : RInv R sem t₀ g D c m σ) (hs : RPoolStep R.MR c m B c' m') (hd : Disjoint B D) :
    ∃ D' σ', RInv R sem t₀ g D' c' m' σ' ∧ PoolKeeps M sem g t₀ D σ D' σ' := by
  obtain ⟨D', σ', hI', hk⟩ := hI.toRuns.forward hs hd
  exact ⟨D', σ', hI'.toInv (hk.keeps.good _ (fun _ _ _ _ _ h => h) hI.rel.good), hk.keeps⟩

/-- A physical submemory whose erasure lies in the frame survives one step. -/
theorem RInvRuns.step_sub {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (hI : RInvRuns R sem t₀ g D c m σ) (hs : RPoolStep R.MR c m B c' m') {q : Mem} (hq : Sub q m)
    (hg : Sub (R.erase q) g.1) : Sub q m' :=
  RInvRuns.proof_step_sub hI hs hq hg

/-- The per-thread version of `RInvRuns.step_sub`. -/
theorem _root_.SSA.Vccc6d3b1.RAV.RInv.step_sub
    {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (hI : RInv R sem t₀ g D c m σ) (hs : RPoolStep R.MR c m B c' m') {q : Mem} (hq : Sub q m)
    (hg : Sub (R.erase q) g.1) : Sub q m' :=
  hI.toRuns.step_sub hs hq hg

end RAV

end SSA
