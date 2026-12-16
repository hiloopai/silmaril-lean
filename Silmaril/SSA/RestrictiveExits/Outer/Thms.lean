module

public import Silmaril.SSA.RestrictiveExits.Outer.Witnesses
public import Silmaril.SSA.RestrictiveExits.Cycles.Thms
import Silmaril.Proofs.SSA.RestrictiveExits.Outer.Boundary
import Silmaril.Proofs.SSA.RestrictiveExits.Outer.Strict

/-! # Pure uniformity with the outer exchange laws of Neel Krishnaswami's heap

New Silmaril results on *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See
`NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-heap-exchanges.md`.
The four cancellation laws are the exact boundary of this test.
Unrestricted outer S8 for partially typed regions remains open.
 -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Outer

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}

variable {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T} {A B : Law → Prop} {j : CJudg T E}

/-- A selected proof gives a proof of the very same pinned judgment. -/
theorem Der.pinned (d : Der Sg E Ax A j) : CDer Sg E Ax j :=
  Arguments.pinned d

theorem Der.mono (h : ∀ c, A c → B c) (d : Der Sg E Ax A j) : Der Sg E Ax B j :=
  Arguments.mono h d

/-- Apply any pinned rule except law instantiation to selected premises. -/
theorem Der.close {c : CRule} (h : c ≠ .law) (d : CStep Sg E Ax (Der Sg E Ax A) c j) :
    Der Sg E Ax A j :=
  .step h d (fun _ t => t)

/-- Selecting all law schemas recovers the pinned calculus exactly. -/
theorem all_iff : Der Sg E Ax (fun _ => True) j ↔ CDer Sg E Ax j :=
  ⟨Arguments.pinned, Arguments.all⟩

/-- With no additional laws both flags give exactly the original inner theory. -/
theorem none_iff : Der Sg E Ax (fun _ => False) j ↔ CDer Sg E Ax (inner j) :=
  ⟨Arguments.none, .base⟩

/-- Typings and inner equations never depend on the selection. -/
theorem fixed_iff (h : inner j = j) : Der Sg E Ax A j ↔ CDer Sg E Ax j :=
  ⟨Arguments.pinned, fun d => .base (h.symm ▸ d)⟩

open _root_.SSA.Std Uniform
variable {P : CAssn (thr 𝔸) []}

/-- With all thread exchanges, a dead scheduler entry cannot be removed
at any inhabited input, even though both partial typings exist. -/
theorem separate (h : (P.sat ()).Nonempty) :
    ¬ Der (specs 𝔸) (eff 𝔸) (ax 𝔸) exchanges
      (.eqReg true .top (Scheduler.one.emb (thr 𝔸)) (Scheduler.two.emb (thr 𝔸)) P) :=
  Arguments.separate h

/-- The impossible input is the precise exception for every selection
contained in the exchange theory. -/
theorem equation_iff_empty (h : ∀ c, A c → exchanges c) (P : CAssn (thr 𝔸) []) :
    Der (specs 𝔸) (eff 𝔸) (ax 𝔸) A
      (.eqReg true .top (Scheduler.one.emb (thr 𝔸)) (Scheduler.two.emb (thr 𝔸)) P) ↔ P.sat () = ∅ :=
  ⟨fun d => Set.not_nonempty_iff_eq_empty.mp (fun k => separate k (d.mono h)),
    fun e => .base ((Cycles.equation_iff_empty P).mpr e)⟩

/-- Any sufficient set of outer laws must contain a cancellation.
This is a necessary condition only. -/
theorem needs_cancellation (h : (P.sat ()).Nonempty)
    (d : Der (specs 𝔸) (eff 𝔸) (ax 𝔸) A
      (.eqReg true .top (Scheduler.one.emb (thr 𝔸)) (Scheduler.two.emb (thr 𝔸)) P)) :
    A .forkJoin ∨ A .forkFirst ∨ A .newlockDestroy ∨ A .acquireRelease :=
  Arguments.needs h d

/-- Exact inclusion criterion, over all pinned equations. Each excluded
schema alone gives an equation outside the exchange theory. -/
theorem below_exchanges_iff (A : Law → Prop) :
    (∀ i : CEqJ (thr 𝔸), Der (specs 𝔸) (eff 𝔸) (ax 𝔸) A (i.judg true) →
      Der (specs 𝔸) (eff 𝔸) (ax 𝔸) exchanges (i.judg true)) ↔ ∀ c, A c → exchanges c :=
  Arguments.maximal A

/-- A strictly new equation, already with a single exchange schema. -/
theorem detach_newlock (h : A .detachNewlock) :
    Der (specs 𝔸) (eff 𝔸) (ax 𝔸) A (Witness.commute.judg true) ∧
      ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (Witness.commute.judg false) :=
  ⟨Arguments.commute_allowed h, Arguments.commute_not_inner⟩

theorem fork_join (h : A .forkJoin) :
    Der (specs 𝔸) (eff 𝔸) (ax 𝔸) A (Witness.fork.judg true) ∧
      ¬ Der (specs 𝔸) (eff 𝔸) (ax 𝔸) exchanges (Witness.fork.judg true) :=
  ⟨Arguments.fork_allowed h, Arguments.fork_excluded⟩

theorem fork_first (h : A .forkFirst) :
    Der (specs 𝔸) (eff 𝔸) (ax 𝔸) A (Witness.first.judg true) ∧
      ¬ Der (specs 𝔸) (eff 𝔸) (ax 𝔸) exchanges (Witness.first.judg true) :=
  ⟨Arguments.first_allowed h, Arguments.first_excluded⟩

theorem newlock_destroy (h : A .newlockDestroy) :
    Der (specs 𝔸) (eff 𝔸) (ax 𝔸) A (Witness.lock.judg true) ∧
      ¬ Der (specs 𝔸) (eff 𝔸) (ax 𝔸) exchanges (Witness.lock.judg true) :=
  ⟨Arguments.lock_allowed h, Arguments.lock_excluded⟩

theorem acquire_release (h : A .acquireRelease) :
    Der (specs 𝔸) (eff 𝔸) (ax 𝔸) A (Witness.whole.judg true) ∧
      ¬ Der (specs 𝔸) (eff 𝔸) (ax 𝔸) exchanges (Witness.whole.judg true) :=
  ⟨Arguments.whole_allowed h, Arguments.whole_excluded⟩

end Silmaril.SSA.RestrictiveExits.Outer
