module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Multiple.Defs
import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Multiple.Typed

/-!
# Multiple outcomes in SC loop simulation

Independent proofs for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/ghost.md` case (c) at `40205948d21147ae5b2b42aff969102051e0c930`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/loop-multiple-outcomes.md`.
-/

public section
namespace SSA.LoopConversion.SilentTransfer

open Nom SepAlg Machine Pool Designated.SC Designated.Ref Labels
open Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

section Prefix

variable {Y : Type} [Nominal A Y] {γ : (model A).env Γ} {x : (model A).lab m}
  {p : LPart A (Heap A) (thr A).Fml} {E : Pool.Env A (Heap A) (thr A).Fml Y}
  [MulAction (FinPerm A) E.Q] {D : Finset A} {σ : Cfg A (model A).sig (Heap A) (thr A).Fml Y}
  {q : E.Q} {i : A} {f : (model A).lab m' → (thr A).Tr Y}
  (vh : CValidLab J' h J) (ph : Private h) (ends : Terminates J h)
  (adm : p ∈ J.at γ x) (kn : Known E D σ q) (good : GoodRev (model A).Mt (thr A).sem D σ (E.part q))
  (root : σ.pool.val i = some (Tree.bind (h.den γ x) f, p.1))

include vh ph ends adm kn good root

/-- Replay any conversion exit by internal steps with the same reservation
and peer. Siblings can be present. No drain test or square is used. -/
theorem replay_private {y : (model A).lab m'} {v : Heap A}
    (ex : (model A).Mt.Exits (base h γ x) p.1.1 ∅ y v) :
    (sys (model A).Mt (thr A).sem E).SReach (D, σ, q) (D, σ.setThr i (f y) (v, p.1.2), q) :=
  Proofs.Multiple.replay_private vh ph ends adm kn good root ex

/-- A whole well-founded test passes before conversion exactly when
it passes at some concrete converted entry. The outcome can depend
on the test. The continuation and surrounding pool can use threads. -/
theorem private_test_iff_exit (k : Sys.MarkRank.Test) :
    Sys.MarkRank.Pass (sys (model A).Mt (thr A).sem E) k (D, σ, q) ↔
      ∃ y v, (model A).Mt.Exits (base h γ x) p.1.1 ∅ y v ∧
        Sys.MarkRank.Pass (sys (model A).Mt (thr A).sem E) k (D, σ.setThr i (f y) (v, p.1.2), q) :=
  Proofs.Multiple.private_test_iff_exit vh ph ends adm kn good root k

end Prefix

/-- Joining on arbitrarily long batches at each admitted entry suffices.
Use `JoinedBatches.of_joined` for a structural check of just one round. -/
theorem DrainedBatches.of_joinedBatches {X Y : Type} [Nominal A X] [Nominal A Y] {s : Finset A}
    {P : Set (X × Part A (Heap A) (thr A).Fml)} {c : X → (thr A).Tr (Y ⊕ X)}
    (ok : UniformSwap.JoinedBatches P c) : DrainedBatches s P c :=
  Proofs.Multiple.of_joined ok

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (ph : Private h) (ends : Terminates J h)

include ve vt vu vh ph ends

/-- The one-way square transfers all five observations, including
infinitely many observer marks on one run, from original to converted. -/
theorem backward_of_drained (sq : Ordered J (t.ssubst (Labels.edge h)) (h.ssubst u))
    (ok : ∀ γ o, DrainedBatches (supp γ) (postD J γ o) (t.den γ)) :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) :=
  Proofs.Multiple.backward ve vt vu vh ph ends ok sq

variable (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)
include sq

/-- Two-way simulation with possibly different returns and final heaps.
Test drain only for the original body. The common exit is unrestricted. -/
theorem simulation_of_drained (ok : ∀ γ o, DrainedBatches (supp γ) (postD J γ o) (t.den γ)) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J :=
  Proofs.Multiple.simulation ve vt vu vh ph ends ok sq

/-- Structural corollary allowing outstanding joins across intermediate rounds. -/
theorem simulation_of_joinedBatches (ok : ∀ γ o, UniformSwap.JoinedBatches (postD J γ o) (t.den γ)) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J :=
  simulation_of_drained ve vt vu vh ph ends sq fun γ o => DrainedBatches.of_joinedBatches (ok γ o)

/-- Joining in each original round suffices even if private conversion
erases fresh names and makes new nondeterministic choices every time. -/
theorem simulation_of_joined (ok : ∀ γ x, UniformSwap.Joined ∅ (t.den γ x)) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J :=
  simulation_of_joinedBatches ve vt vu vh ph ends sq fun γ _ => UniformSwap.JoinedBatches.of_joined _ (ok γ)

end SSA.LoopConversion.SilentTransfer
