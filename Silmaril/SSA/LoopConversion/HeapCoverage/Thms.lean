module

public import Silmaril.SSA.LoopConversion.HeapCoverage.Words
public import Silmaril.SSA.LoopConversion.Alternatives.Thms
public import Silmaril.SSA.LoopConversion.Backup.Thms
import Silmaril.Proofs.SSA.LoopConversion.HeapCoverage.Labels

/-!
# Silent conversions into local heap programs

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/ghost.md`, case (c)
at `40205948d21147ae5b2b42aff969102051e0c930`. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/loop-heap-coverage.md`. These are independent proofs.
-/

public section
namespace SSA.LoopConversion.HeapCoverage

open Nom SepAlg Pool Designated.SC Designated.Ref Labels
open scoped ProdAlg

section General

variable {A : Type} [DecidableEq A] [Infinite A]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B (Heap A)} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hl : ∀ a, I.mach.LocalAct a)
  (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
  (vu : CValidLab (.prod K J') u J') (vh : CValidLab J' h J)

include he hi hl ve vt in
/-- Transfer the full original-to-converted order when the conversion and
converted round have local representatives. Only the original-to-converted
round order and silence at the immediate exit type are used. -/
theorem backward_of_eq
    (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab k ⊕ (I.lab m ⊕ I.lab m')))
    (sq : Ordered J (t.ssubst (edge h)) (h.ssubst u)) (quiet : SilentAt k J h)
    {h₀ : CTm T Γ ξ m' (.lab m)} {u₀ : CTm T Γ ξ (.prod k m') (.lab m')}
    (ch : CEqLab (PoolOrders.SC.EqSem.pool T he hi Heap.w1 hl) J' h h₀ J)
    (cu : CEqLab (PoolOrders.SC.EqSem.pool T he hi Heap.w1 hl) (.prod K J') u u₀ J')
    (lh : h₀.Local) (lu : u₀.Local) : Ordered J (.fix e t) (h.ssubst (.fix e u)) :=
  Proofs.backward_of_eq he hi hl ve vt fin sq quiet ch cu lh lu

include he hi hl ve vt vu vh in
/-- The local conversion and converted round may allocate and free.
The original round and common exit may use arbitrary thread nodes. -/
theorem backward
    (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab k ⊕ (I.lab m ⊕ I.lab m')))
    (sq : Ordered J (t.ssubst (edge h)) (h.ssubst u)) (quiet : SilentAt k J h)
    (lh : h.Local) (lu : u.Local) : Ordered J (.fix e t) (h.ssubst (.fix e u)) :=
  Proofs.backward he hi hl ve vt vu vh fin sq quiet lh lu

include he hi hl ve vt in
/-- A forward backup and local representatives of the conversion and
converted round suffice for the two-way law from a semantic square.
The comparison allows lost names and multiple outcomes. -/
theorem simulation_of_eq
    (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab k ⊕ (I.lab m ⊕ I.lab m')))
    (sq : UniformDer.Square (PoolOrders.SC.EqSem.pool T he hi Heap.w1 hl) K J J' t u h)
    (aux : ForwardBackup (PoolOrders.SC.EqSem.pool T he hi Heap.w1 hl) J J' h)
    {h₀ : CTm T Γ ξ m' (.lab m)} {u₀ : CTm T Γ ξ (.prod k m') (.lab m')}
    (ch : CEqLab (PoolOrders.SC.EqSem.pool T he hi Heap.w1 hl) J' h h₀ J)
    (cu : CEqLab (PoolOrders.SC.EqSem.pool T he hi Heap.w1 hl) (.prod K J') u u₀ J')
    (lh : h₀.Local) (lu : u₀.Local) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi Heap.w1 hl) L (.fix e t) (h.ssubst (.fix e u)) J :=
  Proofs.simulation_of_eq he hi hl ve vt fin sq aux ch cu lh lu

end General

section Standard

open Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

/-- The designated standard heap supplies the branching and action hypotheses.
With a forward backup it suffices that the conversion and converted round
have no thread nodes. No assumption of name retention or derivability. -/
theorem standard (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)
    (aux : ForwardBackup (PoolOrders.SC.Std.poolEq A) J J' h) (lh : h.Local) (lu : u.Local) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J :=
  Proofs.standard ve vt vu sq aux lh lu

open PrivateStore in
/-- A store of a number over any owned value, even the sole occurrence of
a pointer. The converted round is local. No restriction on tokens,
the original round or the common exit beyond the displayed typings. -/
theorem overwrite (j : ℕ) {M : LTyR (thr A).parts [] loc} (own : HasCell M)
    {L : LTyR (thr A).parts [] l} {K : LTyR (thr A).parts [] k}
    {e : Label (A := A) l k} {t u : Label (A := A) (.prod k loc) loc}
    (ve : CValidLab L e K) (vt : CValidLab (.prod K M) t M) (vu : CValidLab (.prod K (holds j)) u (holds j))
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K M (holds j) t u (put j)) (lu : u.Local) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) ((put j).ssubst (.fix e u)) M :=
  Proofs.overwrite j own ve vt vu sq lu

end Standard

end SSA.LoopConversion.HeapCoverage
