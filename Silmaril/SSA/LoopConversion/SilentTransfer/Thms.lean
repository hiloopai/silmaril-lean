module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Defs
public import Silmaril.SSA.LocalDivergence.Runs.Observer.Joined.Thms
import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Representatives

/-!
# Loop simulation with terminating private conversions

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/ghost.md` lines 237–283
and 315–331 at `40205948d21147ae5b2b42aff969102051e0c930`.
New proofs for his standard SC order. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/loop-silent-transfer.md`.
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

/-- Total label validity supplies the separate convergence premise. -/
theorem terminates_of_total (ph : Private h) (vh : CValidLabT J' h J) : Terminates J h :=
  fun γ => (Labels.total equivariantD16 noInventD16 Heap.w1 localActD16 ph vh γ).ends

/-- Local rounds, including those that allocate or free, satisfy the
joined-child test. For other fork-free rounds use `ForkFree.joined`. -/
theorem joined_of_local (ph : h.Local) (γ : (model A).env Γ) (x : (model A).lab m) :
    Pool.UniformSwap.Joined ∅ (h.den γ x) :=
  Proofs.joined_local ph γ x

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (ph : Private h) (endH : Terminates J h)

include vh ph endH

/-- One-way silence follows at every result type. -/
theorem silent : SilentAt l J h :=
  Proofs.quiet vh ph endH

include ve vt vu

/-- Converted to original, on all five observations. Neither body has a
thread restriction. Multiple conversion outcomes and name loss are allowed. -/
theorem forward (sq : Ordered J (h.ssubst u) (t.ssubst (Labels.edge h))) :
    Ordered J (h.ssubst (.fix e u)) (.fix e t) :=
  Proofs.forward ve vt vu vh ph endH sq

/-- Original to converted, on all five observations. The second and
third alternatives allow name loss. The last allows fresh names at
every backedge, with no test on children of the converted round. -/
theorem backward (sq : Ordered J (t.ssubst (Labels.edge h)) (h.ssubst u)) (one : Single J h)
    (guard : Retains J h ∨ FeedbackWithin J t ∨ ∀ γ x, Pool.UniformSwap.Joined ∅ (t.den γ x)) :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) :=
  Proofs.backward ve vt vu vh ph endH sq one guard

variable (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)
include sq

/-- At the same observer state after finite interaction, autonomous
divergence agrees. No retention, uniqueness, feedback bound or join
condition is required. -/
theorem divAt_iff
    {E : Pool.Env A (Heap A) (thr A).Fml ((model A).lab l)} [MulAction (FinPerm A) E.Q]
    {γ : (model A).env Γ} {x : (model A).lab m} {p : LPart A (Heap A) (thr A).Fml}
    {D : Finset A} {U : Tbl A (Heap A) (thr A).Fml} {i : A} {o : Option (thr A).Fml} {q r : E.Q}
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D) (st : Start E D U i p.1 o q)
    (fit : Fits (thr A).sem (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) (E.part q)) :
    DivAt (model A).Mt (thr A).sem E D (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) q r ↔
      DivAt (model A).Mt (thr A).sem E D (Cfg.one U i ((h.ssubst (.fix e u)).den γ x) p.1 o) q r :=
  Proofs.divAt_iff ve vt vu vh ph endH sq had env st fit

/-- The full semantic loop equation. A local converted round permits
multiple outcomes and unrestricted original rounds. For a single
outcome the other tests leave the converted round unrestricted. -/
theorem simulation (ok : u.Local ∨ (Single J h ∧
    (Retains J h ∨ FeedbackWithin J t ∨ ∀ γ x, Pool.UniformSwap.Joined ∅ (t.den γ x)))) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J :=
  Proofs.simulation ve vt vu vh ph endH sq ok

/-- With no additional guard the only possible separation is an
infinitely marked original run at a single observer with live original
feedback possible at every finite depth. -/
theorem feedback_iff_infs :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J ↔
      ∀ (γ : (model A).env Γ) (x : (model A).lab m) (p : LPart A (Heap A) (thr A).Fml) (D : Finset A)
        (E : Pool.Env A (Heap A) (thr A).Fml ((model A).lab l)) [MulAction (FinPerm A) E.Q]
        (U : Tbl A (Heap A) (thr A).Fml) (i : A) (o : Option (thr A).Fml) (q : E.Q),
        let old := Cfg.one U i ((CTm.fix e t).den γ x) p.1 o
        let new := Cfg.one U i ((h.ssubst (.fix e u)).den γ x) p.1 o
        p ∈ J.at γ x → supp γ ∪ supp x ⊆ D → Start E D U i p.1 o q → Fits (thr A).sem old (E.part q) →
        (∀ n, Divergence.LiveFeedback (model A).Mt (thr A).sem
          ((UniformDer.withExit e t).den γ) E D U i x p.1 o q n) →
        Infs (model A).Mt (thr A).sem E D old q → Infs (model A).Mt (thr A).sem E D new q :=
  Proofs.feedback_iff_infs ve vt vu vh ph endH sq

omit vh ph endH sq
variable {h₀ : CTm (thr A) Γ ξ m' (.lab m)}
  (ch : CEqLab (PoolOrders.SC.Std.poolEq A) J' h h₀ J) (pr : Private h₀) (ends : Terminates J h₀)
include ch pr ends

/-- Transfer the forward order if the conversion has a private terminating
representative. The square compares the actual programs. -/
theorem forward_of_eq (cmp : Ordered J (h.ssubst u) (t.ssubst (Labels.edge h))) :
    Ordered J (h.ssubst (.fix e u)) (.fix e t) :=
  Proofs.forward_of_eq ve (CEqLab.refl equivariantD16 Heap.w1 vt)
    (CEqLab.refl equivariantD16 Heap.w1 vu) ch pr ends cmp

/-- A private terminating representative of the conversion suffices
for agreement after interaction. -/
theorem divAt_iff_of_eq (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)
    {E : Pool.Env A (Heap A) (thr A).Fml ((model A).lab l)} [MulAction (FinPerm A) E.Q]
    {γ : (model A).env Γ} {x : (model A).lab m} {p : LPart A (Heap A) (thr A).Fml}
    {D : Finset A} {U : Tbl A (Heap A) (thr A).Fml} {i : A} {o : Option (thr A).Fml} {q r : E.Q}
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D) (st : Start E D U i p.1 o q)
    (fit : Fits (thr A).sem (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) (E.part q)) :
    DivAt (model A).Mt (thr A).sem E D (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) q r ↔
      DivAt (model A).Mt (thr A).sem E D (Cfg.one U i ((h.ssubst (.fix e u)).den γ x) p.1 o) q r :=
  Proofs.divAt_iff_of_eq ve (CEqLab.refl equivariantD16 Heap.w1 vt)
    (CEqLab.refl equivariantD16 Heap.w1 vu) ch pr ends sq had env st fit

omit vt vu

/-- Check the structural restrictions on equivalent representatives of
the conversion and both rounds. No loop equation is required of them. -/
theorem simulation_of_eq
    {t₀ : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u₀ : CTm (thr A) Γ ξ (.prod k m') (.lab m')}
    (ct : CEqLab (PoolOrders.SC.Std.poolEq A) (.prod K J) t t₀ J)
    (cu : CEqLab (PoolOrders.SC.Std.poolEq A) (.prod K J') u u₀ J')
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)
    (ok : u₀.Local ∨ (Single J h₀ ∧
      (Retains J h₀ ∨ FeedbackWithin J t₀ ∨ ∀ γ x, Pool.UniformSwap.Joined ∅ (t₀.den γ x)))) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J :=
  Proofs.simulation_of_eq ve ct cu ch pr ends sq ok

end SSA.LoopConversion.SilentTransfer
