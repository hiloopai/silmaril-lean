module

public import Silmaril.SSA.Refinement.UniformReserve.Standard.Defs
import Silmaril.Proofs.SSA.Refinement.UniformReserve.Standard

/-!
# Uniformity with a hidden index on the standard heap

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.UniformReserve

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l k m m' : sigD16.LTy} {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {M : LTyR (thr A).parts Γ m} {M' : LTyR (thr A).parts Γ m'} {s : CTm (thr A) Γ ξ l (.lab k)}
  {h : CTm (thr A) Γ ξ m' (.lab m)} {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)}
  {t' : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

/-- A proof of one projected round and a preserved index give an outer
proof of the loop, using the same fixed standard axioms. -/
theorem feedback {O : sigD16.Ty} {V : LTyR (thr A).parts (O :: Γ) m}
    (idx : Indexed M h V) (pure : h.Pure) (exit : Fixed A (.lab .part L s K))
    (step : Fixed A (.lab .part (.prod K.wk V) t.wkG V))
    (other : Fixed A (.lab .part (.prod K M') t' M'))
    (map : Fixed A (.lab .part M' h M))
    (square : Fixed A (.eqLab true (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M)) :
    Fixed A (.eqLab true L (.fix s t) (h.ssubst (.fix s t')) M) :=
  derive ax_substClosed idx pure exit step other map square

/-- Apply to `feedback` at the original entry and observer. No ghost names are exposed. -/
theorem paths {u v : CTm (thr A) Γ ξ l (.lab m)}
    (d : Fixed A (.eqLab true L u v M))
    {γ : (model A).env Γ} {x : (model A).lab m} {q : LPart A (Heap A) (thr A).Fml}
    (had : q ∈ M.at γ x) {D : Finset A} (env : supp γ ∪ supp x ⊆ D) (hp : supp q.1 ⊆ D)
    {E : Pool.Env A (Heap A) (thr A).Fml ((model A).lab l)} [MulAction (FinPerm A) E.Q]
    {a : A} {T : Tbl A (Heap A) (thr A).Fml} {o : Option (thr A).Fml} {y : E.Q}
    (start : Start E D T a q.1 o y) (ok : StopOk (thr A).sem (fun _ => ∅) o)
    (fit : Fits (thr A).sem (Cfg.one T a (u.den γ x) q.1 o) (E.part y)) :
    let U := Cfg.one T a (u.den γ x) q.1 o
    let V := Cfg.one T a (v.den γ x) q.1 o
    (∀ z, DivAt (model A).Mt (thr A).sem E D U y z ↔ DivAt (model A).Mt (thr A).sem E D V y z) ∧
      (Infs (model A).Mt (thr A).sem E D U y ↔ Infs (model A).Mt (thr A).sem E D V y) :=
  Proofs.paths d had env hp start ok fit

/-- Path witnesses at any admitted start of a pool equation. -/
theorem histories_of_pool {u v : CTm (thr A) Γ ξ l (.lab m)}
    (d : CEqLab (poolEq A) L u v M)
    {γ : (model A).env Γ} {x : (model A).lab m} {q : LPart A (Heap A) (thr A).Fml}
    (had : q ∈ M.at γ x) {D : Finset A} (env : supp γ ∪ supp x ⊆ D) (hp : supp q.1 ⊆ D)
    {E : Pool.Env A (Heap A) (thr A).Fml ((model A).lab l)} [MulAction (FinPerm A) E.Q]
    {a : A} {T : Tbl A (Heap A) (thr A).Fml} {o : Option (thr A).Fml} {y : E.Q}
    (start : Start E D T a q.1 o y) (ok : StopOk (thr A).sem (fun _ => ∅) o)
    (fit : Fits (thr A).sem (Cfg.one T a (u.den γ x) q.1 o) (E.part y)) :
    let U := Cfg.one T a (u.den γ x) q.1 o
    let V := Cfg.one T a (v.den γ x) q.1 o
    PoolTraces.History.Inclusion (model A).Mt (thr A).sem E D U V y ∧
      PoolTraces.History.Inclusion (model A).Mt (thr A).sem E D V U y :=
  Proofs.histories_of_pool d had env hp start ok fit

/-- Match whole histories of the square or the derived feedback. Each
marked path has a matching path in the other pool. -/
theorem histories {u v : CTm (thr A) Γ ξ l (.lab m)}
    (d : Fixed A (.eqLab true L u v M))
    {γ : (model A).env Γ} {x : (model A).lab m} {q : LPart A (Heap A) (thr A).Fml}
    (had : q ∈ M.at γ x) {D : Finset A} (env : supp γ ∪ supp x ⊆ D) (hp : supp q.1 ⊆ D)
    {E : Pool.Env A (Heap A) (thr A).Fml ((model A).lab l)} [MulAction (FinPerm A) E.Q]
    {a : A} {T : Tbl A (Heap A) (thr A).Fml} {o : Option (thr A).Fml} {y : E.Q}
    (start : Start E D T a q.1 o y) (ok : StopOk (thr A).sem (fun _ => ∅) o)
    (fit : Fits (thr A).sem (Cfg.one T a (u.den γ x) q.1 o) (E.part y)) :
    let U := Cfg.one T a (u.den γ x) q.1 o
    let V := Cfg.one T a (v.den γ x) q.1 o
    PoolTraces.History.Inclusion (model A).Mt (thr A).sem E D U V y ∧
      PoolTraces.History.Inclusion (model A).Mt (thr A).sem E D V U y :=
  histories_of_pool (sound_rules (j := .lab L u v M) d) had env hp start ok fit

end SSA.Designated.SC.Std.UniformReserve
