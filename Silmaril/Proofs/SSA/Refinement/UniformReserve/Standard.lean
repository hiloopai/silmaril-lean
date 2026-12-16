module

public import Silmaril.SSA.Refinement.UniformReserve.Standard.Defs

/-!
# Transferring infinite path witnesses at the original entry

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

namespace Proofs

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
      (Infs (model A).Mt (thr A).sem E D U y ↔ Infs (model A).Mt (thr A).sem E D V y) := by
  obtain ⟨f, b⟩ := (sound_rules (j := .lab L u v M) d γ x q had D env hp).2.2
  have fit' := (fits_one_iff (c' := v.den γ x)).mp fit
  exact ⟨fun z => ⟨f.shows.divAt E D y a T o subset_rfl start ok fit z,
                   b.shows.divAt E D y a T o subset_rfl start ok fit' z⟩,
    f.shows.infs E D y a T o subset_rfl start ok fit,
    b.shows.infs E D y a T o subset_rfl start ok fit'⟩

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
      PoolTraces.History.Inclusion (model A).Mt (thr A).sem E D V U y := by
  obtain ⟨f, b⟩ := (sound_rules (j := .lab L u v M) d γ x q had D env hp).2.2
  have fit' := (fits_one_iff (c' := v.den γ x)).mp fit
  exact ⟨PoolTraces.History.shows_iff_coherent.mp f.shows E D y a T o subset_rfl start ok fit,
    PoolTraces.History.shows_iff_coherent.mp b.shows E D y a T o subset_rfl start ok fit'⟩

end Proofs

end SSA.Designated.SC.Std.UniformReserve
