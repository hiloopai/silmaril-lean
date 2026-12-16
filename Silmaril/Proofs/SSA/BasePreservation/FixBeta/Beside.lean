module

public import Silmaril.Proofs.SSA.BasePreservation.FixBeta.Domain
public import Silmaril.Proofs.SSA.BasePreservation.FixBeta.Fold
public import Silmaril.Proofs.SSA.BasePreservation.FixBeta.Read
public import Silmaril.Proofs.SSA.BasePreservation.FixBeta.Release
import Silmaril.Proofs.SSA.BasePreservation.Invariant.RoundTrip

/-! Both versions are admissible thread trees. Test both positions. -/

public section

namespace SSA.BasePreservation.FixBeta.Proofs

open Nom Ref SSA.Std SepAlg BaseStructure Escape
open Invariant (loc finish entry dispose emptyExit)
open Invariant renaming cell → owned

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l j k : sig.LTy}

theorem unfolded :
    Proven (.lab .tot (emptyExit N) (unfoldOnce (dispose N) (Release.body N (Γ := Γ)))
      (.arr loc (owned N) Fx.detNb)) :=
  projected (RTm.fix (dispose N) (Release.body N))

theorem needs (γ : (model N).env Γ) (m : Mode) (φ : Fx) :
    ¬ On (specs N) (HeapTypicality.effects N) Standard.NoInv
      (.lab m (emptyExit N) (unfoldOnce (dispose N) (Release.body N (Γ := Γ))) (.arr loc (owned N) φ)) := by
  intro d
  let z := RTm.fix (dispose N) (Release.body N (Γ := Γ))
  obtain ⟨_, ht, hr⟩ := Expansion.factor_lab (t := .fst (.pair (dispose N) z)) (s := entry N) d
  have e := (RootBeta.project (.fst (dispose N) z) trivial (toDer ht)).1
  exact Invariant.no_label (E := HeapTypicality.effects N) γ m .none (.sletLab e (toDer hr))

theorem read_thread (N : Type) [DecidableEq N] [Infinite N] (left : Bool) :
    let r := RTm.app (.fix (Read.exit N) (Read.body N)) .unit
    let s := RTm.app (unfoldOnce (Read.exit N) (Read.body N)) .unit
    r.Thr ∧ s.Thr ∧
      Proven (.reg .part (Read.out N) (Parallel.beside left r) (owned N) Fx.none) ∧
      ∀ m ε, ¬ Proven (.reg m (Read.out N) (Parallel.beside left s) (owned N) ε) := by
  intro r s
  have wf : r.Wf := ⟨trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, trivial⟩
  have a : r.Thr := wf.thr localAct
  have b : s.Thr := by
    intro γ
    change Machine.Acts _ ((unfoldOnce (Read.exit N) (Read.body N)).den γ ())
    rw [unfoldOnce, ← RTm.den_fix_beta]
    exact a γ
  have d : Proven (.reg .part (Read.out N) r (owned N) Fx.none) :=
    .app (.forgetLab folded) .unit (Fx.le_none _)
  exact ⟨a, b, (Parallel.beside_iff left a).mpr d, fun m ε h => no_unfold_call m ε (Parallel.project left h)⟩

private theorem entry_wk {A : sig.Ty} :
    (entry N (Γ := Γ)).wk (A := A) = entry N := by
  simp only [entry, Invariant.receiver, RTm.wk, RTm.ren, Tm.ren]
  congr 3
  · refine Assn.ext fun ⟨⟨γ, x⟩, a⟩ => ?_
    simp only [Assn.ren, Assn.map]
    ext w
    exact (Invariant.Proofs.cell_at _ x w).trans (Invariant.Proofs.cell_at γ x w).symm
  · refine Assn.ext fun ⟨γ, x⟩ => ?_
    simp only [Assn.ren, Assn.map]
    ext w
    exact (Invariant.Proofs.cell_at _ x w).trans (Invariant.Proofs.cell_at γ x w).symm

private theorem release_call :
    Proven (.reg .part (emptyExit N)
      (.app (unfoldOnce (dispose N) (Release.body N (Γ := Γ))).wk (.var .z)) (owned N) Fx.none) := by
  have e : unfoldOnce (dispose N) (Release.body N (Γ := Γ)) =
      (entry N).ssubst (.fst (.pair (dispose N) (.fix (dispose N) (Release.body N)))) := rfl
  rw [e, ssubst_wk, entry_wk]
  change Proven (.reg .part (emptyExit N)
    (.app ((entry N).ssubst (.fst (.pair (dispose N).wk (RTm.fix (dispose N) (Release.body N)).wk)))
      (.var .z)) (owned N) Fx.none)
  rw [Invariant.Proofs.dispose_wk]
  refine .conseq (.app (.forgetLab (projected _)) (.var .z) (Fx.le_none _)) ?_
  rintro ⟨γ, a⟩ w hw
  change w ∈ (owned N (Γ := loc :: Γ)).sat ((γ, a), (model N).val (.var .z) (γ, a))
  simp only [Model.val, Model.var]
  exact (Invariant.Proofs.cell_at (N := N) _ a w).mpr ((Invariant.Proofs.cell_at γ a w).mp hw)

private theorem use_label (t : RTm (model N) Γ finish (.lab (.arr loc))) (ht : t.ThrLab) :
    (RTm.app (t.wk (A := loc)) (.var .z)).Thr := by
  rintro ⟨δ, x⟩
  simp only [RTm.den, Model.val, Model.var]
  rw [RTm.den_wk]
  exact ht δ x

theorem release_thread (γ : (model N).env Γ) (left : Bool) :
    let r := RTm.app (RTm.fix (dispose N) (Release.body N (Γ := Γ))).wk (.var .z)
    let s := RTm.app (unfoldOnce (dispose N) (Release.body N (Γ := Γ))).wk (.var .z)
    r.Thr ∧ s.Thr ∧
      Proven (.reg .part (emptyExit N) (Parallel.beside left s) (owned N) Fx.none) ∧
      ∀ m ε, ¬ Proven (.reg m (emptyExit N) (Parallel.beside left r) (owned N) ε) := by
  intro r s
  have det {Δ : Ctx sig} (P : Assn (model N) Δ) (hp : HeapTypicality.Exact P) :
      ∀ γ, ((P.wk (A := .unit)).fam γ).Determinate := by
    intro γ w p u q v x y hj hk hu hv
    obtain rfl := hp γ hu hv
    exact ⟨rfl, join_cancel hj hk⟩
  have wf : (RTm.fix (dispose N) (Release.body N (Γ := Γ))).Wf :=
    ⟨⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, det _ (fun γ => Invariant.Proofs.unique γ.1), trivial⟩,
      det _ Invariant.Proofs.unique, trivial⟩
  have f : (RTm.fix (dispose N) (Release.body N (Γ := Γ))).ThrLab :=
    fun δ x => RTm.acts_den localAct _ wf δ x
  have a : r.Thr := use_label _ f
  have b : s.Thr := use_label _ (by
    intro δ x
    rw [unfoldOnce, ← RTm.den_fix_beta]
    exact f δ x)
  exact ⟨a, b, (Parallel.beside_iff left b).mpr release_call,
    fun m ε h => no_fold_call γ m ε (Parallel.project left h)⟩

end SSA.BasePreservation.FixBeta.Proofs
