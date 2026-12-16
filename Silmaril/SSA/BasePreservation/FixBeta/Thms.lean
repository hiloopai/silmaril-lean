module

public import Silmaril.SSA.BasePreservation.FixBeta.Defs
public import Silmaril.SSA.BasePreservation.Endpoints.Thms
import Silmaril.Proofs.SSA.BasePreservation.FixBeta.Beside

/-!
# Neither direction of unrestricted base fix β preserves typing

New counterexamples for Neel Krishnaswami's *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-v2/comparisons/base-fix-beta.md`.
-/

public section

namespace SSA.BasePreservation.FixBeta

open Nom Ref SSA.Std BaseStructure Escape
open Invariant (loc finish entry dispose emptyExit)
open Invariant renaming cell → owned

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l j k : sig.LTy}
  {E : EffAlg (model N)}

/-- A loop whose step only takes the first exit denotes the corresponding stoup binding. -/
theorem bind_tree (s : RTm (model N) Γ l (.lab j)) (u : RTm (model N) Γ j (.lab k)) (γ : (model N).env Γ) :
    (RTm.fix s (u.ssubst (.fst .stoup))).den γ = (RTm.slet s u).den γ :=
  Proofs.bind_tree s u γ

/-! ## Forward failure -/

theorem Read.folded :
    Proven (.lab .tot (Read.out N) (.fix (Read.exit N) (Read.body N)) (Read.input N .one)) :=
  Proofs.folded

/-- Any mode, effect algebra and entry grade still fail. -/
theorem Read.no_unfold (m : Mode) (φ : Fx) :
    ¬ Der (specs N) E (.lab m (Read.out N) (unfoldOnce (Read.exit N) (Read.body N)) (Read.input N φ)) :=
  Proofs.no_unfold m φ

theorem Read.needs_invariance (m : Mode) (φ : Fx) :
    ¬ On (specs N) (HeapTypicality.effects N) Standard.NoInv
      (.lab m (Read.out N) (.fix (Read.exit N) (Read.body N)) (Read.input N φ)) :=
  fun d => Read.no_unfold m φ (Standard.lab_beta (.fix _ _) d).1

theorem Read.no_equation (φ : Fx) (u : RTm (model N) [loc] finish (.lab finish)) :
    ¬ Proven (.eqLab (Read.out N) u (unfoldOnce (Read.exit N) (Read.body N)) (Read.input N φ)) :=
  fun h => Read.no_unfold .part .none (Endpoints.label (S := specs N) (fun _ _ _ _ e => e) h).2

/-! ## Reverse failure -/

/-- The exit may be paired with any unused label, including the loop itself. -/
theorem Release.projected (z : RTm (model N) Γ finish (.lab k)) :
    Proven (.lab .tot (emptyExit N) ((entry N).ssubst (.fst (.pair (dispose N) z)))
      (.arr loc (owned N) Fx.detNb)) :=
  Proofs.projected z

theorem Release.unfolded :
    Proven (.lab .tot (emptyExit N) (unfoldOnce (dispose N) (Release.body N (Γ := Γ)))
      (.arr loc (owned N) Fx.detNb)) :=
  Proofs.unfolded

/-- No invariant, variant sort, order or effect can type this loop on an inhabited context. -/
theorem Release.no_fold (γ : (model N).env Γ) (m : Mode) (φ : Fx) :
    ¬ Der (specs N) E (.lab m (emptyExit N)
      (.fix (dispose N) (Release.body N (Γ := Γ))) (.arr loc (owned N) φ)) :=
  Proofs.no_fold γ m φ

theorem Release.needs_invariance (γ : (model N).env Γ) (m : Mode) (φ : Fx) :
    ¬ On (specs N) (HeapTypicality.effects N) Standard.NoInv
      (.lab m (emptyExit N) (unfoldOnce (dispose N) (Release.body N (Γ := Γ))) (.arr loc (owned N) φ)) :=
  Proofs.needs γ m φ

theorem Release.no_equation (γ : (model N).env Γ) (φ : Fx) (u : RTm (model N) Γ finish (.lab (.arr loc))) :
    ¬ Proven (.eqLab (emptyExit N) (.fix (dispose N) (Release.body N)) u (.arr loc (owned N) φ)) :=
  fun h => Release.no_fold γ .part .none (Endpoints.label (S := specs N) (fun _ _ _ _ e => e) h).1

/-! ## Applications in either thread of a parallel composition -/

theorem Read.thread (N : Type) [DecidableEq N] [Infinite N] (left : Bool) :
    let r := RTm.app (.fix (Read.exit N) (Read.body N)) .unit
    let s := RTm.app (unfoldOnce (Read.exit N) (Read.body N)) .unit
    r.Thr ∧ s.Thr ∧
      Proven (.reg .part (Read.out N) (Parallel.beside left r) (owned N) Fx.none) ∧
      ∀ m ε, ¬ Proven (.reg m (Read.out N) (Parallel.beside left s) (owned N) ε) :=
  Proofs.read_thread N left

theorem Release.thread (γ : (model N).env Γ) (left : Bool) :
    let r := RTm.app (RTm.fix (dispose N) (Release.body N (Γ := Γ))).wk (.var .z)
    let s := RTm.app (unfoldOnce (dispose N) (Release.body N (Γ := Γ))).wk (.var .z)
    r.Thr ∧ s.Thr ∧
      Proven (.reg .part (emptyExit N) (Parallel.beside left s) (owned N) Fx.none) ∧
      ∀ m ε, ¬ Proven (.reg m (emptyExit N) (Parallel.beside left r) (owned N) ε) :=
  Proofs.release_thread γ left

end SSA.BasePreservation.FixBeta
