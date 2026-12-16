module

public import Silmaril.SSA.ReturningRecords.Scheduler.Defs
public import Silmaril.SSA.ReturningRecords.Thms
import Silmaril.Proofs.SSA.ReturningRecords.Scheduler.Counterexample

/-!
# Equal outcomes without a scheduler equation

New results about [Neel Krishnaswami's calculus](../../../../NOTICES/KrishnaswamiSSA/README.md).
Both programs are total, with identical nominal outcomes on every heap.
The standard five contracts and empty equation table distinguish their
responses to an explicit scheduler reply.
-/

public section
namespace SSA.ReturningRecords.Scheduler

open Ref SSA.Std HeapTypicality
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {l k : sig.LTy} {p : sig.CTy}

/-! ## A necessary test for any derivation -/

theorem resolve_subst (b : Bool) (r : RTm (model N) Γ l p) (σ : Subst Γ Δ) :
    resolve b (r.subst σ) = (resolve b r).subst σ :=
  Proofs.resolve_subst b r σ

theorem resolve_ren (b : Bool) (r : RTm (model N) Γ l p) (ρ : Ren Γ Δ) :
    resolve b (r.ren ρ) = (resolve b r).ren ρ :=
  Proofs.resolve_ren b r ρ

theorem resolve_ssubst (b : Bool) (r : RTm (model N) Γ l p) (t : RTm (model N) Γ k (.lab l)) :
    resolve b (r.ssubst t) = (resolve b r).ssubst (resolve b t) :=
  Proofs.resolve_ssubst b r t

/-- All four judgments survive uniform resolution to either bit.
Only explicit calls outside the two isolated threads of each parallel node change. -/
theorem preserve (b : Bool) {j : Judg (model N) (effects N)} (d : Der (specs N) (effects N) j) :
    Der (specs N) (effects N) (resolveJudg b j) :=
  Proofs.preserve b d

/-! ## Return the reply or complement it -/

theorem total_region (flip : Bool) :
    Der (specs N) (effects N) (.reg .tot (exit N Γ) (realize (model N) (query flip)) .top Fx.nbOnly) :=
  Proofs.typed flip

theorem total_label (flip : Bool) :
    Der (specs N) (effects N)
      (.lab .tot (exit N Γ) (realize (model N) (label flip)) (.arr .unit .top Fx.nbOnly)) :=
  Proofs.total flip

/-- Even the returning-run premise of `ReturningRecords.label_iff` holds on both sides. -/
theorem returns (flip : Bool) : ReturnsOn (N := N) (label (Γ := Γ) flip) (.arr .unit .top Fx.nbOnly) :=
  returns_of_total (total_label flip)

/-- Neither program faults or diverges. Each can exit with either bit on the unchanged heap. -/
theorem region_outcomes (γ : (model N).env Γ) (w : Heap N) (flip : Bool) :
    (model N).M.OutIs ((realize (model N) (query flip)).den γ) w (outcomes w) :=
  Proofs.possible γ w flip

theorem label_outcomes (γ : (model N).env Γ) (x : (model N).lab Entry) (w : Heap N) (flip : Bool) :
    (model N).M.OutIs ((realize (model N) (label flip)).den γ x) w (outcomes w) :=
  region_outcomes (Γ := .unit :: Γ) (γ, x) w flip

/-- Semantic validity includes both partial typings and agreement under every frame. -/
theorem semantic_region :
    EqReg (exit N Γ) (realize (model N) (query false)) (realize (model N) (query true)) .top :=
  Proofs.semantic_region

theorem semantic_label :
    EqLab (exit N Γ) (realize (model N) (label false)) (realize (model N) (label true))
      (.arr .unit .top Fx.nbOnly) :=
  Proofs.semantic_label

/-- For any exit refinement, the equation is derivable exactly on empty inputs. -/
theorem region_eq_iff {L : LTyR (model N) Γ Exit} {P : Assn (model N) Γ} :
    Der (specs N) (effects N) (.eqReg L (realize (model N) (query false)) (realize (model N) (query true)) P) ↔
      P.Entails .bot :=
  Proofs.region_eq_iff

/-- The same exact criterion at a label entry of arbitrary grade. -/
theorem label_eq_iff {L : LTyR (model N) Γ Exit} {P : Assn (model N) (.unit :: Γ)} {φ : Fx} :
    Der (specs N) (effects N)
      (.eqLab L (realize (model N) (label false)) (realize (model N) (label true)) (.arr .unit P φ)) ↔
      P.Entails .bot :=
  Proofs.label_eq_iff

/-- A closed, semantically valid judgment with no derivation. This refutes
outcome-only completeness for explicit scheduler calls, even without loops. -/
theorem counterexample (N : Type) [DecidableEq N] [Infinite N] :
    let j : Judg (model N) (effects N) := .eqLab (exit N []) (realize (model N) (label false))
      (realize (model N) (label true)) (.arr .unit .top Fx.nbOnly)
    j.Valid ∧ ¬ Der (specs N) (effects N) j :=
  ⟨semantic_label, fun h => label_eq_iff.mp h ((), ()) (show (SepAlg.emp : Heap N) ∈ _ from trivial)⟩

end SSA.ReturningRecords.Scheduler
