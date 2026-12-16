module

public import Silmaril.SSA.BasePreservation.LoopNaturality.Defs
import Silmaril.Proofs.SSA.BasePreservation.LoopNaturality.Release

/-!
# Neither side of base fix naturality supplies the other typing

New S7 results for Neel Krishnaswami's *ssa-v2*. See
`docs/projects/compilers/ssa-v2/comparisons/base-loop-naturality.md`.
-/

public section

namespace SSA.BasePreservation.LoopNaturality

open Ref SSA.Std Escape BaseStructure
open Invariant (loc finish entry dispose emptyExit)
open Invariant renaming cell → owned
open FixBeta.Read (out input exit)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l j k i : sig.LTy}
  {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k} {m : Mode}

/-- Eliminate an immediate exit even when equality supplied its entry effects. -/
theorem unwrap {s : RTm (model N) Γ l (.lab k)} (d : Proven (.lab m L (direct s) M)) :
    Proven (.lab m L s M) ∧ Proven (.eqLab L (direct s) s M) :=
  Proofs.unwrap d

theorem direct_iff {s : RTm (model N) Γ l (.lab k)} :
    Proven (.lab m L (direct s) M) ↔ Proven (.lab m L s M) :=
  ⟨fun d => (unwrap d).1, Proofs.wrap⟩

/-- Add a projection around the body. Retain the mode and forget entry effects. -/
theorem add {s : RTm (model N) Γ l (.lab j)} {t : RTm (model N) Γ (.prod j k) (.lab k)}
    (u : RTm (model N) Γ (.prod j k) (.lab i)) (d : Proven (.lab m L (.fix s t) M)) :
    Proven (.lab m L (.fix s (.fst (.pair t u))) (M.set .none)) :=
  Proofs.add u d

/-- Eliminate a projection around the body under the same conditions. -/
theorem drop {s : RTm (model N) Γ l (.lab j)} {t : RTm (model N) Γ (.prod j k) (.lab k)}
    {u : RTm (model N) Γ (.prod j k) (.lab i)} (d : Proven (.lab m L (.fix s (.fst (.pair t u))) M)) :
    Proven (.lab m L (.fix s t) (M.set .none)) :=
  Proofs.drop d

/-- At a jump, it suffices that each inhabited input heap is nonempty
and has some run to the empty heap. -/
theorem drop_call {A : sig.Ty} {s : RTm (model N) Γ l (.lab j)}
    {t : RTm (model N) Γ (.prod j (.arr A)) (.lab (.arr A))} {u : RTm (model N) Γ (.prod j (.arr A)) (.lab i)}
    {v : Tm sig .pure Γ A} {P : Assn (model N) Γ} {ε : Fx}
    (d : Proven (.reg m L (.app (.fix s (.fst (.pair t u))) v) P ε))
    (h : ∀ γ w, w ∈ P.sat γ → w ≠ SepAlg.emp ∧
      ∃ B x, (model N).M.Exits ((RTm.app (.fix s (.fst (.pair t u))) v).den γ) w B x SepAlg.emp) :
    Proven (.reg m L (.app (.fix s t) v) P Fx.none) :=
  Proofs.drop_call d h

/-- Krishnaswami's tree identity at this round, even on untypable inputs. -/
theorem tree (s : RTm (model N) Γ l (.lab j)) (u : RTm (model N) Γ j (.lab k)) (γ : (model N).env Γ) :
    (direct (u.ssubst s)).den γ = (inside s u).den γ :=
  Proofs.tree s u γ

/-! ## Forward failure at an empty-heap exit -/

theorem Release.left :
    Proven (.lab .tot (emptyExit N) (direct ((entry N (Γ := Γ)).ssubst (dispose N))) (.arr loc (owned N) Fx.detNb)) :=
  Proofs.release_left

theorem Release.no_right (γ : (model N).env Γ) (m : Mode) (φ : Fx) :
    ¬ Proven (.lab m (emptyExit N) (inside (dispose N) (entry N (Γ := Γ))) (.arr loc (owned N) φ)) :=
  Proofs.no_right γ m φ

theorem Release.needs_invariance (γ : (model N).env Γ) (m : Mode) (φ : Fx) :
    ¬ On (specs N) (HeapTypicality.effects N) Standard.NoInv
      (.lab m (emptyExit N) (direct ((entry N (Γ := Γ)).ssubst (dispose N))) (.arr loc (owned N) φ)) :=
  Proofs.left_needs γ m φ

theorem Release.no_equation (γ : (model N).env Γ) (φ : Fx) (u : RTm (model N) Γ finish (.lab (.arr loc))) :
    ¬ Proven (.eqLab (emptyExit N) u (inside (dispose N) (entry N)) (.arr loc (owned N) φ)) :=
  fun h => Release.no_right γ .part .none (Endpoints.label (S := specs N) (fun _ _ _ _ e => e) h).2

/-! ## Reverse failure even at a permissive exit -/

theorem Read.right : Proven (.lab .tot (out N) (inside (exit N) (see N)) (input N .none)) :=
  Proofs.read_right

theorem Read.no_left (m : Mode) (φ : Fx) :
    ¬ Proven (.lab m (out N) (direct ((see N).ssubst (exit N))) (input N φ)) :=
  Proofs.no_left m φ

theorem Read.needs_invariance (m : Mode) (φ : Fx) :
    ¬ On (specs N) (HeapTypicality.effects N) Standard.NoInv
      (.lab m (out N) (inside (exit N) (see N)) (input N φ)) :=
  Proofs.right_needs m φ

theorem Read.no_equation (φ : Fx) (u : RTm (model N) [loc] finish (.lab finish)) :
    ¬ Proven (.eqLab (out N) (direct ((see N).ssubst (exit N))) u (input N φ)) :=
  fun h => Read.no_left .part .none (Endpoints.label (S := specs N) (fun _ _ _ _ e => e) h).1

/-! ## Parallel applications, with either choice of thread -/

theorem Read.thread (N : Type) [DecidableEq N] [Infinite N] (left : Bool) :
    let r := RTm.app (direct ((see N).ssubst (exit N))) .unit
    let s := RTm.app (inside (exit N) (see N)) .unit
    r.Thr ∧ s.Thr ∧
      Proven (.reg .part (out N) (Parallel.beside left s) (owned N) Fx.none) ∧
      ∀ m ε, ¬ Proven (.reg m (out N) (Parallel.beside left r) (owned N) ε) :=
  Proofs.read_thread N left

theorem Release.thread (γ : (model N).env Γ) (left : Bool) :
    let r := RTm.app (direct ((entry N (Γ := Γ)).ssubst (dispose N))).wk (.var .z)
    let s := RTm.app (inside (dispose N) (entry N (Γ := Γ))).wk (.var .z)
    r.Thr ∧ s.Thr ∧
      Proven (.reg .part (emptyExit N) (Parallel.beside left r) (owned N) Fx.none) ∧
      ∀ m ε, ¬ Proven (.reg m (emptyExit N) (Parallel.beside left s) (owned N) ε) :=
  Proofs.release_thread γ left

end SSA.BasePreservation.LoopNaturality
