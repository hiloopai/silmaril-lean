module

public import Silmaril.SSA.FeedbackMeet.Cells.Defs
public import Silmaril.SSA.RuleCorrespondence.HeapRules
import Silmaril.SSA.RuleCorrespondence.Heap
import Silmaril.SSA.ReturningRecords.Scheduler.Thms

/-! # Why the simulation condition fails on the union

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Cells.Proofs

open Ref SSA.Std HeapTypicality RecordBasis.Example ReturningRecords.Scheduler
local notation "I" => model ℕ

open Nom SepAlg RuleCorrespondence

private theorem bit_results {l : sig.LTy} {t : RTm I [] l (.lab Port)}
    (f : Reply → (model ℕ).lab l) (ef : ∀ b, t.den () b = Tree.ret (f b))
    (b : Reply) (w : Heap ℕ) :
    (model ℕ).M.ExitsTo ((RTm.slet t toss).den () (.inl ())) w (Res.mk ∅ (f b, w)) := by
  have e : (model ℕ).M.ExitsTo (toss.den () (.inl ())) w (Res.mk ∅ (b, w)) :=
    ((region_outcomes (N := ℕ) (Γ := [Bit]) ((), .inl ()) w false).2.2 _).mpr ⟨b, rfl⟩
  have d : (model ℕ).M.ExitsTo (t.den () b) w (Res.mk ∅ (f b, w)) := by
    rw [ef]
    exact ⟨_, _, _, .ret _ _, rfl⟩
  have em : (model ℕ).M.Equivariant := Machine.withGhost_equivariant equivariant
  have ni : (model ℕ).M.NoInvent := Machine.withGhost_noInvent noInvent Heap.w1
  have run := Machine.ExitsTo.bind em ni (t.funSupports_den ()) e
    (Finset.disjoint_empty_left _) d
  rwa [Res.nu_empty] at run

private theorem distinct {l : sig.LTy} {t : RTm I [] l (.lab Port)}
    (f : Reply → (model ℕ).lab l) (ef : ∀ b, t.den () b = Tree.ret (f b))
    (ne : f (.inl ()) ≠ f (.inr ())) :
    ¬ (model ℕ).M.OneOut ((RTm.slet t toss).den () (.inl ())) emp := by
  have a := bit_results f ef (.inl ()) emp
  have b := bit_results f ef (.inr ()) emp
  rintro ⟨_, ⟨_, no⟩ | ⟨o, _, _, uniq⟩⟩
  · exact no _ a
  · have same := (uniq _ a).trans (uniq _ b).symm
    exact ne (Prod.mk.inj (Res.eq_of_mk_eq_mk_empty same).1).1

theorem round_nondet {m : Mode} {K : LTyR I [] (.prod Port State)} {φ : Fx}
    (d : ValidLab m K body (both.set φ)) : ¬ φ.det := by
  intro flag
  have q := ((d () (.inl (.inr (.inl ())))).2 .det flag).1
  have run := q emp (.inl trivial) emp emp (join_emp emp)
  exact distinct (t := .fst .stoup) (l := .prod Port State) Sum.inl
    (fun _ => rfl) (fun h => by cases h) run

theorem map_nondet {m : Mode} {K : LTyR I [] State} {φ : Fx}
    (d : ValidLab m K mediator (both.set φ)) : ¬ φ.det := by
  intro flag
  have q := ((d () (.inr (.inl ()))).2 .det flag).1
  have run := q emp (.inr trivial) emp emp (join_emp emp)
  exact distinct (t := .snd .stoup) (l := State) Sum.inr
    (fun _ => rfl) (fun h => by cases h) run

theorem no_joint (K : LTyR I [] Port) (X : LTyR I [] State) (a b c : Fx) :
    ¬ Grades (baseSpecs ℕ) (effects ℕ) K body body mediator both X a b c := by
  intro g
  rcases g.side with ok | ⟨ok, _⟩
  · exact map_nondet (base_sound g.map) ok
  · exact round_nondet (base_sound g.first) ok

end SSA.FeedbackMeet.Cells.Proofs
