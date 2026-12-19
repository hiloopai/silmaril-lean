module

public import Silmaril.SSA.FeedbackMeet.Overlap.Defs
import Silmaril.SSA.FeedbackMeet.Cycles.Thms
import Silmaril.SSA.SchedulerRecords.Thms

/-! # The three different targets of a round

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Overlap.Proofs

open Ref SSA.Std HeapTypicality RecordBasis.Example Cycles
local notation "I" => model ℕ
local notation "D" => Der (specs ℕ) (effects ℕ)
local notation "KeyR" => (fun (A : Assn I [Loc]) => LTyR.arr Loc A Fx.none)
local notation "Rest" => (LTyR.prod out out)
local notation "Wide" => (fun (A : Assn I [Loc]) => LTyR.prod (KeyR A) Rest)

theorem head {H : LTyR I [] Open} {P : Assn I [Loc]}
    (back : D (.lab .part H (.fst (.snd .stoup)) (KeyR P)))
    (ports : ∀ i, D (.lab .part H (leave i) out)) : D (.lab .part H recur (KeyR P)) := by
  have one : ∀ i, D (.lab .part H (leave i) (KeyR P)) :=
    fun i => (ports i).subLab (.arr (fun _ _ _ => trivial) (Fx.le_refl _))
  have next := SchedulerRecords.typed one
  apply SchedulerRecords.typed (M := KeyR P)
  rintro (_ | _)
  · exact back
  · exact next

theorem part (P : Assn I [Loc]) (X Y : LTyR I [] Key) :
    D (.lab .part (inputs out (X.prod (gate false)) (Y.prod (gate true)) (focus (KeyR P) Ends))
      recur (KeyR P)) := by
  apply head (.fst (.snd .stoup))
  rintro (_ | _)
  · exact .fst (.snd (.fst (.snd (.fst .stoup))))
  · exact .snd (.snd (.snd (.snd (.fst .stoup))))

theorem endType (i : Bool) (P : Assn I [Loc]) :
    D (.lab .part (full out (Wide P)) (tail i) Rest) := by
  cases i
  · exact .pair (.fst (.fst .stoup)) (.fst (.snd (.snd .stoup)))
  · exact .pair (.snd (.snd (.snd .stoup))) (.fst (.fst .stoup))

theorem splitType (i : Bool) (P : Assn I [Loc]) :
    D (.lab .part (full out (Wide P)) (.pair recur (tail i)) (Wide P)) := by
  refine .pair (head (.fst (.snd .stoup)) ?_) (endType i P)
  rintro (_ | _)
  · exact .fst (.snd (.fst (.snd (.fst .stoup))))
  · exact .snd (.snd (.snd (.snd (.fst .stoup))))

theorem loopType (i : Bool) (P : Assn I [Loc]) : D (.lab .part out (loop i) (Wide P)) :=
  .fix .stoup (tying (splitType i P))

theorem covered : BaseRecordEquality.Covered (gate false) (gate true) :=
  ⟨BaseRecordEquality.cover_of_comparable fun _ => .inl (fun _ h => h.elim),
    BaseRecordEquality.cover_of_comparable fun _ => .inr (fun _ h => h.elim)⟩

theorem allEnds : ((gate false).meet (gate true)).set .none = Rest := by
  have l : (Assn.top.or .bot : Assn I [Loc]) = .top := Assn.ext fun _ => Set.union_empty _
  have r : (Assn.bot.or .top : Assn I [Loc]) = .top := Assn.ext fun _ => Set.empty_union _
  change (KeyR (Assn.top.or .bot)).prod (KeyR (Assn.bot.or .top)) = Rest
  rw [l, r]

end SSA.FeedbackMeet.Overlap.Proofs
