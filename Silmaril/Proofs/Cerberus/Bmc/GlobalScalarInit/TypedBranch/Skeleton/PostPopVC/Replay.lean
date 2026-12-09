module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Defs

public section

namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Replay

open Silmaril.Logic.Smt (SE)
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay

private theorem child {m : Model} {xs : List SE} {t : SE} (h : evalAll m xs) (mem : t ∈ xs) :
    eval m t := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact h.1
    · exact ih h.2 mem

private theorem symm {m : Model} {s x y : SE} (h : eval m (eqTerm s x y)) :
    eval m (eqTerm s y x) := by
  change (if s = boolSort then (eval m x ↔ eval m y) else equalObjects m s x y) at h
  change if s = boolSort then (eval m y ↔ eval m x) else equalObjects m s y x
  by_cases hs : s = boolSort
  · simp only [ite_eq_left hs] at h ⊢
    exact h.symm
  · by_cases hl : s = loadedSort
    · simp [hl, equalObjects] at h ⊢
      exact h.symm
    · by_cases hi : s = intSort
      · simp [hi, equalObjects] at h ⊢
        exact h.symm
      · by_cases hp : s = pnviSort
        · simp [hp,equalObjects] at h ⊢
          exact h.symm
        · by_cases ha : s = pnviAddrSort <;> by_cases he : s = eventSort <;>
            simp [hs,hl,hi,hp,ha,he,equalObjects] at h ⊢ <;> exact h.symm

private theorem trans {m : Model} {s x y z : SE} (h₁ : eval m (eqTerm s x y))
    (h₂ : eval m (eqTerm s y z)) : eval m (eqTerm s x z) := by
  change (if s = boolSort then (eval m x ↔ eval m y) else equalObjects m s x y) at h₁
  change (if s = boolSort then (eval m y ↔ eval m z) else equalObjects m s y z) at h₂
  change if s = boolSort then (eval m x ↔ eval m z) else equalObjects m s x z
  by_cases hs : s = boolSort
  · simp only [ite_eq_left hs] at h₁ h₂ ⊢
    exact h₁.trans h₂
  · by_cases hl : s = loadedSort
    · simp [hl, equalObjects] at h₁ h₂ ⊢
      exact h₁.trans h₂
    · by_cases hi : s = intSort
      · simp [hi, equalObjects] at h₁ h₂ ⊢
        exact h₁.trans h₂
      · by_cases hp : s = pnviSort
        · simp [hp,equalObjects] at h₁ h₂ ⊢
          exact h₁.trans h₂
        · by_cases ha : s = pnviAddrSort <;> by_cases he : s = eventSort <;>
            simp [hs,hl,hi,hp,ha,he,equalObjects] at h₁ h₂ ⊢ <;> exact h₁.trans h₂

private theorem value {ns : Array Node} {k : Nat} {m : Model} {t : SE}
    (h : Holds ns m k) (ht : meaning ns k = some t) : eval m t := by
  obtain ⟨u, hu, hv⟩ := h
  rw [ht] at hu
  cases hu
  exact hv

theorem checked_sound_on {p : LinkedPacket} {ns : Array Node} {prev : Entries} {out : Nat} {m : Model}
    (h : Checked p ns prev out) (inputs : InputsOn p m h.sources)
    (earlier : ∀ k ∈ h.parents, ∀ r, prev.lookup k = some r → Holds ns m r) : Holds ns m out := by
  cases h with
  | input source t href hbase outTerm => exact ⟨t, outTerm, inputs source (by simp [Checked.sources]) out t href hbase⟩
  | andElim ord parent xs t _ prior hp ht hi =>
      exact ⟨t, ht, child (value (earlier ord (by simp [Checked.parents]) parent prior) hp) (List.mem_of_getElem? hi)⟩
  | symm ord parent s x y prior hp ht =>
      exact ⟨eqTerm s y x, ht, symm (value (earlier ord (by simp [Checked.parents]) parent prior) hp)⟩
  | transTwo ord₁ ord₂ first second s x y z prior₁ prior₂ hp hq ht =>
      exact ⟨eqTerm s x z, ht, trans (value (earlier ord₁ (by simp [Checked.parents]) first prior₁) hp)
        (value (earlier ord₂ (by simp [Checked.parents]) second prior₂) hq)⟩

theorem checked_sound {p : LinkedPacket} {ns : Array Node} {prev : Entries} {out : Nat} {m : Model}
    (h : Checked p ns prev out) (inputs : InputsHold p m) (earlier : TableHolds ns m prev) : Holds ns m out :=
  checked_sound_on h (fun s _ => inputs s) (fun n _ => earlier n)

private theorem cons_sound {ns : Array Node} {m : Model} {prev : Entries} {ord out : Nat}
    (h : Holds ns m out) (earlier : TableHolds ns m prev) : TableHolds ns m ((ord,out) :: prev) := by
  intro k ref hk
  by_cases he : k = ord
  · subst k
    simp at hk
    simpa [hk] using h
  · have hb : (k == ord) = false := by simpa using he
    exact earlier k ref (by simpa [List.lookup, hb] using hk)

/-- The semantic invariant is maintained across the actual replay order. -/
theorem run_sound {p : LinkedPacket} {a : Asserted.Projection} {ns : Array Node} {m : Model}
    {prev out : Entries} {rows : List Replay.Row} (h : run p a ns prev rows = some out)
    (inputs : InputsHold p m) (earlier : TableHolds ns m prev) : TableHolds ns m out := by
  induction rows generalizing prev with
  | nil =>
    simp [run] at h
    cases h
    exact earlier
  | cons r rs ih =>
    cases hc : certify p a ns prev r with
    | none => simp [run, hc] at h
    | some edge =>
      exact ih (by simpa [run, hc] using h) (cons_sound (checked_sound edge inputs earlier) earlier)

theorem validate_sound {dag asserted table : ByteArray} {r : Result} {m : Model}
    (h : Replay.validate dag asserted table = some r) (inputs : InputsHold r.packet m) :
    TableHolds r.terms m r.entries := by
  cases hp : decodeLinked true dag with
  | none => simp [Replay.validate, hp] at h
  | some p =>
    cases ha : Asserted.decode asserted with
    | none => simp [Replay.validate, hp, ha] at h
    | some a =>
      by_cases ac : Asserted.check p a = true
      · cases hd : Replay.decode p.nodes table with
        | none => simp [Replay.validate, hp, ha, ac, hd] at h
        | some pair =>
          obtain ⟨ns, rows⟩ := pair
          cases rows with
          | nil => simp [Replay.validate, hp, ha, ac, hd] at h
          | cons first rest =>
            cases hr : run p a ns [] (first :: rest) with
            | none => simp [Replay.validate, hp, ha, ac, hd, hr] at h
            | some done_ =>
              simp [Replay.validate, hp, ha, ac, hd, hr] at h
              cases h
              exact run_sound hr inputs (by intro n k hk; cases hk)
      · simp [Replay.validate, hp, ha, ac] at h

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Replay
