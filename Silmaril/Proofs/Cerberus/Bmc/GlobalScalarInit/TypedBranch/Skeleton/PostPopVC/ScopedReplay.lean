module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Replay
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.BooleanReplay

public section

namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.ScopedReplay

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Silmaril.Logic.Smt (SE)
open Replay Replay.Scoped

private theorem lookup_mem {α : Type} {n : Nat} {e : α} {t : List (Nat × α)}
    (h : t.lookup n = some e) : (n,e) ∈ t := by
  induction t with
  | nil => simp at h
  | cons a t ih =>
    obtain ⟨k,v⟩ := a
    by_cases he : n = k
    · subst k
      simp [List.lookup] at h
      simp [h]
    · have hb : (n == k) = false := by simpa using he
      exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,hb] using h))

private theorem available_sound {ns : Array Node} {m : Model} {t : Table} {ctx : Context}
    (ok : Scoped.TableHolds ns m t) (local_ : Context.Holds ns m ctx) :
    Replay.TableHolds ns m (available ctx t) := by
  induction t with
  | nil => simp [available, Replay.TableHolds]
  | cons a t ih =>
    obtain ⟨k,v⟩ := a
    have tail := ih (fun n e h => ok n e (List.mem_cons_of_mem _ h))
    intro n ref hf
    by_cases u : usable ctx v = true
    · by_cases he : n = k
      · subst n
        simp [available,u] at hf
        rw [← hf]
        apply ok k v (by simp)
        intro h hm
        have all_ := (List.all_eq_true.mp u) h hm
        exact local_ h (List.contains_iff_mem.mp all_)
      · have hb : (n == k) = false := by simpa using he
        exact tail n ref (by simpa [available,u,List.lookup,hb] using hf)
    · exact tail n ref (by simpa [available,u] using hf)

private theorem obtain_value {ns : Array Node} {m : Model} {ref : Nat} {s : SE}
    (h : Replay.Holds ns m ref) (eq : meaning ns ref = some s) : eval m s := by
  obtain ⟨t,ht,h⟩ := h
  rw [eq] at ht
  cases ht
  exact h

private theorem at_parent {ns : Array Node} {m : Model} {t : Table} {s : SE}
    (earlier : Scoped.TableHolds ns m t) (p : Parent t) (ctx : Context.Holds ns m p.entry.context)
    (eq : meaning ns p.entry.ref = some s) : eval m s :=
  obtain_value (earlier p.ordinal p.entry (lookup_mem p.found) ctx) eq

private theorem left_ctx {ns : Array Node} {m : Model} {l r : Context}
    (h : Context.Holds ns m (l ++ r)) : Context.Holds ns m l :=
  fun e he => h e (List.mem_append_left _ he)

private theorem right_ctx {ns : Array Node} {m : Model} {l r : Context}
    (h : Context.Holds ns m (l ++ r)) : Context.Holds ns m r :=
  fun e he => h e (List.mem_append_right _ he)

private theorem bool_eq (m : Model) (x y : SE) : eval m (eqTerm boolSort x y) ↔ (eval m x ↔ eval m y) := by
  change (if boolSort = boolSort then (eval m x ↔ eval m y) else _) ↔ _
  simp

private theorem loaded_eq (m : Model) (x y : SE) :
    eval m (eqTerm loadedSort x y) ↔ loadedDenote m x = loadedDenote m y := by
  change (if loadedSort = boolSort then _ else equalObjects m loadedSort x y) ↔ _
  have h : loadedSort ≠ boolSort := by decide
  simp [h,equalObjects]

private theorem recognize (m : Model) (x : SE) : eval m (recognized x) ↔ (loadedDenote m x).isSpecified = true := Iff.rfl
private theorem negate (m : Model) (x : SE) : eval m (notTerm x) ↔ ¬ eval m x := Iff.rfl

private theorem step_sound {p : LinkedPacket} {ns : Array Node} {prev : Table} {out : Nat}
    {m : Model} {ctx : Context} (ev : Scoped.Checked p ns prev out ctx) (inputs : InputsHold p m)
    (prior : Scoped.TableHolds ns m prev) (local_ : Context.Holds ns m ctx) : Replay.Holds ns m out := by
  cases ev with
  | core checked => exact Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Replay.checked_sound checked inputs (available_sound prior local_)
  | hyp n => exact local_ (n,out) (by simp)
  | congr e x y hp hr =>
      have same := (loaded_eq m x y).mp (at_parent prior e local_ hp)
      refine ⟨_, hr, (bool_eq m _ _).mpr ?_⟩
      rw [recognize, recognize, same]
  | conflict h e x z hn he hr =>
      have neg := (negate m _).mp (at_parent prior h (left_ctx local_) hn)
      have eq := (loaded_eq m _ _).mp (at_parent prior e (right_ctx local_) he)
      have hc : eval m (recognized x) := by
        rw [recognize, ← eq]
        simp [ctorTerm, loadedDenote]
        rfl
      exact (neg hc).elim
  | discharge e x localId localRef only localTerm hp hr =>
      refine ⟨_,hr,?_⟩
      by_contra neg
      have loc : Context.Holds ns m e.entry.context := by
        rw [only]
        intro pair he
        have eq : pair = (localId,localRef) := by simpa using he
        subst pair
        exact ⟨_,localTerm,(negate m _).mpr neg⟩
      exact at_parent prior e loc hp
  | iffTrue e x hp hr =>
      exact ⟨_,hr,(bool_eq m _ _).mpr ⟨fun _ => trivial, fun _ => at_parent prior e local_ hp⟩⟩
  | rewriteTrue x hr =>
      exact ⟨_,hr,(bool_eq m _ _).mpr ((bool_eq m _ _).trans ⟨fun h => h.mpr trivial, fun h => ⟨fun _ => trivial, fun _ => h⟩⟩)⟩
  | mp f e x y hf he hr =>
      exact ⟨_,hr,((bool_eq m _ _).mp (at_parent prior e (right_ctx local_) he)).mp
        (at_parent prior f (left_ctx local_) hf)⟩
  | propositional ps result accepted =>
      apply (BooleanReplay.reify_sound result m).mp
      apply BooleanReplay.check_sound accepted
      intro f member
      obtain ⟨e, mem, rfl⟩ := List.mem_map.mp member
      apply (BooleanReplay.reify_sound e.quoted m).mpr
      apply prior e.parent.ordinal e.parent.entry (lookup_mem e.parent.found)
      intro assumption h
      exact local_ assumption (List.mem_flatMap.mpr ⟨e,mem,h⟩)

private theorem run_sound {p : LinkedPacket} {a : Asserted.Projection} {ns : Array Node} {m : Model}
    {prev result : Table} {rows : List Scoped.Row} (h : Scoped.run p a ns prev rows = some result)
    (inputs : InputsHold p m) (earlier : Scoped.TableHolds ns m prev) : Scoped.TableHolds ns m result := by
  induction rows generalizing prev with
  | nil => simp [Scoped.run] at h; cases h; exact earlier
  | cons r rs ih =>
    cases hc : Scoped.certify p a ns prev r with
    | none => simp [Scoped.run,hc] at h
    | some edge =>
      obtain ⟨ctx,ev⟩ := edge
      apply ih (by simpa [Scoped.run,hc] using h)
      intro n e mem local_
      rcases List.mem_cons.mp mem with he | ht
      · cases he
        exact step_sound ev inputs earlier local_
      · exact earlier n e ht local_

private theorem selected {p : LinkedPacket} {ns : Array Node} {t : Table} {g : Nat}
    {r : Scoped.Result} (sel : selectGoal p ns t g = some r) :
    r.packet = p ∧ r.terms = ns ∧ r.table = t := by
  unfold selectGoal at sel
  cases h : t.lookup g with
  | none => simp [h] at sel
  | some e =>
    simp [h] at sel
    obtain ⟨_, rfl⟩ := sel
    exact ⟨rfl,rfl,rfl⟩

theorem validate_sound {dag asserted table : ByteArray} {r : Scoped.Result} {m : Model}
    (h : Scoped.validate dag asserted table = some r) (inputs : InputsHold r.packet m) :
    Scoped.TableHolds r.terms m r.table ∧ Replay.Holds r.terms m r.ref := by
  cases hp : decodeLinked true dag with
  | none => simp [Scoped.validate,hp] at h
  | some p =>
    cases ha : Asserted.decode asserted with
    | none => simp [Scoped.validate,hp,ha] at h
    | some a =>
      by_cases ac : Asserted.check p a = true ∧ loadedSchema ∈ p.packet.datatypes
      · cases hd : Scoped.decode p.nodes table with
        | none => simp [Scoped.validate,hp,ha,ac,hd] at h
        | some data =>
          obtain ⟨ns,rows,goal⟩ := data
          cases hr : Scoped.run p a ns [] rows with
          | none => simp [Scoped.validate,hp,ha,ac,hd,hr] at h
          | some t =>
            have s := selected (by simpa [Scoped.validate,hp,ha,ac,hd,hr] using h)
            have sound := run_sound hr (s.1 ▸ inputs) (fun _ _ bad => nomatch bad)
            have whole : Scoped.TableHolds r.terms m r.table := by simpa [s.2.1,s.2.2] using sound
            exact ⟨whole, whole r.goal ⟨r.ref,[]⟩ (lookup_mem r.closedGoal) (fun _ bad => nomatch bad)⟩
      · simp [Scoped.validate,hp,ha,ac] at h

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.ScopedReplay
