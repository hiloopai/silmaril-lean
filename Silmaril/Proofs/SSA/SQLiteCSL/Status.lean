module

public import Silmaril.SSA.SQLiteCSL.Defs

public section

namespace Silmaril.Proofs.SSA.SQLiteCSL

open Silmaril.Logic.Separation
open Silmaril.Logic.Separation.FirstOrder
open Silmaril.SSA.SeparationInstitution
open Silmaril.SSA.SQLiteCSL

variable {S : Type} {h f w : Fields} {a d : Nat} {x : Word}
  {I : S → Set heap.carrier}

theorem visible (j : Join h f w) (ha : h a ≠ none) : w a = h a ∧ f a = none := by
  rcases j a with ⟨e, _⟩ | ⟨e, g⟩
  · exact (ha e).elim
  · exact ⟨g.symm, e⟩

theorem put_join (j : Join h f w) (hd : h d ≠ none) (v : Word) :
    Join (put h d v) f (put w d v) := by
  intro k
  by_cases e : k = d
  · subst k
    exact .inr ⟨(visible j hd).2, by simp [put]⟩
  · simpa only [put, Function.update_of_ne e] using j k

private theorem present_after (hd : h a ≠ none) : put h d x a ≠ none := by
  by_cases e : a = d <;> simp [put, e, hd]

theorem assign_object (ha : h a = some x) (hd : h d ≠ none) :
    (assign d a).Triple I (object h) (fun _ => object (put h d x)) := by
  have hp : h a ≠ none := ha ▸ Option.some_ne_none _
  let A : PC → Set heap.carrier
    | .read => object h
    | .write v => {g | g = h ∧ v = x}
    | .done => object (put h d x)
  refine ⟨A, le_rfl, ?_, ?_, ?_⟩
  · rintro _ _ rfl
    exact le_rfl
  · intro c s w F hw bad
    rw [heap.sep_assoc] at hw
    obtain ⟨g, f, j, hg, _⟩ := hw
    cases c with
    | read =>
      change g = h at hg
      subst g
      exact hp ((visible j hp).1.symm.trans bad)
    | write v =>
      obtain ⟨rfl, _⟩ := hg
      exact hd ((visible j hd).1.symm.trans bad)
    | done => exact bad
  · intro c s w c' t v F hw e
    rw [heap.sep_assoc] at hw ⊢
    obtain ⟨g, f, j, hg, hf⟩ := hw
    cases c <;> cases c' <;> try exact e.elim
    · obtain ⟨hr, rfl, rfl⟩ := e
      change g = h at hg
      subst g
      exact ⟨h, f, j, ⟨rfl, Option.some.inj (hr.symm.trans ((visible j hp).1.trans ha))⟩, hf⟩
    · obtain ⟨_, rfl, rfl⟩ := e
      obtain ⟨rfl, rfl⟩ := hg
      exact ⟨_, f, put_join j hd _, rfl, hf⟩

theorem state_split (b : Status) (n p : Word) :
    object (b.state n p) = heap.sep (field b.now n) (field b.peak p) := by
  have j : Join (FirstOrder.singleton b.now n) (FirstOrder.singleton b.peak p) (b.state n p) := by
    intro k
    by_cases e : k = b.peak
    · subst k
      exact .inl ⟨by simp [FirstOrder.singleton, b.distinct.symm], by simp [Status.state, put, FirstOrder.singleton]⟩
    · exact .inr ⟨by simp [FirstOrder.singleton, e], by simp [Status.state, put, e]⟩
  apply Set.Subset.antisymm
  · rintro _ rfl
    exact ⟨_, _, j, rfl, rfl⟩
  · rintro _ ⟨_, _, g, rfl, rfl⟩
    exact heap.functional g j

theorem exclusive (b : Status) (J : Word → Word → Prop) :
    heap.sep (b.protected J) (b.protected J) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨_, _, j, ⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩⟩
  simpa [SlotJoin, Status.state, put] using j b.peak

theorem status_body (b : Status) (r : Request) (n p : Word) (out : Fields)
    (hw : r.writable out) :
    (b.body r).Triple I (heap.sep (object (b.state n p)) (object out))
      (fun _ => heap.sep (object (b.state n (if r.reset then n else p)))
        (object (r.result out n p))) := by
  apply Process.triple_iff_safe.mpr
  rintro w ⟨_, out, j, rfl, rfl⟩
  have hn : b.state n p b.now = some n := by simp [Status.state, put, FirstOrder.singleton, b.distinct]
  have hp : b.state n p b.peak = some p := by simp [Status.state, put]
  have readNow {f w : Fields} (g : Join (b.state n p) f w) : w b.now = some n :=
    (visible g (hn ▸ Option.some_ne_none _)).1.trans hn
  have readPeak {f w : Fields} (g : Join (b.state n p) f w) : w b.peak = some p :=
    (visible g (hp ▸ Option.some_ne_none _)).1.trans hp
  have swap {a b c : Fields} (g : Join a b c) : Join b a c := (heap.comm _ _ _).mp g
  have write {f w : Fields} {k : Nat} (g : Join (b.state n p) f w) (hk : f k ≠ none) :
      w k ≠ none := (visible (swap g) hk).1.symm ▸ hk
  have j₁ := swap (put_join (swap j) hw.1 n)
  have h₂ : put out r.current n r.highwater ≠ none := present_after hw.2
  have j₂ := swap (put_join (swap j₁) h₂ p)
  have report := (assign_object (I := I) (readNow j) (write j hw.1)).seq
    (assign_object (readPeak j₁) (write j₁ h₂))
  dsimp only [Status.body]
  split
  · rw [ite_eq_left ‹_›]
    have reset := report.seq (assign_object (readNow j₂)
      ((readPeak j₂) ▸ Option.some_ne_none _))
    have j₃ := put_join j₂ (hp ▸ Option.some_ne_none _) n
    have eq : put (b.state n p) b.peak n = b.state n n := by
      simp [Status.state, put]
    rw [eq] at j₃
    refine (Process.triple_iff_safe.mp (reset.consequence le_rfl ?_)) rfl
    rintro _ _ rfl
    exact ⟨_, _, j₃, rfl, rfl⟩
  · rw [ite_eq_right ‹_›]
    refine (Process.triple_iff_safe.mp (report.consequence le_rfl ?_)) rfl
    rintro _ _ rfl
    exact ⟨_, _, j₂, rfl, rfl⟩

theorem protected_body (b : Status) (J : Word → Word → Prop) (r : Request) (out : Fields)
    (hw : r.writable out) (reset : r.reset = true → ∀ n p, J n p → J n n) :
    (b.body r).Triple I (heap.sep (b.protected J) (object out))
      (fun _ => heap.sep (b.protected J) (r.reported out J)) := by
  apply Process.triple_iff_safe.mpr
  rintro w ⟨_, out, j, ⟨n, p, h, rfl⟩, rfl⟩
  refine Process.triple_iff_safe.mp
    ((status_body b r n p out hw).consequence le_rfl ?_) ⟨_, _, j, rfl, rfl⟩
  rintro _ _ ⟨_, _, g, rfl, rfl⟩
  refine ⟨_, _, g, ⟨n, _, ?_, rfl⟩, n, p, h, rfl⟩
  split
  · exact reset ‹_› n p h
  · exact h

theorem aliased_run (n p : Word) :
    let b : Status := ⟨0, 1, by decide⟩
    let r : Request := ⟨2, 2, false⟩
    let w := put (b.state n p) 2 0
    let m := b.body (S := Bool) r
    w ∈ heap.sep (object (b.state n p)) (field 2 0) ∧
      ∃ z, m.Reaches (m.start, true, w) z ∧ m.exits z.1 () ∧ z.2.2 2 = some p := by
  dsimp only
  let b : Status := ⟨0, 1, by decide⟩
  let w := put (b.state n p) 2 0
  constructor
  · refine ⟨_, _, ?_, rfl, rfl⟩
    intro k
    by_cases e : k = 2
    · subst k
      exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨by simp [FirstOrder.singleton, e], by simp [put, e]⟩
  · refine ⟨(.inr .done, true, put (put w 2 n) 2 p), ?_, rfl, rfl⟩
    refine Relation.ReflTransGen.head (b := (Sum.inl (PC.write n), true, w)) ⟨rfl, rfl, rfl⟩ ?_
    refine Relation.ReflTransGen.head (b := (Sum.inl PC.done, true, put w 2 n))
      ⟨Option.some_ne_none _, rfl, rfl⟩ ?_
    refine Relation.ReflTransGen.head (b := (Sum.inr PC.read, true, put w 2 n))
      ⟨rfl, rfl, rfl, rfl⟩ ?_
    refine Relation.ReflTransGen.head (b := (Sum.inr (PC.write p), true, put w 2 n))
      ⟨rfl, rfl, rfl⟩ ?_
    exact .single ⟨Option.some_ne_none _, rfl, rfl⟩

end Silmaril.Proofs.SSA.SQLiteCSL
