module

public import Silmaril.Machine.SQLiteCSL.Buffer.Defs

public section
namespace Silmaril.Proofs.Machine.SQLiteCSL.Buffer

open Silmaril.Machine.MemInterface.V2.Sail
open Silmaril.Logic.Separation
open Silmaril.SSA.SeparationInstitution (Process)
open Silmaril.Machine.SQLiteCSL
open Silmaril.Machine.SQLiteCSL.Buffer

theorem apply_rule {C : Type} (op : Action C) (l : Mutex.Lock Box) (L : Set R.carrier)
    (t i n : Nat) (P Q : Box → Prop)
    (ok : ∀ s b c, s.owners l.key = some t → P b → ∃ u, op s b c = some u ∧ Q u) :
    (applyAt l.key t i op).Triple (Mutex.bank l L)
      (R.sep (Mutex.ticket l t (n+1)) (owns i P))
      (fun _ => R.sep (Mutex.ticket l t (n+1)) (owns i Q)) := by
  apply Process.atomic_iff.mpr
  intro s F w hw
  change FirstOrder.Store Box at w
  have lock := Mutex.owner l L t hw
  have guard : s.owners l.key = some t := by simp [SQLiteMutex.State.owners, lock, SQLiteMutex.Slot.owner]
  erw [R.sep_comm (Mutex.ticket l t _) (owns i P), R.sep_assoc, R.sep_assoc] at hw
  obtain ⟨_, f, j, ⟨b, hb, rfl⟩, hf⟩ := hw
  have atSlot := j i
  simp [FirstOrder.SlotJoin, FirstOrder.singleton] at atSlot
  obtain ⟨free, hit⟩ := atSlot
  constructor
  · rintro (bad | bad | ⟨a, c, ha, bad⟩)
    · exact bad guard
    · rw [← hit] at bad
      cases bad
    · have eq := Option.some.inj (hit.trans ha)
      subst a
      obtain ⟨u, e, _⟩ := ok s b c guard hb
      rw [e] at bad
      cases bad
  · rintro _ _ ⟨rfl, _, a, c, b', ha, e, rfl⟩
    have eq := Option.some.inj (hit.trans ha)
    subst a
    obtain ⟨u, eu, hu⟩ := ok _ b c guard hb
    cases Option.some.inj (eu.symm.trans e)
    erw [R.sep_comm (Mutex.ticket l t _) (owns i Q), R.sep_assoc, R.sep_assoc]
    refine ⟨_, f, ?_, ⟨_, hu, rfl⟩, hf⟩
    intro x
    by_cases g : x = i
    · subst x
      exact .inr ⟨free, by simp [FirstOrder.singleton]⟩
    · simpa [FirstOrder.singleton, g] using j x

theorem release_result (b : Box) (hb : b.ready) :
    ∃ h, Alloc.release b.heap b.ptr = (.ok (), h) ∧ h.table.Valid ∧
      (∀ r, b.ptr = some r → h.table.Dead r.generation) := by
  have safe := (Alloc.release_safe b.heap b.ptr).1 hb.1
  have ok : (Alloc.release b.heap b.ptr).1 = .ok () := by
    cases hp : b.ptr with
    | none => rfl
    | some r =>
      obtain ⟨a, ha⟩ := hb.2 r hp
      simp [Alloc.release, ha]
  refine ⟨_, Prod.ext ok rfl, safe, ?_⟩
  intro r hr
  rw [hr] at ok ⊢
  exact Alloc.freed_dead hb.1 ok

theorem resize_result (b : Box) (hb : b.ready) (n : Nat) (c : Alloc.Choice) :
    let a := (Alloc.Policy.sqlite.select n c).layout
    ∃ r h, Alloc.resize b.heap b.ptr n a = (.ok r, h) ∧ Resized n b (stage n b r h) := by
  dsimp only
  let a := (Alloc.Policy.sqlite.select n c).layout
  let z := Alloc.resize b.heap b.ptr n a
  have safe := Alloc.resize_safe b.heap b.ptr n a
  by_cases zero : n = 0
  · subst n
    obtain ⟨h, he, hv, hd⟩ := release_result b hb
    rw [Alloc.resize_zero, he] at safe ⊢
    exact ⟨none, h, rfl, ⟨hv, by simp [stage]⟩, safe, rfl, hd⟩
  have pos : 0 < n := Nat.pos_of_ne_zero zero
  obtain ⟨o, he⟩ : ∃ o, z = Alloc.replace b.heap o n a false := by
    cases hp : b.ptr with
    | none => exact ⟨none, by simp [z, Alloc.resize, hp]⟩
    | some r =>
      obtain ⟨old, hr⟩ := hb.2 r hp
      exact ⟨some old, by simp [z, Alloc.resize, hp, hr]⟩
  have normal : ∃ r, z.1 = .ok r := by
    rw [he]
    unfold Alloc.replace
    dsimp only
    split <;> first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩)
  obtain ⟨r, hr⟩ := normal
  refine ⟨r, z.2, Prod.ext hr rfl, ?_⟩
  cases r with
  | none =>
    have eq : z.2 = b.heap := Alloc.resize_failure pos hr
    simp only [Resized, Box.ready, stage, ite_eq_right zero, Option.none_or, eq]
    exact ⟨hb, Alloc.safe_refl _, True.intro, True.intro⟩
  | some r =>
    have success : (Alloc.replace b.heap o n a false).1 = .ok (some r) := he ▸ hr
    obtain ⟨_, _, align, fits⟩ := Alloc.allocation_profile success
    have check (m : Alloc.Mode) (k : Nat) (le : k ≤ a.capacity) :
        ∃ a', z.2.check r m k = .ok a' := by
      obtain ⟨_, ref, install⟩ := Alloc.replace_success success
      rw [he, install, ref]
      exact ⟨_, Alloc.install_check _ _ _ _ _ _ le⟩
    simp only [Resized, Box.ready, stage, ite_eq_right zero, Option.some_or]
    refine ⟨⟨safe.1 hb.1, ?_⟩, safe, True.intro, pos, align, check .write n fits, ?_⟩
    · rintro x hx
      cases Option.some.inj hx
      exact check .release 0 (Nat.zero_le _)
    · intro x old hx hc
      dsimp only [z] at hr ⊢
      rw [hx] at hr ⊢
      refine ⟨Alloc.resized_dead hb.1 hr, ?_⟩
      intro j hj
      rw [Alloc.resize_bytes hc hr j ((lt_of_lt_of_le hj (min_le_left ..)).trans_le fits),
        ite_eq_left hj]

theorem resize_normal (n : BitVec 64) (s : SQLiteMutex.State Nat)
    (b : Box) (hb : b.ready) (c : Alloc.Choice) :
    ∃ u, resize n s b c = some u ∧ Resized n.toNat b u := by
  obtain ⟨r, h, he, ok⟩ := resize_result b hb n.toNat c
  refine ⟨_, ?_, ok⟩
  simp [resize, Alloc.run, Alloc.step, Alloc.Op.request, he, Except.toOption]

theorem release_normal (s : SQLiteMutex.State Nat) (b : Box) (hb : b.ready) :
    ∃ u, release s b () = some u ∧ u.ready ∧ u.ptr = none ∧
      ∀ r, b.ptr = some r → u.heap.table.Dead r.generation := by
  obtain ⟨h, e, valid, dead⟩ := release_result b hb
  exact ⟨⟨h, none, none⟩, by simp [release, e, Except.toOption], ⟨valid, by simp⟩, rfl, dead⟩

theorem realloc64 (n : BitVec 64) (b : Box) (hb : b.ready)
    (l : Mutex.Lock Box) (L : Set R.carrier) (t i d : Nat) :
    (applyAt l.key t i (resize n)).Triple (Mutex.bank l L)
      (R.sep (Mutex.ticket l t (d+1)) (owns i (· = b)))
      (fun _ => R.sep (Mutex.ticket l t (d+1)) (owns i (Resized n.toNat b))) := by
  apply apply_rule
  intro s x c _ hx
  subst x
  exact resize_normal n s b hb c

theorem guarded_update {C : Type} (op : Action C) (l : Mutex.Lock Box) (t i : Nat)
    (P : Box → Prop)
    (ok : ∀ s b c, s.owners l.key = some t → P b → ∃ u, op s b c = some u ∧ P u) :
    (Mutex.critical l t (applyAt l.key t i op)).Triple (Mutex.bank l (owns i P))
      (Mutex.ticket l t 0) (fun _ => Mutex.ticket l t 0) := by
  exact (Mutex.first l _ t).seq ((apply_rule op l _ t i 0 P P ok).seq (Mutex.last l _ t))

theorem guarded_resize (n : BitVec 64) (l : Mutex.Lock Box) (t i : Nat) :
    (Mutex.critical l t (applyAt l.key t i (resize n))).Triple (Mutex.bank l (owns i Box.ready))
      (Mutex.ticket l t 0) (fun _ => Mutex.ticket l t 0) := by
  apply guarded_update
  intro s b c _ h
  obtain ⟨u, e, post⟩ := resize_normal n s b h c
  exact ⟨u, e, post.1⟩

theorem guarded_free (l : Mutex.Lock Box) (t i : Nat) :
    (Mutex.critical l t (applyAt l.key t i release)).Triple (Mutex.bank l (owns i Box.ready))
      (Mutex.ticket l t 0) (fun _ => Mutex.ticket l t 0) := by
  apply guarded_update
  intro s b _ _ h
  obtain ⟨u, e, post⟩ := release_normal s b h
  exact ⟨u, e, post.1⟩

private theorem joinOne (f : FirstOrder.Store Box) (k : Nat) (v : Box) (g : f k = none) :
    FirstOrder.Join (FirstOrder.singleton k v) f (Function.update f k (some v)) := by
  intro x
  by_cases h : x = k
  · subst x
    exact .inr ⟨g, by simp [FirstOrder.singleton]⟩
  · exact .inl ⟨by simp [FirstOrder.singleton, h], by simp [h]⟩

theorem initial_pair (l : Mutex.Lock Box) (t u i : Nat) (s : SQLiteMutex.State Nat)
    (idle : s.slot l.key = .idle l.kind) (diff : t ≠ u) (low : i < l.base)
    (b : Box) (h : b.ready) :
    ∃ w, w ∈ R.sep (R.sep (Mutex.ticket l t 0) (Mutex.ticket l u 0))
      (Mutex.bank l (owns i Box.ready) s) := by
  let f := Mutex.gates l none
  let k (x : Nat) := l.base + Nat.pair x 0
  have sep : k t ≠ k u := by
    intro e
    have g := congrArg Nat.unpair (Nat.add_left_cancel e)
    simp [diff] at g
  have openSlot (x : Nat) : f (k x) = none := by simp [k, f, Mutex.gates, Mutex.depth]
  have outside (x : Nat) : k x ≠ i := by unfold k; omega
  let a := Function.update f i (some b)
  let a' := Function.update a (k u) (some l.mark)
  have banked : a ∈ Mutex.bank l (owns i Box.ready) s := by
    have j := joinOne f i b (by simp [f, Mutex.gates, Nat.not_le.mpr low])
    exact ⟨none, idle, _, _, (R.comm _ _ _).mp j, rfl, b, h, rfl⟩
  have ju := joinOne a (k u) l.mark (by simp [a, outside, openSlot])
  have jt := joinOne a' (k t) l.mark (by simp [a', a, sep, outside, openSlot])
  erw [R.sep_assoc]
  exact ⟨_, _, _, jt, rfl, _, _, ju, rfl, banked⟩

end Silmaril.Proofs.Machine.SQLiteCSL.Buffer
