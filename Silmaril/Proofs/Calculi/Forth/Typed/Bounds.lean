module

public import Silmaril.Calculi.Forth.Typed.Bounds.Defs
public import Silmaril.Calculi.Forth.Typed.Open.Thms

/-! # Bounding every operational path by induction over the expansion -/

namespace Silmaril.Calculi.Forth.Typed.Proofs

open Effects Typed.Open

variable {A N P T W : Type} {S : Spec A P T} {Q : Policy A W}
variable {rules : Rules A N P} {rel : PrimSpec A P W} {i j o : Shape T}
variable {n m : Nat} {c d : Config A N P W} {ws : Code A N P}

private theorem weaken (h : Bounded S Q rules rel o n c) (le : n ≤ m) :
    Bounded S Q rules rel o m c :=
  ⟨fun _ _ p => ⟨Nat.lt_of_lt_of_le (h.1 _ _ p).1 le, (h.1 _ _ p).2⟩,
   fun _ _ p => ⟨Nat.le_trans (h.2 _ _ p).1 le, (h.2 _ _ p).2⟩⟩

private theorem advance (start : Enabled S Q rel → ∃ r, Step rules rel c r)
    (stop : ∀ r, Step rules rel c (.inl r) → ReplyOK S Q o r)
    (more : ∀ d, Step rules rel c (.inr d) → Bounded S Q rules rel o n d) :
    Bounded S Q rules rel o (n + 1) c := by
  constructor
  · intro k d h
    cases h with
    | zero => exact ⟨Nat.zero_lt_succ _, fun he bad => bad (start he)⟩
    | step h t =>
      obtain ⟨lt, rest⟩ := (more _ h).1 _ _ t
      exact ⟨Nat.succ_lt_succ lt, rest⟩
  · intro k r h
    cases h with
    | halt h => exact ⟨Nat.succ_le_succ (Nat.zero_le _), stop _ h⟩
    | step h t =>
      obtain ⟨le, hr⟩ := (more _ h).2 _ _ t
      exact ⟨Nat.succ_le_succ le, hr⟩

private theorem localStep (h : dispatch rules c = .step (.inr d))
    (next : Bounded S Q rules rel o n d) : Bounded S Q rules rel o (n + 1) c := by
  have step {r} : Step rules rel c r ↔ .inr d = r := by
    rw [step_dispatch_iff, h]; rfl
  exact advance (fun _ => ⟨_, step.mpr rfl⟩) (fun _ hr => by cases step.mp hr)
    (fun _ hr => Sum.inr.inj (step.mp hr) ▸ next)

private def atCode (k : Code A N P) (ks : List (Code A N P)) (s : Store A W) : Config A N P W :=
  ⟨⟨k, s.stack, ks⟩, s.world⟩

/-- The bound on a prefix is independent of its suffix and the world. -/
private def Delivers (S : Spec A P T) (Q : Policy A W) (rules : Rules A N P) (rel : PrimSpec A P W)
    (o : Shape T) (ws : Code A N P) (i j : Shape T) (cost : Nat) : Prop :=
  ∀ k ks n, (∀ s, StoreOK S Q j s → Bounded S Q rules rel o n (atCode k ks s)) →
    ∀ s, StoreOK S Q i s → Bounded S Q rules rel o (cost + n) (atCode (ws ++ k) ks s)

private theorem save (h : Delivers S Q rules rel o ws i j m) {k ks}
    (hk : ∀ s, StoreOK S Q j s → Bounded S Q rules rel o n (atCode k ks s))
    (s : Store A W) (hs : StoreOK S Q i s) :
    Bounded S Q rules rel o (m + (n + 1)) (atCode ws (k :: ks) s) := by
  have ret st hst : Bounded S Q rules rel o (n + 1) (atCode [] (k :: ks) st) :=
    localStep rfl (hk st hst)
  simpa only [List.append_nil] using h [] (k :: ks) (n + 1) ret s hs

private theorem delivers (hp : Preserves S Q rel) (f : Finite S rules.dict ws i j) :
    Delivers S Q rules rel o ws i j f.cost := by
  induction f with
  | skip =>
    intro k ks n hk s hs
    simpa only [Finite.cost, Nat.zero_add, List.nil_append] using hk s hs
  | seq f g ih ig =>
    intro k ks n hk s hs
    rw [Finite.cost, Nat.add_assoc, List.append_assoc]
    exact ih _ ks _ (ig k ks n hk) s hs
  | lit a =>
    intro k ks n hk s hs
    rw [Finite.cost, Nat.add_comm]
    exact localStep rfl (hk ⟨a :: s.stack, s.world⟩ ⟨.cons (S.literal a) hs.1, hs.2⟩)
  | prim h =>
    intro k ks n hk s hs
    rw [Finite.cost, Nat.add_comm]
    obtain ⟨xs, w⟩ := s
    refine advance ?_ ?_ ?_
    · intro he
      obtain ⟨r, hr⟩ := he _ _ _ h _ hs
      cases r with
      | ok _ => exact ⟨_, .primOk hr⟩
      | error _ _ => exact ⟨_, .primError hr⟩
    · intro r hr
      cases hr with | primError hr => exact hp _ _ _ h _ hs _ hr
    · intro d hd
      cases hd with | primOk hr => exact hk _ (hp _ _ _ h _ hs _ hr)
  | call found f ih =>
    intro k ks n hk s hs
    rw [Finite.cost, show f.cost + 2 + n = f.cost + (n + 1) + 1 by omega]
    exact localStep (by simp [atCode, dispatch, found]) (save ih hk s hs)
  | branch _ yes no iy ino =>
    intro k ks n hk s hs
    obtain ⟨_, w⟩ := s
    obtain ⟨hx, hw⟩ := hs
    cases hx with
    | @cons _ a _ xs _ tail =>
      rw [Finite.cost]
      cases ht : rules.test a
      · apply weaken (localStep (by simp [atCode, dispatch, ht]) (save ino hk ⟨xs, w⟩ ⟨tail, hw⟩))
        omega
      · apply weaken (localStep (by simp [atCode, dispatch, ht]) (save iy hk ⟨xs, w⟩ ⟨tail, hw⟩))
        omega

public theorem bounded (hp : Preserves S Q rel) (f : Finite S rules.dict ws i o)
    (s : Store A W) (hs : StoreOK S Q i s) :
    Bounded S Q rules rel o (f.cost + 1) (.start ws s.stack s.world) := by
  have halt st (h : StoreOK S Q o st) : Bounded S Q rules rel o 1 (atCode [] [] st) := by
    refine advance (n := 0) (fun _ => ⟨_, .done⟩) (fun _ hr => ?_) (fun _ hr => ?_)
    · cases hr; exact h
    · cases hr
  have hb := delivers hp f [] [] 1 halt s hs
  rwa [List.append_nil] at hb

public theorem reaches (hb : Bounded S Q rules rel o n c) (he : Enabled S Q rel) :
    ∃ r, Exec rules rel c r := by
  apply Classical.byContradiction
  intro bad
  have live : ∀ k, ∃ d, Runs rules rel k c (.inr d) := by
    intro k
    induction k with
    | zero => exact ⟨c, .zero⟩
    | succ k ih =>
      obtain ⟨d, hr⟩ := ih
      obtain ⟨r, hs⟩ := Classical.not_not.mp ((hb.1 _ _ hr).2 he)
      cases r with
      | inl r => exact (bad ⟨r, k + 1, hr.append hs.single⟩).elim
      | inr d' => exact ⟨d', hr.append hs.single⟩
  obtain ⟨_, h⟩ := live n
  exact Nat.lt_irrefl n (hb.1 _ _ h).1

variable {M : Machine A N P}

public theorem sufficient (hp : SafePrim S M) (f : Finite S M.dict ws i o) (x : Stack S i) :
    M.run (f.cost + 1) ⟨ws, x.val, []⟩ = some (.ok (f.denote M.test (safeHandler hp) x).val) := by
  let c : Config A N P Unit := .start ws x.val ()
  let n := f.cost + 1
  have hb := bounded (rules := .ofMachine M) (Open.ofMachine_preserves (W := Unit) hp) f
    ⟨x.val, ()⟩ ⟨x.property, trivial⟩
  have eq := (run_ofMachine M c n).1
  cases he : run (.ofMachine M) (pureHandler M) n c with
  | inr d => exact (Nat.lt_irrefl n (hb.1 n d (run_more_iff.mpr he)).1).elim
  | inl r =>
    rw [he] at eq
    exact eq.symm.trans (congrArg some ((f.run_iff hp.models x).mp ⟨n, eq.symm⟩))

end Silmaril.Calculi.Forth.Typed.Proofs
