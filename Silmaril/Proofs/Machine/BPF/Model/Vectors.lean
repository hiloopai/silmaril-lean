module

public import Silmaril.Machine.BPF.Model.Thms

/-! Closed, kernel-checked model fixtures. No bytecode or kernel interface is used. -/

@[expose] public section

namespace Silmaril.Machine.BPF.Model.Vectors

/-! One 64-bit atomic fetch-add per thread, followed by return of the old value. -/

def fetch : VM Unit (Option UInt64) Unit UInt64 UInt64 Empty where
  supported _ := True
  next _ s := match s with
    | none => .request () some
    | some v => .stop (.returned v)

def cell : Env UInt64 Unit UInt64 :=
  fun w _ a w' => a = w ∧ w' = w + 1

theorem fetch_wrap :
    (fetch.single cell ()).Runs (none, 0xffffffffffffffff)
      (.finite [some ((), 0xffffffffffffffff)] (.returned (0xffffffffffffffff, 0))) := by
  refine ⟨(some 0xffffffffffffffff, 0), .cons ?_ (.nil _), .returned _, rfl, rfl⟩
  exact ⟨_, ⟨rfl, by decide⟩, rfl, rfl⟩

def pairStart : (Bool → Option UInt64) × UInt64 := (fun _ => none, 7)

def afterFirst (first : Bool) : (Bool → Option UInt64) × UInt64 :=
  (fun j => if j = first then some 7 else none, 8)

def values (first j : Bool) : UInt64 := if j = first then 7 else 8

theorem two_orders (first : Bool) :
    (fetch.concurrent cell (fun _ : Bool => ())).Runs pairStart
      (.finite [(first, some ((), 7)), (!first, some ((), 8))] (.returned (values first, 9))) := by
  refine ⟨(fun j => some (values first j), 9),
    .cons (t := afterFirst first) ?_ (.cons ?_ (.nil _)), rfl, fun _ => rfl⟩
  · refine ⟨?_, ?_⟩
    · cases first <;> exact ⟨7, ⟨rfl, rfl⟩, rfl, rfl⟩
    · intro j hj; simp [afterFirst, pairStart, hj]
  · refine ⟨?_, ?_⟩
    · cases first <;> exact ⟨8, ⟨rfl, rfl⟩, rfl, rfl⟩
    · intro j hj; cases j <;> cases first <;> simp_all [values, afterFirst]

theorem orders_differ : values true true ≠ values false true := by decide

theorem stale_read_impossible (y : (Bool → Option UInt64) × UInt64) :
    ¬ (fetch.concurrent cell (fun _ : Bool => ())).step
      (afterFirst true) (false, some ((), 7)) y := by
  rintro ⟨⟨a, ⟨ha, _⟩, he, _⟩, _⟩
  simp [afterFirst] at ha
  simp [ha] at he

/-! A synthetic precondition on a reply. A negative answer violates the
precondition of this toy program. This is not a Linux helper contract. -/

def checkReply : VM Bool (Option Bool) Unit Bool UInt64 Unit where
  supported p := p = true
  next _ s := match s with
    | none => .request () some
    | some true => .stop (.returned 42)
    | some false => .stop .ub

def happy : Env Unit Unit Bool := fun _ _ a _ => a = true
def full : Env Unit Unit Bool := fun _ _ _ _ => True
def start (_ : Bool) (_ : Unit) (s : Option Bool × Unit) : Prop := s = (none, ())

theorem restricted : (checkReply.profile happy start).Refines (checkReply.profile full start) :=
  checkReply.happy_refines (fun _ _ _ _ _ => trivial) start

theorem happy_return : (checkReply.profile happy start).allows true ()
    (.finite [some ((), true)] (.returned (42, ()))) :=
  ⟨rfl, _, rfl, (some true, ()), .cons ⟨true, rfl, rfl, rfl⟩ (.nil _), .returned 42, rfl, rfl⟩

theorem full_ub : (checkReply.profile full start).allows true ()
    (.finite [some ((), false)] .ub) :=
  ⟨rfl, _, rfl, (some false, ()), .cons ⟨false, trivial, rfl, rfl⟩ (.nil _), .ub, rfl, rfl⟩

theorem happy_sound : Profile.Sound (fun p => p = true) (checkReply.profile happy start) := by
  rintro _ rfl
  refine ⟨rfl, denote_safe (fun s => s.1 ≠ some false) ?_ ?_ ?_⟩
  · rintro _ _ rfl; decide
  · rintro ⟨_ | (_ | _), _⟩ e t _ he
    · obtain ⟨a, ha, _, ht⟩ := he
      change a = true at ha
      rw [ht, ha]
      decide
    · exact he.elim
    · exact he.elim
  · rintro ⟨_ | (_ | _), _⟩ hs ⟨o, ho, hr⟩
    · cases ho
    · exact hs rfl
    · cases ho; cases hr

theorem full_unsafe : ¬ (checkReply.profile full start).Safe true :=
  fun h => h () _ full_ub trivial

theorem outside_support (r) : ¬ (checkReply.profile full start).allows false () r :=
  fun h => Bool.noConfusion h.1

/-! UB erasure admits an infinite continuation but preserves the first reply. -/

def prefixUB (r : Run Bool Unit Unit) : Prop := r = .finite [false] .ub

theorem erases_to_infinite : Erased prefixUB (.diverges (fun _ => false)) := by
  refine ⟨id, .inr ⟨[false], rfl, ?_⟩⟩
  intro i hi
  have : i = 0 := by simpa using hi
  subst i
  rfl

theorem cannot_change_prefix : ¬ Erased prefixUB (.finite [true] (.faulted ())) := by
  rintro ⟨_, he | ⟨xs, hu, hp⟩⟩
  · cases he
  · cases hu
    obtain ⟨_, he⟩ := hp
    cases he

/-! Silent divergence is witnessed by an infinite execution. -/

def loop : VM Unit Unit Unit Bool UInt64 Empty := ⟨fun _ => True, fun _ _ => .internal ()⟩

theorem spins : (loop.single happy ()).Runs ((), ()) (.diverges (fun _ => none)) :=
  ⟨fun _ => ((), ()), rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem embedded_spins :
    (loop.concurrent happy (fun _ : Unit => ())).Runs (singleton ((), ()))
      (.diverges (fun _ => ((), none))) :=
  (loop.embed happy ()).runs spins

/-! Two incompatible total constant specifications at the return-value observation. -/

def constant (v : Bool) : Profile Unit Unit Bool where
  supported _ := True
  allows _ _ b := b = v
  within _ := trivial

theorem constants_inhabited (v) : (constant v).NonemptyOn () := fun _ => ⟨v, rfl⟩

theorem incompatible (m : Profile Unit Unit Bool)
    (h : m.Refines (constant true)) (k : m.Refines (constant false)) : ¬ m.NonemptyOn () :=
  Profile.no_nonempty_lower_bound h k trivial trivial ()
    (fun _ ht hf => Bool.noConfusion (ht.symm.trans hf))

end Silmaril.Machine.BPF.Model.Vectors
