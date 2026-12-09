module

public import Silmaril.Machine.BPF.Semantics.Thms

/-! Executable and relational checks on decoded Classic and Extended instructions. -/

@[expose] public section

namespace Silmaril.Machine.BPF.Semantics.Vectors

open Model

/-! A packet drop is a defined halt. An unwritten scratch slot is UB. -/

def readByte : Classic.Program := #[.loadAbs .b 0, .retA]
def scratch : Classic.Program := #[.loadMem .a 0, .retA]
def filters := classicProfile (fun _ => True) (id : Classic.Env → Classic.Env)

theorem packet : ∃ es, filters.allows readByte { packet := #[25] }
    (.finite es (.returned (.ret 25))) :=
  classic_eval.mpr ⟨trivial, by decide +kernel⟩

theorem drop : ∃ es, filters.allows readByte {} (.finite es (.returned (.drop .packet))) :=
  classic_eval.mpr ⟨trivial, by decide +kernel⟩

theorem unwritten : ∃ es, filters.allows scratch {} (.finite es .ub) :=
  classic_eval.mpr ⟨trivial, by decide +kernel⟩

theorem checked : safePrograms filters readByte :=
  classic_verify_sound (fun _ _ => trivial) readByte (by decide +kernel)

/-! One synthetic helper, with a successful return or an external precondition failure. -/

abbrev Prog := Extended.Program Unit Empty
abbrev Oracle := Extended.Oracle Unit Empty Unit
abbrev Env := Extended.Environment Unit Empty Unit

def call : Prog := [.helper (), .core .exit]
def initial (_ : Unit) : Extended.State Unit := Extended.initial { shared := () }

def success : Oracle := fun q => .returned 42 q.world
def failure : Oracle := fun _ => .fail (.ub .external)
def happy : Env := fun q a => a = success q
def full : Env := fun q a => happy q a ∨ a = failure q
def calls (env : Env) := extendedProfile (· = call) {} env initial

theorem inclusion : (calls happy).Refines (calls full) :=
  extended_refines (fun _ _ h => .inl h)

theorem happy_return : ∃ es, (calls happy).allows call ()
    (.finite es (.returned (42, (initial ()).world))) := by
  refine extended_finite.mpr ⟨rfl, 2, fun _ => success, .exit 42,
    (Extended.run {} call (fun _ => success) 2 (initial ())).state, ?_, rfl, rfl⟩
  exact Extended.follows_of_allowed _ (fun _ _ => rfl)

theorem full_ub : ∃ es, (calls full).allows call () (.finite es .ub) := by
  refine extended_finite.mpr ⟨rfl, 1, fun _ => failure, .fault (.ub .external), initial (), ?_, rfl, rfl⟩
  exact Extended.follows_of_allowed _ (fun _ _ => .inr rfl)

theorem full_unsafe : ¬ safePrograms (calls full) call :=
  fun h => ((safe_iff _ _).mp h).2 () full_ub

theorem happy_safe : safePrograms (calls happy) call := by
  refine (extended_safe_iff _ _ _ _ _).2 ⟨rfl, ?_⟩
  intro i n d hd f t he
  cases n with
  | zero => cases he
  | succ n =>
    let q : Extended.Request Unit Empty Unit := Extended.request (.inl ()) (initial i)
    have ha : d 0 q = success q := hd.1
    have edge : Extended.step {} call (d 0) (initial i) =
        Extended.resume (initial i) (success q) := congrArg (Extended.resume (initial i)) ha
    rw [Extended.run, edge] at he
    cases n <;> cases he

/-- Writing the read-only frame pointer is classified as rejection. -/
theorem rejected :
    ∃ es, (extendedProfile (fun _ => True) {} happy initial).allows
      [.core (.alu .w64 .mov 10 (.imm 1))] () (.finite es (.faulted (.register 10))) :=
  extended_finite.mpr ⟨trivial, 1, fun _ => success, .fault (.rejected (.register 10)),
    initial (), Extended.follows_of_allowed _ (fun _ _ => rfl), rfl, rfl⟩

theorem jumps_forever :
    ∃ es, (extendedProfile (fun _ => True) {} happy initial).allows
      [.core (.ja (-1))] () (.diverges es) :=
  extended_diverges.mpr ⟨trivial, fun _ => initial (), rfl, fun _ => rfl⟩

/-! Both threads add one to a shared word via R1 and return its old value in R0. -/

def counter (_ : Bool) : Prog :=
  [.core (.alu .w64 .mov 0 (.imm 1)), .core (.atomic .w32 (.add true) 1 0 0), .core .exit]

def start (_ : Unit) : Threads Bool Unit :=
  let mem : Extended.Memory := fun i =>
    if i = 0 then .rw 7 else if i < 4 then .rw 0 else .unmapped
  let s := Extended.initial { shared := (), memory := mem }
  (fun _ => .next s, s.world)

def order (j : Bool) := [true, false, j, !j, true, false]
def exec (j : Bool) := schedule {} counter success (order j) (start ())
def result (j : Bool) := (exec j).getD ([], start ())
def values (first j : Bool) : Extended.Word := if first = j then 7 else 8

theorem schedules_run (j : Bool) : exec j = some (result j) := by
  cases j <;> rfl

theorem final_cell (j : Bool) : (result j).2.2.memory.load .little true .w 0 = .ok 9 := by
  cases j <;> rfl

theorem two_orders (j : Bool) :
    (sharedProfile (fun p => p = counter true) {} happy start).allows counter ()
      (.finite (result j).1 (.returned (values j, (result j).2.2))) := by
  refine schedule_allows (env := happy) (support := fun p => p = counter true)
    (ps := counter) (d := success) (fun _ => rfl) (fun _ => rfl) (schedules_run j) ?_
  refine ⟨rfl, ?_⟩
  intro k
  cases j <;> cases k <;> rfl

theorem orders_differ : values true true ≠ values false true := by decide

end Silmaril.Machine.BPF.Semantics.Vectors
