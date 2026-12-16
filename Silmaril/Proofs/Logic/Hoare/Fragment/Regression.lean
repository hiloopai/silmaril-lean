module
import Silmaril.Logic.Hoare.Fragment.Thms

open Silmaril.Logic.Hoare.Typed Silmaril.Logic.Hoare.Fragment

namespace Example

inductive Port where | entry | block
inductive Label where | jump | ret

abbrev State : Port → Type
  | .entry => Nat
  | .block => Bool

abbrev dest : Label → Port
  | .jump => .block
  | .ret => .entry

abbrev Args (l : Label) := State (dest l)

abbrev E := Sigma Args
abbrev P := Kernel.program State E
abbrev M := Kernel.semantics State E

def checkZero : P.Code .entry .block := Kernel.next (fun n => decide (n = 0))
def jump : P.Code .block .entry := Kernel.leave (fun b => ⟨.jump, b⟩)
def ret : P.Code .entry .block := Kernel.leave (fun n => ⟨.ret, n⟩)

def mid : M.Post .entry .block := fun (n : Nat) => {Sum.inl (decide (n = 0))}
def sent : M.Post .block .entry := fun (b : Bool) => {Sum.inr ⟨.jump, b⟩}
def post : M.Post .entry .entry := fun (n : Nat) => {Sum.inr ⟨.jump, decide (n = 0)⟩}

example : TotalCorrectness M.logic Set.univ (Algebra.seq checkZero jump) post := by
  have ha : TotalCorrectness M.logic Set.univ checkZero mid :=
    (Kernel.total_next _ _ _).2 (fun _ _ => rfl)
  have hb : TotalCorrectness M.logic Set.univ jump sent :=
    (Kernel.total_leave _ _ _).2 (fun _ _ => rfl)
  refine Rules.total_seq ha hb ?_
  refine ⟨fun _ => Set.mem_univ _, ?_, ?_⟩
  · intro x y z h h'
    cases Sum.inl.inj h
    exact h'
  · intro x e h
    cases h

example : TotalCorrectness M.logic Set.univ (Algebra.seq ret jump)
    (fun n => {Sum.inr ⟨.ret, n⟩}) :=
  (Kernel.total_leave_seq _ _ _ _).2 (fun _ _ => rfl)

example : ¬ PartialCorrectness M.logic Set.univ
    (Algebra.seq ret (Kernel.next (j := Port.entry) (fun _ => 0)))
    (fun _ => Set.range Sum.inl) :=
  (Kernel.wrong_exit (S := State) (E := E) (i := Port.entry) (j := Port.block)
    (k := Port.entry) 7 (fun n => ⟨.ret, n⟩) (fun _ => 0)).2.2

def loop : P.Code .block .entry := ⟨fun _ => .spin⟩

example : TotalCorrectness M.logic Set.univ (Algebra.seq ret loop)
    (fun n => {Sum.inr ⟨.ret, n⟩}) :=
  (Kernel.total_leave_seq _ _ _ _).2 (fun _ _ => rfl)

example : ¬ TotalCorrectness M.logic Set.univ (Algebra.seq checkZero loop) (fun _ => Set.univ) := by
  intro h
  have e := (M.must_seq_iff checkZero loop _).1 h.must
  have h' := e.2 (0 : Nat) (Set.mem_univ _) true (Silmaril.Elgot.Nondet.mem_pure _)
  exact (Behavior.all_spin _ _ _).1 h'

def reroute : ∀ e, Args e → Behavior Nat
  | .ret, n => .done n
  | .jump, b => .done (if b then 1 else 0)

example (x : Nat) : (ret.run x).bindExit (fun _ => Behavior.trap) reroute = .done x :=
  Behavior.done_bind _ _

example : PartialCorrectness (logicFor P M) Set.univ checkZero (fun _ => Set.univ) :=
  ((Kernel.total_next (E := E) Set.univ _ mid).2 (fun _ _ => rfl)).toPartial.conseq
    le_rfl (fun _ _ _ => Set.mem_univ _)

example : wp M.logic (Algebra.seq checkZero jump) post =
    wp M.logic checkZero (M.before jump False False post) :=
  M.wp_seq _ _ _

example : TotalCorrectness (quotientLogic M.logic) Set.univ (ofCode ret)
    (fun n => {Sum.inr ⟨.ret, n⟩}) :=
  (total_ofCode M.logic _ _ _).mpr ((Kernel.total_leave _ _ _).2 (fun _ _ => rfl))

open CategoryTheory

example {X Y Z W : Boundary P} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) :
    (a ≫ b) ≫ c = a ≫ (b ≫ c) := Category.assoc _ _ _

/-- A maximal successful exit and a nonprogress path coexist. -/
def both : Behavior Nat :=
  ⟨⟨fun z => z = none ∨ z = some (.returned 7)⟩, none, .inl rfl⟩

example : both.liberal (· = 7) ∧ ¬ both.progress := by
  refine ⟨?_, fun h => h none (.inl rfl)⟩
  intro z hz
  rcases hz with rfl | h
  · trivial
  · cases h
    rfl

example : ¬ (Behavior.trap (X := Nat)).liberal (fun _ => True) :=
  fun h => (Behavior.all_trap _ _ _).mp h

def handlers : (l : Label) → Kernel State E (dest l) .entry
  | .jump => Kernel.next (fun b => if b then 1 else 0)
  | .ret => Kernel.forward dest .ret

def fallback : P.Code .entry .entry := ⟨fun _ => .spin⟩

example : TotalCorrectness M.logic Set.univ (Kernel.link dest jump fallback handlers)
    (fun (b : Bool) => {Sum.inl (if b then (1 : Nat) else 0)}) := by
  apply (Kernel.total_link_iff dest jump fallback handlers _ _).2
  apply (Kernel.total_leave _ _ _).2
  intro b _
  exact (Behavior.all_done _ _ _ _).2 rfl

example (n : Nat) :
    (Kernel.link dest ret jump handlers).run n = Behavior.done (.inr ⟨.ret, n⟩) :=
  Kernel.link_exit dest ret jump handlers n .ret n rfl

example : Kernel.link dest checkZero jump (Kernel.forward dest) = Algebra.seq checkZero jump :=
  Kernel.link_forward _ _ _

example (q : M.Post .block .entry) :
    wlp M.logic (Kernel.link dest jump fallback handlers) q =
      wlp M.logic jump (Kernel.beforeLink dest fallback handlers False True q) :=
  Kernel.wlp_link _ _ _ _ _

example :
    Kernel.link dest (Kernel.link dest checkZero jump handlers) fallback handlers =
      Kernel.link dest checkZero (Kernel.link dest jump fallback handlers)
        (fun l => Kernel.link dest (handlers l) fallback handlers) :=
  Kernel.link_assoc _ _ _ _ _ _ _

end Example
