module

public import Silmaril.SSA.ReturningRecords.Scheduler.Defs

/-! # Choosing between two labels at the same entry

Independent work on Neel Krishnaswami's base λ_lab record equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`.
-/

@[expose] public noncomputable section

namespace SSA.SchedulerRecords
open Ref SSA.Std ReturningRecords.Scheduler
open Silmaril.SSA.AssertionCompleteness (realize)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N

/-- Call the chosen copy of an arrow with the unchanged argument.
The two latest binders are the unit payload and the scheduler bit. -/
def jump (A : sig.Ty) : Reg sig (Bit :: A :: Γ) (.prod (.arr A) (.arr A)) :=
  .case (.var .z) (.app (.fst .stoup) (.var (.s (.s .z))))
    (.app (.snd .stoup) (.var (.s (.s .z))))

/-- Follow the entry projections, then ask the physical scheduler once.
With a supplied reply, bind that constant instead. -/
def route (reply : Option Bool) : (k : sig.LTy) → Lbl sig Γ (.prod k k) k
  | .top => .top
  | .arr A => .lam (match reply with
    | none => .op (S := sig) .ch .unit (jump A)
    | some b => .let_ (bit b) (jump A))
  | .prod a b =>
    .pair (.slet (.pair (.fst (.fst .stoup)) (.fst (.snd .stoup))) (route reply a))
      (.slet (.pair (.snd (.fst .stoup)) (.snd (.snd .stoup))) (route reply b))

/-- Install a pair of refined handlers behind an ordinary caller. -/
def install (p : Bool → RTm I Γ l (.lab k)) (v : Lbl sig Γ (.prod k k) k) : RTm I Γ l (.lab k) :=
  .slet (.pair (p false) (p true)) (realize I v)

/-- The handlers remain in their original data context. The two replies
may select different code, including recursive or ghost programs. -/
def choose (p : Bool → RTm I Γ l (.lab k)) : RTm I Γ l (.lab k) :=
  install p (route none k)

/-- Uniform resolution to each reply leaves its selected handler unchanged. -/
def Stable (p : Bool → RTm I Γ l (.lab k)) : Prop :=
  ∀ b, resolve b (p b) = p b

/-- The same choice in ordinary λ_lab syntax. -/
def scheduled (p : Bool → Lbl sig Γ l k) : Lbl sig Γ l k :=
  .slet (.pair (p false) (p true)) (route none k)

/-- Specialize the continuation of a leading scheduler query. -/
def branch {A : sig.Ty} (r : Reg sig (Bit :: A :: Γ) l) (b : Bool) : Lbl sig Γ l (.arr A) :=
  .lam (r.subst₁ (bit b))

/-- Compare the nominal outcomes of the *original* programs separately
for each uniform scheduler reply on the owned heap, with no added frame. -/
def Replies (M : LTyR I Γ k) (t u : RTm I Γ l (.lab k)) : Prop :=
  ∀ (b : Bool) γ x w, w ∈ M.at γ x →
    (model N).M.out ((resolve b t).den γ x) w = (model N).M.out ((resolve b u).den γ x) w

/-- Each reply selects real four-action heap code. Either both programs
are loop-free or one has a returning run on some admitted heap at each
enabled environment and entry. The side can differ between replies. -/
structure HeapBranches (M : LTyR I Γ k) (p q : Bool → Lbl sig Γ l k) : Prop where
  first : ∀ b, ReturningRecords.HeapProgram (p b)
  second : ∀ b, ReturningRecords.HeapProgram (q b)
  runs : ∀ b, (RecordSaturation.Straight (p b) ∧ RecordSaturation.Straight (q b)) ∨
    ReturningRecords.ReturnsOn (p b) M ∨ ReturningRecords.ReturnsOn (q b) M

end SSA.SchedulerRecords
