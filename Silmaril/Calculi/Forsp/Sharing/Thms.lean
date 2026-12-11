module

public import Silmaril.Calculi.Forsp.Sharing.Spec
import Silmaril.Proofs.Calculi.Forsp.Sharing.Images
import Silmaril.Proofs.Calculi.Forsp.Sharing.Refinement

/-! # Observable sharing and fuel-preserving core refinement -/

public section
namespace Silmaril.Calculi.Forsp.Sharing

open Reference (Prim Value State rules)

/-- Sealing fixes the address of every previously issued ticket, even
if the next allocation starts at a different address. -/
theorem Arena.address_seal (a : Arena) (t : Ticket) (base later : Nat)
    (h : t.block ≤ a.bases.size) :
    (a.seal base).address later t = a.address base t :=
  Proofs.sealAddress a t base later h

theorem stackImage_iff {vs : List Value} {ids : List Nat} {bound : Nat} {v : Value} :
    stackImage vs ids bound = some v ↔ StackImage vs ids bound v :=
  Proofs.stackIff

theorem envImage_iff {es : Bindings} {ids : List Nat} {bound : Nat} {v : Value} :
    envImage es ids bound = some v ↔ EnvImage es ids bound v :=
  Proofs.envIff

variable {r : Roots} {st : State} {v : Value}

/-- Extending a stack creates a new head with exactly the old tail. -/
theorem image_push (h : image r .stack st = some v) (pos : 0 < r.limit st) (x : Value) :
    image r.push .stack { st with stack := x :: st.stack } =
      some (.pair x v (r.limit st)) :=
  Proofs.pushImage h pos x

/-- Replacing the top by an identical value still gives the cell a
strictly larger label. The tail retains all of its labels. -/
theorem image_repush {x : Value} {i : Nat}
    (h : image r .stack st = some (.pair x v i)) :
    i < r.limit st ∧ image (r.drop 1).push .stack st = some (.pair x v (r.limit st)) :=
  Proofs.repushImage h

/-- Even rebinding the same name to the same value creates two new cells. -/
theorem image_bind (h : image r .env st = some v) (pos : 0 < r.limit st)
    (k : String) (x : Value) :
    image r.bind .env { st with env := (k, x) :: st.env } =
      some (.pair (.pair (.sym k) x (r.limit st)) v (r.limit st + 1)) :=
  Proofs.bindImage h pos k x

/-- Two successive environment queries share every cell. -/
theorem image_env_env (h : image r .env st = some v)
    (issued : ∀ t ∈ r.env, t.block ≤ r.arena.bases.size) :
    image (r.afterPrim .env st) .env (reflected st v (r.limit st)).2 = some v :=
  Proofs.repeatEnv h issued

/-- The second stack's head and tail both denote the first stack. -/
theorem image_stack_stack (h : image r .stack st = some v)
    (issued : ∀ t ∈ r.stack, t.block ≤ r.arena.bases.size) (pos : 0 < r.limit st) :
    image (r.afterPrim .stack st) .stack (reflected st v (r.limit st)).2 =
      some (.pair v v (r.limit st)) :=
  Proofs.repeatStack h issued pos

theorem handler_sound (r : Roots) (p : Prim) (st : State) :
    Replies p st (handler r p st) :=
  Proofs.reply r p st

/-- Erase only the private roots, retaining all object labels and effects. -/
theorem step_sound (c : Cfg) (r : Roots) : Step rules Replies c (step c r).result :=
  Proofs.stepSound c r

theorem drive_sound (n : Nat) (c : Cfg) (r : Roots) :
    Within rules Replies n c (drive n ⟨.more c, r⟩).result :=
  Proofs.driveSound n c r

theorem run_sound (n : Nat) (body : Value) (input : List Value) :
    Within rules Replies n (Reference.start body input) (run n body input).result :=
  drive_sound n _ _

/-- Exact equality including faults, remaining computation, IDs and fresh
counter when no reflective primitive is invoked within the budget. -/
theorem drive_ordinary (n : Nat) (c : Cfg) (r : Roots) (h : NoReflection n c) :
    (drive n ⟨.more c, r⟩).result = Forsp.run rules Reference.handler n c :=
  Proofs.ordinaryDrive n c r h

theorem run_ordinary (n : Nat) (body : Value) (input : List Value)
    (h : NoReflection n (Reference.start body input)) :
    (run n body input).result = Reference.run n body input :=
  drive_ordinary n _ _ h

/-- Split fuel at any point, including between resolution and invocation. -/
theorem drive_add (n k : Nat) (m : Machine) : drive (n + k) m = drive k (drive n m) :=
  Proofs.driveAdd n k m

/-- The same environment is observable on successive invocations. -/
theorem env_env_eq_print :
    ∃ st, (run 9 (Obj.list [.sym "env", .sym "env", .sym "eq", .sym "print"])).result =
      .done st ∧ st.world.output = [.sym "t"] :=
  ⟨_, rfl, rfl⟩

end Silmaril.Calculi.Forsp.Sharing
