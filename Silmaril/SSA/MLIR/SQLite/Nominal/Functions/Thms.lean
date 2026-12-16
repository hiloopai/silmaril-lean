module

public import Silmaril.SSA.MLIR.SQLite.Nominal.Functions.Defs
public import Silmaril.SSA.MLIR.SQLite.Nominal.Locals.Thms
import Silmaril.Proofs.SSA.MLIR.SQLite.Nominal.Functions.Project

/-! Project every binding and edge while retaining all checked effects. -/

public section
namespace Silmaril.MLIR.SQLite.Nominal.Functions

open Silmaril.SSA.SimpleProfiles.Nominal (Schema Kind Op)
open Silmaril.SSA.SQLite.CallsABI.Nominal (View void_decl void_env)
open Arith (Width)

variable {s : Schema} {k : Kind} {L : List Width → Type} {Γ Δ : List Width}
variable {ts out : Scope} {predicates : Bool}

theorem prototype_bits (op : Op s k) : (prototype op).erase = op.bits := by
  cases op <;> rfl

/-- The function's own ABI and all admissible callees survive projection. -/
theorem abi_project (s : Schema) :
    s.spec.voidPtr.self.erase = s.spec.self.erase ∧ s.spec.voidPtr.eraseEnv = s.spec.eraseEnv :=
  ⟨void_decl _, void_env _⟩

theorem atoms_project (ts : Sorts) : atoms .voidPtr ts = projectScope (atoms .typed ts) :=
  Proofs.atoms_project ts

theorem body_project (b : Body (s.opaque k) Γ Δ) (ok : bodyOK predicates .typed ts out b) :
    bodyOK predicates .voidPtr (projectScope ts) (projectScope out) b :=
  Proofs.body_project b ok

theorem block_project {params : Tags L} {b : CF.Ordered.Block (Body (s.opaque k)) L Γ (outputs s)}
    (ok : BlockOK predicates .typed params ts out b) :
    BlockOK predicates .voidPtr (projectTags params) (projectScope ts) (projectScope out) b :=
  Proofs.block_project ok

/-- Proof-producing rewrite for a whole function. Code stays in the
native width representation with the original operations. All local
annotations and all typing obligations change to the projected view. -/
@[expose] def Function.voidPtr (f : Function s k predicates .typed L) :
    Function s k predicates .voidPtr L where
  wellFormed := f.wellFormed
  code := f.code
  params := projectTags f.params
  entryOut := projectScope f.entryOut
  blockOut := projectTags f.blockOut
  entry := by rw [atoms_project]; exact block_project f.entry
  blocks l := by
    simpa only [atoms_project, projectTags, projectScope, List.map_append] using
      block_project (f.blocks l)

/-- Equality includes every metadata-bearing request and reply continuation,
even when execution exhausts fuel. -/
theorem Function.run_project (f : Function s k predicates .typed L) (fuel : Nat)
    (env : Arith.Env (inputs s)) :
    run f.voidPtr.code fuel env = run f.code fuel env := rfl

end Silmaril.MLIR.SQLite.Nominal.Functions
