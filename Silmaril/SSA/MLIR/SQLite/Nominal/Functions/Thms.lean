module

public import Silmaril.SSA.MLIR.SQLite.Nominal.Functions.Defs
public import Silmaril.SSA.MLIR.SQLite.Nominal.Locals.Thms
import Silmaril.Proofs.SSA.MLIR.SQLite.Nominal.Functions.Project
import Silmaril.Proofs.SSA.MLIR.SQLite.Nominal.Functions.Rewrite

/-! Project every binding and edge while retaining all checked effects. -/

public section
namespace Silmaril.MLIR.SQLite.Nominal.Functions

open Silmaril.SSA.SimpleProfiles.Nominal (Schema Kind Op)
open Silmaril.SSA.SQLite.CallsABI.Nominal (LocalTy View void_decl void_env)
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

/-- All bindings, including dead locals, fit the same type table as the ABI slots. -/
theorem bindings_allowed {v : View} (b : Body (s.opaque k) Γ Δ)
    (ok : bodyOK predicates v ts out b) :
    ∀ t ∈ bindings v b, { s.locals with allowI1 := predicates }.allows v t :=
  Proofs.bindings_allowed b ok

theorem SourceFits.allows {s predicates d v} (ok : SourceFits s predicates d v)
    (t : LocalTy) (ht : { s.locals with allowI1 := predicates }.allows v t) : d.allows v t :=
  Proofs.allows ok t ht

/-- Every intermediate MLIR result in the block belongs to the source
dialect, even if no terminator uses it. -/
theorem SourceFits.bindings {s k predicates d v Γ Δ ts out} (ok : SourceFits s predicates d v)
    (b : MLIR.SQLite.Body (s.opaque k) Γ Δ) (admitted : bodyOK predicates v ts out b) :
    ∀ t ∈ bindings v b, d.allows v t :=
  fun t ht => ok.allows t (bindings_allowed b admitted t ht)

theorem bindings_project (b : Body (s.opaque k) Γ Δ) :
    bindings .voidPtr b = projectScope (bindings .typed b) :=
  Proofs.bindings_project b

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

/-- Specialization keeps the entry well typed and all other blocks unchanged. -/
theorem Function.specialize_ok {v : View} (f : Function s k predicates v L)
    (x : Arith.Env (inputs s)) :
    BlockOK predicates v f.params (atoms v s.spec.self.sig.params) f.entryOut
      (specialize f.code x).entry ∧
    (∀ {args} (l : L args), (specialize f.code x).block l = f.code.block l) :=
  Proofs.specialize_ok f x

/-- Specialize the entry at one input, retaining the function's typing proofs. -/
@[expose] def Function.specialize {v : View} (f : Function s k predicates v L)
    (x : Arith.Env (inputs s)) : Function s k predicates v L :=
  { f with
    code := SQLite.specialize f.code x
    entry := (f.specialize_ok x).1
    blocks l := by rw [(f.specialize_ok x).2 l]; exact f.blocks l }

/-- Valid at the specialization input, at every fuel, in either view. -/
theorem Function.specialize_run {v : View} (f : Function s k predicates v L)
    (x : Arith.Env (inputs s)) (fuel : Nat) :
    run (f.specialize x).code fuel x = run f.code fuel x :=
  SQLite.specialize_run f.code x fuel

theorem Function.specialize_project (f : Function s k predicates .typed L)
    (x : Arith.Env (inputs s)) :
    (f.specialize x).voidPtr = f.voidPtr.specialize x := rfl

end Silmaril.MLIR.SQLite.Nominal.Functions
