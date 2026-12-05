module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.LiveOut.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable

/-! # Writable registers: the actual mutable RTL run through register versioning

**Existing state threading.** `CFG.Cyclic.Versioning.compile` already
threads every syntactically read register through the packets of internal
jumps. Each block unpacks the incoming packet, reads every register at its
current version, and installs a new version at each write. External exits
keep their payload. `Versioning.run_commutes` equates the mutable run with
the generated lexical table's run in any lawful Elgot monad, so it holds in
the weak ITree model and does not depend on termination. `NamedFlat.compile`
elaborates the generated table, with the version-zero inputs named by
`names`.

**The bridge** (`mutable_run_tree`). The actual mutable RTL run is the
elaborated region's run at any environment that holds the initial store at
the input names. A writable register:
- is initialized from the RTL store, as one of the input names;
- is carried along every internal jump in the packet, rather than being reset
  between blocks;
- is read at its current version, and is rewritten once per assignment.

Nothing requires a register to be read-only. Registers are names, so there
is no aliasing.

**What the interface exposes at returns.**
- `mutable_run_tree`: `obs` keeps the exit label and payload and drops the
  final store. The writable register is internal, as in #8202.
- `mutable_run_tree_liveOut`: to make registers observable,
  `LiveOut.attach fields` reads the chosen registers into each exit payload.
  The attached table's elaboration runs the original mutable table and
  projects its actual final store (`LiveOut.run_project`).

**Not covered.**
- The compiled-validity iff. The versioned rows unpack packets before their
  request and branch, so they are not in #8177/#8202's certified forms; new
  source certificates are needed.
- General aliasing.
- Arbitrary graph extraction.
- Native RTL refinement.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (Primitive region)

universe u v

variable {E : Type u → Type u} {F : Type v} {V K α : Type (u + 1)} {n : Nat} [DecidableEq V] [DecidableEq K]

/-- **The actual mutable run is the versioned elaboration's run.** -/
theorem mutable_run_tree (instr : Primitive E F α) (source : CFG V K F) (exits : List K) (names : Fin n → V)
    {target : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}
    (accepted : compile source exits names = some target)
    (store : V → Value α) (env : Env α) (inputs : ∀ i : Fin n, env i.val = store (names i)) :
    (CFG.Cyclic.run (treeModel instr) source store >>= fun t => pure (treeExitNumber exits (obs t))) =
      region instr env target.erase :=
  mutable_run_tree_proof instr source exits names accepted store env inputs

/-- **Observable registers at returns**, through `LiveOut.attach`. -/
theorem mutable_run_tree_liveOut (instr : Primitive E F α) (source : CFG V K F) (fields : K → List V)
    (exits : List K) (names : Fin n → V)
    {target : LambdaSSA.FiniteCFG F
      (CFG.Cyclic.Versioning.compile (CFG.Cyclic.LiveOut.attach fields source)).blocks.length exits.length n}
    (accepted : compile (CFG.Cyclic.LiveOut.attach fields source) exits names = some target)
    (store : V → Value α) (env : Env α) (inputs : ∀ i : Fin n, env i.val = store (names i)) :
    (CFG.Cyclic.run (treeModel instr) source store >>= fun t =>
        pure (treeExitNumber exits (obs (CFG.Cyclic.LiveOut.project (treeModel instr) fields t)))) =
      region instr env target.erase :=
  mutable_run_tree_liveOut_proof instr source fields exits names accepted store env inputs

end Silmaril.Isotope.Bridge.NamedFlat
