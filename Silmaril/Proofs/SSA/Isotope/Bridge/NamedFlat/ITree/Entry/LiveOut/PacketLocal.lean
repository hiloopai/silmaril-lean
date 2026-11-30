module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Defs

public section

namespace Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal

open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat Silmaril.Isotope.Bridge.NamedFlat.Entry
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal
open Silmaril.SSA.LambdaRTL
open LambdaSSA (FiniteCFG Region)
open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Interaction (Primitive region)
open LambdaSSA.Semantics.Interaction.Typed (AtomValues)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open Silmaril.Isotope.Semantics (encodeValue)

universe u v
variable {κ V K : Type (u + 1)} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{u, v} κ} {I : Interface κ V K}
  {fields : K → List (V × Ty κ)} {source : CFG V K P.Instr}
  {Events : Type u → Type u}

/-- Apply the cyclic versioning and attachment theorems in the shared
weak-tree model, before any typing or handling of replies. -/
theorem observe_versioned_raw {α : Type (u + 1)}
    (instr : Primitive Events P.Instr α) (a : Admission P I fields source)
    (input : V × Nat → Value α) :
    (CFG.Cyclic.runSSA (treeModel instr) a.versioned.source input >>= fun out =>
      pure (FiniteCFG.packedTreeOutput (treeExitNumber I.exits out))) =
      LiveOut.observeRaw instr I.exits (fun k => (fields k).map Prod.fst) source
        (fun r => input (r, 0)) := by
  let m := treeModel instr
  have run := CFG.Cyclic.Versioning.runPacketLocal_commutes m ⟨fun _ _ => rfl⟩
    (CFG.Cyclic.LiveOut.attach (fun k => (fields k).map Prod.fst) source) a.closed input
  rw [a.compiled, ← run, CFG.Cyclic.LiveOut.run_project]
  simp only [LiveOut.observeRaw, bind_map_left]
  rfl

variable [AtomValues κ]

local notation "A" => Region.packedInputType I.context.toList
local notation "C" => AtomValues.carrier (κ := κ)

theorem packed_tree (M : Model (κ := κ) Events P.Instr) (admission : Admission P I fields source)
    (x : Ty.denote C A) (ambient : Env (Sigma C)) :
    region M.raw (extend ambient (encodeValue C A x)) admission.program.code =
      LiveOut.observe M I fields source x := by
  calc
    _ = admission.versioned.observe M x := (SSA.observe_tree M admission.versioned x ambient).symm
    _ = _ := ?_
  change (CFG.Cyclic.runSSA (treeModel M.raw) admission.versioned.source
      (store (fun i => (I.names i, 0)) I.context x) >>= fun out =>
      pure (FiniteCFG.packedTreeOutput (treeExitNumber I.exits out))) = _
  rw [observe_versioned_raw M.raw admission, funext (store_version_zero I.names I.context x)]
  rfl

end Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal
