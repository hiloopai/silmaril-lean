module

public import Silmaril.Cerberus.Mem.InitializedInt.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Operational.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Operational

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch

open Silmaril.Cerberus Core Core.Dynamics
open Mem.Concrete

/-- The erased body has the same four effect sites, including the untaken
alternative. This is static correspondence, not a theorem about a trace. -/
theorem Erased.sourceSites {c : Capture} (e : Erased c) :
    sites 128 [] e.body = some [(c.reader.guardPath, .pos, .load .na),
      (c.reader.yesPath, .neg, .store .na), (c.reader.noPath, .neg, .store .na),
      (c.reader.resultPath, .pos, .load .na)] :=
  e.sites_eq.trans c.reader.sites_eq

/-- At the lifted negative store's primitive application, `excluded` records
which lifted action supplied the access. Its successful Raw request really
writes the typed slot and establishes the footprint consumed by the next load.
This lemma starts at the ready action: it does not prove how it was reached. -/
theorem negativeStoreReady (program : Program) (labels : Labels)
    {m : Mem.Concrete.State} {id addr old value : Int}
    (ann : List Annot) (token : Nat) (tail : List Frame)
    (initialized : InitializedInt.Holds m id addr old) (fits : IntRange value) :
    ∃ written, InitializedInt.Holds written id addr value ∧
      request program labels ⟨.apply (.memory .store) [.ctype (intType ann),
          .object (.pointer (.allocated id addr)), .loaded (.specified (.integer value))],
          .excluded token :: tail, m⟩ =
        .memory "Store" written (.value .unit)
          (.annotations [⟨some token, [], true, addr, 4⟩] :: .excluded token :: tail) :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.negativeStoreReady program labels ann token tail initialized fits

/-- The actual Raw load request uses the supplied memory, with the registered
signed-int bytes and allocated pointer. Its only memory update is `lastUsed`. -/
theorem loadReady (program : Program) (labels : Labels)
    {m : Mem.Concrete.State} {id addr value : Int}
    (ann : List Annot) (k : List Frame) (initialized : InitializedInt.Holds m id addr value) :
    request program labels ⟨.apply (.memory .load) [.ctype (Mem.Concrete.intType ann),
        .object (.pointer (.allocated id addr))], k, m⟩ =
      .memory "Load" {m with lastUsed := some id} (.value (.loaded (.specified (.integer value))))
        (.annotations [⟨k.findSome? (fun | .excluded token => some token | _ => none), [], false, addr, 4⟩] :: k) :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.loadReady program labels ann k initialized

/-- Once the actual `effectIf` has its Boolean value, Raw selects only that
continuation. This does not compute the Boolean from the guard load. -/
theorem branchReady (program : Program) (labels : Labels) (m : Mem.Concrete.State)
    (taken : Bool) (yes no : EE) (env : Env) (tail : List Frame) :
    request program labels ⟨.value (if taken then .true else .false), .effectIf yes no env :: tail, m⟩ =
      .next (.effectExpr (if taken then yes else no) env) tail :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.branchReady program labels m taken yes no env tail

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch
