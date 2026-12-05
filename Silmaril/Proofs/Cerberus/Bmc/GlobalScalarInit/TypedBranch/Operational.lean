module

public import Silmaril.Cerberus.Mem.InitializedInt.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Operational.Defs

@[expose] public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch

open Silmaril.Cerberus Core Core.Dynamics
open Mem.Concrete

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
          (.annotations [⟨some token, [], true, addr, 4⟩] :: .excluded token :: tail) := by
  let tags : Mem.Concrete.Tags := ⟨program.tagDefs, m.enumTypes⟩
  obtain ⟨written, result, held⟩ :=
    InitializedInt.store tags ann m id addr value initialized.aligned initialized.live fits
  have access := initialized.access tags ann
  refine ⟨written, held, ?_⟩
  simp [request, requestAux, awaitsScheduling, memoryRequest, toMemory, objectMemory,
    Mem.Concrete.intType, Dynamics.intType, Mem.Concrete.unatomic, tags] at result access ⊢
  simp [result, access]

/-- The actual Raw load request uses the supplied memory, with the registered
signed-int bytes and allocated pointer. Its only memory update is `lastUsed`. -/
theorem loadReady (program : Program) (labels : Labels)
    {m : Mem.Concrete.State} {id addr value : Int}
    (ann : List Annot) (k : List Frame) (initialized : InitializedInt.Holds m id addr value) :
    request program labels ⟨.apply (.memory .load) [.ctype (Mem.Concrete.intType ann),
        .object (.pointer (.allocated id addr))], k, m⟩ =
      .memory "Load" {m with lastUsed := some id} (.value (.loaded (.specified (.integer value))))
        (.annotations [⟨k.findSome? (fun | .excluded token => some token | _ => none), [], false, addr, 4⟩] :: k) := by
  let tags : Mem.Concrete.Tags := ⟨program.tagDefs, m.enumTypes⟩
  have read := initialized.load tags ann
  have access := initialized.access tags ann
  simp [request, requestAux, awaitsScheduling, memoryRequest, tags] at read access ⊢
  rw [read, access]
  rfl

theorem branchReady (program : Program) (labels : Labels) (m : Mem.Concrete.State)
    (taken : Bool) (yes no : EE) (env : Env) (tail : List Frame) :
    request program labels ⟨.value (if taken then .true else .false), .effectIf yes no env :: tail, m⟩ =
      .next (.effectExpr (if taken then yes else no) env) tail := by
  cases taken <;> simp [request, requestAux, awaitsScheduling]

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch
