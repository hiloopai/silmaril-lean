module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Execution.Thms
import Silmaril.Compiler.Core.Verified.StrongSequence.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Return.Thms
import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Thms
import Silmaril.Cerberus.Core.MemoryTrace.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain

open Core Core.Dynamics Core.MemoryTrace Core.MemoryTrace.IntSlot Guard
open Silmaril.Compile.Core.Verified.ConvInt

variable {p : TypedProfile.FileProjection} {loc : Loc} {marker : Option Nat} {ci : Sym}
  {source : Body} {raw : EE} {budget : Nat} {rows : List SourceRow}
  {file : Program} {labels : Labels} {id addr : Int}

private theorem matched {pat : Pattern Sym} (discard : discardUnit pat = true) : matchPattern pat .unit = some [] := by
  unfold discardUnit at discard
  split at discard
  · simp_all [matchPattern]
  · contradiction

theorem executeStoresProof (c : Spine p loc marker ci source raw budget rows) (env : Env) (k : List Frame)
    (lookup : env.lookup p.global.name = some (.object (.pointer (.allocated id addr))))
    {m : Mem.Concrete.State} {old : Int} (init : Mem.Concrete.InitializedInt.Holds m id addr old) :
    ∃ mid, Local file labels false ⟨.effectExpr raw env,k,m⟩ (List.replicate c.stores.length "Store")
      ⟨.effectExpr c.readerRaw env,k,mid⟩ ∧ Mem.Concrete.InitializedInt.Holds mid id addr (c.last old) := by
  induction c generalizing m old with
  | ending _ => exact ⟨m,.refl,init⟩
  | @store lhs rhs rawL rawR budget rows ann pat value discard operand left _ _ _ _ _ tail ih =>
    obtain ⟨wrote,_,step,held⟩ := typedStoreLink (file := file) (labels := labels)
      (k := .strongBind pat rawR env :: k) operand left lookup init
    obtain ⟨mid,rest,endSlot⟩ := ih held
    have enter := Silmaril.Compile.Core.Verified.StrongSequence.enter (file := file) (labels := labels)
      (env := env) (k := k) (m := m) ann pat rawL rawR
    have resume := Silmaril.Compile.Core.Verified.StrongSequence.resume (file := file) (labels := labels)
      (env := env) (k := k) (r := rawR) (m := wrote) (matched discard)
    refine ⟨mid,?_,endSlot⟩
    simpa [Spine.stores,Spine.readerRaw,List.replicate_succ,Op.label] using enter.trans (step.local.trans (resume.trans rest))

private theorem fitsArm {ctx : ReaderContext} {e : Erased ctx} (checked : CheckedReader e) (b : Bool) :
    IsInt (checked.armsFor b).arm.literal := by
  cases b
  · exact checked.noFits
  · exact checked.yesFits

theorem completeProof {fuel : Nat} (q : Selected p fuel) (base : Env) {m : Mem.Concrete.State} {old : Int}
    (init : Mem.Concrete.InitializedInt.Holds m id addr old)
    (integerRuntime : isConvInt file q.body.spine.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.body.spine.reader.integerConverter = true) :
    ∃ final, Run file labels (q.entry base id addr m)
      (List.replicate q.body.spine.stores.length "Store" ++ ["Load","Store","Load"])
      (definedReturn (q.body.spine.result old) final) ∧
      Mem.Concrete.InitializedInt.Holds final id addr (q.body.spine.result old) := by
  let env := slotEnv p base id addr
  have lookup : env.lookup p.global.name = some (.object (.pointer (.allocated id addr))) := by
    simp [env,slotEnv,extendEnv]
  obtain ⟨mid,front,held⟩ := executeStoresProof (file := file) (labels := labels) q.body.spine env q.stack lookup init
  have front' : Run file labels (q.entry base id addr m) (List.replicate q.body.spine.stores.length "Store")
      (q.body.spine.readerErased.entry base mid id addr) := by
    change Run file labels (q.entry base id addr m) _
      ⟨.effectExpr q.body.spine.readerErased.body env,
        [.procedureReturn (Map.ofList (saves q.body.spine.readerErased.body).reverse)],mid⟩
    rw [← q.stack_eq, q.body.spine.readerRaw_eq]
    exact front.sound
  let checked := q.body.spine.readerChecked
  obtain ⟨final,_,_,endSlot,_,_,_,_,back⟩ := checked.ret.entryToReturn checked.armsFor file labels base held
    checked.comparisonFits (fitsArm checked _) integerRuntime loadedRuntime
  exact ⟨final,front'.trans back,endSlot⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain
