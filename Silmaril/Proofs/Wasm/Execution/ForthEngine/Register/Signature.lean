module

public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Words.Thms
import Silmaril.Wasm.Binaryen.Pass.DirectizeCast
import Silmaril.Wasm.Validation.Subtyping.DefInv

/-! # Exact casts for scalar, variable-arity word signatures -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register.Proofs

open Core Validation

variable {H : Type} {s t : Store H} {mi : ModuleInst} {n a : Nat} {b : Bool}
  {sig expected : Words.Signature} {ty : TypeIdx}

private theorem valid_cells {Δ : TypeCtx} (k : Nat) :
    TyOk Δ (Ty.ofList (List.replicate k Ty.i32)) :=
  TyOk.ofList _ (by intro v hv; rw [List.eq_of_mem_replicate hv]; exact .num _)

private theorem valid (d : Words.Signature) : TyOk {} d.defined := by
  simp only [Words.Signature.defined, Words.Signature.recType, Words.Signature.funcType, liftRec, liftSub,
    liftComp, liftResult, List.map_cons, List.map_nil, List.map_replicate, liftVal]
  exact .defn (.cons (.noSuper (.func (valid_cells _) (valid_cells _))) .nil) (by exact Nat.zero_lt_one)

/-- Subtyping preserves input and output arity. For all-i32 signatures
these two numbers determine the complete signature. -/
private theorem sub_eq (sub : Sub {} (Ty.defHeap sig.defined) (Ty.defHeap expected.defined)) :
    sig = expected := by
  obtain ⟨_, _, exp, hp, hr⟩ := sub.defHeap_func_full (valid sig) (valid expected) (Words.expand expected)
  have eq := Option.some.inj ((Expand.iff.mp exp).symm.trans (Expand.iff.mp (Words.expand sig)))
  obtain ⟨rfl, rfl⟩ := Ty.func.inj eq
  have p := hp.list_length
  have r := hr.list_length
  simp only [Ty.toList_ofList, List.length_replicate] at p r
  cases sig; cases expected
  exact congrArg₂ Words.Signature.mk p.symm r

theorem cast_iff (bound : Words.Bound s a sig) (typeAt : mi.types[ty.toNat]? = some expected.defined) :
    RefOk s (.func a) (mi.instRef ⟨true, .typeIdx ty⟩) ↔ sig = expected := by
  obtain ⟨_, _, fn⟩ := bound
  constructor
  · rw [Binaryen.DirectizeCast.instRef_typeIdx typeAt,
      RefOk.iff_principal s _ _ (.ref (.use (.dt (valid expected))))]
    rintro ⟨rt, hit, sub, _⟩
    simp only [Ref.type?, fn, Option.map_some, Option.some.injEq] at hit
    subst rt
    cases sub with
    | refNull hh => exact sub_eq hh
  · rintro rfl
    exact Binaryen.DirectizeCast.refOk_cast fn typeAt (valid sig)

theorem preserves (h : Rep s mi n b) (keep : Words.Preserves mi s t) : Rep t mi n b :=
  h.preserve (keep.tables _ (List.mem_of_getElem? h.localTable))

end Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
