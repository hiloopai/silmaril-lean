module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.GC.Defs
public import Silmaril.Wasm.Wax.Full.Elab.GC.Defs
public import Silmaril.Wasm.Wax.Full.Elab.GC.Types.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Target.Proposals.Defs

@[expose] public section

/-! # Laws of the gc lowering

* **The immediates are lossless.** A cast, test or `ref.null` carries its reference
  type as an immediate (`refType remap`). When the type-name remap is injective, as
  upstream's `make_type_remap` is on declared names, distinct Wax reference types get
  distinct immediates. So the lowering keeps every type, nullability bit and exactness
  flag, and a decompiler can recover them.
* **Casts on the supported profile.** Every cast between references lowers to
  something (`castTo_ref_isSome`). A cast inside the `any` hierarchy is exactly one
  `ref.cast` to the lowered target (`castTo_any_any`). Boxing is `ref.i31`, after a
  wrap from `i64`.
* **Reference equality** is `ref.eq`, and `!=` is its negation. A numeric operand is
  left to the numeric lane.
* **Feature gates agree.** The elaborator rejects an exact heap type unless custom
  descriptors are on (`Elab.GC.needsDescriptors`). The target checker's rule
  (`Target.HeapType.proposals`) assigns custom descriptors to exactly the lowered
  images of those types. Each rule stays on its own side; the theorem relates them
  through `heapType`.
* **Type indices are kept.** The target of a branching cast is the written type,
  lowered, and a default struct allocation names the written type, whatever types
  are equal to it.
* **Branching-cast residuals.** `diff(rt₁, t)` is a subtype of `rt₁`, and it is
  non-null when `t` is nullable.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.GC

open Target

/-- A lowering monad for stating the laws: reading the typing, failing with a message. -/
abbrev LowerGCM := ReaderT Typing (Except String)

theorem index_injective {remap : String → String} (h : Function.Injective remap) {x y : Ident}
    (e : index remap x = index remap y) : x.desc = y.desc := h (by simpa [index] using e)

theorem heapType_injective {remap : String → String} (h : Function.Injective remap)
    {a b : HeapType} (e : heapType remap a = heapType remap b) : Full.Lower.GC.sameHeap a b := by
  cases a <;> cases b <;> simp_all [heapType, sameHeap, index, h.eq_iff]

theorem refType_injective {remap : String → String} (h : Function.Injective remap)
    {a b : RefType} (e : refType remap a = refType remap b) :
    a.nullable = b.nullable ∧ sameHeap a.typ b.typ := by
  simp only [refType, Target.RefType.mk.injEq] at e
  exact ⟨e.1, heapType_injective h e.2⟩

theorem castTo_ref_isSome (remap : String → String) (s r : RefType) :
    (castTo remap (.ref s) r).isSome := by
  rcases r with ⟨_, _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;>
    simp [castTo] <;> split <;> simp

theorem castTo_any_any (remap : String → String) (s r : RefType) (hs : anyHeap s.typ)
    (hr : anyHeap r.typ) : castTo remap (.ref s) r = some [.refCast (refType remap r)] := by
  rcases s with ⟨_, hs'⟩
  rcases r with ⟨_, _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;>
    cases hs' <;> simp_all [castTo, anyHeap, externHeap]

theorem castTo_box (remap : String → String) (n : Bool) :
    castTo remap .i32 ⟨n, .i31⟩ = some [.refI31] ∧
      castTo remap .i64 ⟨n, .i31⟩ = some [.i32WrapI64, .refI31] := by
  simp [castTo]

theorem refEq?_eq (t : RefType) (ca cb : List TInstr) :
    refEq? .eq (.ref t) ca cb = some (ca ++ cb ++ [.refEq]) ∧
      refEq? .ne (.ref t) ca cb = some (ca ++ cb ++ [.refEq, .unOp (.i32 .eqz)]) := by
  simp [refEq?]

theorem refEq?_numeric (op : BinOp) (ca cb : List TInstr) :
    refEq? op .i32 ca cb = none ∧ refEq? op .i64 ca cb = none ∧
      refEq? op .f32 ca cb = none ∧ refEq? op .f64 ca cb = none := by
  simp [refEq?]

theorem heapType_proposals_descriptors (remap : String → String) (h : HeapType) :
    Proposal.customDescriptors ∈ (heapType remap h).proposals ↔ Elab.GC.needsDescriptors h := by
  cases h <;> simp [heapType, Target.HeapType.proposals, Elab.GC.needsDescriptors]

theorem castBranchImmediates_target (remap : String → String) (op : Option ValType) (t : RefType) :
    (castBranchImmediates remap op t).2 = refType remap t := rfl

theorem lower_structDefault (L : LEnv) (recur : LRecur LowerGCM) (n : Ident) (a : Annot) (h : Hints)
    (t : Typing) : (lower? L recur (.mk (.structDefault (some n)) a h)).run t =
      .ok (some [.structNewDefault (index t.info.remap n)]) := rfl

theorem diffRef_sub (T : Elab.GC.TypeTable) (a b : RefType) : T.refSub (Elab.GC.diffRef a b) a = true := by
  rcases a with ⟨n, _⟩; cases b; cases n <;> simp [Elab.GC.diffRef, Elab.GC.TypeTable.refSub,
    Elab.GC.TypeTable.heapSub_refl]

theorem diffRef_nullable (a b : RefType) (hb : b.nullable = true) : (Elab.GC.diffRef a b).nullable = false := by
  simp [Elab.GC.diffRef, hb]

end Silmaril.Wasm.Wax.Full.Lower.GC
