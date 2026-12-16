module

public import Silmaril.Formats.Sqlite.ABI.Reflection.Fields.Defs
import Silmaril.Prelude.PointerMeta.ShapeThms

/-! Pointer summaries are unchanged by the extra singleton layer in a
record or a one-field union arm. -/

namespace Silmaril.Proofs.SqliteReflection

open SqliteABI SqliteABI.Reflection PointerMeta

private theorem singleton (x : Info) :
    (Fields.mk (fun _ : Fin 1 => x)).summary = x.nested := by cases x <;> rfl

private theorem nested_summary {n : Nat} (f : Fin n → Info) :
    (Fields.mk (Info.nested ∘ f)).summary = (Fields.mk f).summary := by
  have h : Info.hasPointer ∘ Info.nested = Info.hasPointer := by
    funext i; cases i <;> rfl
  have q : (fun i => i == Info.free) ∘ Info.nested = (fun i => i == Info.free) := by
    funext i; cases i <;> rfl
  simp only [Fields.summary, ← List.map_ofFn, List.any_map, List.all_map, h, q]

private abbrev summary (ms : Members) :=
  (Fields.mk (fun i => (ms.field i).pointers.info)).summary

private def storedInfo (ms : Members) (T : Type) (k : CLayout.Kind) : Info :=
  letI : CReflect.HasShape T := ⟨ms.shape T k⟩
  letI : ArmInfo T := ⟨ms.armInfo T k⟩
  letI : Children T := ⟨ms.childInfo T k, .payloads⟩
  stored T

private theorem stored_eq (ms : Members) (T : Type) (k : CLayout.Kind) :
    storedInfo ms T k = summary ms := by
  cases k with
  | struct =>
    change (Fields.mk (fun _ : Fin 1 => summary ms)).summary = _
    rw [singleton]
    have h : summary ms ≠ .direct := Fields.summary_ne_direct _
    cases e : summary ms <;> simp_all [Info.nested]
  | union =>
    change (Fields.mk (fun v => (Fields.mk (fun _ : Fin 1 =>
      (ms.field v).pointers.info)).summary.withArm (some (ms.field v).pointers.info))).summary = _
    simp only [Info.withArm_singleton]
    exact nested_summary (fun v => (ms.field v).pointers.info)

private theorem tree_summary (ms : Members) (k : CLayout.Kind) (label : String) (f : Atom → Layout) :
    summary ms = ofTree Atom.info (ms.tree k label f) :=
  congrArg (fun xs => (Fields.mk xs).summary) (funext fun i => (ms.field i).coherent f)

variable {A K : Type} (abi : A) [ABI.Aligned abi Atom]

private theorem agrees (ms : Members) (T : Type) (k : CLayout.Kind) (t : LayoutTree.Tree Atom)
    (g : CReflect.Group k ms.slots t) (h : summary ms = ofTree Atom.info t) :
    letI : CReflect.HasShape T := ⟨ms.shape T k⟩
    letI : ArmInfo T := ⟨ms.armInfo T k⟩
    letI : Children T := ⟨ms.childInfo T k, .payloads⟩
    Agrees T (ms.bind T k g) (ms.providers abi T k g) := by
  have root := (stored_eq ms T k).trans h
  cases k with
  | struct =>
    exact ⟨rfl, rfl, root, rfl, fun _ => ⟨rfl, .inl rfl, fun i => (ms.field i).coherent _⟩⟩
  | union =>
    exact ⟨rfl, rfl, root, rfl, fun v =>
      ⟨congrArg some ((ms.field v).coherent _).symm, .inr (singleton _).symm,
       fun _ => (ms.field v).coherent _⟩⟩

public theorem fullIn [Declaration K] (x : K) [r : Reflected x] : FullIn abi (Object x) Atom := by
  have h := tree_summary r.members r.kind r.label (ABI.field abi)
  rw [← r.eq] at h
  exact FullIn.ofAgrees abi (Object x) Atom (agrees abi r.members (Object x) _ _ (group x (ABI.field abi)) h)

end Silmaril.Proofs.SqliteReflection
