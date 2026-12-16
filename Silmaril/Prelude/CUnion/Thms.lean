module

public import Silmaril.Prelude.CUnion.Defs
import Silmaril.Prelude.CLayout.Thms
import Silmaril.Proofs.Prelude.CUnion.Tags

/-! # Arm placement and tag lookup -/

public section
namespace Silmaril.CUnion

variable {ι A κ : Type} {n : Nat} (arms : Fin n → CLayout.Ty ι)
    (abi : A) [ABI.Aligned abi ι]

@[simp] theorem arm_offset (i : Fin n) : ((payload arms).layout abi).offset i = 0 :=
  CLayout.Layout.union_offset _ _ rfl

theorem arm_fits (i : Fin n) : ((arms i).field abi).size ≤ ((payload arms).layout abi).size := by
  have h := ((payload arms).layout abi).bound i
  rw [arm_offset, Nat.zero_add] at h
  simpa [CLayout.Record.layout, payload, CLayout.effective] using h

theorem tag_before_payload (tag : CLayout.Ty ι) :
    let l := (tagged tag arms).layout abi
    l.offset 0 + (l.member 0).size ≤ l.offset 1 :=
  CLayout.Layout.ordered _ _ rfl _ (by decide)

@[simp] theorem Tags.index_value [DecidableEq κ] (t : Tags κ n) (i : Fin n) :
    t.index? (t.value i) = some i := Proofs.Prelude.CUnion.index_value t i

theorem Tags.index_iff [DecidableEq κ] (t : Tags κ n) (code : κ) (i : Fin n) :
    t.index? code = some i ↔ t.value i = code :=
  ⟨fun h => of_decide_eq_true (List.find?_some (p := fun j => decide (t.value j = code)) h),
    fun h => h ▸ t.index_value i⟩

end Silmaril.CUnion

namespace Silmaril.CUnion.Arms

variable {T : Type} {n : Nat} {variant : T → Fin n} (a : Arms variant)

theorem variant_put (i : Fin n) (v : a.Fields i) : variant (a.put i v) = i :=
  congrArg Sigma.fst (a.get_put i v)

theorem split_injective : Function.Injective a.split := by
  intro x y h
  exact (a.put_get x).symm.trans ((congrArg (fun z => a.put z.1 z.2) h).trans (a.put_get y))

@[simp] theorem get?_put (i : Fin n) (v : a.Fields i) : a.get? i (a.put i v) = some v := by
  unfold get? split
  rw [a.get_put]
  simp

theorem get?_eq_some_iff (i : Fin n) (x : T) (v : a.Fields i) :
    a.get? i x = some v ↔ a.put i v = x := by
  by_cases h : variant x = i
  · subst i; simp [get?, split, ← a.split_injective.eq_iff, a.get_put, eq_comm]
  · exact iff_of_false (by simp [get?, split, h]) (fun e => h (e ▸ a.variant_put i v))

end Silmaril.CUnion.Arms
