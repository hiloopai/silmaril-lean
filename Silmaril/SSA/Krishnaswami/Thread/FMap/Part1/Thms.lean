module

public import Silmaril.SSA.Krishnaswami.Thread.FMap.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.FMap.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/FMap.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

section OJoin

variable {β : Type*} [Cell β]

namespace OJoin

theorem comm : ∀ {x y z : Option β}, OJoin x y z → OJoin y x z :=
  @proof_comm β _

theorem assoc {a b c ab abc : Option β} (h1 : OJoin a b ab) (h2 : OJoin ab c abc) :
    ∃ bc, OJoin b c bc ∧ OJoin a bc abc :=
  proof_assoc h1 h2

theorem func {x y z z' : Option β} (h : OJoin x y z) (h' : OJoin x y z') : z = z' :=
  proof_func h h'

theorem cancel {x x' g z : Option β} (h : OJoin x g z) (h' : OJoin x' g z) : x = x' :=
  proof_cancel h h'

/-- A join is `none` only if both parts are. -/
theorem eq_none_iff {x y z : Option β} (h : OJoin x y z) : z = none ↔ x = none ∧ y = none :=
  proof_eq_none_iff h

/-- A function that keeps the join of cells keeps the join of optional cells. -/
theorem map {f : β → β} (hf : ∀ {a b c : β}, Cell.cjoin a b c → Cell.cjoin (f a) (f b) (f c))
    {x y z : Option β} (h : OJoin x y z) : OJoin (x.map f) (y.map f) (z.map f) :=
  proof_map hf h

end OJoin

end OJoin

namespace FMap

variable {𝔸 : Type*} {β : Type*}

theorem ext_val {m m' : FMap 𝔸 β} (e : m.val = m'.val) : m = m' :=
  proof_ext_val e

theorem val_eq_none {m : FMap 𝔸 β} {a : 𝔸} (ha : a ∉ m.dom) : m.val a = none :=
  proof_val_eq_none ha

theorem mem_dom_of_eq_some {m : FMap 𝔸 β} {a : 𝔸} {b : β} (e : m.val a = some b) :
    a ∈ m.dom :=
  proof_mem_dom_of_eq_some e

theorem mem_dom_iff {m : FMap 𝔸 β} {a : 𝔸} : a ∈ m.dom ↔ ∃ b, m.val a = some b :=
  proof_mem_dom_iff

theorem not_mem_dom_iff {m : FMap 𝔸 β} {a : 𝔸} : a ∉ m.dom ↔ m.val a = none := by
  rw [m.hdom, not_not]

@[simp] theorem val_empty (a : 𝔸) : (empty : FMap 𝔸 β).val a = none :=
  proof_val_empty a

@[simp] theorem dom_empty : (empty : FMap 𝔸 β).dom = ∅ :=
  proof_dom_empty

section SMul

variable [SMul (FinPerm 𝔸) β]

@[simp] theorem smul_val (π : FinPerm 𝔸) (m : FMap 𝔸 β) (a : 𝔸) :
    (π • m).val a = (m.val (π⁻¹ a)).map fun b => π • b :=
  proof_smul_val π m a

@[simp] theorem smul_dom (π : FinPerm 𝔸) (m : FMap 𝔸 β) :
    (π • m).dom = m.dom.map π.toEmbedding :=
  proof_smul_dom π m

@[simp] theorem smul_empty (π : FinPerm 𝔸) : π • (empty : FMap 𝔸 β) = empty :=
  proof_smul_empty π

/-- A permutation that fixes the domain and the cells fixes the map. -/
theorem smul_eq_self {π : FinPerm 𝔸} {m : FMap 𝔸 β} (hd : ∀ a ∈ m.dom, π a = a)
    (hv : ∀ a b, m.val a = some b → π • b = b) : π • m = m :=
  proof_smul_eq_self hd hv

end SMul

instance instNominal [Nominal 𝔸 β] : Nominal 𝔸 (FMap 𝔸 β) where
  one_smul m := ext_val (funext fun a => by
    rw [smul_val, inv_one, FinPerm.one_apply]
    cases m.val a <;> simp only [Option.map_none, Option.map_some, one_smul])
  mul_smul π σ m := ext_val (funext fun a => by
    rw [smul_val, smul_val, smul_val, mul_inv_rev, FinPerm.mul_apply]
    cases m.val (σ⁻¹ (π⁻¹ a)) <;> simp only [Option.map_none, Option.map_some, mul_smul])
  exists_supports m := by exact proof_exists_supports m

/-! ### The operations -/

section Ops

variable [DecidableEq 𝔸]

/-- The map with one name. -/
def single (a : 𝔸) (b : β) : FMap 𝔸 β :=
  ⟨{a}, fun x => if x = a then some b else none, fun x => by
    by_cases h : x = a <;> simp [h]⟩

/-- The map with the cell `b` at `a`.  A cell that was at `a` is lost. -/
def insert (m : FMap 𝔸 β) (a : 𝔸) (b : β) : FMap 𝔸 β :=
  ⟨Insert.insert a m.dom, fun x => if x = a then some b else m.val x, fun x => by
    by_cases h : x = a <;> simp [h, m.hdom]⟩

/-- The map without the name `a`. -/
def erase (m : FMap 𝔸 β) (a : 𝔸) : FMap 𝔸 β :=
  ⟨m.dom.erase a, fun x => if x = a then none else m.val x, fun x => by
    by_cases h : x = a <;> simp [h, m.hdom]⟩

theorem val_single (a x : 𝔸) (b : β) :
    (single a b).val x = if x = a then some b else none :=
  rfl

@[simp] theorem val_single_self (a : 𝔸) (b : β) : (single a b).val a = some b := ite_eq_left rfl

@[simp] theorem val_single_of_ne {a x : 𝔸} (h : x ≠ a) (b : β) : (single a b).val x = none :=
  ite_eq_right h

@[simp] theorem dom_single (a : 𝔸) (b : β) : (single a b).dom = {a} := rfl

theorem val_insert (m : FMap 𝔸 β) (a x : 𝔸) (b : β) :
    (m.insert a b).val x = if x = a then some b else m.val x :=
  rfl

@[simp] theorem val_insert_self (m : FMap 𝔸 β) (a : 𝔸) (b : β) : (m.insert a b).val a = some b :=
  ite_eq_left rfl

@[simp] theorem val_insert_of_ne (m : FMap 𝔸 β) {a x : 𝔸} (h : x ≠ a) (b : β) :
    (m.insert a b).val x = m.val x :=
  ite_eq_right h

@[simp] theorem dom_insert (m : FMap 𝔸 β) (a : 𝔸) (b : β) :
    (m.insert a b).dom = Insert.insert a m.dom :=
  rfl

theorem val_erase (m : FMap 𝔸 β) (a x : 𝔸) :
    (m.erase a).val x = if x = a then none else m.val x :=
  rfl

@[simp] theorem val_erase_self (m : FMap 𝔸 β) (a : 𝔸) : (m.erase a).val a = none := ite_eq_left rfl

@[simp] theorem val_erase_of_ne (m : FMap 𝔸 β) {a x : 𝔸} (h : x ≠ a) :
    (m.erase a).val x = m.val x :=
  ite_eq_right h

@[simp] theorem dom_erase (m : FMap 𝔸 β) (a : 𝔸) : (m.erase a).dom = m.dom.erase a := rfl

end Ops

section Join

variable [DecidableEq 𝔸] [Infinite 𝔸] [NomCell 𝔸 β]

instance instNomSepAlg : NomSepAlg 𝔸 (FMap 𝔸 β) where
  toNominal := inferInstance
  Join := IsJoin
  emp := empty
  join_comm h a := (h a).comm
  join_assoc := by exact @proof_join_assoc 𝔸 β _ _
  join_emp m a := OJoin.none_right (m.val a)
  join_func h h' := ext_val (funext fun a => (h a).func (h' a))
  join_cancel h h' := ext_val (funext fun a => (h a).cancel (h' a))
  join_smul π _ _ _ h a :=
    OJoin.map (f := fun b => π • b) (fun hc => NomCell.cjoin_smul π hc) (h (π⁻¹ a))

end Join

end FMap

end SSA
