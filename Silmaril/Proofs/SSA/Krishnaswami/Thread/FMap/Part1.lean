module

public import Silmaril.SSA.Krishnaswami.Thread.FMap.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/FMap.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

section OJoin

variable {β : Type*} [Cell β]

namespace OJoin

theorem proof_comm : ∀ {x y z : Option β}, OJoin x y z → OJoin y x z
  | none, none, _, h => h
  | none, some _, _, h => h
  | some _, none, _, h => h
  | some _, some _, some _, h => Cell.cjoin_comm (some_iff.1 h)
  | some _, some _, none, h => False.elim h

theorem proof_assoc {a b c ab abc : Option β} (h1 : OJoin a b ab) (h2 : OJoin ab c abc) :
    ∃ bc, OJoin b c bc ∧ OJoin a bc abc := by
  cases a with
  | none =>
    obtain rfl : ab = b := h1
    exact ⟨abc, h2, none_left abc⟩
  | some a =>
    cases b with
    | none =>
      obtain rfl : ab = some a := h1
      exact ⟨c, none_left c, h2⟩
    | some b =>
      cases ab with
      | none => exact False.elim h1
      | some ab =>
        cases c with
        | none =>
          obtain rfl : abc = some ab := h2
          exact ⟨some b, none_right _, h1⟩
        | some c =>
          cases abc with
          | none => exact False.elim h2
          | some abc =>
            obtain ⟨bc, hbc, habc⟩ := Cell.cjoin_assoc (some_iff.1 h1) (some_iff.1 h2)
            exact ⟨some bc, hbc, habc⟩

theorem proof_func {x y z z' : Option β} (h : OJoin x y z) (h' : OJoin x y z') : z = z' := by
  cases x with
  | none => exact (none_left_iff.1 h).trans (none_left_iff.1 h').symm
  | some a =>
    cases y with
    | none => exact (none_right_iff.1 h).trans (none_right_iff.1 h').symm
    | some b =>
      obtain ⟨c, hc, rfl⟩ := some_some_iff.1 h
      obtain ⟨c', hc', rfl⟩ := some_some_iff.1 h'
      exact congrArg some (Cell.cjoin_func hc hc')

theorem proof_cancel {x x' g z : Option β} (h : OJoin x g z) (h' : OJoin x' g z) : x = x' := by
  cases g with
  | none => exact (none_right_iff.1 h).symm.trans (none_right_iff.1 h')
  | some g =>
    cases x with
    | none =>
      cases x' with
      | none => rfl
      | some a' =>
        obtain rfl : z = some g := h
        exact (Cell.cjoin_irrefl (some_iff.1 h')).elim
    | some a =>
      cases x' with
      | none =>
        obtain rfl : z = some g := h'
        exact (Cell.cjoin_irrefl (some_iff.1 h)).elim
      | some a' =>
        obtain ⟨c, hc, rfl⟩ := some_some_iff.1 h
        exact congrArg some (Cell.cjoin_cancel hc (some_iff.1 h'))

theorem proof_eq_none_iff {x y z : Option β} (h : OJoin x y z) : z = none ↔ x = none ∧ y = none := by
  cases x with
  | none =>
    obtain rfl : z = y := h
    simp
  | some a =>
    cases y with
    | none =>
      obtain rfl : z = some a := h
      simp
    | some b =>
      obtain ⟨c, -, rfl⟩ := some_some_iff.1 h
      simp

theorem proof_map {f : β → β} (hf : ∀ {a b c : β}, Cell.cjoin a b c → Cell.cjoin (f a) (f b) (f c))
    {x y z : Option β} (h : OJoin x y z) : OJoin (x.map f) (y.map f) (z.map f) := by
  cases x with
  | none =>
    obtain rfl : z = y := h
    exact none_left _
  | some a =>
    cases y with
    | none =>
      obtain rfl : z = some a := h
      exact none_right _
    | some b =>
      obtain ⟨c, hc, rfl⟩ := some_some_iff.1 h
      exact some_iff.2 (hf hc)

end OJoin

end OJoin

namespace FMap

variable {𝔸 : Type*} {β : Type*}

theorem proof_ext_val {m m' : FMap 𝔸 β} (e : m.val = m'.val) : m = m' := by
  obtain ⟨d, v, hd⟩ := m
  obtain ⟨d', v', hd'⟩ := m'
  have e' : v = v' := e
  subst e'
  have e'' : d = d' := Finset.ext fun a => (hd a).trans (hd' a).symm
  subst e''
  rfl

theorem proof_val_eq_none {m : FMap 𝔸 β} {a : 𝔸} (ha : a ∉ m.dom) : m.val a = none := by
  by_contra hn
  exact ha ((m.hdom a).2 hn)

theorem proof_mem_dom_of_eq_some {m : FMap 𝔸 β} {a : 𝔸} {b : β} (e : m.val a = some b) :
    a ∈ m.dom :=
  (m.hdom a).2 (by rw [e]; exact Option.some_ne_none b)

theorem proof_mem_dom_iff {m : FMap 𝔸 β} {a : 𝔸} : a ∈ m.dom ↔ ∃ b, m.val a = some b := by
  rw [m.hdom, Option.ne_none_iff_exists']

@[local simp] theorem proof_val_empty (a : 𝔸) : (empty : FMap 𝔸 β).val a = none := rfl

@[local simp] theorem proof_dom_empty : (empty : FMap 𝔸 β).dom = ∅ := rfl

section SMul

variable [SMul (FinPerm 𝔸) β]

@[local simp] theorem proof_smul_val (π : FinPerm 𝔸) (m : FMap 𝔸 β) (a : 𝔸) :
    (π • m).val a = (m.val (π⁻¹ a)).map fun b => π • b :=
  rfl

@[local simp] theorem proof_smul_dom (π : FinPerm 𝔸) (m : FMap 𝔸 β) :
    (π • m).dom = m.dom.map π.toEmbedding :=
  rfl

@[local simp] theorem proof_smul_empty (π : FinPerm 𝔸) : π • (empty : FMap 𝔸 β) = empty :=
  proof_ext_val rfl

theorem proof_smul_eq_self {π : FinPerm 𝔸} {m : FMap 𝔸 β} (hd : ∀ a ∈ m.dom, π a = a)
    (hv : ∀ a b, m.val a = some b → π • b = b) : π • m = m := by
  refine proof_ext_val (funext fun a => ?_)
  rw [proof_smul_val]
  by_cases ha : a ∈ m.dom
  · have : π⁻¹ a = a := by
      conv_lhs => rw [← hd a ha]
      exact FinPerm.inv_apply_self π a
    rw [this]
    cases e : m.val a with
    | none => rfl
    | some b => exact congrArg some (hv a b e)
  · have : π⁻¹ a ∉ m.dom := fun hin => by
      have e := hd _ hin
      rw [FinPerm.apply_inv_self] at e
      exact ha (e ▸ hin)
    rw [proof_val_eq_none ha, proof_val_eq_none this]
    rfl

end SMul

theorem proof_exists_supports [Nominal 𝔸 β] (m : FMap 𝔸 β) :
    ∃ s : Finset 𝔸, ∀ π : FinPerm 𝔸, (∀ a ∈ (s : Set 𝔸), π a = a) → π • m = m := by
  classical
  refine ⟨m.dom ∪ m.dom.biUnion fun a => (m.val a).elim ∅ fun b =>
    Classical.choose (Nominal.exists_supports (𝔸 := 𝔸) b), fun π hπ => proof_smul_eq_self
      (fun a ha => hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ ha))) fun a b e =>
      Classical.choose_spec (Nominal.exists_supports (𝔸 := 𝔸) b) π fun x hx =>
        hπ x (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨a, proof_mem_dom_of_eq_some e, ?_⟩)))⟩
  rw [e]
  exact Finset.mem_coe.1 hx

theorem proof_join_assoc [DecidableEq 𝔸] [Cell β] :
    ∀ {a b c ab abc : FMap 𝔸 β}, IsJoin a b ab → IsJoin ab c abc →
      ∃ bc, IsJoin b c bc ∧ IsJoin a bc abc := by
  intro a b c ab abc h1 h2
  have hex : ∀ x, ∃ bc, OJoin (b.val x) (c.val x) bc ∧ OJoin (a.val x) bc (abc.val x) :=
    fun x => (h1 x).proof_assoc (h2 x)
  choose f hf1 hf2 using hex
  refine ⟨⟨b.dom ∪ c.dom, f, fun x => ?_⟩, hf1, hf2⟩
  rw [Finset.mem_union, b.hdom, c.hdom, ne_eq, ne_eq, ne_eq, (hf1 x).proof_eq_none_iff]
  tauto

end FMap

end SSA
