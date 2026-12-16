module

public import Silmaril.Proofs.SSA.RAPrograms.Action

public section

namespace SSA.RAF.Program.Proofs

open Nom
variable {A : Type} [DecidableEq A] [Infinite A]
  {D B F : Finset A} {J K : Archive A} {U V W Z : RA.View A} {m n : RAV.Mem A}
  {l : Language} {k : (l.sig A).Kind} {v : (l.sig A).Arg k} {b : (l.sig A).Ret k}

theorem machine_equivariant : (l.machine A).Equivariant := by
  cases l with
  | heap => exact RAV.equivariant
  | region => exact (RAV.overT A).equivariant

theorem records_unique (h : Related D J m) {w : Heap A} (he : records J w) : w = RAV.erase m :=
  Heap.ext_val (funext fun a => (he a).trans (records_erase h a).symm)

theorem language_expand (h : Related D J m) (u : Views J U V) (hs : supp (𝔸 := A) v ⊆ F)
    (hd : Disjoint B D) (st : (l.machine A).ActStep ⟨k, (v, V)⟩ m B (b, Z) n) :
    ∃ K W, l.act J U B K W k v b ∧ Extends J K ∧ Related (D ∪ B ∪ F) K n ∧ Views K W Z := by
  cases l with
  | heap => exact action_expand h u hs hd st
  | region =>
    cases k with
    | inl k => exact action_expand (k := k) h u hs hd st
    | inr g =>
      obtain ⟨rfl, rfl, rfl, O, he, hb⟩ := ((RAV.over A).machT_actStep_ghost (γ := g)).mp st
      exact ⟨_, _, ⟨rfl, rfl, rfl, _, O, records_erase h, he, hb⟩,
        ⟨fun _ _ _ => rfl, fun _ a => a⟩, widen h reserve_sub, u⟩

theorem language_compress (h : Related D J m) (u : Views J U V) (hs : supp (𝔸 := A) v ⊆ F)
    (hd : Disjoint B D) (hf : Disjoint B F) (st : l.act J U B K W k v b) :
    ∃ n Z, (l.machine A).ActStep ⟨k, (v, V)⟩ m B (b, Z) n ∧
      Extends J K ∧ Related (D ∪ B ∪ F) K n ∧ Views K W Z := by
  cases l with
  | heap => exact action_compress h u hs hd hf st
  | region =>
    cases k with
    | inl k => exact action_compress (k := k) h u hs hd hf st
    | inr g =>
      obtain ⟨rfl, rfl, rfl, w, O, hw, he, hb⟩ := st
      rw [records_unique h hw] at he hb
      exact ⟨_, _, ((RAV.over A).machT_actStep_ghost (γ := g)).mpr ⟨rfl, rfl, rfl, O, he, hb⟩,
        ⟨fun _ _ _ => rfl, fun _ a => a⟩, widen h reserve_sub, u⟩

theorem language_fault (h : Related D J m) (u : Views J U V) :
    (l.machine A).step ⟨k, (v, V)⟩ m = none ↔ l.bad J U k v := by
  cases l with
  | heap => exact action_fault h u
  | region =>
    cases k with
    | inl k => exact action_fault (k := k) h u
    | inr g =>
      have eqv := (RAV.over A).machT_ghost_ne_none (γ := g) (𝓟 := v) (V := V) (m := m)
      constructor
      · intro he
        exact ⟨_, records_erase h, by by_contra hn; exact eqv.mpr hn he⟩
      · rintro ⟨w, hw, he⟩
        rw [records_unique h hw] at he
        by_contra hn
        exact eqv.mp hn he

end SSA.RAF.Program.Proofs
