module

public import Silmaril.Proofs.SSA.RAPrograms.Views

public section

namespace SSA.RAF.Program.Proofs

open Nom
variable {A : Type} [DecidableEq A] [Infinite A]
  {D B F : Finset A} {J K : Archive A} {U V W Z : RA.View A} {m n : RAV.Mem A}

omit [Infinite A] in
theorem reserve_sub : D ⊆ D ∪ B ∪ F := fun _ hx =>
  Finset.mem_union_left _ (Finset.mem_union_left _ hx)

private theorem write_sub {x : A} {v : Val A} (hs : supp (𝔸 := A) (x, v) ⊆ F) :
    (Event.write x v).reserve D ⊆ D ∪ ∅ ∪ F := by
  rw [supp_prod, supp_name] at hs
  intro y hy
  simp only [Event.reserve, Finset.mem_insert, Finset.mem_union] at hy
  rcases hy with h | h | h
  · exact Finset.mem_union_right _ (hs (by simp [h]))
  · exact reserve_sub h
  · exact Finset.mem_union_right _ (hs (Finset.mem_union_right _ h))

private theorem alloc_sub {x : A} {v : Val A} (hs : supp (𝔸 := A) v ⊆ F) :
    (Event.alloc x v).reserve D ⊆ D ∪ {x} ∪ F := by
  intro y hy
  simp only [Event.reserve, Finset.mem_insert, Finset.mem_union] at hy
  rcases hy with h | h | h
  · simp [h]
  · exact reserve_sub h
  · exact Finset.mem_union_right _ (hs h)

variable {k : (Std.asigD16 A).Kind} {v : (Std.asigD16 A).Arg k} {b : (Std.asigD16 A).Ret k}

theorem action_expand (h : Related D J m) (u : Views J U V) (hs : supp (𝔸 := A) v ⊆ F)
    (hd : Disjoint B D) (st : (RAV.mach A).ActStep ⟨k, (v, V)⟩ m B (b, Z) n) :
    ∃ K W, Act J U B K W k v b ∧ Extends J K ∧ Related (D ∪ B ∪ F) K n ∧ Views K W Z := by
  obtain ⟨O, ho, hb, ht, _⟩ := st
  cases k with
  | read =>
    change A at v
    obtain ⟨_, hc, _⟩ := RAV.read_ne_none (ho ▸ Option.some_ne_none _)
    obtain ⟨_, rfl, _⟩ := RAV.read_mem hc ho hb ht
    obtain ⟨_, _, s, g, r, p⟩ := expand h u (e := .read v b) trivial ⟨O, ho, hb⟩
    exact ⟨_, _, ⟨rfl, s⟩, g, widen r reserve_sub, p⟩
  | write =>
    obtain ⟨x, y⟩ := v
    obtain ⟨_, hc, _⟩ := RAV.write_ne_none (ho ▸ Option.some_ne_none _)
    obtain ⟨_, rfl, _⟩ := RAV.write_mem hc ho hb ht
    obtain ⟨_, _, s, g, r, p⟩ := expand h u (e := .write x y) trivial ⟨O, ho, hb⟩
    exact ⟨_, _, ⟨rfl, s⟩, g, widen r (write_sub hs), p⟩
  | free =>
    change A at v
    obtain ⟨_, hc, _⟩ := RAV.free_ne_none (ho ▸ Option.some_ne_none _)
    obtain ⟨_, rfl, _⟩ := RAV.free_mem hc ho hb ht
    obtain ⟨_, _, s, g, r, p⟩ := expand h u (e := .free v) trivial ⟨O, ho, hb⟩
    exact ⟨_, _, ⟨rfl, s⟩, g, widen r reserve_sub, p⟩
  | alloc =>
    change A at b
    obtain ⟨rfl, _, hv, _⟩ := RAV.alloc_mem ho hb ht
    have hx := Finset.disjoint_singleton_left.mp hd
    obtain ⟨_, _, s, g, r, p⟩ := expand h u (e := .alloc b v) ⟨hx, hv⟩ ⟨O, ho, hb⟩
    exact ⟨_, _, ⟨rfl, s⟩, g, widen r (alloc_sub hs), p⟩
  | flip =>
    obtain ⟨rfl, rfl, rfl⟩ := RAV.flip_mem ho hb ht
    exact ⟨_, _, ⟨rfl, rfl, rfl⟩, ⟨fun _ _ _ => rfl, fun _ a => a⟩, widen h reserve_sub, u⟩

theorem action_compress (h : Related D J m) (u : Views J U V) (hs : supp (𝔸 := A) v ⊆ F)
    (hd : Disjoint B D) (hf : Disjoint B F) (st : Act J U B K W k v b) :
    ∃ n Z, (RAV.mach A).ActStep ⟨k, (v, V)⟩ m B (b, Z) n ∧
      Extends J K ∧ Related (D ∪ B ∪ F) K n ∧ Views K W Z := by
  cases k with
  | read =>
    change A at v
    obtain ⟨rfl, s⟩ := st
    obtain ⟨n, Z, ⟨O, ho, hb⟩, g, r, p⟩ := compress h u (e := .read v b) trivial s
    exact ⟨n, Z, ⟨O, ho, hb, Finset.empty_subset _, by simp⟩, g, widen r reserve_sub, p⟩
  | write =>
    obtain ⟨x, y⟩ := v
    obtain ⟨rfl, s⟩ := st
    obtain ⟨n, Z, ⟨O, ho, hb⟩, g, r, p⟩ := compress h u (e := .write x y) trivial s
    exact ⟨n, Z, ⟨O, ho, hb, Finset.empty_subset _, by simp⟩, g, widen r (write_sub hs), p⟩
  | free =>
    change A at v
    obtain ⟨rfl, s⟩ := st
    obtain ⟨n, Z, ⟨O, ho, hb⟩, g, r, p⟩ := compress h u (e := .free v) trivial s
    exact ⟨n, Z, ⟨O, ho, hb, Finset.empty_subset _, by simp⟩, g, widen r reserve_sub, p⟩
  | alloc =>
    change A at b
    obtain ⟨rfl, s⟩ := st
    have hx := Finset.disjoint_singleton_left.mp hd
    have hv := Finset.disjoint_singleton_left.mp (hf.mono_right hs)
    obtain ⟨n, Z, ⟨O, ho, hb⟩, g, r, p⟩ := compress h u (e := .alloc b v) ⟨hx, hv⟩ s
    have sub : {b} ⊆ supp (𝔸 := A) (((b : A), Z), n) := by simp [supp_prod, supp_name]
    exact ⟨n, Z, ⟨O, ho, hb, sub, hd.mono_right h.names⟩, g, widen r (alloc_sub hs), p⟩
  | flip =>
    obtain ⟨rfl, rfl, rfl⟩ := st
    refine ⟨m, V, ⟨_, RAV.step_flip v V m, ?_, Finset.empty_subset _, by simp⟩,
      ⟨fun _ _ _ => rfl, fun _ a => a⟩, widen h reserve_sub, u⟩
    cases b with
    | inl _ => exact .inl rfl
    | inr _ => exact .inr rfl

theorem action_fault (h : Related D J m) (u : Views J U V) :
    (RAV.mach A).step ⟨k, (v, V)⟩ m = none ↔ Bad J U k v := by
  cases k with
  | read => exact fault_iff h u (.read v (.num 0))
  | write => obtain ⟨x, y⟩ := v; exact fault_iff h u (.write x y)
  | free => exact fault_iff h u (.free v)
  | alloc => exact fault_iff h u (.alloc (Classical.arbitrary A) v)
  | flip => exact ⟨fun e => Option.some_ne_none _ ((RAV.step_flip v V m).symm.trans e), False.elim⟩

end SSA.RAF.Program.Proofs
