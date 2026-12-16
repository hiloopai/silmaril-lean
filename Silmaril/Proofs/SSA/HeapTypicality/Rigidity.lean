module

public import Silmaril.SSA.HeapTypicality.Defs
public import Silmaril.SSA.Krishnaswami.Par.Only.Thms
import Silmaril.Proofs.SSA.HeapTypicality.Occupied
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms

/-!
# Missing cells and persistence

If a missing-cell action were safe, put the missing cell in the frame.
Write and free could not preserve it. Read would have to return the
same value when the frame contains zero and when it contains one.
-/

public section

namespace SSA.HeapTypicality.Proofs

open Nom SepAlg SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {I : Implementation N}

theorem standard_specified : (standard N).Specified := specs_valid

theorem standard_sub (hs : I.Specified) : (mach N).Sub I.machine := by
  rintro ⟨k, a⟩ w
  cases k with
  | read =>
    change N at a
    cases e : w.val a with
    | none => left; rw [SSA.Std.step_read, e]; rfl
    | some v => exact .inr ((readAt standard_specified e).trans (readAt hs e).symm)
  | write =>
    obtain ⟨l, v⟩ := a
    cases e : w.val l with
    | none => left; rw [SSA.Std.step_write, ite_eq_right (fun h => (w.hdom l).1 h e)]; rfl
    | some u => exact .inr ((writeAt standard_specified e v).trans (writeAt hs e v).symm)
  | free =>
    change N at a
    cases e : w.val a with
    | none => left; rw [SSA.Std.step_free, ite_eq_right (fun h => (w.hdom a).1 h e)]; rfl
    | some u => exact .inr ((freeAt standard_specified e).trans (freeAt hs e).symm)
  | alloc =>
    change Val N at a
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) w ∪ supp (𝔸 := N) a)
    have ⟨hlw, hlv⟩ := not_or.mp (mt Finset.mem_union.2 hl)
    exact .inr ((allocAt standard_specified w a l hlw hlv).trans (allocAt hs w a l hlw hlv).symm)
  | ch => exact .inr (I.choice w).symm

theorem specified_of_sub (h : (mach N).Sub I.machine) : I.Specified := by
  intro f a b w hw g z hj
  obtain ⟨O, he, hn, ho⟩ := Std.specs_valid f a b w hw g z hj
  rcases h ⟨f, a⟩ z with hf | ha
  · exact (Option.some_ne_none _ (he.symm.trans hf)).elim
  · exact ⟨O, ha.symm.trans he, hn, ho⟩

/-- Give a successful zero result on a missing read, without changing other steps. -/
private noncomputable def defaultRead (N : Type) [DecidableEq N] [Infinite N] : Implementation N :=
  ⟨⟨fun a w => match a with
    | ⟨.read, l⟩ => some {Res.mk ∅ ((w.val l).getD (.num 0), w)}
    | ⟨.write, v⟩ => (mach N).step ⟨.write, v⟩ w
    | ⟨.alloc, v⟩ => (mach N).step ⟨.alloc, v⟩ w
    | ⟨.free, l⟩ => (mach N).step ⟨.free, l⟩ w
    | ⟨.ch, u⟩ => (mach N).step ⟨.ch, u⟩ w⟩, fun _ => rfl⟩

theorem distinct_implementation : ∃ J : Class N, J.val ≠ standard N := by
  have hs : (mach N).Sub (defaultRead N).machine := by
    rintro ⟨k, v⟩ w
    cases k with
    | free | alloc | write | ch => exact .inr rfl
    | read =>
      change N at v
      rw [Std.step_read]
      change _ ∨ _ = some {Res.mk ∅ ((w.val v).getD (.num 0), w)}
      cases w.val v with
      | none => exact .inl rfl
      | some u => exact .inr rfl
  refine ⟨⟨defaultRead N, specified_of_sub hs⟩, fun h => ?_⟩
  obtain ⟨l, _⟩ := Infinite.exists_notMem_finset (∅ : Finset N)
  have e := congrArg (fun I : Implementation N => I.machine.step ⟨.read, l⟩ emp) h
  cases e

variable (hs : I.Specified) (hp : ∀ a, I.machine.PersAct a)
include hs hp

private theorem absentRead (w : Heap N) {l : N} (hl : l ∉ w.dom) :
    I.machine.step ⟨.read, l⟩ w = none := by
  by_contra hn
  have h₀ := Heap.join_single hl (.num 0)
  have h₁ := Heap.join_single hl (.num 1)
  have e₀ := readAt hs (of_join_single h₀).1
  have e₁ := readAt hs (of_join_single h₁).1
  obtain ⟨_, he, hm⟩ := (hp _).move hn h₀ e₀ (Set.mem_singleton _) (Finset.empty_subset _)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) h₀ h₁ h₁ (Finset.disjoint_empty_left _)
  rw [Option.some.inj (he.symm.trans e₁)] at hm
  have eq := (Res.eq_of_mk_eq_mk_empty (Set.mem_singleton_iff.1 hm)).1
  exact Nat.zero_ne_one (Val.num.inj (congrArg Prod.fst eq))

private theorem absentWrite (w : Heap N) {l : N} (hl : l ∉ w.dom) (v : Val N) :
    I.machine.step ⟨.write, (l, v)⟩ w = none := by
  by_contra hn
  obtain ⟨u, hu⟩ : ∃ u : Val N, u ≠ v := by
    cases v with
    | name _ => exact ⟨.num 0, nofun⟩
    | num _ => exact ⟨.name l, nofun⟩
  have hj := Heap.join_single hl u
  have he := writeAt hs (of_join_single hj).1 v
  obtain ⟨_, hj'⟩ := (hp _).frame hn hj he (Set.mem_singleton _) (Finset.empty_subset _)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
  have eq := (of_join_single hj').1
  rw [set_set] at eq
  exact hu (Option.some.inj (eq.symm.trans (of_join_single (Heap.join_single hl v)).1))

private theorem absentFree (w : Heap N) {l : N} (hl : l ∉ w.dom) :
    I.machine.step ⟨.free, l⟩ w = none := by
  by_contra hn
  have hj := Heap.join_single hl (.num 0)
  have he := freeAt hs (of_join_single hj).1
  obtain ⟨_, hj'⟩ := (hp _).frame hn hj he (Set.mem_singleton _) (Finset.empty_subset _)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
  have eq := (of_join_single hj').1
  simp only [Heap.erase_val, ↓reduceIte, reduceCtorEq] at eq

theorem rigid : I = standard N := by
  have he : I.machine.step = (mach N).step := by
    funext a w
    rcases standard_sub hs a w with hf | he
    · rw [hf]
      obtain ⟨k, v⟩ := a
      cases k with
      | read =>
        change N at v
        apply absentRead hs hp
        intro h
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp ((w.hdom v).1 h)
        rw [SSA.Std.step_read, hu] at hf
        cases hf
      | write =>
        obtain ⟨l, u⟩ := v
        exact absentWrite hs hp w (fun hl => by rw [SSA.Std.step_write, ite_eq_left hl] at hf; cases hf) u
      | free =>
        change N at v
        exact absentFree hs hp w (fun hl => by rw [SSA.Std.step_free, ite_eq_left hl] at hf; cases hf)
      | alloc | ch => cases hf
    · exact he.symm
  cases I with
  | mk M hc =>
    cases M with
    | mk step =>
      change step = _ at he
      subst step
      rfl

end SSA.HeapTypicality.Proofs
