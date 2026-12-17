module

public import Silmaril.SSA.DeterministicThroughBind.Defs

/-! No autonomous end of the prefix in Neel Krishnaswami's SC pool.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.DeterministicThroughBind.Lock.Proofs

open Nom SepAlg Pool Refinement.OpenLock
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A]
  {ℓ t : A} {x : X} {D : Finset A} {p : Resource A}

local notation "mach" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "R" => Standard.emptyInv A

variable {E : Pool.Env A (Heap A) (Std.Fml A) X}
  {T : Tbl A (Heap A) (Std.Fml A)} {o : Option (Std.Fml A)} {q : E.Q}
  {σ τ : Cfg A (Std.modelD16 A).sig (Heap A) (Std.Fml A) X}
  {u v : Finset A × Cfg A (Std.modelD16 A).sig (Heap A) (Std.Fml A) X × E.Q}

theorem must_hold {c : Code A X} (hf : Fits sem (Cfg.one T t c (whole ℓ) o) (E.part q)) :
    T.lk.val ℓ = some (R, .held) := by
  obtain ⟨z, hz⟩ := hf
  have ht : (Cfg.one T t c (whole ℓ) o).pool.val t = some (c, whole ℓ) := FMap.val_single_self ..
  obtain ⟨_, rest, _⟩ := hz.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  have he := cell_full_sub (Sub.of_join_left (hz.thr_join ht rest))
  have ha := hz.agree.cells ℓ
  change z.2.2.1.val ℓ = (T.lk.val ℓ).map _ at ha
  rw [he] at ha
  cases h : T.lk.val ℓ with
  | none => rw [h] at ha; cases ha
  | some e =>
    obtain ⟨F, s⟩ := e
    rw [h] at ha
    have eq : LCell.full true R = LCell.full s.isHeld F := Option.some.inj ha
    obtain rfl : F = R := congrArg LCell.fml eq.symm
    cases s with
    | free => cases congrArg LCell.held eq
    | held => rfl

private structure Waiting (ℓ a : A) (σ : Cfg A (Std.modelD16 A).sig (Heap A) (Std.Fml A) X) : Prop where
  held : σ.lk.val ℓ = some (R, .held)
  child : ∃ p, σ.pool.val a = some (worker ℓ, p)
  rest : ∀ i c p, i ≠ a → σ.pool.val i = some (c, p) → ∃ x, c = Tree.ret x

private theorem waiting_step {a : A} {g : Resource A} {B N : Finset A}
    (h : Waiting ℓ a σ) (st : Step mach sem σ g t B N τ) : Waiting ℓ a τ := by
  obtain ⟨pc, child⟩ := h.child
  by_cases e : t = a
  · subst t
    obtain ⟨_, _, _, _, _, act, _⟩ := st.acquire_inv child
    obtain ⟨_, _, _, _, _, free, _⟩ := act.acquire_inv
    rw [h.held] at free
    cases (Prod.mk.inj (Option.some.inj free)).2
  obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp st.mem_pool
  obtain ⟨_, rfl⟩ := h.rest _ _ _ e ht
  obtain ⟨_, _, rfl⟩ := st.ret_inv ht
  refine ⟨h.held, ⟨pc, (FMap.val_erase_of_ne _ (Ne.symm e)).trans child⟩, ?_⟩
  intro i d v ne hv
  change (σ.pool.erase t).val i = some (d, v) at hv
  by_cases hi : i = t
  · simp [hi] at hv
  exact h.rest _ _ _ ne ((FMap.val_erase_of_ne _ hi).symm.trans hv)

private theorem waiting_reach {a : A} (hs : (sys mach sem E).SReach u v)
    (h : Waiting ℓ a u.2.1) : Waiting ℓ a v.2.1 := by
  induction hs with
  | refl => exact h
  | tail _ hs ih => cases hs with | mk _ st _ => exact waiting_step ih st

theorem first_live (hs : (sys mach sem E).SReach (D, Cfg.one T t (first ℓ x) (whole ℓ) o, q) v) :
    v.2.1.pool.dom ≠ ∅ := by
  rcases hs.cases_head with rfl | ⟨_, st, rest⟩
  · exact Finset.singleton_ne_empty t
  cases st with
  | @mk _ _ _ _ i _ _ _ fit step _ =>
    obtain rfl : i = t := Finset.mem_singleton.mp step.mem_pool
    have ht : (Cfg.one T i (first ℓ x) (whole ℓ) o).pool.val i = some (first ℓ x, whole ℓ) :=
      FMap.val_single_self ..
    obtain ⟨pc, _, pp, _, a, T', _, _, _, _, _, fresh, _, act, _, _, rfl⟩ := step.fork_inv ht
    have ne : a ≠ i := fun h => fresh (Finset.mem_singleton.mpr h)
    obtain rfl := act.fork_inv.2.2
    have live := waiting_reach (ℓ := ℓ) (a := a) rest
    have waiting : Waiting ℓ a v.2.1 := by
      apply live
      refine ⟨must_hold (T := T) (E := E) ⟨_, fit⟩, ⟨pc, (FMap.val_insert_of_ne _ ne _).trans (FMap.val_insert_self ..)⟩, ?_⟩
      intro j c p hj ent
      have hi := FMap.mem_dom_of_eq_some ent
      change j ∈ insert i (insert a ({i} : Finset A)) at hi
      obtain rfl : j = i := by simpa [hj] using hi
      exact ⟨x, (Prod.mk.inj (Option.some.inj (ent.symm.trans (FMap.val_insert_self ..)))).1⟩
    obtain ⟨_, ha⟩ := waiting.child
    exact fun h => Finset.notMem_empty a (h ▸ FMap.mem_dom_of_eq_some ha)

end SSA.DeterministicThroughBind.Lock.Proofs
