module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.WorkerStep
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Exterior

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

@[expose] public section
noncomputable section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Pool
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A} {P : Finset A → Set (Val A × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

variable {σ τ : Config A} {a i j t : A} {k k' : Count A} {u v : ℕ}
  {g z : Resources A} {B N : Finset A}

abbrev handle (l a i : A) := hdl (Heap A) i (half a (occupied l))
abbrev again (l a i : A) := spawn l a (occupied l) (fun j => joinN i (joinN j (finish l a)))

/-- Outstanding children include those that have already stopped but
have not yet been joined. The count includes previously joined children. -/
inductive Phase (σ : Config A) (l a t : A) (k : Count A) : Finset A → ℕ → Prop
  | first : k.1 = 0 → σ.pool.val t = some (parallel l a (occupied l), full a (occupied l)) →
      Phase σ l a t k ∅ 16
  | second {i p f} : i ≠ t → σ.pool.val t = some (again l a i, p) →
      Join (share a (occupied l)) (handle l a i) p → Worker σ l a i k k.1 f →
      Phase σ l a t k {i} (10+f)
  | both {i j p u v f f'} : i ≠ t → j ≠ t → i ≠ j →
      σ.pool.val t = some (joinN i (joinN j (finish l a)), p) →
      Join (handle l a i) (handle l a j) p →
      Worker σ l a i k u f → Worker σ l a j k v f' → k.1 = u+v → Phase σ l a t k {i, j} (4+f+f')
  | last {j p v f} : j ≠ t → σ.pool.val t = some (joinN j (finish l a), p) →
      Join (share a (occupied l)) (handle l a j) p → Worker σ l a j k v f →
      k.1 = 1+v → Phase σ l a t k {j} (3+f)
  | finish : k.1 = 2 → σ.pool.val t = some (N8.finish l a, full a (occupied l)) →
      Phase σ l a t k ∅ 2

def Covers (σ : Config A) (t : A) (I : Finset A) : Prop :=
  ∀ s, s ≠ t → s ∉ I → σ.pool.val s = none

abbrev result (_l : A) : Code A := Tree.ret (.num 2)
abbrev serialTree (l : A) : Code A := write l (.num 2) (result l)
abbrev readyPool (T : Table A) (l t : A) (o : Option (Std.Fml A)) :=
  Cfg.one T t (result l) (part l (.num 2)) o

/-- Before the parent returns, record the exact number of remaining
internal steps and the table after removing the private entries. -/
inductive Stage (T : Table A) (l t : A) (o : Option (Std.Fml A)) : Config A → ℕ → Prop
  | start : Stage T l t o (Cfg.one T t (wide l) (part l (.num 0)) o) 17
  | active {σ a k I n} : Lock σ l a k → Phase σ l a t k I n → Covers σ t I →
      Shadow σ T t o a I → Stage T l t o σ n
  | read : Stage T l t o (Cfg.one T t (NaturalOrder.read l Tree.ret) (part l (.num 2)) o) 1
  | write : Stage T l t o (Cfg.one T t (serialTree l) (part l (.num 0)) o) 1
  | done : Stage T l t o (readyPool T l t o) 0

variable {I : Finset A} {n : ℕ} {T : Table A} {o : Option (Std.Fml A)}

theorem Phase.live (h : Phase σ l a t k I n) : t ∈ σ.pool.dom := by
  cases h with
  | first _ ht | second _ ht _ _ | both _ _ _ ht _ _ _ _ | last _ ht _ _ _ | finish _ ht =>
    exact FMap.mem_dom_of_eq_some ht

private theorem covers_other (hc : Covers σ t I) (hi : i ∈ I)
    (h : ∀ j, j ≠ i → View σ τ j ∧ (k.2 = some j → k' = k)) : Covers τ t I :=
  fun s hst hs => (h s (fun e => hs (e.symm ▸ hi))).1.1.trans (hc s hst hs)

theorem Phase.child (h : Phase σ l a t k I n) (hl : Lock σ l a k) (hc : Covers σ t I)
    (sh : Shadow σ T t o a I) (hi : i ∈ I) (hs : Step M sem σ g i B N τ) :
    ∃ m, n = m+1 ∧ Stage T l t o τ m := by
  cases h with
  | first | finish => simp at hi
  | second hn ht hj w =>
    obtain rfl := Finset.mem_singleton.mp hi
    obtain ⟨d, k', f, dec, eq, hl', w', he, h⟩ := w.step hl hs
    rw [← eq] at w'
    exact ⟨10+f, by omega, .active hl' (.second hn ((h t hn.symm).1.1.trans ht) hj w')
      (covers_other hc hi h) (sh.child hi (fun j hn => (h j hn).1) he)⟩
  | last hn ht hj w eq =>
    obtain rfl := Finset.mem_singleton.mp hi
    obtain ⟨d, k', f, dec, eq', hl', w', he, h⟩ := w.step hl hs
    exact ⟨3+f, by omega, .active hl' (.last hn ((h t hn.symm).1.1.trans ht) hj w' (by omega))
      (covers_other hc hi h) (sh.child hi (fun j hn => (h j hn).1) he)⟩
  | @both s j p u v f₁ f₂ hn hm hne ht hj w w' eq =>
    rcases Finset.mem_insert.mp hi with ei | ei
    · subst i
      obtain ⟨d, k', f, dec, eq', hl', w₁, he, h⟩ := w.step hl hs
      have w₂ := w'.transport (h j hne.symm).1 (h j hne.symm).2
      exact ⟨4+f+f₂, by omega, .active hl'
        (.both hn hm hne ((h t hn.symm).1.1.trans ht) hj w₁ w₂ (by omega))
        (covers_other hc hi h) (sh.child hi (fun j hn => (h j hn).1) he)⟩
    · have ej := Finset.mem_singleton.mp ei
      subst i
      obtain ⟨d, k', f, dec, eq', hl', w₂, he, h⟩ := w'.step hl hs
      have w₁ := w.transport (h s hne).1 (h s hne).2
      exact ⟨4+f₁+f, by omega, .active hl'
        (.both hn hm hne ((h t hm.symm).1.1.trans ht) hj w₁ w₂ (by omega))
        (covers_other hc hi h) (sh.child hi (fun j hn => (h j hn).1) he)⟩

theorem start_step (hs : Step M sem (Cfg.one T t (wide l) (part l (.num 0)) o) g t B N τ) :
    Stage T l t o τ 16 := by
  obtain ⟨a, r, p, _, _, _, h, rfl⟩ := hs.newlock_inv (FMap.val_single_self ..)
  cases h with
  | newlock _ _ _ hp hnew hm hj hj' =>
    have eq := hp _ _ _ hm (show part l (.num 0) ∈ sem (occupied l) from ⟨_, rfl⟩)
      ⟨_, join_comm hj⟩ ⟨_, join_comm (join_emp _)⟩
    subst r
    have eq := join_cancel (join_comm hj) (join_comm (join_emp _))
    rw [eq] at hj'
    have he := join_func hj' (join_comm (join_emp _))
    subst p
    refine .active (k := (0, none)) (FMap.val_insert_self ..) (.first rfl (FMap.val_insert_self ..))
      (fun i hn _ => (FMap.val_insert_of_ne _ hn _).trans (FMap.val_single_of_ne hn _)) ?_
    exact ⟨⟨hnew, fun _ hn => (FMap.val_insert_of_ne _ hn _).symm, by simp, fun _ _ => rfl⟩,
      rfl, rfl, fun _ _ => rfl⟩

end SSA.Refinement.NaturalOrder.N8.Proofs
