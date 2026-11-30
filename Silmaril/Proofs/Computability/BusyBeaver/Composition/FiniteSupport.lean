module

public import Silmaril.Computability.BusyBeaver.Composition.Compiler.Defs

public section

namespace Silmaril.Computability.BusyBeaver.Composition.Compiler.Proofs

open Turing

private theorem mem_pairs {X Y : Type} {xs : List X} {ys : List Y} {x : X} {y : Y} :
    (x, y) ∈ pairs xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [pairs, List.mem_flatMap]

private theorem mem_entries {X : Type} {xs : List X} (h : ∀ x, x ∈ xs) (v : Option X) :
    v ∈ none :: xs.map some := by
  cases v <;> simp [h]

private theorem stores_complete {q r a b : Nat} (s : Store (Fin q) (Fin r) (Fin a) (Fin b)) :
    s ∈ stores q r a b := by
  rcases s with ⟨l, r⟩
  refine List.mem_map.mpr ⟨(l, r), mem_pairs.mpr ⟨?_, ?_⟩, rfl⟩
  all_goals exact mem_entries (fun ⟨_, _⟩ => mem_pairs.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩) _

theorem symbols_complete {a b : Nat} (s : Alphabet (Fin a) (Fin b)) :
    s ∈ symbols a b := by
  rcases s with ⟨bit, f⟩
  have h (k : Stack) : f k ∈ none :: (pairs (List.finRange a) (List.finRange b)).map some :=
    mem_entries (fun ⟨_, _⟩ => mem_pairs.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩) _
  refine List.mem_map.mpr
    ⟨(bit, (f (false, false), f (false, true)), (f (true, false), f (true, true))),
     mem_pairs.mpr ⟨by cases bit <;> simp, mem_pairs.mpr
        ⟨mem_pairs.mpr ⟨h _, h _⟩, mem_pairs.mpr ⟨h _, h _⟩⟩⟩, ?_⟩
  apply congrArg (fun t => (bit, t))
  funext k
  rcases k with ⟨i, j⟩
  cases i <;> cases j <;> rfl

private theorem mem_stackLabels {K Γ Λ σ : Type} (s : TM2.Stmt (fun _ : K => Γ) Λ σ)
    (l : TM2to1.Λ' K (fun _ => Γ) Λ σ) : l ∈ stackLabels s ↔ l ∈ TM2to1.trStmts₁ s := by
  classical
  induction s using TM2to1.stmtStRec with
  | run k op s ih =>
    rw [TM2to1.trStmts₁_run]
    have h : stackLabels (TM2to1.stRun op s) =
        .go k op s :: .ret s :: stackLabels s := by cases op <;> rfl
    simp [h, ih]
  | load f s ih => exact ih
  | branch p s t ihl ihr =>
    change l ∈ stackLabels s ++ stackLabels t ↔ _
    simp [TM2to1.trStmts₁, ihl, ihr]
  | goto f => simp [stackLabels, TM2to1.stmtStRec, TM2to1.trStmts₁]
  | halt => simp [stackLabels, TM2to1.stmtStRec, TM2to1.trStmts₁]

private theorem mem_subterms {Γ Λ σ : Type} (s t : TM1.Stmt Γ Λ σ) :
    t ∈ subterms s ↔ t ∈ TM1.stmts₁ s := by
  classical
  induction s <;> simp_all [subterms, TM1.stmts₁]

private theorem singleton_supports {K Γ σ : Type} (M : Unit → TM2.Stmt (fun _ : K => Γ) Unit σ) :
    TM2.Supports M {()} := by
  refine ⟨by simp, fun u _ => ?_⟩
  induction M u <;> simp_all [TM2.SupportsStmt]

private theorem mem_controlLabels {q r a b : Nat} (g : Gate)
    (m : Machine (Fin (q + 1)) (Fin (a + 1))) (n : Machine (Fin (r + 1)) (Fin (b + 1)))
    (l : TM1to0.Λ' (tm1 g m n)) :
    l ∈ controlLabels g m n ↔
      l ∈ TM1to0.trStmts (tm1 g m n) (TM2to1.trSupp (tm2 g m n) {()}) := by
  classical
  let labels := TM2to1.Λ'.normal () :: stackLabels (tm2 g m n ())
  let support := TM2to1.trSupp (tm2 g m n) {()}
  have hl (k : BottomLabel (Fin (q + 1)) (Fin (r + 1)) (Fin (a + 1)) (Fin (b + 1))) :
      k ∈ labels ↔ k ∈ support := by
    simp [labels, support, TM2to1.trSupp, mem_stackLabels]
  change Option (TM1.Stmt _ _ _) × Store _ _ _ _ at l
  rcases l with ⟨s, v⟩
  change (s, v) ∈ pairs (none :: (labels.flatMap fun k => subterms (tm1 g m n k)).map some)
      (stores (q + 1) (r + 1) (a + 1) (b + 1)) ↔
    (s, v) ∈ (TM1.stmts (tm1 g m n) support) ×ˢ Finset.univ
  rw [mem_pairs, Finset.mem_product]
  simp only [stores_complete, Finset.mem_univ, and_true]
  cases s with
  | none => simp [TM1.stmts]
  | some s =>
    simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_map, List.mem_flatMap,
      Option.some.injEq, TM1.stmts, Finset.mem_insertNone, Finset.mem_biUnion]
    simp only [exists_eq_right, mem_subterms, hl, Option.mem_def, Option.some.injEq, forall_eq']

theorem controlLabels_support {q r a b : Nat} (g : Gate)
    (m : Machine (Fin (q + 1)) (Fin (a + 1))) (n : Machine (Fin (r + 1)) (Fin (b + 1))) :
    TM0.Supports (TM1to0.tr (tm1 g m n)) {l | l ∈ controlLabels g m n} := by
  have h := TM1to0.tr_supports (tm1 g m n)
    (TM2to1.tr_supports (tm2 g m n) (singleton_supports (tm2 g m n)))
  exact ⟨(mem_controlLabels g m n _).mpr h.1,
    fun ht hs => (mem_controlLabels g m n _).mpr (h.2 ht ((mem_controlLabels g m n _).mp hs))⟩

theorem controls_closed {L A : Type} [Inhabited L] [Inhabited A]
    (m : TM0.Machine A L) (ls : List L) (h : TM0.Supports m {l | l ∈ ls}) (mark : A) :
    ∀ (s : Control L) (a : A) (i : Instruction (Control L) A), s ∈ default :: controls ls →
      (blankMachine m mark).transition s a = some i → i.target ∈ default :: controls ls := by
  intro s a i hs hi
  cases s with
  | start =>
    cases Option.some.inj hi
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, h.1, by simp⟩)
  | back l =>
    change Control.back l ∈ Control.start :: controls ls at hs
    cases Option.some.inj hi
    have hm : l ∈ ls := by simpa [controls, List.mem_flatMap] using hs
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hm, by simp⟩)
  | read l =>
    change Control.read l ∈ Control.start :: controls ls at hs
    have hm : l ∈ ls := by simpa [controls, List.mem_flatMap] using hs
    change (m l a).map _ = some i at hi
    obtain ⟨⟨k, op⟩, ht, rfl⟩ := Option.map_eq_some_iff.mp hi
    have hk := h.2 ht hm
    cases op <;> exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hk, by simp⟩)

end Silmaril.Computability.BusyBeaver.Composition.Compiler.Proofs
