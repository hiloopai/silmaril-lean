module

public import Silmaril.Proofs.SSA.LoopConversion.HeapCoverage.Footprint

/-! Determining the table and the status of the result from visible events.
Independent proof for Neel Krishnaswami's SC pools. -/

public section
namespace SSA.LoopConversion.HeapCoverage.Proofs

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A F X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
  [Nominal A F] [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {sem : F → Set (Part A (Heap A) F)}
  {E : Pool.Env A (Heap A) F X} [MulAction (FinPerm A) E.Q]
  {T : Tbl A (Heap A) F} {t : A} {o : Option F} {k : Tok A F}
  {D U : Finset A} {q : E.Q}

open PoolTraces.History
open V54a6cc9d.SC.Pool.Cfg (done)

variable {g g' : Part A (Heap A) F} {l : MvLbl A (Heap A) F X}
  {c : Tree S.R X ⊕ X} {h : Heap A} {σ : Cfg A S (Heap A) F X}

private theorem thread_unique {a : Pool.Lbl A (Heap A) F} {V W : Tbl A (Heap A) F}
    {r r' : Part A (Heap A) F} (x : TAct sem T g a V g') (y : TAct sem T r a W r') : V = W := by
  cases x <;> cases y <;> first | rfl | grind

private theorem node_unique {a : Pool.Lbl A (Heap A) F} {V W : Tbl A (Heap A) F}
    (x : EAct sem T g a V g') (y : EAct sem T g a W g') : V = W := by
  cases x <;> cases y <;> first | exact thread_unique (by assumption) (by assumption) | grind [Pool.Lbl.plain]

/-- Only a node changes the table. Its target is unique on legal histories. -/
@[expose] noncomputable def tableStep (sem : F → Set (Part A (Heap A) F))
    (T : Tbl A (Heap A) F) (g : Part A (Heap A) F) (l : MvLbl A (Heap A) F X)
    (g' : Part A (Heap A) F) : Tbl A (Heap A) F := by
  classical
  exact match l with
  | .node a => if found : ∃ V, EAct sem T g a V g' then found.choose else T
  | _ => T

omit [Nominal A X] in
private theorem table_node {V : Tbl A (Heap A) F} {a : Pool.Lbl A (Heap A) F} (act : EAct sem T g a V g') :
    tableStep sem T g (.node a : MvLbl A (Heap A) F X) g' = V := by
  have ex : ∃ V, EAct sem T g a V g' := ⟨_, act⟩
  simp only [tableStep, dite_eq_left ex]
  exact node_unique ex.choose_spec act

@[expose] def collects : MvLbl A (Heap A) F X → Bool
  | .cont .. => true
  | _ => false

omit [Nominal A X] [∀ j, Nominal A (S.Arg j)] [∀ j, Nominal A (S.Ret j)] in
theorem waiting_ids : (waiting T t o k c h).pool.dom ∪ (waiting T t o k c h).out.dom = {t} := by
  cases c with
  | inl b => exact Finset.union_empty _
  | inr x => rw [waiting, done, Cfg.one_dropThr_putOut]; exact Finset.empty_union _

omit [Nominal A X] [∀ j, Nominal A (S.Arg j)] [∀ j, Nominal A (S.Ret j)] in
theorem waiting_table : (waiting T t o k c h).toTbl = T := by cases c <;> rfl

omit [Nominal A X] [∀ j, Nominal A (S.Arg j)] [∀ j, Nominal A (S.Ret j)] in
theorem waiting_set (V : Tbl A (Heap A) F) : (waiting T t o k c h).withTbl V = waiting V t o k c h :=
  by cases c <;> rfl

omit [Nominal A X] [∀ j, Nominal A (S.Arg j)] [∀ j, Nominal A (S.Ret j)] in
theorem move_waiting (mv : Move sem (waiting T t o k c h) g l σ g') :
    let V := tableStep sem T g l g'
    if collects l then σ = blank S X V else
      σ = waiting V t o k c h ∧ Move sem (hole S X T t o k) g l (hole S X V t o k) g' := by
  cases mv with
  | quiet eq => exact ⟨rfl, .quiet eq⟩
  | node act fresh =>
    rw [waiting_table] at act
    rw [table_node act, waiting_set]
    exact ⟨rfl, .node act (by simpa [hole, Cfg.one, waiting_ids] using fresh)⟩
  | @cont _ i x p _ hit _ _ =>
    cases c with
    | inl b => cases hit
    | inr y =>
      simp only [waiting, done, Cfg.one_dropThr_putOut] at hit ⊢
      have eq : i = t := by
        by_contra ne
        change (FMap.single t _).val i = _ at hit
        rw [FMap.val_single_of_ne ne] at hit
        cases hit
      subst i
      cases o <;> simp [collects, tableStep, Cfg.oneRet, tokOne, blank, Cfg.dropOut, Cfg.dropTok]
      all_goals constructor <;> apply FMap.ext_val <;> funext a <;> by_cases eq : a = t <;> simp [eq]

omit [Nominal A X] [∀ j, Nominal A (S.Arg j)] [∀ j, Nominal A (S.Ret j)] in
theorem move_blank (mv : Move sem (blank S X T) g l σ g') :
    collects l = false ∧ σ = blank S X (tableStep sem T g l g') := by
  cases mv with
  | quiet _ => exact ⟨rfl, rfl⟩
  | node act _ => rw [table_node (T := T) act]; exact ⟨rfl, rfl⟩
  | cont hit _ _ => cases hit

omit [Nominal A X] [∀ j, Nominal A (S.Arg j)] [∀ j, Nominal A (S.Ret j)] in
theorem fill_move {V : Tbl A (Heap A) F}
    (mv : Move sem (hole S X T t o k) g l (hole S X V t o k) g') :
    Move sem (waiting T t o k c h) g l (waiting V t o k c h) g' := by
  generalize eq : hole S X V t o k = τ at mv
  cases mv with
  | quiet hc =>
    have : V = T := congrArg Cfg.toTbl eq
    subst V
    exact .quiet hc
  | node act fresh =>
    have ty := congrArg Cfg.toTbl eq
    change V = _ at ty
    rw [← waiting_set (T := T) V, ty]
    apply Move.node
    · rwa [waiting_table]
    · rw [waiting_ids]
      simpa [hole, Cfg.one] using fresh
  | cont hit _ _ => cases hit

end SSA.LoopConversion.HeapCoverage.Proofs
