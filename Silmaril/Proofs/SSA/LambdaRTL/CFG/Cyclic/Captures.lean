module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Captures.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.RoundTrip.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Lexical.Thms
public import Silmaril.SSA.LambdaRTL.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Thms

/-! # Proofs: mutable runs with read-only captures -/

@[expose] public section

namespace Silmaril.Proofs.SSA.LambdaRTL.CFG.Captures

open Silmaril.SSA.LambdaRTL Silmaril.SSA.LambdaRTL.CFG Silmaril.SSA.LambdaRTL.CFG.Cyclic
open Silmaril.SSA.LambdaRTL.CFG.Cyclic.Captures
open Silmaril.Elgot

universe v w

variable {V K : Type w} {F : Type v} {M : Type w → Type w} {α : Type w}
  [Monad M] [LawfulMonad M] [DecidableEq V] [DecidableEq K]

/-- `σ` holds the values of `τ` on `C`. -/
def Agree (C : Finset V) (σ τ : V → α) : Prop := ∀ r ∈ C, σ r = τ r

omit [Monad M] [LawfulMonad M] [DecidableEq K] in
theorem agree_upd {C : Finset V} {σ τ : V → α} {x : V} (hx : x ∉ C) (a : α) (h : Agree C σ τ) :
    Agree C (upd σ x a) τ := fun r hr => by
  have : r ≠ x := fun e => hx (e ▸ hr)
  simp [upd, this, h r hr]

omit [Monad M] [LawfulMonad M] [DecidableEq K] in
theorem agree_upd_left {C : Finset V} {σ s : V → α} {x : V} (hx : x ∉ C) (a : α)
    (h : Agree C s (upd σ x a)) : Agree C s σ := fun r hr => by
  have : r ≠ x := fun e => hx (e ▸ hr)
  rw [h r hr]
  simp [upd, this]

omit [LawfulMonad M] [DecidableEq K] in
/-- A terminator that assigns no register of `C` only continues on stores
that agree with its input on `C`. -/
theorem term_exec_congr (model : Model F M α) {R : Type w} (C : Finset V) :
    ∀ (t : Term V K F) (σ : V → α) (j j' : K → α → (V → α) → M R), Disjoint t.binders C →
      (∀ l v s, Agree C s σ → j l v s = j' l v s) → t.exec model j σ = t.exec model j' σ
  | .br _ _, σ, j, j', _, h => h _ _ _ (fun _ _ => rfl)
  | .case o x t y u, σ, j, j', hd, h => by
    simp only [Term.binders, Finset.disjoint_insert_left, Finset.disjoint_union_left] at hd
    simp only [Term.exec]
    refine bind_congr fun e => ?_
    split
    · exact term_exec_congr model C t _ j j' hd.2.2.1 fun l v s hs => h l v s (agree_upd_left hd.1 _ hs)
    · exact term_exec_congr model C u _ j j' hd.2.2.2 fun l v s hs => h l v s (agree_upd_left hd.2.1 _ hs)

omit [LawfulMonad M] [DecidableEq K] in
/-- A body that assigns no register of `C` only continues on stores that
agree with its input on `C`. -/
theorem body_exec_congr (model : Model F M α) {R : Type w} (C : Finset V) :
    ∀ (b : Body V K F) (σ : V → α) (j j' : K → α → (V → α) → M R), Disjoint b.binders C →
      (∀ l v s, Agree C s σ → j l v s = j' l v s) → b.exec model j σ = b.exec model j' σ
  | .let1 x o β, σ, j, j', hd, h => by
    simp only [Body.binders, Finset.disjoint_insert_left] at hd
    simp only [Body.exec]
    exact bind_congr fun a => body_exec_congr model C β _ j j' hd.2 fun l v s hs =>
      h l v s (agree_upd_left hd.1 _ hs)
  | .let2 x y o β, σ, j, j', hd, h => by
    simp only [Body.binders, Finset.disjoint_insert_left] at hd
    simp only [Body.exec]
    exact bind_congr fun p => body_exec_congr model C β _ j j' hd.2.2 fun l v s hs =>
      h l v s (agree_upd_left hd.1 _ (agree_upd_left hd.2.1 _ hs))
  | .term τ, σ, j, j', hd, h => term_exec_congr model C τ σ j j' hd h

omit [Monad M] [LawfulMonad M] [DecidableEq V] in
theorem lookup_mem {B : Type*} : ∀ (table : List (K × B)) {k : K} {b : B},
    table.lookup k = some b → (k, b) ∈ table
  | [], _, _, h => by simp at h
  | (k', b') :: rest, k, b, h => by
    by_cases e : k = k'
    · subst e
      simp only [List.lookup_cons, beq_self_eq_true] at h
      cases h
      exact List.mem_cons_self
    · simp only [List.lookup_cons, beq_false_of_ne e] at h
      exact List.mem_cons_of_mem _ (lookup_mem rest h)

/-- Blocks of a table with read-only captures `C`. -/
def BlocksReadOnly (C : Finset V) (table : List (K × Block V K F)) : Prop :=
  ∀ item ∈ table, item.2.param ∉ C ∧ Disjoint item.2.body.binders C ∧ item.2.body.toRegion.fv ⊆ insert item.2.param C

/-- The mutable step after restoring the captures. -/
def stepC (model : Model F M α) (table : List (K × Block V K F)) (C : Finset V) (input : V → α)
    (t : Transfer V K α) : M (Transfer V K α ⊕ Transfer V K α) :=
  step model table (t.1, t.2.1, restore C input t.2.2)

/-- **The restored step is the lexical step**, at every transfer. -/
theorem stepC_encoding (model : Model F M α) (table : List (K × Block V K F)) (C : Finset V)
    (hb : BlocksReadOnly C table) (input : V → α) (t : Transfer V K α) :
    Sum.map obs obs <$> stepC model table C input t = Cyclic.stepSSA model table input (obs t) := by
  rcases t with ⟨label, payload, store⟩
  simp only [stepC, step, Cyclic.stepSSA, obs]
  cases hl : table.lookup label with
  | none => rw [map_pure]; rfl
  | some block =>
    simp only
    obtain ⟨hp, -, hfv⟩ : block.param ∉ C ∧ Disjoint block.body.binders C ∧
        block.body.toRegion.fv ⊆ insert block.param C := hb (label, block) (lookup_mem table hl)
    have same : block.body.evalJump model (upd (restore C input store) block.param payload) =
        block.body.evalJump model (upd input block.param payload) := by
      rw [Body.evalJump_eq_evalSSA, Body.evalJump_eq_evalSSA]
      apply Region.evalSSA_congr
      intro y hy
      rcases Finset.mem_insert.mp (hfv hy) with rfl | hc
      · simp [upd]
      · have : y ≠ block.param := fun e => hp (e ▸ hc)
        simp [upd, this, restore, hc]
    rw [← same, Body.evalJump]
    simp only [Body.exec_eq_evalRTL, map_bind, map_pure, Sum.map_inr]
    rfl

theorem exec_map (model : Model F M α) {R S : Type w} (f : R → S) (b : Body V K F)
    (j : K → α → (V → α) → M R) (σ : V → α) :
    f <$> b.exec model j σ = b.exec model (fun l v s => f <$> j l v s) σ := by
  rw [Body.exec_eq_evalRTL, Body.exec_eq_evalRTL, map_bind]

/-- Transfers whose store holds the captures' initial values. -/
abbrev Held (C : Finset V) (input : V → α) := {t : Transfer V K α // Agree C t.2.2 input}

open Classical in
/-- The mutable step, tracking that the captures are still held. -/
noncomputable def stepI (model : Model F M α) (table : List (K × Block V K F)) (C : Finset V) (input : V → α)
    (t : Held (K := K) C input) : M (Transfer V K α ⊕ Held (K := K) C input) :=
  match table.lookup t.1.1 with
  | none => pure (.inl t.1)
  | some block => block.body.exec model
      (fun l v s => if h : Agree C s input then pure (.inr ⟨(l, v, s), h⟩) else pure (.inl (l, v, s)))
      (upd t.1.2.2 block.param t.1.2.1)

theorem stepI_val (model : Model F M α) (table : List (K × Block V K F)) (C : Finset V)
    (hb : BlocksReadOnly C table) (input : V → α) (t : Held (K := K) C input) :
    Sum.map id Subtype.val <$> stepI model table C input t = step model table t.1 := by
  rcases t with ⟨⟨label, payload, store⟩, ht⟩
  simp only [stepI, step]
  cases hl : table.lookup label with
  | none => rw [map_pure]; rfl
  | some block =>
    obtain ⟨hp, hd, -⟩ : block.param ∉ C ∧ Disjoint block.body.binders C ∧
        block.body.toRegion.fv ⊆ insert block.param C := hb (label, block) (lookup_mem table hl)
    simp only
    rw [exec_map]
    refine body_exec_congr model C _ _ _ _ hd fun l v s hs => ?_
    have hs' : Agree C s input := fun r hr => by
      rw [hs r hr]
      have : r ≠ block.param := fun e => hp (e ▸ hr)
      simp only [upd, this, ite_false]
      exact ht r hr
    simp only [hs', ↓reduceDIte, map_pure, Sum.map_inr]

theorem restore_held {C : Finset V} {input store : V → α} (h : Agree C store input) :
    restore C input store = store := funext fun r => by
  by_cases hr : r ∈ C
  · simp [restore, hr, h r hr]
  · simp [restore, hr]

variable [Iterate M] [LawfulElgotMonad M]

/-- **Invariant**: from a transfer holding the captures, the mutable
iteration equals the restored iteration. -/
theorem iter_step_eq_stepC (model : Model F M α) (table : List (K × Block V K F)) (C : Finset V)
    (hb : BlocksReadOnly C table) (input : V → α) (t : Held (K := K) C input) :
    iter (step model table) t.1 = iter (stepC model table C input) t.1 := by
  have u₁ := congrFun (LawfulElgotMonad.uniformity (stepI model table C input) (step model table) Subtype.val
    (by
      funext t'
      change stepI model table C input t' >>= (fun r => pure (Sum.map id Subtype.val r)) = pure t'.1 >>= _
      rw [pure_bind, bind_pure_comp, stepI_val model table C hb input t'])) t
  have u₂ := congrFun (LawfulElgotMonad.uniformity (stepI model table C input) (stepC model table C input)
    Subtype.val (by
      funext t'
      change stepI model table C input t' >>= (fun r => pure (Sum.map id Subtype.val r)) = pure t'.1 >>= _
      rw [pure_bind, bind_pure_comp, stepI_val model table C hb input t']
      simp only [stepC, restore_held t'.2])) t
  change iter (stepI model table C input) t = pure t.1 >>= _ at u₁ u₂
  rw [pure_bind] at u₁ u₂
  exact u₁.symm.trans u₂

omit [DecidableEq V] [DecidableEq K] in
/-- A step that commutes with projecting the store away iterates likewise. -/
theorem iter_obs (f : Transfer V K α → M (Transfer V K α ⊕ Transfer V K α))
    (g : K × α → M ((K × α) ⊕ (K × α))) (commutes : ∀ t, Sum.map obs obs <$> f t = g (obs t))
    (t : Transfer V K α) : obs <$> iter f t = iter g (obs t) := by
  let observed := mapReturn f (fun result => pure (obs result))
  have square : (observed >=> liftPure (Sum.map id obs)) = (liftPure obs >=> g) := by
    funext transfer
    change (observed transfer >>= liftPure (Sum.map id obs)) = (pure (obs transfer) >>= g)
    rw [pure_bind, ← commutes transfer, ← bind_pure_comp]
    simp only [observed, mapReturn, bind_assoc]
    congr 1
    funext result
    cases result <;> simp [liftPure]
  have natural := congrFun (LawfulElgotMonad.naturality f (fun result => pure (obs result))) t
  have uniform := congrFun (LawfulElgotMonad.uniformity observed g obs square) t
  have result := natural.trans uniform
  change (iter f t >>= fun exit => pure (obs exit)) = (pure (obs t) >>= iter g) at result
  simpa using result

/-- **Read-only captures**: the actual mutable run projects to the lexical run. -/
theorem run_readOnly_obs (model : Model F M α) (graph : CFG V K F) (C : Finset V)
    (h : ReadOnly C graph) (input : V → α) :
    obs <$> Cyclic.run model graph input = Cyclic.runSSA model graph input := by
  have hb : BlocksReadOnly C graph.blocks := h.2
  have h1 : Cyclic.run model graph input =
      graph.entry.exec model (fun l v next => iter (stepC model graph.blocks C input) (l, v, next)) input := by
    unfold Cyclic.run
    exact body_exec_congr model C _ _ _ _ h.1 fun l v s hs =>
      iter_step_eq_stepC model graph.blocks C hb input ⟨(l, v, s), hs⟩
  rw [h1, CFG.Cyclic.runSSA, CFG.Body.evalJump]
  simp only [CFG.Body.exec_eq_evalRTL, map_bind, bind_assoc, pure_bind]
  apply bind_congr
  intro transfer
  exact iter_obs _ _ (stepC_encoding model graph.blocks C hb input) _

omit [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M] [DecidableEq K] in
/-- Packet closure is read-only captures with no captures. -/
theorem readOnly_empty_iff (graph : CFG V K F) :
    ReadOnly (∅ : Finset V) graph ↔ CFG.Cyclic.RoundTrip.PacketClosed graph := by
  simp [ReadOnly, CFG.Cyclic.RoundTrip.PacketClosed, CFG.Cyclic.RoundTrip.PacketClosedTable]

end Silmaril.Proofs.SSA.LambdaRTL.CFG.Captures
