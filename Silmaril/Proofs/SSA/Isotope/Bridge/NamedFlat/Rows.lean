module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Erasure
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Semantics

/-! # Proofs: lexical runs of row-environment elaborations -/

@[expose] public section

namespace Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Erasure

open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat Silmaril.SSA.LambdaRTL
open Silmaril.Elgot (Iterate LawfulElgotMonad iter liftPure mapReturn flattenBody flatten)
open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Interaction (splitTransfer Transfer BlockInput)

universe u v

variable {m : Type u → Type u} [Monad m] [LawfulMonad m] {F : Type v} {V K α : Type u}
variable {n : Nat}
variable (instr : LambdaSSA.Semantics.Erasure.Primitive m F α)
  (bad : {A : Type u} → m A)
  (bad_bind : ∀ {A B : Type u} (k : A → m B), (bad >>= k) = bad)

local notation "evalRegion" => LambdaSSA.Semantics.Erasure.region

variable [DecidableEq V] [DecidableEq K] [Iterate m]

/-- The capture names agree with an environment that holds the store at
every capture. -/
theorem agrees_first (captures : Fin n → V) {store : V → Value α} {env : Env α}
    (inputs : ∀ i : Fin n, env i.val = store (captures i)) : Agrees (first captures) store env := by
  intro name slot found
  unfold first at found
  have eq : captures slot = name :=
    of_decide_eq_true (List.find?_some (p := fun i : Fin n => decide (captures i = name)) found)
  simpa [eq] using inputs slot

include bad_bind

theorem entry_erasedW (rows : V → Names V (n + 1)) (graph : CFG V K F) (exits : List K) (captures : Fin n → V)
    {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborateWith rows graph exits captures = some target)
    (store : V → Value α) (env : Env α)
    (inputs : ∀ i : Fin n, env i.val = store (captures i)) :
    (graph.entry.evalJump (erasureModel instr bad) store >>= fun p => pure (treeNumber (labelIndex graph.blocks exits) p)) =
      evalRegion bad bad instr env target.entry.erase := by
  simp only [elaborateWith, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
  obtain ⟨entry, compiled, blocks, _, rfl⟩ := accepted
  exact body_erased instr bad bad_bind _ _ compiled (agrees_first captures inputs)

theorem block_erasedW (rows : V → Names V (n + 1)) (graph : CFG V K F) (exits : List K) (captures : Fin n → V)
    {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborateWith rows graph exits captures = some target)
    (i : Fin graph.blocks.length) (store : V → Value α) (env : Env α) (payload : Value α)
    (row : Agrees (rows graph.blocks[i].2.param) (upd store graph.blocks[i].2.param payload) (extend env payload)) :
    (graph.blocks[i].2.body.evalJump (erasureModel instr bad) (upd store graph.blocks[i].2.param payload) >>=
      fun p => pure (treeNumber (labelIndex graph.blocks exits) p)) =
      evalRegion bad bad instr (extend env payload) (target.block i).erase := by
  simp only [elaborateWith, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
  obtain ⟨entry, _, blocks, compiled, rfl⟩ := accepted
  exact body_erased instr bad bad_bind _ _ (tabulate_at compiled i) row

variable [LawfulElgotMonad m]

/-- **Lexical simulation** for any row environment whose rows agree with the
run's store and environment. -/
theorem run_erasedW (rows : V → Names V (n + 1)) (graph : CFG V K F) (exits : List K) (captures : Fin n → V)
    {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborateWith rows graph exits captures = some target)
    (store : V → Value α) (env : Env α)
    (inputs : ∀ i : Fin n, env i.val = store (captures i))
    (rowsAgree : ∀ (i : Fin graph.blocks.length) (payload : Value α),
      Agrees (rows graph.blocks[i].2.param) (upd store graph.blocks[i].2.param payload) (extend env payload)) :
    (CFG.Cyclic.runSSA (erasureModel instr bad) graph store >>= fun p => pure (treeExitNumber exits p)) =
      evalRegion bad bad instr env target.erase := by
  let number := treeNumber (labelIndex graph.blocks exits) (α := α)
  let encode := splitTransfer graph.blocks.length ∘ number
  let namedStep := CFG.Cyclic.stepSSA (erasureModel instr bad) graph.blocks store
  let indexedStep (p : BlockInput α graph.blocks.length) :=
    evalRegion bad bad instr (extend env p.2) (target.block p.1).erase >>= fun out =>
      pure (splitTransfer graph.blocks.length out)
  let delayed (p : Transfer α ⊕ BlockInput α graph.blocks.length) :=
    Sum.elim (pure ∘ Sum.inl) (fun b => indexedStep b >>= fun next => pure (.inr next)) p
  let numberedStep := mapReturn namedStep (fun p => pure (treeExitNumber exits p))
  have commute : (numberedStep >=> liftPure (Sum.map id encode)) = (liftPure encode >=> delayed) := by
    funext p
    rcases p with ⟨label, payload⟩
    have split := split_number (F := F) (V := V) (label := label) (payload := payload) graph.blocks exits
    cases hit : graph.blocks.findFinIdx? (fun item => label == item.1) with
    | none =>
      have found : graph.blocks.lookup label = none := by rw [lookup_index, hit]; rfl
      simp [numberedStep, namedStep, CFG.Cyclic.stepSSA, found, mapReturn, Bind.kleisliRight, liftPure,
        encode, number, delayed, split, hit]
    | some i =>
      have found : graph.blocks.lookup label = some graph.blocks[i].2 := by rw [lookup_index, hit]; rfl
      simp only [numberedStep, namedStep, CFG.Cyclic.stepSSA, found, ← bind_pure_comp, mapReturn,
        Bind.kleisliRight, liftPure, Function.comp_apply, bind_assoc, pure_bind, Sum.elim_inr, Sum.map_inr]
      have atBlock : encode (label, payload) = .inr (i, payload) := split.trans (by rw [hit])
      rw [atBlock]
      simp only [delayed, indexedStep, Sum.elim_inr, bind_assoc, pure_bind]
      rw [← block_erasedW instr bad bad_bind rows graph exits captures accepted i store env payload
        (rowsAgree i payload)]
      simp only [bind_assoc, pure_bind]
      rfl
  have loop (p : K × Value α) :
      (iter namedStep p >>= fun q => pure (treeExitNumber exits q)) =
        Sum.elim pure (iter indexedStep) (encode p) := by
    calc
      _ = iter numberedStep p := congrFun (LawfulElgotMonad.naturality namedStep _) p
      _ = iter delayed (encode p) := by
        simpa [Bind.kleisliRight, liftPure] using congrFun (LawfulElgotMonad.uniformity _ _ _ commute) p
      _ = _ := congrFun (iterate_delayed indexedStep) (encode p)
  change (graph.entry.evalJump (erasureModel instr bad) store >>= iter namedStep) >>= _ =
    (evalRegion bad bad instr env target.entry.erase >>= fun out =>
      Sum.elim pure (iter indexedStep) (splitTransfer graph.blocks.length out))
  rw [bind_assoc, ← entry_erasedW instr bad bad_bind rows graph exits captures accepted store env inputs]
  simp only [bind_assoc, pure_bind]
  exact congrArg _ (funext loop)

/-- **Capture-exposing elaboration**: the lexical run simulates the
elaborated graph, with blocks reading the captures. -/
theorem run_erasedCaptures (graph : CFG V K F) (exits : List K) (captures : Fin n → V)
    {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborateCaptures graph exits captures = some target)
    (store : V → Value α) (env : Env α)
    (inputs : ∀ i : Fin n, env i.val = store (captures i)) :
    (CFG.Cyclic.runSSA (erasureModel instr bad) graph store >>= fun p => pure (treeExitNumber exits p)) =
      evalRegion bad bad instr env target.erase :=
  run_erasedW instr bad bad_bind (captureNames captures) graph exits captures accepted store env inputs
    fun _ payload => agrees_bind (agrees_first captures inputs) _ payload

end Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Erasure
