module

public import Silmaril.SSA.NativeEquations.Decisions.Model
import Silmaril.Proofs.SSA.NativeEquations.DecisionTrees

/-! # Both term interpreters follow the two replies at every action -/

public section

namespace SSA.NativeEquations.Decisions.Proofs

attribute [local instance] types effects

variable {E : Type}

local notation "yes" => (Tree.ret (Sum.inl ()) : Tree (Reply E) (Unit ⊕ Unit))
local notation "no" => (Tree.ret (Sum.inr ()) : Tree (Reply E) (Unit ⊕ Unit))

private theorem interp_tests (b : Body E) {Γ : Ctx (sig E)} (γ : (model E).ctx Γ) :
    (model E).interp (tests b) γ = expand yes no b := by
  induction b generalizing Γ with
  | leaf bit => cases bit <;> exact Tree.ret_bind _ _
  | node e l r il ir =>
    change Tree.bind (Tree.bind (Tree.ret ()) (fun _ => Tree.node (some e) Tree.ret)) _ = _
    erw [Tree.ret_bind, Tree.bind_node]
    congr 1
    funext z
    erw [Tree.ret_bind]
    cases z with
    | inl u => exact il (Γ := .unit :: Γ) (γ, u)
    | inr u => exact ir (Γ := .unit :: Γ) (γ, u)

theorem interp_source (b : Body E) :
    (model E).interp (source b) () = run b () () := by
  have body : (model E).interp (step b) = fun _ => marked b yes no := by
    funext γ
    change Tree.bind (Tree.bind (Tree.ret ()) (fun _ => Tree.node none Tree.ret)) _ = _
    erw [Tree.ret_bind, Tree.bind_node]
    congr 1
    funext z
    erw [Tree.ret_bind]
    exact interp_tests b (Γ := [.sum .unit .unit, .unit]) (γ, z)
  change Tree.bind (Tree.ret ()) (fun a => (M E).iter ((model E).interp (step b)) ((), a)) = _
  erw [body, Tree.ret_bind]
  rfl

theorem source_necessary {b c : Body E} (h : Eqv (source b) (source c)) : b = c := by
  have he := congrFun ((model E).sound h) ()
  rw [interp_source, interp_source] at he
  exact run_inj () () he

open Silmaril.Isotope Silmaril.Isotope.LetIter
open Silmaril.Isotope.LetIter.LocallyNameless

local notation "J" => instructions E

private theorem denote_tests (b : Body E) {n : Nat} {β : BoundCtx (Silmaril.Ty Empty) n}
    (ρ : Silmaril.Isotope.Semantics.BoundEnv D β) :
    (testsTyped β b).denote D J (fun x => x.elim) ρ = expand yes no b := by
  induction b generalizing n with
  | leaf bit => cases bit <;> exact Tree.ret_bind _ _
  | node e l r il ir =>
    change Tree.bind (Tree.bind (Tree.ret ()) (fun _ => Tree.node (some e) Tree.ret)) _ = _
    erw [Tree.ret_bind, Tree.bind_node]
    congr 1
    funext z
    erw [Tree.ret_bind]
    cases z with
    | inl u => exact il (ρ.snoc (A := U) u)
    | inr u => exact ir (ρ.snoc (A := U) u)

theorem denote_native (b : Body E) :
    (typed b).denote D J (fun x => x.elim) (fun i => Fin.elim0 i) = run b () () := by
  let ρ : Silmaril.Isotope.Semantics.BoundEnv D .nil := fun i => Fin.elim0 i
  let body (a : Unit) := Tree.bind (Tree.bind (Tree.ret ()) (fun _ => Tree.node none Tree.ret))
    (fun z => (testsTyped ((BoundCtx.nil.snoc U).snoc Bit) b).denote D J (fun x => x.elim)
      ((ρ.snoc (A := U) a).snoc (A := Bit) z))
  have hb (a : Unit) : body a = marked b yes no := by
    unfold body
    erw [Tree.ret_bind, Tree.bind_node]
    congr 1
    funext z
    erw [Tree.ret_bind]
    exact denote_tests b _
  change Tree.bind (Tree.ret ()) (fun a => (M E).iter
    (fun p => Tree.bind (body p.2) Tree.ret) ((), a)) = _
  simp only [hb]
  erw [Tree.ret_bind, Tree.bind_ret]
  rfl

theorem native_necessary {b c : Body E} (h : AbortEquiv false .nil .nil (native b) (native c) U) :
    b = c := by
  have hp : Silmaril.Isotope.Semantics.InstructionModel.RespectsPure (ε := Bool) J :=
    fun _ h => nomatch h
  have he := LetIter.Semantics.Categorical.denote_eq_of_abortEquiv_nil Empty.elim J hp h
    (typed b) (typed c) (fun i => Fin.elim0 i)
  rw [denote_native, denote_native] at he
  exact run_inj () () he

end SSA.NativeEquations.Decisions.Proofs
