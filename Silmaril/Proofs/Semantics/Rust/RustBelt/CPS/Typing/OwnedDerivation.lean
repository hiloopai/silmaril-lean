module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Borrow.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Primitive.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Conditional.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.PathJump.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Linking.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Transport.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Reborrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.LetCall.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Recursive.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Packed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.BoxAccess.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.OwnedRead.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Nested.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Read.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Share.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Copy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Write.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Traits.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Inclusion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Variance.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.OwnedDerivation
open Iris Iris.BI Iris.ProgramLogic Lifetime

private theorem value_closed (v : Value) (scope : List String) : v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (by simp)

private theorem value_fixed (v w : Value) (x : String) : v.toExpr.subst x w.toExpr = v.toExpr :=
  subst_eq_self_of_closed _ _ _ v.closed (by simp)

private theorem path_closed {scope : List String} {p : Expr} (bound : PathBound scope p) :
    p.Closed scope := by
  induction bound with
  | var bound => simp [Expr.Closed, Expr.isClosed, bound]
  | offset _ ih => simpa [Expr.Closed, Expr.isClosed] using ih

private theorem jump_argument_closed {scope : List String} {T : OwnedDerivation.Context} {p : Expr}
    (arg : JumpArgument scope T p) : p.Closed scope := by
  cases arg with
  | var bound => exact path_closed (.var bound)
  | value v => exact value_closed v scope
  | offset base _ _ => exact path_closed (.offset base)

private theorem path_weaken {scope scope' : List String} {p : Expr} (bound : PathBound scope p)
    (includeScope : ∀ x ∈ scope, x ∈ scope') : PathBound scope' p := by
  induction bound with
  | var bound => exact .var (includeScope _ bound)
  | offset _ ih => exact .offset ih

private theorem paired_lookup {α β : Type} {xs : List α} {ys : List β} {i : Nat} {b : β}
    (length : xs.length = ys.length) (lookup : ys[i]? = some b) : ∃ a, xs[i]? = some a := by
  obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp lookup
  have within' : i < xs.length := by rw [length]; exact within
  exact ⟨xs[i], List.getElem?_eq_some_iff.mpr ⟨within', rfl⟩⟩

private theorem are_closed_of_members {scope : List String} {es : List Expr}
    (closed : ∀ e ∈ es, e.Closed scope) : Expr.areClosed scope es = true := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have head := closed e List.mem_cons_self
    have tail := ih (fun e' mem => closed e' (List.mem_cons_of_mem _ mem))
    simp [Expr.areClosed, head, tail]

private theorem named_binders (xs : List String) : Binder.names (xs.map Binder.named) = xs := by
  simp [Binder.names, List.filterMap_map, Binder.name?, Function.comp_def]

private theorem named_cont_binders (label : String) (params : List String) :
    Binder.names (.named label :: params.map Binder.named) = label :: params := by
  change label :: Binder.names (params.map Binder.named) = _
  rw [named_binders]

private def closureParameter {n : Nat} (scheme : FunctionScheme n) : scheme.Parameter :=
  match scheme with
  | .fixed _ => ()
  | .forLifetimes (m := m) _ => Vector.replicate m static
  | .recursiveCallable signature => Vector.replicate signature.binders static

section Closure

attribute [local simp] Expr.letIn Expr.isClosed Expr.areClosed Binder.names Binder.name?
  List.filterMap newExpr deleteExpr memcpyExpr sumUnitExpr sumMemcpyExpr sumPayloadPath

private theorem jump_paths_closed {n : Nat} {scope T label} (paths : Vector Expr n)
    (arguments : ∀ i : Fin n, JumpArgument scope T paths[i.val]) (targetBound : label ∈ scope) :
    (Expr.app (.var label) paths.toList).Closed scope := by
  have closedArgs : Expr.areClosed scope paths.toList = true := by
    apply are_closed_of_members
    intro path mem
    obtain ⟨i, within, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp mem)
    exact jump_argument_closed (arguments ⟨i, within⟩)
  simp [Expr.Closed, targetBound, closedArgs]

private theorem parameter_member {n : Nat} (params : Vector String n) (i : Fin n) :
    params[i.val] ∈ params.toList :=
  Vector.mem_toList_iff.mpr (Vector.mem_iff_getElem.mpr ⟨i.val, i.isLt, rfl⟩)

private theorem selected_case_closed {n : Nat} {scope label} (params : Vector String n)
    (position : Fin n) (arms : Bool → Expr)
    (closed : ∀ b, (arms b).Closed (label :: (params.toList ++ scope))) :
    (Expr.case (.var params[position.val]) [arms false, arms true]).Closed
      (label :: (params.toList ++ scope)) := by
  have bound := List.mem_cons_of_mem label (List.mem_append_left scope (parameter_member params position))
  simp [Expr.Closed, bound, closed false, closed true]

private theorem let_cont_closed {label : String} {params scope : List String} {cont next : Expr}
    (closedCont : cont.Closed (label :: (params ++ scope))) (closedNext : next.Closed (label :: scope)) :
    (Expr.letCont (.named label) (params.map Binder.named) cont next).Closed scope := by
  simp only [Expr.letCont, Expr.Closed, Expr.letIn, Expr.isClosed, Expr.areClosed,
    named_cont_binders, List.cons_append, closedCont]
  simpa using closedNext

private theorem fork_child_closed {ret : String} {scope : List String} {size : Nat} {child : Expr}
    (closed : child.Closed (ret :: scope)) : (forkChild ret size child).Closed scope := by
  apply let_cont_closed (params := ["result"]) _ closed
  simp [Expr.Closed, value_closed]

theorem primitive_instruction_closed {scope L required input rhs output}
    (instr : PrimitiveInstruction scope L required input rhs output) : rhs.Closed scope := by
  cases instr with
  | new => simp [Expr.Closed, value_closed]
  | intLiteral => rfl
  | boolLiteral => exact value_closed _ _
  | path bound _ => exact path_closed bound
  | intOp _ left right => simp [Expr.Closed, path_closed left, path_closed right]
  | delete _ bound => simp [Expr.Closed, path_closed bound, value_closed]
  | assign _ dst src _ => simp [Expr.Closed, path_closed dst, path_closed src]
  | deref _ bound _ => simpa [Expr.Closed] using path_closed bound
  | derefCoreOwner _ bound _ | derefCoreUnique _ bound _ _ =>
    simp [Expr.Closed, path_closed bound]
  | memcpy dst src _ _ => simp [Expr.Closed, path_closed dst, path_closed src, value_closed]
  | sumUnit bound _ _ | coreSumUnit bound _ _ => simp [Expr.Closed, path_closed bound]
  | sumAssign _ dst src _ _ =>
    simp [Expr.Closed, sumAssignExpr, sumUnitExpr, sumPayloadPath, path_closed dst, path_closed src]
  | sumMemcpy dst src _ _ _ =>
    simp [Expr.Closed, sumMemcpyExpr, sumUnitExpr, sumPayloadPath, path_closed dst, path_closed src, value_closed]

private theorem function_intro_closed {scope : List String} {n : Nat} (fn : FunctionIntro n)
    (closed : fn.body.Closed (fn.bodyScope scope)) : fn.expr.Closed scope := by
  have weakened : fn.body.Closed (fn.self :: fn.ret :: (fn.params.toList ++ scope)) := by
    apply closed_weaken _ closed
    simp only [FunctionIntro.bodyScope, List.mem_cons, List.mem_append]
    intro p mem
    rcases mem with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (List.mem_filter.mp h).1))
  simpa [FunctionIntro.expr, Expr.Closed, List.filterMap_map, Function.comp_def] using weakened

private theorem sum_case_closed {scope p} {variants : List Layout} {arms : List (Expr × CaseMode)}
    (bound : PathBound scope p) (length : variants.length = arms.length)
    (branches : ∀ (i : Nat) (payload : Layout) (e : Expr) (mode : CaseMode), variants[i]? = some payload →
      arms[i]? = some (e, mode) → e.Closed scope) :
    (Expr.case (.read .na1 p) (arms.map Prod.fst)).Closed scope := by
  simp only [Expr.Closed, Expr.isClosed, path_closed bound, Bool.true_and]
  apply are_closed_of_members
  intro e mem
  obtain ⟨⟨branch, mode⟩, member, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, arm⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨payload, lookup⟩ := paired_lookup length arm
  exact branches i payload branch mode lookup arm

theorem body_closed {ret returnL scope T e localCont L returnTy required} (derivation : Body ret returnL scope T e localCont L returnTy required) : e.Closed scope := by
  induction derivation with
  | letInstr instr _ _ _ ih => simpa [Expr.Closed, primitive_instruction_closed instr] using ih
  | letFunctionInstr fn _ _ _ _ _ _ _ _ calleeIH tailIH =>
    simpa [Expr.Closed, function_intro_closed fn (calleeIH (closureParameter fn.scheme) static)] using tailIH
  | seqInstr instr _ _ ih => simpa [Expr.Closed, primitive_instruction_closed instr] using ih
  | permute _ _ ih => exact ih
  | consequence _ _ _ _ ih => exact ih
  | ifBool bound _ _ _ yes no =>
    simp [Expr.Closed, Expr.isClosed, Expr.areClosed, path_closed bound, yes, no]
  | releaseValue _ _ ih => exact ih
  | letpath _ bound _ _ ih => simpa [Expr.Closed, path_closed bound] using ih
  | @caseOwn ret returnL returnTy required L localCont scope T rest p owner variants arms bound _ _ length _ _ ih =>
    exact sum_case_closed bound length ih
  | shareUnique _ _ _ _ ih => exact ih
  | aliasShared _ bound _ _ ih => simpa [Expr.Closed, path_closed bound] using ih
  | releaseShared _ _ ih => exact ih
  | borrowBox _ _ _ ih => exact ih
  | releaseUnique _ _ ih => exact ih
  | reborrowUnique _ _ _ _ ih => exact ih
  | @caseUnique ret returnL returnTy required L localCont scope T rest p κ variants arms bound _ _ length _ ih =>
    simp only [Expr.Closed, Expr.isClosed, path_closed bound, Bool.true_and]
    apply are_closed_of_members
    intro e mem
    obtain ⟨i, lookupArm⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨payload, lookup⟩ := paired_lookup length lookupArm
    exact ih i payload e lookup lookupArm
  | @caseBorrow ret returnL returnTy required L localCont scope T rest p κ variants kind arms bound _ _ length _ ih =>
    exact sum_case_closed bound length ih
  | deleteParts bound _ _ _ ih => simpa [Expr.Closed, path_closed bound, value_closed] using ih
  | productContext _ _ ih => exact ih
  | contContext _ _ ih => exact ih
  | contConsequence _ _ ih => exact ih
  | lifetimeContext _ _ ih => exact ih
  | equalizeLifetime _ ih => exact ih
  | newLifetime _ _ ih => simpa [Expr.Closed, newLifetimeExpr] using ih static
  | newLifetimeWithAtom _ _ ih => simpa [Expr.Closed, newLifetimeExpr] using ih 1
  | endLifetime _ ih => simpa [Expr.Closed, endLifetimeExpr] using ih
  | jump retBound bound _ _ => simp [Expr.Closed, retBound, bound]
  | @jumpLocal ret returnL returnTy required L entryL localCont n scope T label slots args bound targetBound _ _ _ =>
    have closedArgs : Expr.areClosed scope (args.toList.map Expr.var) = true := by
      apply are_closed_of_members
      rintro e mem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      exact path_closed (.var (bound x hx))
    simp [Expr.Closed, targetBound, closedArgs]
  | letContWithContract _ _ _ _ _ _ _ _ contIH tailIH =>
    exact let_cont_closed (closed_weaken _ contIH (fun _ mem => List.mem_cons_of_mem _ mem)) tailIH
  | letContRecWithContract _ _ _ _ _ _ _ _ contIH tailIH => exact let_cont_closed contIH tailIH
  | letJumpSelect paths instruction _ _ jump =>
    simpa [Expr.Closed, primitive_instruction_closed instruction] using
      jump_paths_closed paths jump.arguments (List.mem_cons_of_mem _ jump.targetBound)
  | letContRecSelect params position _ arms _ _ _ _ _ _ contIH tailIH =>
    exact let_cont_closed (selected_case_closed params position arms contIH) tailIH
  | jumpSelect paths _ _ arguments targetBound _ _ _ | jumpTemplate paths arguments targetBound _ _ _ =>
    exact jump_paths_closed paths arguments targetBound
  | returnBox retBound bound _ => simp [Expr.Closed, retBound, bound]
  | @letFunction _ _ _ _ _ _ _ scope _ _ calleeRet _ _ params scheme _ _ _ _ _ calleeIH tailIH =>
    have closed := closed_weaken _ (calleeIH (closureParameter scheme) static)
      (larger := calleeRet :: (params.toList ++ scope))
      (by
        intro x member
        rcases List.mem_cons.mp member with rfl | member
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ member))
    simpa [Expr.Closed, List.filterMap_map, Function.comp_def] using
      Bool.and_eq_true_iff.mpr ⟨tailIH, closed⟩
  | @letRecFunction _ _ _ _ _ _ _ scope _ _ self calleeRet _ _ params scheme _ _ _ _ _ _
      calleeIH tailIH =>
    have closed := closed_weaken _ (calleeIH (closureParameter scheme) static)
      (larger := self :: calleeRet :: (params.toList ++ scope))
      (by
        intro x member
        simp only [List.mem_cons, List.mem_append] at member ⊢
        rcases member with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h)))
    simpa [Expr.Closed, List.filterMap_map, Function.comp_def] using
      Bool.and_eq_true_iff.mpr ⟨tailIH, closed⟩
  | @letRecFunctionCapture _ _ _ _ _ _ _ _ scope _ _ self calleeRet _ _ _ params scheme _ _ _ _ _ _ _ _ _
      calleeIH tailIH =>
    have closed := closed_weaken _ (calleeIH (closureParameter scheme) static)
      (larger := self :: calleeRet :: (params.toList ++ scope))
      (by
        intro x member
        simp only [List.mem_cons, List.mem_append] at member ⊢
        rcases member with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (List.mem_filter.mp h).1)))
    simpa [Expr.Closed, List.filterMap_map, Function.comp_def] using
      Bool.and_eq_true_iff.mpr ⟨tailIH, closed⟩
  | @callTemplate _ _ _ _ _ _ _ scope _ _ fn label _ _ _ _ args fnBound bound targetBound _ _ _ _ _ _ _ _ _ =>
    have closedArgs := are_closed_of_members (fun p mem => path_closed (bound p mem))
    simp [Typing.callTo, Expr.Closed, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?,
      path_closed fnBound, targetBound, closedArgs, endLifetimeExpr]
  | @letCallWithInclusion _ _ _ _ _ _ _ scope _ _ fn out next _ _ args _ _ _ fnBound bound _ _ _ _ _ _ ih =>
    apply let_cont_closed (params := [out])
    · exact closed_weaken _ ih (fun _ mem => List.mem_cons_of_mem _ mem)
    · have argClosed : Expr.areClosed ("_k" :: scope) (args.toList.map Expr.var) = true := by
        apply are_closed_of_members
        rintro e mem
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
        exact path_closed (.var (List.mem_cons_of_mem _ (bound x hx)))
      have wrapper : (Expr.recursive .anon [.named "_r"]
          (.letIn .anon endLifetimeExpr (.app (.var "_k") [.var "_r"]))).Closed ("_k" :: scope) := rfl
      change ((Expr.var fn).isClosed ("_k" :: scope) &&
        (_ && Expr.areClosed ("_k" :: scope) (args.toList.map Expr.var))) = true
      exact Bool.and_eq_true_iff.mpr ⟨path_closed (.var (List.mem_cons_of_mem _ fnBound)),
        Bool.and_eq_true_iff.mpr ⟨wrapper, argClosed⟩⟩
  | forkSend _ _ result _ bound _ _ _ _ workerIH tailIH =>
    have child := closed_weaken _ (fork_child_closed (size := result.width) workerIH) bound
    simpa [Expr.Closed, child] using tailIH
  | forgetFunction _ _ ih => exact ih

theorem instruction_closed {scope L required input rhs output}
    (instr : Instruction scope L required input rhs output) : rhs.Closed scope := by
  cases instr with
  | primitive derivation => exact primitive_instruction_closed derivation
  | function fn _ _ _ _ callee =>
    exact function_intro_closed fn (body_closed (callee (closureParameter fn.scheme) static))

end Closure

private theorem close_cons (x : String) (v : Value) (env : Environment) (e : Expr) :
    Environment.close ((x, v) :: env) e = env.close (e.subst x v.toExpr) := rfl

private theorem close_append (env more : Environment) (e : Expr) :
    (env ++ more : Environment).close e = more.close (env.close e) := by
  simp [Environment.close, List.foldl_append]

private theorem close_extend (env : Environment) (x : String) (v : Value) (e : Expr) :
    Environment.close (env ++ [(x, v)]) e = (env.close e).subst x v.toExpr :=
  close_append env [(x, v)] e

private theorem close_value (env : Environment) (v : Value) : env.close v.toExpr = v.toExpr := by
  induction env with
  | nil => rfl
  | cons pair env ih =>
    obtain ⟨x, w⟩ := pair
    rw [close_cons, value_fixed, ih]

private theorem close_scoped (env : Environment) (e : Expr) {scope : List String}
    (closed : e.Closed scope) (disjoint : ∀ x ∈ env.names, x ∉ scope) : env.close e = e := by
  induction env with
  | nil => rfl
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    rw [close_cons, subst_eq_self_of_closed _ x v.toExpr closed (disjoint x List.mem_cons_self)]
    exact ih (fun y mem => disjoint y (List.mem_cons_of_mem _ mem))

private theorem close_closed (env : Environment) (e : Expr) (closed : e.Closed []) :
    env.close e = e :=
  close_scoped env e closed (by simp)

/-- Restrict closure to the first binding of each name available to the child. -/
private def restrictEnv : Environment → List String → Environment
  | [], _ => []
  | (name, value) :: env, scope =>
    if name ∈ scope then (name, value) :: restrictEnv env (scope.erase name)
    else restrictEnv env scope

private theorem restrict_env_names (env : Environment) (scope : List String) (distinct : scope.Nodup)
    (available : scope ⊆ env.names) : (restrictEnv env scope).names.Perm scope := by
  induction env generalizing scope with
  | nil =>
    cases scope with
    | nil => exact .refl _
    | cons name rest => exact (List.not_mem_nil (available List.mem_cons_self)).elim
  | cons binding env ih =>
    obtain ⟨name, value⟩ := binding
    by_cases member : name ∈ scope
    · rw [restrictEnv, ite_eq_left member]
      have tail : scope.erase name ⊆ Environment.names env := by
        intro x mem
        rcases List.mem_cons.mp (available (List.erase_subset mem)) with eq | found
        · exact ((distinct.mem_erase_iff.mp mem).1 eq).elim
        · exact found
      exact (List.Perm.cons name (ih _ (distinct.erase _) tail)).trans (List.perm_cons_erase member).symm
    · rw [restrictEnv, ite_eq_right member]
      apply ih _ distinct
      intro x mem
      rcases List.mem_cons.mp (available mem) with rfl | found
      · exact (member mem).elim
      · exact found

private theorem close_restrict (env : Environment) (scope : List String) (distinct : scope.Nodup)
    (e : Expr) (closed : e.Closed scope) : env.close e = (restrictEnv env scope).close e := by
  induction env generalizing scope e with
  | nil => rfl
  | cons binding env ih =>
    obtain ⟨name, value⟩ := binding
    by_cases member : name ∈ scope
    · rw [restrictEnv, ite_eq_left member, close_cons, close_cons]
      apply ih _ (distinct.erase _) _
      apply closed_subst _ _ _ (value_closed value _)
      apply closed_weaken _ closed
      intro x here
      by_cases equal : x = name
      · exact List.mem_cons.mpr (.inl equal)
      · exact List.mem_cons.mpr (.inr ((List.mem_erase_of_ne equal).mpr here))
    · rw [restrictEnv, ite_eq_right member, close_cons, subst_eq_self_of_closed _ _ _ closed member]
      exact ih scope distinct e closed

private theorem close_var_fresh (env : Environment) (p : String) (fresh : p ∉ env.names) :
    env.close (.var p) = .var p := by
  induction env with
  | nil => rfl
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    change p ∉ x :: Environment.names env at fresh
    rw [List.mem_cons, not_or] at fresh
    rw [close_cons]
    simpa only [Expr.subst, ite_eq_right fresh.1] using ih fresh.2

private theorem close_var_value (env : Environment) (p : String) (bound : p ∈ env.names) :
    ∃ v : Value, env.close (.var p) = v.toExpr := by
  induction env with
  | nil => simp [Environment.names] at bound
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    change p ∈ x :: Environment.names env at bound
    rw [List.mem_cons] at bound
    rw [close_cons, Expr.subst]
    rcases bound with rfl | bound
    · exact ⟨v, by simpa using close_value env v⟩
    · split
      · exact ⟨v, close_value env v⟩
      · exact ih bound

private theorem close_var_of_mem (env : Environment) {x : String} {v : Value}
    (distinct : env.names.Nodup) (member : (x, v) ∈ env) :
    env.close (.var x) = v.toExpr := by
  induction env with
  | nil => contradiction
  | cons binding env ih =>
    obtain ⟨y, w⟩ := binding
    rcases List.mem_cons.mp member with eq | mem
    · cases eq
      simpa [close_cons, Expr.subst] using close_value env v
    · have nodup : (y :: Environment.names env).Nodup := distinct
      obtain ⟨fresh, distinctTail⟩ := List.nodup_cons.mp nodup
      have different : x ≠ y := fun eq => fresh (eq ▸ List.mem_map_of_mem mem)
      simpa only [close_cons, Expr.subst, ite_eq_right different] using ih distinctTail mem

private theorem close_named_args {n : Nat} (env : Environment) (names : Vector String n)
    (bound : ∀ p ∈ names.toList, p ∈ env.names) :
    ∃ args : Vector Value n, ∀ (i : Nat) (hi : i < n),
      env.close (.var names[i]) = args[i].toExpr := by
  classical
  have resolve (i : Fin n) : ∃ v : Value, env.close (.var names[i.val]) = v.toExpr := by
    have member : names[i.val] ∈ names.toList :=
      Vector.mem_toList_iff.mpr (Vector.mem_iff_getElem.mpr ⟨i.val, i.isLt, rfl⟩)
    exact close_var_value env _ (bound _ member)
  refine ⟨Vector.ofFn (fun i => (resolve i).choose), ?_⟩
  intro i hi
  simpa using (resolve ⟨i, hi⟩).choose_spec

private theorem argument_names {n : Nat} (params : Vector String n) (args : Vector Value n) :
    Environment.names (params.zip args).toList.reverse = params.toList.reverse := by
  simp [Environment.names, Vector.toList_zip, List.map_fst_zip]

private theorem close_parameter {n : Nat} (env : Environment)
    (params : Vector String n) (args : Vector Value n)
    (distinct : params.toList.Nodup) (fresh : ∀ p ∈ params.toList, p ∉ env.names)
    (i : Nat) (hi : i < n) :
    (env ++ (params.zip args).toList.reverse : Environment).close (.var params[i]) = args[i].toExpr := by
  have paramMem : params[i] ∈ params.toList :=
    Vector.mem_toList_iff.mpr (Vector.mem_iff_getElem.mpr ⟨i, hi, rfl⟩)
  rw [close_append, close_var_fresh env _ (fresh _ paramMem)]
  apply close_var_of_mem
  · rw [argument_names]
    exact (List.reverse_perm _).nodup_iff.mpr distinct
  · apply List.mem_reverse.mpr (Vector.mem_toList_iff.mpr (Vector.mem_iff_getElem.mpr ⟨i, hi, ?_⟩))
    simp

private theorem close_body (env : Environment) (extra : List String) (e : Expr)
    (closed : e.Closed (env.names ++ extra)) : (env.close e).Closed extra := by
  induction env generalizing e with
  | nil => exact closed
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    rw [close_cons]
    apply ih
    exact closed_subst _ _ _ (value_closed v _) closed

private theorem extended_names (env : Environment) (x : String) (v : Value)
    {scope : List String} (names : env.names.Perm scope) :
    (Environment.names (env ++ [(x, v)])).Perm (x :: scope) := by
  rw [Environment.names, List.map_append]
  exact (names.append_right [x]).trans List.perm_append_comm

private theorem extended_argument_names {n : Nat} (env : Environment)
    (params : Vector String n) (args : Vector Value n) {scope : List String}
    (names : env.names.Perm scope) :
    (env ++ (params.zip args).toList.reverse : Environment).names.Perm (params.toList ++ scope) := by
  rw [Environment.names, List.map_append]
  change (env.names ++ Environment.names (params.zip args).toList.reverse).Perm (params.toList ++ scope)
  rw [argument_names]
  exact (names.append (List.reverse_perm _)).trans List.perm_append_comm

private theorem close_for_params (env : Environment) {scope params : List String}
    (names : env.names.Perm scope) {e : Expr} (closed : e.Closed (params ++ scope)) :
    (env.close e).Closed params := by
  apply close_body
  apply closed_weaken _ closed
  intro p mem
  rcases List.mem_append.mp mem with mem | mem
  · exact List.mem_append_right _ mem
  · exact List.mem_append_left _ (names.mem_iff.mpr mem)

private theorem close_for_binder (env : Environment) (x : String) {scope : List String}
    (names : env.names.Perm scope) {e : Expr} (closed : e.Closed (x :: scope)) :
    (env.close e).Closed [x] :=
  close_for_params env names closed

private theorem scope_after (env : Environment) {scope : List String}
    (names : env.names.Perm scope) {e : Expr} (closed : e.Closed scope) :
    (env.close e).Closed [] := by
  apply close_body
  rw [List.append_nil]
  exact closed_weaken _ closed (fun _ mem => names.mem_iff.mpr mem)

section Substitution

attribute [local simp] Expr.letIn Expr.subst Expr.substEach Binder.names Binder.name?
  List.filterMap newExpr deleteExpr memcpyExpr sumUnitExpr sumAssignExpr sumMemcpyExpr sumPayloadPath value_fixed

private theorem close_let (env : Environment) (b : Binder) (rhs body : Expr)
    (fresh : ∀ x ∈ env.names, x ∉ Binder.names [b]) :
    env.close (.letIn b rhs body) = .letIn b (env.close rhs) (env.close body) := by
  induction env generalizing rhs body with
  | nil => rfl
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    have h : x ∉ Binder.names [.anon, b] := fresh x List.mem_cons_self
    have tail : ∀ y ∈ Environment.names env, y ∉ Binder.names [b] :=
      fun y mem => fresh y (List.mem_cons_of_mem _ mem)
    have step : (Expr.letIn b rhs body).subst x v.toExpr =
        .letIn b (rhs.subst x v.toExpr) (body.subst x v.toExpr) := by
      simp only [Expr.letIn, Expr.subst, Expr.substEach, ite_eq_right h]
    rw [close_cons, close_cons, close_cons, step]
    exact ih _ _ tail

private def visibleEnv (env : Environment) (binders : List String) : Environment :=
  env.filter (fun entry => !(binders.contains entry.1))

private theorem visible_env_names (env : Environment) (binders : List String) :
    (visibleEnv env binders).names = visibleScope env.names binders := by
  unfold visibleEnv visibleScope Environment.names
  rw [List.filter_map]
  rfl

private theorem close_rec_visible (env : Environment) (self : Binder) (params : List Binder) (body : Expr) :
    env.close (.recursive self params body) =
      .recursive self params ((visibleEnv env (Binder.names (self :: params))).close body) := by
  induction env generalizing body with
  | nil => rfl
  | cons binding env ih =>
    obtain ⟨x, v⟩ := binding
    by_cases h : x ∈ Binder.names (self :: params)
    · have drop : (!(Binder.names (self :: params)).contains x) = false := by
        rw [List.contains_eq_mem, decide_eq_true h]
        rfl
      unfold visibleEnv at ih ⊢
      rw [List.filter_cons, ite_eq_right (by rw [drop]; decide), close_cons]
      simp only [Expr.subst, ite_eq_left h]
      exact ih body
    · have keep : (!(Binder.names (self :: params)).contains x) = true := by
        rw [List.contains_eq_mem, decide_eq_false h]
        rfl
      unfold visibleEnv at ih ⊢
      rw [List.filter_cons, ite_eq_left keep, close_cons, close_cons]
      simp only [Expr.subst, ite_eq_right h]
      exact ih (body.subst x v.toExpr)

private theorem close_visible_var (env : Environment) (binders : List String) (p : String)
    (visible : p ∉ binders) : (visibleEnv env binders).close (.var p) = env.close (.var p) := by
  induction env with
  | nil => rfl
  | cons binding env ih =>
    obtain ⟨x, v⟩ := binding
    by_cases hides : x ∈ binders
    · have different : p ≠ x := fun eq => visible (eq ▸ hides)
      simpa [visibleEnv, close_cons, hides, different] using ih
    · by_cases equal : p = x
      · subst p
        simp [visibleEnv, close_cons, hides, close_value]
      · simpa [visibleEnv, close_cons, hides, equal] using ih

private theorem close_cont (env : Environment) (label : String) (params : List Binder) (cont : Expr)
    (fresh : ∀ x ∈ env.names, x ∉ Binder.names (.named label :: params)) :
    env.close (.recursive (.named label) params cont) =
      .recursive (.named label) params (env.close cont) := by
  induction env generalizing cont with
  | nil => rfl
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    have head := fresh x List.mem_cons_self
    rw [close_cons, close_cons]
    simp only [Expr.subst, ite_eq_right head]
    exact ih _ (fun y mem => fresh y (List.mem_cons_of_mem _ mem))

private theorem close_let_cont (env : Environment) {scope : List String}
    (label : String) (params : List String) (cont next : Expr)
    (names : env.names.Perm scope) (labelFresh : label ∉ scope)
    (paramFresh : ∀ p ∈ params, p ∉ label :: scope) :
    env.close (.letCont (.named label) (params.map Binder.named) cont next) =
      .letCont (.named label) (params.map Binder.named) (env.close cont) (env.close next) := by
  have fresh : ∀ x ∈ env.names, x ∉ Binder.names (.named label :: params.map Binder.named) := by
    intro x mem occurs
    rw [named_cont_binders] at occurs
    have xScope := names.mem_iff.mp mem
    rcases List.mem_cons.mp occurs with rfl | param
    · exact labelFresh xScope
    · exact paramFresh x param (List.mem_cons_of_mem _ xScope)
  have freshLabel : ∀ x ∈ env.names, x ∉ Binder.names [.named label] := by
    intro x mem
    simpa [Binder.names, Binder.name?] using
      (show x ≠ label from fun eq => labelFresh (eq ▸ names.mem_iff.mp mem))
  rw [Expr.letCont, close_let env _ _ _ freshLabel, close_cont _ _ _ _ fresh]
  rfl

private theorem close_new (env : Environment) (n : Int) :
    env.close (newExpr n) = newExpr n := by
  induction env with
  | nil => rfl
  | cons pair env ih => rcases pair with ⟨x, v⟩; simpa [close_cons] using ih

private theorem close_delete (env : Environment) (n : Int) (p : Expr) :
    env.close (deleteExpr n p) = deleteExpr n (env.close p) := by
  induction env generalizing p with
  | nil => rfl
  | cons pair env ih => rcases pair with ⟨x, v⟩; simpa [close_cons] using ih (p.subst x v.toExpr)

private theorem close_copy (env : Environment) (n : Int) (dst src : Expr) :
    env.close (memcpyExpr dst (.lit (.int n)) src) =
      memcpyExpr (env.close dst) (.lit (.int n)) (env.close src) := by
  induction env generalizing dst src with
  | nil => rfl
  | cons pair env ih =>
    rcases pair with ⟨x, v⟩
    simpa [close_cons] using ih (dst.subst x v.toExpr) (src.subst x v.toExpr)

private theorem close_sum_unit (env : Environment) (tag : Int) (p : Expr) :
    env.close (sumUnitExpr tag p) = sumUnitExpr tag (env.close p) := by
  induction env generalizing p with
  | nil => rfl
  | cons pair env ih => rcases pair with ⟨x, v⟩; simpa [close_cons] using ih (p.subst x v.toExpr)

private theorem close_sum_assign (env : Environment) (tag : Int) (dst src : Expr) :
    env.close (sumAssignExpr tag dst src) =
      sumAssignExpr tag (env.close dst) (env.close src) := by
  induction env generalizing dst src with
  | nil => rfl
  | cons pair env ih =>
    rcases pair with ⟨x, v⟩
    simpa [close_cons] using ih (dst.subst x v.toExpr) (src.subst x v.toExpr)

private theorem close_sum_move (env : Environment) (tag n : Int) (dst src : Expr) :
    env.close (sumMemcpyExpr tag n dst src) =
      sumMemcpyExpr tag n (env.close dst) (env.close src) := by
  induction env generalizing dst src with
  | nil => rfl
  | cons pair env ih =>
    rcases pair with ⟨x, v⟩
    simpa [close_cons] using ih (dst.subst x v.toExpr) (src.subst x v.toExpr)

private theorem close_offset (env : Environment) (p : Expr) (n : Int) :
    env.close (.binOp .offset p (.lit (.int n))) = .binOp .offset (env.close p) (.lit (.int n)) := by
  induction env generalizing p with
  | nil => rfl
  | cons pair env ih =>
    rcases pair with ⟨x, v⟩
    exact ih (p.subst x v.toExpr)

private theorem subst_each_map (es : List Expr) (x : String) (v : Expr) :
    Expr.substEach x v es = es.map (fun e => e.subst x v) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ih]

private theorem close_visible_path (env : Environment) {scope binders : List String} {p : Expr}
    (bound : PathBound (visibleScope scope binders) p) :
    (visibleEnv env binders).close p = env.close p := by
  induction bound with
  | var member =>
    exact close_visible_var env binders _ (by simpa using (List.mem_filter.mp member).2)
  | offset _ ih => rw [close_offset, close_offset, ih]

private theorem close_read (env : Environment) (p : Expr) :
    env.close (.read .na1 p) = .read .na1 (env.close p) := by
  induction env generalizing p with
  | nil => rfl
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    exact ih (p.subst x v.toExpr)

private theorem close_write (env : Environment) (dst src : Expr) :
    env.close (.write .na1 dst src) = .write .na1 (env.close dst) (env.close src) := by
  induction env generalizing dst src with
  | nil => rfl
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    exact ih (dst.subst x v.toExpr) (src.subst x v.toExpr)

private theorem close_bin_op (env : Environment) (op : BinOp) (p q : Expr) :
    env.close (.binOp op p q) = .binOp op (env.close p) (env.close q) := by
  induction env generalizing p q with
  | nil => rfl
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    exact ih (p.subst x v.toExpr) (q.subst x v.toExpr)

private theorem close_case_path (env : Environment) (p : Expr) (es : List Expr) :
    env.close (.case p es) = .case (env.close p) (es.map env.close) := by
  induction env generalizing p es with
  | nil =>
    change Expr.case p es = Expr.case p (es.map id)
    simp
  | cons pair env ih =>
    rcases pair with ⟨x, v⟩
    simp only [close_cons, Expr.subst, subst_each_map]
    rw [ih (p.subst x v.toExpr) (es.map (fun e => e.subst x v.toExpr)), List.map_map]
    rfl

private theorem close_case (env : Environment) (p : Expr) (es : List Expr) :
    env.close (.case (.read .na1 p) es) = .case (.read .na1 (env.close p)) (es.map env.close) := by
  rw [close_case_path, close_read]

private theorem close_app (env : Environment) (fn : Expr) (args : List Expr) :
    env.close (.app fn args) = .app (env.close fn) (args.map env.close) := by
  induction env generalizing fn args with
  | nil =>
    change Expr.app fn args = Expr.app fn (args.map id)
    simp
  | cons pair env ih =>
    rcases pair with ⟨x, v⟩
    simp only [close_cons, Expr.subst, subst_each_map]
    rw [ih (fn.subst x v.toExpr), List.map_map]
    rfl

private theorem close_jump (env : Environment) (fn arg : Expr) :
    env.close (.app fn [arg]) = .app (env.close fn) [env.close arg] :=
  close_app env fn [arg]

private theorem close_call_to (env : Environment) (p : Expr) (ps : List Expr) (label : String) (k : Value)
    (unshadowed : label ≠ "_r") (target : env.close (.var label) = k.toExpr) :
    env.close (Typing.callTo p ps (.var label)) = callPaths (env.close p) (ps.map env.close) k := by
  rw [Typing.callTo, close_app, List.map_cons, close_rec_visible]
  let visible := visibleEnv env ["_r"]
  have fresh : "_r" ∉ visible.names := by
    simp [visible, visible_env_names, visibleScope]
  have closeArg := close_var_fresh visible "_r" fresh
  have closeTarget := close_visible_var env ["_r"] label (by simpa using unshadowed)
  change Expr.app _ (Expr.recursive .anon [.named "_r"]
    (visible.close (.letIn .anon endLifetimeExpr (.app (.var label) [.var "_r"]))) :: _) = _
  rw [close_let visible .anon _ _ (by simp), close_closed _ endLifetimeExpr (by rfl), close_jump,
    closeTarget, target, closeArg]
  rfl

private theorem close_let_call (env : Environment) {scope : List String} (fn : Expr)
    (args : List Expr) (out : String) (next : Expr) (names : env.names.Perm scope)
    (fresh : out ∉ scope) (labelFresh : "_k" ∉ scope) (distinct : out ≠ "_k") :
    env.close (Typing.letCall fn args (.named out) next) =
      Typing.letCall (env.close fn) (args.map env.close) (.named out) (env.close next) := by
  have paramsFresh : ∀ x ∈ [out], x ∉ "_k" :: scope := by
    intro x mem
    have eq := List.mem_singleton.mp mem
    subst x
    exact fun found => (List.mem_cons.mp found).elim distinct fresh
  have wrapper : (Expr.recursive .anon [.named "_r"]
      (.letIn .anon endLifetimeExpr (.app (.var "_k") [.var "_r"]))).Closed ["_k"] := rfl
  have disjoint : ∀ x ∈ env.names, x ∉ ["_k"] := by
    intro x found member
    exact labelFresh (List.mem_singleton.mp member ▸ names.mem_iff.mp found)
  have closeWrapper := close_scoped env _ wrapper disjoint
  change env.close (.letCont (.named "_k") ([out].map Binder.named) next (letCallInvoke fn args)) = _
  rw [close_let_cont env "_k" [out] next _ names labelFresh paramsFresh]
  unfold letCallInvoke
  rw [close_app]
  simp only [List.map_cons, closeWrapper]
  rfl

/-- Frozen right-fold substitution is environment closure with the bindings reversed. -/
private theorem subst_params (e : Expr) (params : List String) (args : List Value)
    (length : params.length = args.length) :
    e.substValues (params.map Binder.named) args =
      some (Environment.close (params.zip args).reverse e) := by
  induction params generalizing args with
  | nil =>
    cases args with
    | nil => rfl
    | cons => simp at length
  | cons p params ih =>
    cases args with
    | nil => simp at length
    | cons a args =>
      have sameLength : params.length = args.length := by simpa using length
      simp only [Expr.substValues, List.map_cons, Expr.substList, List.zip_cons_cons, List.reverse_cons]
      rw [show e.substList (params.map Binder.named) (args.map Value.toExpr) =
        some (Environment.close (params.zip args).reverse e) from ih args sameLength, close_extend]
      rfl

private theorem instantiate_continuation {n : Nat} (env : Environment) (label : String)
    (params : Vector String n) (cont : Expr) (k : Value) (args : Vector Value n) :
    continuationBody (.named label) (params.map Binder.named) (env.close cont) k args =
      (env ++ (params.zip args).toList.reverse ++ [(label, k)] : Environment).close cont := by
  have substituted := subst_params (env.close cont) params.toList args.toList (by simp)
  unfold continuationBody
  simp only [Vector.toList_map, Expr.substValues, List.map_cons, Expr.substList]
  rw [show (env.close cont).substList (params.toList.map Binder.named) (args.toList.map Value.toExpr) =
    some (Environment.close (params.zip args).toList.reverse (env.close cont)) from by
      simpa only [Vector.toList_zip, Expr.substValues] using substituted]
  rw [close_extend, close_append]
  rfl

private theorem instantiate_continuation_norec {n : Nat} (env : Environment) (label : String)
    (params : Vector String n) (cont : Expr) (k : Value) (args : Vector Value n)
    (closed : (env.close cont).Closed params.toList) :
    continuationBody (.named label) (params.map Binder.named) (env.close cont) k args =
      (env ++ (params.zip args).toList.reverse : Environment).close cont := by
  have instantiated : ((env ++ (params.zip args).toList.reverse : Environment).close cont).Closed [] := by
    rw [close_append]
    apply close_body
    rw [argument_names, List.append_nil]
    exact closed_weaken _ closed (fun _ member => List.mem_reverse.mpr member)
  rw [instantiate_continuation, close_extend]
  exact subst_eq_self_of_closed _ _ _ instantiated (by simp)

private theorem instantiate_function {n : Nat} (ret : String) (params : Vector String n)
    (body : Expr) (closed : body.Closed (Binder.names (.anon :: .named ret ::
      (params.map Binder.named).toList))) (k : Value) (args : Vector Value n) :
    functionBody .anon (.named ret) (params.map Binder.named) body closed k args =
      Environment.close ((params.zip args).toList.reverse ++ [(ret, k)]) body := by
  have substituted := subst_params body params.toList args.toList (by simp)
  unfold functionBody
  simp only [Vector.toList_map, Expr.substValues, List.map_cons, Expr.substList]
  rw [show body.substList (params.toList.map Binder.named) (args.toList.map Value.toExpr) =
    some (Environment.close (params.zip args).toList.reverse body) from by
      simpa only [Vector.toList_zip, Expr.substValues] using substituted]
  rw [close_extend]
  rfl

private theorem function_binder_names {n : Nat} (self ret : String) (params : Vector String n) :
    Binder.names (.named self :: .named ret :: (params.map Binder.named).toList) =
      self :: ret :: params.toList := by
  simp [Vector.toList_map, List.filterMap_map, Function.comp_def]

private theorem instantiate_recursive_function {n : Nat} (self ret : String) (params : Vector String n)
    (body : Expr) (closed : body.Closed (Binder.names (.named self :: .named ret ::
      (params.map Binder.named).toList))) (k : Value) (args : Vector Value n) :
    let f := Value.recursive (.named self) (.named ret :: (params.map Binder.named).toList) body closed
    functionBody (.named self) (.named ret) (params.map Binder.named) body closed k args =
      Environment.close (((params.zip args).toList.reverse ++ [(ret, k)]) ++ [(self, f)]) body := by
  have substituted := subst_params body params.toList args.toList (by simp)
  unfold functionBody
  simp only [Vector.toList_map, Expr.substValues, List.map_cons, Expr.substList]
  rw [show body.substList (params.toList.map Binder.named) (args.toList.map Value.toExpr) =
    some (Environment.close (params.zip args).toList.reverse body) from by
      simpa only [Vector.toList_zip, Expr.substValues] using substituted]
  rw [close_extend, close_extend]
  rfl

private theorem close_recursive_binders {n : Nat} (outer : Environment) {scope : List String}
    (outerNames : outer.names.Perm scope) (self ret : String) (params : Vector String n)
    (distinct : params.toList.Nodup) (returnFresh : ret ∉ params.toList)
    (selfFresh : self ∉ ret :: params.toList)
    (visibleFresh : ∀ p ∈ self :: ret :: params.toList, p ∉ scope)
    (f k : Value) (args : Vector Value n) :
    let env : Environment := ((outer ++ (params.zip args).toList.reverse) ++ [(ret, k)]) ++ [(self, f)]
    env.names.Perm (self :: ret :: (params.toList ++ scope)) ∧
      env.close (.var ret) = k.toExpr ∧ env.close (.var self) = f.toExpr ∧
      (∀ (i : Nat) (hi : i < n), env.close (.var params[i]) = args[i].toExpr) := by
  let argsEnv : Environment := outer ++ (params.zip args).toList.reverse
  let retEnv : Environment := argsEnv ++ [(ret, k)]
  have argNames := extended_argument_names outer params args outerNames
  have retNames := extended_names argsEnv ret k argNames
  have retFresh : ret ∉ argsEnv.names := by
    intro mem
    rcases List.mem_append.mp (argNames.mem_iff.mp mem) with mem | mem
    · exact returnFresh mem
    · exact visibleFresh ret (List.mem_cons_of_mem _ List.mem_cons_self) mem
  have namedSelfFresh : self ∉ retEnv.names := by
    intro mem
    rcases List.mem_cons.mp (retNames.mem_iff.mp mem) with equal | mem
    · exact selfFresh (List.mem_cons.mpr (.inl equal))
    · rcases List.mem_append.mp mem with mem | mem
      · exact selfFresh (List.mem_cons_of_mem _ mem)
      · exact visibleFresh self List.mem_cons_self mem
  have retValue : retEnv.close (.var ret) = k.toExpr := by
    change (argsEnv ++ [(ret, k)] : Environment).close (.var ret) = _
    rw [close_extend, close_var_fresh _ _ retFresh]
    simp
  refine ⟨extended_names retEnv self f retNames, ?_, ?_, ?_⟩
  · rw [close_extend, retValue, value_fixed]
  · rw [close_extend, close_var_fresh _ _ namedSelfFresh]
    simp
  · intro i hi
    rw [close_extend, close_extend, close_parameter outer params args distinct ?_ i hi, value_fixed, value_fixed]
    intro p mem pm
    exact visibleFresh p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)) (outerNames.mem_iff.mp pm)

end Substitution

section Interpretation

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

mutual
  private theorem interp_width (ty : Layout) : (ty.interp (GF := GF)).size = ty.width := by
    cases ty with
    | unit | integer | boolean => rfl
    | sum variants => exact congrArg (1 + ·) (interp_max_width variants)
    | product fields => exact (packed_product_size (interpVariants fields)).trans (interp_total_width fields)

  private theorem interp_total_width (fields : List Layout) :
      ((interpVariants (GF := GF) fields).map PackedType.size).sum = totalWidth fields := by
    cases fields with
    | nil => rfl
    | cons field fields =>
      change (field.interp (GF := GF)).size + ((interpVariants fields).map PackedType.size).sum =
        field.width + totalWidth fields
      rw [interp_width field, interp_total_width fields]

  private theorem interp_max_width (types : List Layout) :
      sumPayloadSize (interpVariants (GF := GF) types) = maxWidth types := by
    cases types with
    | nil => rfl
    | cons head tail =>
      change max (head.interp (GF := GF)).size (sumPayloadSize (interpVariants tail)) =
        max head.width (maxWidth tail)
      rw [interp_width head, interp_max_width tail]
end

mutual
  theorem core_type_width (ty : CoreType) : (ty.interp (GF := GF)).size = ty.width := by
    cases ty with
    | layout ty => exact interp_width ty
    | owned | unique | shared => rfl
    | recursive body guarded => exact body.fixed_width guarded
    | product fields => exact (packed_product_size (CoreType.interpList fields)).trans (core_total_width fields)
    | sum variants => exact congrArg (1 + ·) (core_max_width variants)

  private theorem core_total_width (fields : List CoreType) :
      ((CoreType.interpList (GF := GF) fields).map PackedType.size).sum = CoreType.totalWidth fields := by
    cases fields with
    | nil => rfl
    | cons head tail =>
      change (head.interp (GF := GF)).size + ((CoreType.interpList tail).map PackedType.size).sum =
        head.width + CoreType.totalWidth tail
      rw [core_type_width head, core_total_width tail]

  private theorem core_max_width (variants : List CoreType) :
      sumPayloadSize (CoreType.interpList (GF := GF) variants) = CoreType.maxWidth variants := by
    cases variants with
    | nil => rfl
    | cons head tail =>
      change max (head.interp (GF := GF)).size (sumPayloadSize (CoreType.interpList tail)) =
        max head.width (CoreType.maxWidth tail)
      rw [core_type_width head, core_max_width tail]
end

theorem core_contents_own (ty : CoreType) : (Contents.ofCore ty).own (GF := GF) = ty.interp.own := by
  cases ty with
  | owned n ty =>
    cases ty <;> try rfl
    rename_i ty
    change Borrow.ownPtrOwnership n ty.width (ty.interp (GF := GF)).own =
      Borrow.ownPtrOwnership n ty.interp.size ty.interp.own
    rw [interp_width]
  | unique _ ty => cases ty <;> rfl
  | layout | shared | product | sum | recursive => rfl

mutual
  private theorem data_to_core_interp (self : PackedType GF) (body : RecursiveBody) {ty : CoreType}
      (lowered : dataToCore body = some ty) : body.interp self = ty.interp := by
    cases body with
    | self => cases lowered
    | unit | integer | boolean => cases Option.some.inj lowered; rfl
    | owned n body | unique κ body | shared κ body =>
      simp only [dataToCore] at lowered
      cases h : dataToCore body with
      | none => simp [h] at lowered
      | some inner =>
        simp only [h, Option.map_some, Option.some.injEq] at lowered
        subst ty
        simp only [RecursiveBody.interp, CoreType.interp, data_to_core_interp self body h]
    | product fields | sum fields =>
      simp only [dataToCore] at lowered
      cases h : dataListToCore fields with
      | none => simp [h] at lowered
      | some inner =>
        simp only [h, Option.map_some, Option.some.injEq] at lowered
        subst ty
        simp only [RecursiveBody.interp, CoreType.interp, data_list_to_core_interp self fields h]

  private theorem data_list_to_core_interp (self : PackedType GF) (bodies : List RecursiveBody)
      {types : List CoreType} (lowered : dataListToCore bodies = some types) :
      RecursiveBody.interpList self bodies = CoreType.interpList types := by
    cases bodies with
    | nil => cases Option.some.inj lowered; rfl
    | cons body rest =>
      cases h : dataToCore body with
      | none => simp [dataListToCore, h] at lowered
      | some head =>
        cases t : dataListToCore rest with
        | none => simp [dataListToCore, h, t] at lowered
        | some tail =>
          have typesEq : head :: tail = types := by simpa [dataListToCore, h, t] using lowered
          subst types
          simp only [RecursiveBody.interpList, CoreType.interpList,
            data_to_core_interp self body h, data_list_to_core_interp self rest t]
end

private theorem scoped_data_core_interp (payload : ScopedPayload) {ty : CoreType}
    (lowered : scopedDataCore payload = some ty) : payload.interp (GF := GF) = ty.interp := by
  rcases payload with ⟨head, type⟩
  cases type with
  | function => cases lowered
  | data body => exact data_to_core_interp _ _ lowered

private theorem nested_pointer_own (pointer : NestedPointer) :
    (pointer.interp (GF := GF)).own = pointer.contents.own :=
  (core_contents_own pointer.type).symm

private theorem nested_slot_entry (kind : BorrowKind) (κ : Lft) (pointer : NestedPointer) (p : Expr) :
    (kind.nestedSlot κ pointer).entry (GF := GF) p = .hasty p (kind.type κ pointer.type).interp.own := by
  cases kind with
  | unique =>
    change TypeCtxEntry.hasty p (uniqOwnership κ pointer.contents.own) =
      .hasty p (uniqOwnership κ (pointer.interp (GF := GF)).own)
    rw [nested_pointer_own]
  | shared => rfl

theorem core_slot_entry (kind : BorrowKind) (κ : Lft) (ty : CoreType) (p : Expr) :
    (kind.coreSlot κ ty).entry (GF := GF) p = .hasty p (kind.type κ ty).interp.own := by
  cases ty with
  | owned n ty => exact nested_slot_entry kind κ (.ownedType n ty) p
  | unique inner ty => exact nested_slot_entry kind κ (.uniqueType inner ty) p
  | layout ty => cases kind <;> rfl
  | shared | product | sum | recursive => rfl

mutual
  theorem layout_send (layout : Layout) : Packed.Send (layout.interp (GF := GF)) := by
    cases layout with
    | unit | integer | boolean => exact fun _ _ _ => .rfl
    | sum variants => exact sum_send _ (interp_variants_send variants)
    | product fields => exact product_send _ (interp_variants_send fields)

  private theorem interp_variants_send (layouts : List Layout) :
      ∀ ty ∈ interpVariants (GF := GF) layouts, Packed.Send ty := by
    cases layouts with
    | nil => simp [interpVariants]
    | cons head tail =>
      intro ty mem
      rcases List.mem_cons.mp mem with rfl | found
      · exact layout_send head
      · exact interp_variants_send tail ty found
end

mutual
  theorem layout_copy (layout : Layout) : PackedCopy (layout.interp (GF := GF)) := by
    cases layout with
    | unit => exact unit_copy
    | integer => exact packed_copy_of_layout intLayout
    | boolean => exact packed_copy_of_layout boolLayout
    | sum variants => exact sum_copy _ (interp_variants_copy variants)
    | product fields => exact product_copy _ (interp_variants_copy fields)

  private theorem interp_variants_copy (layouts : List Layout) :
      ∀ ty ∈ interpVariants (GF := GF) layouts, PackedCopy ty := by
    cases layouts with
    | nil => simp [interpVariants]
    | cons head tail =>
      intro ty mem
      rcases List.mem_cons.mp mem with rfl | found
      · exact layout_copy head
      · exact interp_variants_copy tail ty found
end

private theorem shared_ref_copy (κ : Lft) (ty : PackedType GF) :
    OwnershipCopy (sharedRef κ ty).own := by
  intro tid vs
  change Persistent (Shared.shrOwnership (ty.shared κ) tid vs)
  unfold Shared.shrOwnership
  split <;> infer_instance

private theorem shared_slot_copy (κ : Lft) (ty : Layout) :
    OwnershipCopy ((Slot.shared κ ty).own (GF := GF)) :=
  shared_ref_copy κ ty.interp

private theorem copy_slot_hasty {slot : Slot} (witness : CopySlot slot) : slot.isHasty := by
  cases witness <;> rfl

private theorem copy_slot_own {slot : Slot} (witness : CopySlot slot) :
    OwnershipCopy (slot.own (GF := GF)) := by
  cases witness with
  | value ty => exact (layout_copy ty).own_copy
  | function scheme =>
    intro tid vs
    unfold Slot.own functionOwnership
    infer_instance
  | shared κ ty => exact shared_slot_copy κ ty
  | sharedNested κ pointer => exact shared_ref_copy κ pointer.interp

private theorem send_slot_hasty {slot : Slot} (witness : SendSlot slot) : slot.isHasty := by
  cases witness <;> rfl

private theorem send_slot_own {slot : Slot} (witness : SendSlot slot) :
    ∀ sender receiver vs, slot.own (GF := GF) sender vs ⊢ slot.own receiver vs := by
  cases witness with
  | function scheme => exact function_ownership_send scheme.interp
  | box ty => exact box_ownership_send ty.width ty.interp.own (layout_send ty)
  | value ty => exact layout_send ty

private theorem interp_variant {types : List Layout} {tag : Nat} {ty : Layout}
    (lookup : types[tag]? = some ty) :
    (interpVariants (GF := GF) types)[tag]? = some ty.interp := by
  induction types generalizing tag with
  | nil => simp at lookup
  | cons head rest ih =>
    cases tag with
    | zero => cases Option.some.inj lookup; rfl
    | succ tag => exact ih lookup

mutual
  private theorem signature_type_map_id {α : Type} (ty : SignatureType α) : ty.mapLifetime id = ty := by
    cases ty with
    | layout => rfl
    | owned _ ty | unique _ ty | shared _ ty =>
      simp only [SignatureType.mapLifetime, id_eq, signature_type_map_id ty]
    | product fields | sum fields =>
      simp only [SignatureType.mapLifetime, signature_type_fields_map_id fields]

  private theorem signature_type_fields_map_id {α : Type} (fields : List (SignatureType α)) :
      SignatureType.mapFields id fields = fields := by
    cases fields with
    | nil => rfl
    | cons ty rest =>
      simp only [SignatureType.mapFields, signature_type_map_id ty, signature_type_fields_map_id rest]
end

private theorem signature_argument_interp_at {binder : SignatureBinder}
    (resolve : binder.Ref → Lft) (arg : SignatureArgument binder) :
    arg.interpAt (GF := GF) resolve = (arg.mapLifetime (target := .concrete) resolve).interp := by
  cases arg <;> rfl

private theorem signature_argument_interp_id (arg : FunctionArgument) :
    arg.interpAt (GF := GF) id = arg.interp := by
  cases arg with
  | owned | unique | callback | scopedPayload => rfl
  | core ty =>
    simp only [SignatureArgument.interpAt, signature_type_map_id, SignatureArgument.interp]

private theorem signature_arguments_interp {binder : SignatureBinder} {n : Nat}
    (resolve : binder.Ref → Lft) (args : SignatureArguments binder n) :
    args.interp (GF := GF) resolve = args.toVector.map (SignatureArgument.interpAt resolve) := by
  cases args with
  | nil => simp only [SignatureArguments.interp, SignatureArguments.toVector, Vector.map_empty]
  | push args arg =>
    simp only [SignatureArguments.interp, SignatureArguments.toVector, Vector.map_push,
      signature_arguments_interp resolve args]

theorem callback_interp (scheme : CallbackScheme) :
    scheme.interp (GF := GF) = packedFunction scheme.toScheme.interp := by
  cases scheme with
  | @fixed n args result edges =>
    rw [CallbackScheme.interp]
    apply congrArg (fun fp : Unit → FunctionParams GF n => packedFunction fp)
    funext _
    change FunctionParams.mk (Signature.mk args.toVector result edges).external (args.interp id)
      (result.interpAt id) = (Signature.mk args.toVector result edges).interp
    have interp : SignatureArgument.interpAt (GF := GF) (binder := .concrete) id = SignatureArgument.interp :=
      funext signature_argument_interp_id
    rw [signature_arguments_interp, interp, Signature.interp]
  | @forLifetimes n m args result edges =>
    rw [CallbackScheme.interp]
    apply congrArg (fun fp : Vector Lft m → FunctionParams GF n => packedFunction fp)
    funext selected
    let resolve := LifetimeRef.resolve selected
    let sig := (SignatureScheme.forLifetimes (Signature.mk args.toVector result edges)).instantiate selected
    change FunctionParams.mk sig.external (args.interp resolve) (result.interpAt resolve) = sig.interp
    have interp : SignatureArgument.interpAt (GF := GF) (binder := .indexed m) resolve =
        fun arg => (arg.mapLifetime (target := .concrete) resolve).interp :=
      funext (signature_argument_interp_at (binder := .indexed m) resolve)
    rw [signature_arguments_interp, interp]
    simp only [sig, SignatureScheme.instantiate, Signature.interp, Vector.map_map, Function.comp_def, resolve]

theorem callback_own (scheme : CallbackScheme) :
    (scheme.interp (GF := GF)).own = functionOwnership scheme.toScheme.interp := by
  rw [callback_interp]
  rfl

private theorem callback_width (scheme : CallbackScheme) : (scheme.interp (GF := GF)).size = 1 := by
  rw [callback_interp]
  rfl

private theorem scoped_arguments_lowering {n k : Nat} (head : RecursiveCallable k)
    (args : ScopedArguments 0 n) :
    let lowered := args.toVector.map (fun ty => SignatureArgument.scopedPayload (binder := .concrete) ⟨head, ty⟩)
    lowered.map (SignatureArgument.interp (GF := GF)) = args.interp #v[] ⟨[], []⟩ head.interp ∧
      lowered.toList.flatMap SignatureArgument.lifetimes = (args.requirements #v[] ⟨[], []⟩).lifetimes ∧
      lowered.toList.flatMap SignatureArgument.wfEdges = (args.requirements #v[] ⟨[], []⟩).external := by
  cases args with
  | nil =>
    simp only [ScopedArguments.toVector, ScopedArguments.interp, ScopedArguments.requirements,
      Vector.map_empty, Vector.toList_empty, List.flatMap_nil, _root_.and_self]
  | push args ty =>
    obtain ⟨types, lifetimes, edges⟩ := scoped_arguments_lowering head args
    simp only [ScopedArguments.toVector, Vector.map_push, ScopedArguments.interp, types,
      SignatureArgument.interp, SignatureArgument.interpAt, ScopedPayload.interp,
      Vector.toList_push, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      lifetimes, edges, ScopedArguments.requirements, SignatureArgument.lifetimes, SignatureArgument.wfEdges,
      ScopedPayload.requirements, SignatureBinder.fixedRef, List.map_id, Prod.map_id, _root_.and_self]

theorem recursive_callable_instantiation_interp {n : Nat} (signature : RecursiveCallable n)
    (selected : Vector Lft signature.binders) :
    (SignatureScheme.recursiveCallable signature).interp (GF := GF) selected =
      ⟨scopedFunctionExternal (signature.ambient ++ selected) ⟨[], []⟩
          signature.inputs signature.result signature.declared,
        signature.inputs.interp (signature.ambient ++ selected) ⟨[], []⟩ signature.interp,
        signature.result.interp (signature.ambient ++ selected) ⟨[], []⟩ signature.interp⟩ := by
  let close := signature.close selected
  let args := signature.inputs.subst close
  let result := signature.result.subst close
  have env : close.environment #v[] = signature.ambient ++ selected := signature.close_environment selected
  obtain ⟨types, lifetimes, edges⟩ := scoped_arguments_lowering (GF := GF) signature args
  change FunctionParams.mk ((SignatureScheme.recursiveCallable signature).instantiate selected).external
    ((args.toVector.map (fun ty => SignatureArgument.scopedPayload ⟨signature, ty⟩)).map SignatureArgument.interp)
    (result.interp #v[] ⟨[], []⟩ signature.interp) = _
  rw [types, ScopedArguments.interp_subst, ScopedType.interp_subst, env]
  congr 1
  funext call
  have external := scopedFunctionExternal_subst close #v[] ⟨[], []⟩
    signature.inputs signature.result signature.declared call
  rw [env] at external
  refine Eq.trans ?_ external
  simp only [SignatureScheme.instantiate, Signature.external, Signature.argWf, Signature.argLifetimes,
    scopedFunctionExternal, RecursiveCallable.declaredAt, SignatureArgument.lifetimes, SignatureArgument.wfEdges,
    ScopedPayload.requirements, SignatureBinder.fixedRef, List.map_id, Prod.map_id]
  rw [← lifetimes, ← edges]

theorem recursive_callable_scheme_interp {n : Nat} (signature : RecursiveCallable n) :
    signature.interp (GF := GF) = packedFunction (SignatureScheme.recursiveCallable signature).interp := by
  refine signature.interp_unfold.trans ?_
  rw [ScopedType.interp]
  apply congrArg (fun params : Vector Lft signature.binders → FunctionParams GF n => packedFunction params)
  funext selected
  exact (recursive_callable_instantiation_interp signature selected).symm

private theorem boxable_own {slot : Slot} {contents : Contents} (value : Boxable slot contents) :
    slot.own (GF := GF) = contents.own := by
  cases value with
  | unique | layout | ownedSlice | typed => rfl
  | typedWhole ty =>
    simp only [Slot.own, core_contents_width, core_contents_own]
    change boxOwnership ty.width (ty.interp (GF := GF)).own =
      Borrow.ownPtrOwnership ty.width ty.interp.size ty.interp.own
    rw [core_type_width]
    exact (Borrow.own_ptr_box _ _).symm
  | ownedWhole ty => exact (Borrow.own_ptr_box ty.width (ty.interp (GF := GF)).own).symm
  | callback scheme => exact (callback_own scheme).symm
  | recursiveCallable signature =>
    change (packedFunction ((SignatureScheme.recursiveCallable signature).interp (GF := GF))).own = signature.interp.own
    exact congrArg (fun ty : PackedType GF => ty.own) (recursive_callable_scheme_interp signature).symm

private theorem sized (ty : Contents) : OwnershipHasSize (ty.own (GF := GF)) ty.width := by
  cases ty with
  | uninit n => exact uninit_ownership_has_size n
  | initialized ty =>
    change OwnershipHasSize (ty.interp (GF := GF)).own ty.width
    rw [← interp_width (GF := GF) ty]
    exact ty.interp.property.2.1
  | typed ty =>
    change OwnershipHasSize (ty.interp (GF := GF)).own ty.width
    rw [← core_type_width (GF := GF) ty]
    exact ty.interp.property.2.1
  | ownedPointer n ty => exact Shared.OwnedPointer.own_ptr_has_size n ty.width ty.interp.own
  | unique κ ty => exact (Shared.UniqueRef.packedUniqueRef κ (ty.interp (GF := GF))).property.2.1
  | callback scheme =>
    change OwnershipHasSize (scheme.interp (GF := GF)).own 1
    rw [← callback_width (GF := GF) scheme]
    exact (scheme.interp (GF := GF)).property.2.1
  | scopedPayload payload =>
    change OwnershipHasSize (payload.interp (GF := GF)).own payload.width
    rw [← payload.interp_width (GF := GF)]
    exact (payload.interp (GF := GF)).property.2.1

private theorem interp_extend_env (env bindings : Environment) (T : OwnedDerivation.Context)
    (scope : List String) (names : env.names.Perm scope) (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    Context.interp (GF := GF) (env ++ bindings) T = Context.interp env T := by
  unfold Context.interp
  apply List.map_congr_left
  intro a mem
  obtain ⟨p, slot⟩ := a
  have closed := scope_after env names (path_closed (pathsBound (p, slot) mem))
  simp only [close_append, close_closed bindings _ closed]

private theorem interp_extend (env : Environment) (x : String) (v : Value)
    (T : OwnedDerivation.Context) (scope : List String) (names : env.names.Perm scope)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    Context.interp (GF := GF) (env ++ [(x, v)]) T = Context.interp (GF := GF) env T :=
  interp_extend_env env _ T scope names pathsBound

private theorem slot_entry_hasty (slot : Slot) (p : Expr) (hasty : slot.isHasty) :
    slot.entry (GF := GF) p = .hasty p slot.own := by
  cases slot <;> first | rfl | contradiction

private theorem owner_hasty {slot : Slot} (owning : slot.isOwner) : slot.isHasty := by
  cases slot <;> first | rfl | contradiction

private theorem hasty_interp_cons (env : Environment) (p : Expr) (slot : Slot)
    (rest : OwnedDerivation.Context) (hasty : slot.isHasty) :
    Context.interp (GF := GF) env ((p, slot) :: rest) =
      .hasty (env.close p) slot.own :: Context.interp env rest :=
  congrArg (· :: Context.interp env rest) (slot_entry_hasty slot _ hasty)

theorem send_context_excludes_loans {input : OwnedDerivation.Context} {p : Expr} {κ parent : Lft} {ty : Layout}
    (send : ∀ entry ∈ input, SendSlot entry.2) :
    (p, .unique κ ty) ∉ input ∧ (p, .whole (.unique κ ty)) ∉ input ∧
      (p, .blockedBox κ ty) ∉ input ∧ (p, .blockedUnique κ parent ty) ∉ input := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro mem <;> cases send _ mem

theorem capture_context_copy (env : Environment) (input : OwnedDerivation.Context)
    (copy : ∀ entry ∈ input, CopySlot entry.2) (tid : NaInvPoolName) :
    Persistent (typeCtx tid (Context.interp (GF := GF) env input)) := by
  induction input with
  | nil => change Persistent (iprop(True) : IProp GF); infer_instance
  | cons entry rest ih =>
    obtain ⟨p, slot⟩ := entry
    have witness := copy (p, slot) List.mem_cons_self
    rw [hasty_interp_cons _ _ _ _ (copy_slot_hasty witness)]
    letI (vs : List Value) : Persistent (slot.own (GF := GF) tid vs) := copy_slot_own witness tid vs
    letI : Persistent (typeCtx tid (Context.interp (GF := GF) env rest)) :=
      ih (fun a mem => copy a (List.mem_cons_of_mem _ mem))
    unfold typeCtx typeCtxEntry
    infer_instance

theorem send_context_interp (env : Environment) (input : OwnedDerivation.Context)
    (send : ∀ entry ∈ input, SendSlot entry.2) (sender receiver : NaInvPoolName) :
    typeCtx sender (Context.interp (GF := GF) env input) ⊢ typeCtx receiver (Context.interp env input) := by
  induction input with
  | nil => exact .rfl
  | cons entry rest ih =>
    obtain ⟨path, slot⟩ := entry
    have head := send (path, slot) List.mem_cons_self
    rw [hasty_interp_cons _ _ _ _ (send_slot_hasty head)]
    iunfold typeCtx
    iintro ⟨Hentry, Hrest⟩
    isplitl [Hentry]
    · iunfold typeCtxEntry at Hentry
      iunfold typeCtxEntry
      icases Hentry with ⟨%value, %pathValue, Hown⟩
      iexists value
      isplit
      · ipureintro
        exact pathValue
      · iapply send_slot_own head sender receiver [value] $$ Hown
    · iapply ih (fun entry mem => send entry (List.mem_cons_of_mem _ mem)) $$ Hrest

private theorem interp_extend_cons (env : Environment) (x : String) (v : Value)
    (T : OwnedDerivation.Context) (slot : Slot) (scope : List String) (names : env.names.Perm scope)
    (fresh : x ∉ scope) (pathsBound : ∀ a ∈ T, PathBound scope a.1) (hasty : slot.isHasty) :
    Context.interp (GF := GF) (env ++ [(x, v)]) ((.var x, slot) :: T) =
      .hasty v.toExpr slot.own :: Context.interp (GF := GF) env T := by
  rw [hasty_interp_cons _ _ _ _ hasty, interp_extend env x v T scope names pathsBound]
  rw [close_extend, close_var_fresh env x (fun mem => fresh (names.mem_iff.mp mem))]
  simp [Expr.subst]

private theorem fresh_for_let (env : Environment) {scope : List String}
    (names : env.names.Perm scope) {x : String} (fresh : x ∉ scope) :
    ∀ p ∈ env.names, p ∉ Binder.names [.named x] := by
  intro p mem
  have bound := names.mem_iff.mp mem
  simpa [Binder.names, Binder.name?] using (show p ≠ x from fun eq => fresh (eq ▸ bound))

private theorem scoped_remainder {scope : List String} {T input rest : OwnedDerivation.Context}
    (take : T.Perm (input ++ rest)) (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    ∀ a ∈ rest, PathBound scope a.1 :=
  fun a mem => pathsBound a (take.mem_iff.mpr (List.mem_append_right input mem))

private theorem scoped_with_head {scope : List String} {p : Expr} {slot : Slot} {T : OwnedDerivation.Context}
    (bound : PathBound scope p) (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    ∀ a ∈ (p, slot) :: T, PathBound scope a.1 := by
  intro a mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact bound
  · exact pathsBound a mem

private theorem instruction_retained_bound {scope L E input rhs output}
    (instr : PrimitiveInstruction scope L E input rhs output) :
    ∀ a ∈ output.retained, PathBound scope a.1 := by
  cases instr
  case assign _ dst _ _ => exact scoped_with_head dst (by simp)
  case deref _ bound _ => exact scoped_with_head bound (by simp)
  case memcpy dst src _ _ => exact scoped_with_head dst (scoped_with_head src (by simp))
  case sumUnit dst _ _ => exact scoped_with_head dst (by simp)
  case coreSumUnit dst _ _ => exact scoped_with_head dst (by simp)
  case sumAssign _ dst _ _ _ => exact scoped_with_head dst (by simp)
  case sumMemcpy dst src _ _ _ => exact scoped_with_head dst (scoped_with_head src (by simp))
  all_goals simp

private theorem output_bind_bound {scope : List String} {output : InstructionOutput} {x : String}
    (bound : ∀ a ∈ output.retained, PathBound scope a.1) :
    ∀ a ∈ output.bind x, PathBound (x :: scope) a.1 := by
  intro a member
  rcases List.mem_append.mp member with retained | result
  · exact path_weaken (bound a retained) (fun _ mem => List.mem_cons_of_mem _ mem)
  · obtain ⟨slot, _, rfl⟩ := List.mem_map.mp result
    exact .var List.mem_cons_self

private theorem forall2_mapped_of_lookup {α β α' β' : Type}
    (f : α → α') (g : β → β') (R : α' → β' → Prop) {xs : List α} {ys : List β}
    (length : xs.length = ys.length)
    (paired : ∀ (i : Nat) a b, xs[i]? = some a → ys[i]? = some b → R (f a) (g b)) :
    List.Forall₂ R (xs.map f) (ys.map g) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons b ys => simp at length
  | cons a xs ih =>
    cases ys with
    | nil => simp at length
    | cons b ys =>
      exact .cons (paired 0 a b rfl rfl) (ih (Nat.succ.inj length)
        (fun i a' b' ha hb => paired (i + 1) a' b' ha hb))

private theorem interp_variants_map (types : List Layout) :
    interpVariants (GF := GF) types = types.map (fun ty => ty.interp) := by
  induction types with
  | nil => rfl
  | cons head rest ih => exact congrArg (head.interp :: ·) ih

theorem shared_context_no_write_destination {T rest : OwnedDerivation.Context} {p : Expr} {slot : Slot}
    (onlyShared : ∀ entry ∈ T, ∃ κ ty, entry.2 = .shared κ ty) (owning : slot.isOwner) :
    ¬ Extract p slot T rest := by
  intro take
  cases take with
  | perm perm _ =>
    obtain ⟨κ, ty, rfl⟩ := onlyShared _ (perm.mem_iff.mpr List.mem_cons_self)
    contradiction
  | splitProduct _ perm _ owner =>
    obtain ⟨κ, ty, eq⟩ := onlyShared _ (perm.mem_iff.mpr List.mem_cons_self)
    cases eq
    contradiction
  | splitUniqueProduct | copyShared | projectSharedProduct => contradiction
  | @mergeProduct p owner fields T rest _ nonempty perm _ =>
    cases fields with
    | nil => exact nonempty rfl
    | cons head tail =>
      obtain ⟨κ, ty, eq⟩ := onlyShared _ (perm.mem_iff.mpr List.mem_cons_self)
      cases eq

private theorem slot_own_ptr (slot : Slot) (owning : slot.isOwner) :
    slot.own (GF := GF) = Borrow.ownPtrOwnership slot.allocation slot.contents.width slot.contents.own := by
  cases slot with
  | whole ty => exact (Borrow.own_ptr_box ty.width ty.own).symm
  | slice n ty => rfl
  | value | typed | unique | shared | blockedBox | blockedUnique | blockedShared | uniqueNested | sharedNested | blockedNestedBox | function => contradiction

private theorem product_unique_parts_bound {scope : List String} {p : Expr} {κ : Lft}
    (fields : List Layout) (off : Nat) (bound : PathBound scope p) :
    ∀ a ∈ productUniqueParts p κ fields off, PathBound scope a.1 := by
  induction fields generalizing off with
  | nil => simp [productUniqueParts]
  | cons field rest ih =>
    intro a mem
    simp only [productUniqueParts, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact .offset bound
    · exact ih (off + field.width) a mem

theorem product_unique_parts_interp (env : Environment) (p : Expr) (κ : Lft)
    (fields : List Layout) (off : Nat) :
    Context.interp (GF := GF) env (productUniqueParts p κ fields off) =
      hastyPtrOffsets (env.close p) (uniqueProductPointer κ) (interpVariants fields) off := by
  induction fields generalizing off with
  | nil => rfl
  | cons field rest ih =>
    simp only [productUniqueParts, Context.interp, List.map_cons, Slot.entry, Slot.own,
      interpVariants, hastyPtrOffsets, uniqueProductPointer, interp_width, productOffsetPath, close_offset] at *
    exact congrArg (_ :: ·) (ih (off + field.width))

private theorem product_shared_parts_bound {scope : List String} {p : Expr} {κ : Lft}
    (fields : List Layout) (off : Nat) (bound : PathBound scope p) :
    ∀ a ∈ productSharedParts p κ fields off, PathBound scope a.1 := by
  induction fields generalizing off with
  | nil => simp [productSharedParts]
  | cons field rest ih =>
    intro a mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .offset bound
    · exact ih (off + field.width) a mem

theorem product_shared_parts_interp (env : Environment) (p : Expr) (κ : Lft)
    (fields : List Layout) (off : Nat) :
    Context.interp (GF := GF) env (productSharedParts p κ fields off) =
      hastyPtrOffsets (env.close p) (sharedProductPointer κ) (interpVariants fields) off := by
  induction fields generalizing off with
  | nil => rfl
  | cons field rest ih =>
    simp only [productSharedParts, Context.interp, List.map_cons, Slot.entry, Slot.own,
      interpVariants, hastyPtrOffsets, sharedProductPointer, interp_width, productOffsetPath, close_offset] at *
    exact congrArg (_ :: ·) (ih (off + field.width))

theorem product_parts_interp (env : Environment) (p : Expr) (n : Nat) (fields : List Layout) (off : Nat) :
    Context.interp (GF := GF) env (productParts p n fields off) =
      hastyPtrOffsets (env.close p) (ownProductPointer n) (interpVariants fields) off := by
  induction fields generalizing off with
  | nil => rfl
  | cons field fields ih =>
    simp only [productParts, Context.interp, List.map_cons, Slot.entry, Slot.own, Contents.width, Contents.own,
      interpVariants, hastyPtrOffsets, ownProductPointer, interp_width, productOffsetPath, close_offset] at *
    exact congrArg (_ :: ·) (ih (off + field.width))

private theorem interp_append (env : Environment) (T U : OwnedDerivation.Context) :
    Context.interp (GF := GF) env (T ++ U) = Context.interp env T ++ Context.interp env U :=
  List.map_append

private theorem output_bind_interp (env : Environment) {scope : List String}
    (names : env.names.Perm scope) (output : InstructionOutput) (x : String) (fresh : x ∉ scope)
    (bound : ∀ a ∈ output.retained, PathBound scope a.1) (v : Value) :
    Context.interp (GF := GF) (env ++ [(x, v)]) (output.bind x) = output.interp env v := by
  unfold InstructionOutput.bind InstructionOutput.interp
  rw [interp_append, interp_extend env x v output.retained scope names bound]
  have boundValue : (env ++ [(x, v)] : Environment).close (.var x) = v.toExpr := by
    rw [close_extend, close_var_fresh env x (fun mem => fresh (names.mem_iff.mp mem))]
    simp [Expr.subst]
  cases output.result <;> simp [Context.interp, boundValue]

private theorem interp_perm (env : Environment) {T U : OwnedDerivation.Context} (perm : T.Perm U) :
    (Context.interp (GF := GF) env T).Perm (Context.interp env U) :=
  perm.map _

private theorem product_slot_own {owner : Slot} {fields : List Layout}
    (layout : owner.contents = .initialized (.product fields)) (owning : owner.isOwner) :
    owner.own (GF := GF) = ownProductPointer owner.allocation (packedProduct (interpVariants fields)) := by
  have size := interp_width (GF := GF) (.product fields)
  rw [slot_own_ptr owner owning, layout]
  simp only [ownProductPointer, show packedProduct (interpVariants (GF := GF) fields) =
    (Layout.product fields).interp from rfl, size, Contents.width, Contents.own]

private theorem product_fields_bound {scope : List String} {p : Expr} (bound : PathBound scope p)
    (n : Nat) (fields : List Layout) (off : Nat) :
    ∀ a ∈ productParts p n fields off, PathBound scope a.1 := by
  induction fields generalizing off with
  | nil => simp [productParts]
  | cons ty fields ih =>
    exact scoped_with_head (.offset bound) (ih (off + ty.width))

private theorem product_parts_hasty (p : Expr) (n : Nat) (fields : List Layout) (off : Nat) :
    ∀ a ∈ productParts p n fields off, a.2.isHasty := by
  induction fields generalizing off with
  | nil => simp [productParts]
  | cons ty fields ih =>
    intro a mem
    rcases List.mem_cons.mp mem with rfl | tail
    · rfl
    · exact ih (off + ty.width) a tail

theorem extract_hasty {p : Expr} {slot : Slot} {T rest : OwnedDerivation.Context}
    (take : Extract p slot T rest) : slot.isHasty := by
  cases take with
  | perm _ hasty => exact hasty
  | splitProduct _ _ field _ =>
    exact product_parts_hasty _ _ _ _ _ (field.mem_iff.mpr List.mem_cons_self)
  | splitUniqueProduct | copyShared | projectSharedProduct => rfl
  | mergeProduct _ _ _ owning => exact owner_hasty owning

private theorem boxed_unique_not_product_part {q : Expr} {κ : Lft} {ty : Layout}
    (p : Expr) (n off : Nat) (fields : List Layout) :
    (q, .whole (.unique κ ty)) ∉ productParts p n fields off := by
  induction fields generalizing off with
  | nil => simp [productParts]
  | cons _ _ ih => simp [productParts, ih]

theorem extract_boxed_unique_mem {p : Expr} {κ : Lft} {ty : Layout} {T rest : OwnedDerivation.Context}
    (take : Extract p (.whole (.unique κ ty)) T rest) :
    (p, .whole (.unique κ ty)) ∈ T := by
  cases take with
  | perm reorder _ => exact reorder.mem_iff.mpr List.mem_cons_self
  | splitProduct _ _ field _ =>
    exact (boxed_unique_not_product_part _ _ _ _ (field.mem_iff.mpr List.mem_cons_self)).elim
  | mergeProduct layout _ _ _ => cases layout

private theorem extract_rest_bound {scope : List String} {p : Expr} {owner : Slot}
    {T rest : OwnedDerivation.Context} (extract : Extract p owner T rest)
    (bound : ∀ a ∈ T, PathBound scope a.1) : ∀ a ∈ rest, PathBound scope a.1 := by
  cases extract with
  | perm take _ => exact scoped_remainder (input := [(_, _)]) take bound
  | @splitProduct base _ product _ fields _ frame rest _ take field _ =>
    have baseBound : PathBound scope base :=
      bound (base, product) (take.mem_iff.mpr List.mem_cons_self)
    have partBound := scoped_remainder (input := [(p, owner)]) field
      (product_fields_bound baseBound product.allocation fields 0)
    intro a mem
    rcases List.mem_append.mp mem with mem | mem
    · exact partBound a mem
    · exact scoped_remainder (input := [(base, product)]) take bound a mem
  | @splitUniqueProduct base _ κ ty fields _ frame rest take field =>
    let product : Slot := .unique κ (.product fields)
    have baseBound : PathBound scope base :=
      bound (base, product) (take.mem_iff.mpr List.mem_cons_self)
    have partBound := scoped_remainder (input := [(p, .unique κ ty)]) field
      (product_unique_parts_bound fields 0 baseBound)
    intro a mem
    rcases List.mem_append.mp mem with mem | mem
    · exact partBound a mem
    · exact scoped_remainder (input := [(base, product)]) take bound a mem
  | copyShared | projectSharedProduct => exact bound
  | mergeProduct _ _ take _ => exact scoped_remainder take bound

private theorem product_context_bound {scope : List String} {T U : OwnedDerivation.Context}
    (step : ProductContext T U) (bound : ∀ a ∈ T, PathBound scope a.1) :
    ∀ a ∈ U, PathBound scope a.1 := by
  cases step with
  | @split p owner fields T frame _ take _ =>
    have base : PathBound scope p := bound (p, owner) (take.mem_iff.mpr List.mem_cons_self)
    intro a mem
    rcases List.mem_append.mp mem with mem | mem
    · exact product_fields_bound base owner.allocation fields 0 a mem
    · exact scoped_remainder (input := [(p, owner)]) take bound a mem
  | @merge p owner fields T frame _ nonempty take _ =>
    have frameBound := scoped_remainder take bound
    cases fields with
    | nil => exact (nonempty rfl).elim
    | cons ty fields =>
      have first : PathBound scope (productOffsetPath p 0) :=
        bound _ (take.mem_iff.mpr List.mem_cons_self)
      cases first with
      | offset base => exact scoped_with_head base frameBound
  | @packUnit p ty T frame take =>
    have base := bound (p, .whole (.initialized ty)) (take.mem_iff.mpr List.mem_cons_self)
    exact scoped_with_head base (scoped_remainder (input := [(p, .whole (.initialized ty))]) take bound)

private theorem components_in_order (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (ptr : PackedType GF → Ownership GF) (fields : List (PackedType GF)) (off : Nat) (rest : TypeCtx GF) :
    ExtractProductComponents E L p ptr fields off (hastyPtrOffsets p ptr fields off ++ rest) rest := by
  induction fields generalizing off with
  | nil => rfl
  | cons field fields ih =>
    exact ⟨_, tctx_incl_perm E L (.refl _), ih (off + field.size)⟩

private theorem components_of_perm (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (ptr : PackedType GF → Ownership GF) (fields : List (PackedType GF)) (off : Nat) (T rest : TypeCtx GF)
    (nonempty : fields ≠ []) (perm : T.Perm (hastyPtrOffsets p ptr fields off ++ rest)) :
    ExtractProductComponents E L p ptr fields off T rest := by
  cases fields with
  | nil => exact (nonempty rfl).elim
  | cons ty fields =>
    exact ⟨_, tctx_incl_perm E L perm, components_in_order E L p ptr fields (off + ty.size) rest⟩

private theorem interp_nonempty {fields : List Layout} (nonempty : fields ≠ []) :
    interpVariants (GF := GF) fields ≠ [] := by
  cases fields with
  | nil => exact (nonempty rfl).elim
  | cons => intro no; cases no

theorem extract_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {p : Expr} {owner : Slot} {T rest : OwnedDerivation.Context} (extract : Extract p owner T rest) :
    TypeCtxExtractHasty E L (env.close p) (owner.own (GF := GF)) (Context.interp env T) (Context.interp env rest) := by
  cases extract with
  | perm take hasty =>
    have perm := interp_perm (GF := GF) env take
    rw [hasty_interp_cons _ _ _ _ hasty] at perm
    exact tctx_incl_perm E L perm
  | @splitProduct base _ product _ fields _ frame rest layout take field owning =>
    let packed := interpVariants (GF := GF) fields
    have parts : TypeCtxExtractHasty E L (env.close p) owner.own
        (hastyPtrOffsets (env.close base) (ownProductPointer product.allocation) packed 0)
        (Context.interp env rest) := by
      rw [← product_parts_interp]
      have perm := interp_perm (GF := GF) env field
      have hasty := product_parts_hasty base product.allocation fields 0 (p, owner)
        (field.mem_iff.mpr List.mem_cons_self)
      rw [hasty_interp_cons _ _ _ _ hasty] at perm
      exact tctx_incl_perm E L perm
    have split := tctx_extract_split_own_prod E L (env.close base) (env.close p) product.allocation
      packed owner.own (Context.interp env frame) (Context.interp env rest) parts
    have perm := interp_perm (GF := GF) env take
    rw [hasty_interp_cons _ _ _ _ (owner_hasty owning), product_slot_own layout owning] at perm
    have arrange := tctx_incl_perm E L perm
    rw [interp_append]
    exact tctx_incl_trans E L arrange split
  | @splitUniqueProduct base _ κ ty fields _ frame rest take field =>
    let packed := interpVariants (GF := GF) fields
    have parts : TypeCtxExtractHasty E L (env.close p) (Slot.unique κ ty).own
        (hastyPtrOffsets (env.close base) (uniqueProductPointer κ) packed 0)
        (Context.interp env rest) := by
      rw [← product_unique_parts_interp]
      exact tctx_incl_perm E L (interp_perm env field)
    have split := tctx_extract_split_uniq_prod E L (env.close base) (env.close p) κ
      packed (Slot.unique κ ty).own (Context.interp env frame) (Context.interp env rest) parts
    rw [interp_append]
    exact tctx_incl_trans E L (tctx_incl_perm E L (interp_perm env take)) split
  | @copyShared _ κ ty _ known =>
    have member : .hasty (env.close p) (Slot.shared κ ty).own ∈ Context.interp (GF := GF) env T :=
      List.mem_map_of_mem (f := fun a : Expr × Slot => a.2.entry (env.close a.1)) known
    exact copy_elem_of_tctx_incl E L _ (env.close p) (Slot.shared κ ty).own (shared_slot_copy κ ty) member
  | @projectSharedProduct base _ κ ty fields _ frame rest take field =>
    let packed := interpVariants (GF := GF) fields
    let own := (Slot.shared κ ty).own (GF := GF)
    have parts : TypeCtxExtractHasty E L (env.close p) own
        (hastyPtrOffsets (env.close base) (sharedProductPointer κ) packed 0)
        (Context.interp env rest) := by
      rw [← product_shared_parts_interp]
      exact tctx_incl_perm E L (interp_perm env field)
    have split := tctx_extract_split_shr_prod E L (env.close base) (env.close p) κ
      packed own (Context.interp env frame) (Context.interp env rest) parts
    have arrange := tctx_incl_perm E L (interp_perm (GF := GF) env take)
    have restore := tctx_incl_cons E L (.hasty (env.close p) own)
      (tctx_incl_perm E L (interp_perm env take.symm))
    exact tctx_incl_trans E L arrange (tctx_incl_trans E L split restore)
  | @mergeProduct p owner fields T rest layout nonempty take owning =>
    let packed := interpVariants (GF := GF) fields
    have packedNonempty : packed ≠ [] := interp_nonempty nonempty
    have perm := interp_perm (GF := GF) env take
    rw [interp_append, product_parts_interp] at perm
    have components := components_of_perm E L (env.close p) (ownProductPointer owner.allocation)
      packed 0 (Context.interp env T) (Context.interp env rest) packedNonempty perm
    rw [product_slot_own layout owning]
    exact tctx_extract_merge_own_prod E L (env.close p) owner.allocation packed _ _ packedNonempty components

theorem extract_inputs_frame_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {T inputs frame : OwnedDerivation.Context} (take : ExtractInputs T inputs frame) :
    TypeCtxExtractCtx E L (Context.interp (GF := GF) env inputs)
      (Context.interp env T) (Context.interp env frame) := by
  induction take with
  | nil => exact tctx_extract_ctx_nil E L _
  | @cons p slot T rest inputs frame head _ ih =>
    have all := tctx_extract_ctx_hasty E L (env.close p) slot.own (extract_interp E L env head) ih
    rw [hasty_interp_cons _ _ _ _ (extract_hasty head)]
    exact all
  | @blocked p κ ty T rest inputs frame take _ ih =>
    let entry : TypeCtxEntry GF := (Slot.blockedBox κ ty).entry (env.close p)
    have perm : (Context.interp env T).Perm (entry :: Context.interp env rest) :=
      interp_perm env take
    have moveToEnd (tail : TypeCtx GF) : (entry :: tail).Perm (tail ++ [entry]) :=
      List.perm_append_comm (l₁ := [entry]) (l₂ := tail)
    exact tctx_incl_trans E L (tctx_incl_perm E L (perm.trans (moveToEnd _)))
      (tctx_incl_trans E L (tctx_incl_frame_r E L [entry] ih)
        (tctx_incl_perm E L (moveToEnd _).symm))

theorem extract_inputs_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {T inputs : OwnedDerivation.Context} (take : ExtractInputs T inputs) :
    TypeCtxIncl E L (Context.interp (GF := GF) env T) (Context.interp env inputs) := by
  simpa only [TypeCtxExtractCtx, Context.interp, List.map_nil, List.append_nil]
    using extract_inputs_frame_interp E L env take

private theorem inputs_frame_bound {scope : List String} {T inputs frame : OwnedDerivation.Context}
    (take : ExtractInputs T inputs frame) (bound : ∀ a ∈ T, PathBound scope a.1) :
    ∀ a ∈ frame, PathBound scope a.1 := by
  induction take with
  | nil => exact bound
  | cons head _ ih => exact ih (extract_rest_bound head bound)
  | blocked perm _ ih => exact ih (scoped_remainder (input := [_]) perm bound)

private theorem argument_paths {n : Nat} {scope : List String} (names : Vector String n)
    (slots : Vector Slot n) (bound : ∀ p ∈ names.toList, p ∈ scope) :
    ∀ entry ∈ argumentContext names slots, PathBound scope entry.1 := by
  intro entry member
  obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp member)
  have memberName : names[i] ∈ names.toList :=
    Vector.mem_toList_iff.mpr (Vector.mem_iff_getElem.mpr ⟨i, hi, rfl⟩)
  simpa using PathBound.var (bound _ memberName)

theorem argument_context_interp {n : Nat} (env : Environment) (names : Vector String n)
    (slots : Vector Slot n) (args : Vector Value n)
    (values : ∀ (i : Nat) (hi : i < n), env.close (.var names[i]) = args[i].toExpr) :
    Context.interp (GF := GF) env (argumentContext names slots) = ownedInputs slots args := by
  unfold Context.interp argumentContext ownedInputs
  rw [← Vector.toList_map]
  congr 1
  apply Vector.ext
  intro i hi
  simp [values i hi]

private theorem layout_unit_eq (E : ExternalCtx) (L : LocalCtx) (ty : Layout) :
    eqtype E L (ty.interp (GF := GF)) (Layout.product [.unit, ty]).interp := by
  let source := ty.interp (GF := GF)
  let target := (Layout.product [.unit, ty]).interp (GF := GF)
  let tail := packedProduct2 source packedUnit
  have right := prod2_unit_rightid E L source
  have left := prod2_unit_leftid E L tail
  exact ⟨subtype_trans E L source tail target right.2 left.2,
    subtype_trans E L target tail source left.1 right.1⟩

theorem layout_incl_interp (E : ExternalCtx) (L : LocalCtx) {a b : Layout} (sub : LayoutIncl a b) :
    subtype E L (a.interp (GF := GF)) b.interp := by
  refine LayoutIncl.rec (motive_1 := fun a b _ => subtype E L (a.interp (GF := GF)) b.interp)
    (motive_2 := fun a b _ => List.Forall₂ (subtype E L) (interpVariants (GF := GF) a) (interpVariants b))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ sub
  · intro ty
    exact subtype_refl E L ty.interp
  · intro a b c _ _ first second
    exact subtype_trans E L a.interp b.interp c.interp first second
  · intro a b _ fields
    exact product_mono' E L (interpVariants a) (interpVariants b) fields
  · intro a b _ variants
    exact sum_mono' E L (interpVariants a) (interpVariants b) variants
  · intro ty
    exact (layout_unit_eq E L ty).1
  · intro ty
    exact (layout_unit_eq E L ty).2
  · exact .nil
  · intro a b source target _ _ head tail
    exact .cons head tail

private theorem whole_layout_incl (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    {source target : Layout} (sub : LayoutIncl source target) :
    TypeCtxIncl E L [(.whole (.initialized source) : Slot).entry (GF := GF) p]
      [(.whole (.initialized target) : Slot).entry p] := by
  let a := source.interp (GF := GF)
  let b := target.interp (GF := GF)
  let sourceBox := Shared.OwnedPointer.packedBox a
  let targetBox := Shared.OwnedPointer.packedBox b
  have boxed := Shared.OwnedPointer.box_mono E L a b (layout_incl_interp E L sub)
  have conv := subtype_tctx_incl E L p sourceBox.own targetBox.own
    (subtype_ownership E L sourceBox targetBox boxed)
  rw [Shared.OwnedPointer.packedBox_own, Shared.OwnedPointer.packedBox_own,
    interp_width (GF := GF) source, interp_width (GF := GF) target] at conv
  exact conv

theorem product_context_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {T U : OwnedDerivation.Context} (step : ProductContext T U) :
    TypeCtxIncl E L (Context.interp (GF := GF) env T) (Context.interp env U) := by
  cases step with
  | @split p owner fields T frame layout take owning =>
    rw [interp_append, product_parts_interp]
    have perm := interp_perm (GF := GF) env take
    have arrange : TypeCtxIncl E L (Context.interp (GF := GF) env T)
        (.hasty (env.close p) (ownProductPointer owner.allocation (packedProduct (interpVariants fields))) ::
          Context.interp env frame) := by
      rw [hasty_interp_cons _ _ _ _ (owner_hasty owning), product_slot_own layout owning] at perm
      exact tctx_incl_perm E L perm
    exact tctx_incl_trans E L arrange (tctx_incl_frame_r E L _
      (tctx_split_own_prod E L (env.close p) owner.allocation (interpVariants fields)))
  | @merge p owner fields T frame layout nonempty take owning =>
    rw [hasty_interp_cons _ _ _ _ (owner_hasty owning)]
    exact extract_interp E L env (.mergeProduct layout nonempty take owning)
  | @packUnit p ty T frame take =>
    exact tctx_incl_trans E L (tctx_incl_perm E L (interp_perm env take))
      (tctx_incl_frame_r E L (Context.interp env frame) (whole_layout_incl E L (env.close p) (.packUnit ty)))

theorem case_parts_interp (env : Environment) (p : Expr) (n : Nat)
    (variants : List Layout) (payload : Layout) (rest : OwnedDerivation.Context) :
    Context.interp (GF := GF) env (caseParts p n variants payload ++ rest) =
      ownedSumParts (env.close p) n (interpVariants variants) payload.interp (Context.interp env rest) := by
  simp only [caseParts, Context.interp, List.cons_append, List.nil_append, List.map_cons,
    ownedSumParts, Slot.entry, Slot.own, Contents.width, Contents.own, sumPayloadPath, close_offset,
    interp_width payload, interp_max_width variants]

private theorem case_context_paths {scope : List String} {p : Expr} {owner : Slot}
    {variants : List Layout} {payload : Layout} {rest : OwnedDerivation.Context}
    (bound : PathBound scope p) (frame : ∀ a ∈ rest, PathBound scope a.1) (mode : CaseMode) :
    ∀ a ∈ caseContext p owner variants payload rest mode, PathBound scope a.1 := by
  cases mode with
  | whole => exact scoped_with_head bound frame
  | split =>
    exact scoped_with_head (.offset bound)
      (scoped_with_head (.offset bound) (scoped_with_head (.offset bound) frame))

private theorem template_path_close {n : Nat} (env capturedEnv : Environment)
    (paths closedPaths : Vector Expr n) (path : TemplatePath n)
    (captures : ∀ q, path.captured = some q → env.close q = capturedEnv.close q)
    (arguments : ∀ i : Fin n, env.close paths[i.val] = closedPaths[i.val]) :
    env.close (path.instantiate id paths) = path.instantiate capturedEnv.close closedPaths := by
  induction path with
  | capture p => exact captures p rfl
  | argument i => exact arguments i
  | offset path delta ih =>
    simp only [TemplatePath.instantiate, close_offset, ih captures]

private theorem context_template_close {n : Nat} (template : ContextTemplate n) (env capturedEnv : Environment)
    (paths closedPaths : Vector Expr n)
    (captures : ∀ p ∈ template.captures, env.close p = capturedEnv.close p)
    (arguments : ∀ i : Fin n, env.close paths[i.val] = closedPaths[i.val]) :
    Context.interp (GF := GF) env (template.plug paths) =
      template.map (fun (path, slot) => slot.entry (path.instantiate capturedEnv.close closedPaths)) := by
  simp only [Context.interp, ContextTemplate.plug, List.map_map, Function.comp_def]
  apply List.map_congr_left
  rintro ⟨path, slot⟩ member
  exact congrArg (slot.entry (GF := GF)) (template_path_close env capturedEnv paths closedPaths path
    (fun q found => captures q (List.mem_filterMap.mpr ⟨(path, slot), member, found⟩)) arguments)

/-- Interpreting a plugged template closes lexical paths separately from
the already resolved argument expressions. -/
theorem context_template_interp {n : Nat} (template : ContextTemplate n) (env capturedEnv : Environment)
    (paths : Vector Expr n) (values : Vector Value n)
    (captures : ∀ p ∈ template.captures, env.close p = capturedEnv.close p)
    (arguments : ∀ i : Fin n, env.close paths[i.val] = values[i.val].toExpr) :
    Context.interp (GF := GF) env (template.plug paths) = template.interp capturedEnv values :=
  context_template_close template env capturedEnv paths (values.map Value.toExpr) captures
    (fun i => by simpa only [Vector.getElem_map] using arguments i)

private theorem template_path_eval {n : Nat} (capture : Expr → Expr) (paths values : Vector Expr n)
    (path : TemplatePath n) (eval : ∀ i : Fin n, evalPath paths[i.val] = evalPath values[i.val]) :
    evalPath (path.instantiate capture paths) = evalPath (path.instantiate capture values) := by
  induction path with
  | capture p => rfl
  | argument i => exact eval i
  | offset path delta ih => simp only [TemplatePath.instantiate, evalPath, ih]

private theorem term_value_eval (v : Value) : evalPath v.toExpr = some v := by
  cases v <;> exact toValue_toExpr _

private theorem slot_entry_eval {tid : NaInvPoolName} (slot : Slot) {p q : Expr}
    (eval : evalPath p = evalPath q) :
    typeCtxEntry (GF := GF) tid (slot.entry p) = typeCtxEntry tid (slot.entry q) := by
  cases slot <;> simp [Slot.entry, typeCtxEntry, eval]

theorem context_template_eval_interp {n : Nat} (template : ContextTemplate n) (env : Environment)
    (paths : Vector Expr n) (values : Vector Value n) (tid : NaInvPoolName)
    (args : ∀ i : Fin n, evalPath (env.close paths[i.val]) = some values[i.val]) :
    typeCtx tid (Context.interp (GF := GF) env (template.plug paths)) =
      typeCtx tid (template.interp env values) := by
  rw [context_template_close template env env paths (paths.map env.close)
    (fun _ _ => rfl) (fun i => by simp only [Vector.getElem_map])]
  unfold ContextTemplate.interp
  induction template with
  | nil => rfl
  | cons entry remaining ih =>
    rcases entry with ⟨path, slot⟩
    simp only [List.map_cons, typeCtx, ih]
    rw [slot_entry_eval slot (template_path_eval env.close (paths.map env.close) (values.map Value.toExpr) path
      (fun i => by simpa only [Vector.getElem_map, term_value_eval] using args i))]

private theorem context_template_eval_incl {n : Nat} (E : ExternalCtx) (L : LocalCtx)
    (template : ContextTemplate n) (env : Environment) (paths : Vector Expr n) (values : Vector Value n)
    (args : ∀ i : Fin n, evalPath (env.close paths[i.val]) = some values[i.val]) :
    TypeCtxIncl E L (Context.interp (GF := GF) env (template.plug paths)) (template.interp env values) := by
  intro tid q
  rw [context_template_eval_interp template env paths values tid args]
  iintro _ _ HL HT
  imodintro
  iframe

private theorem jump_argument_interp {scope : List String} {T : OwnedDerivation.Context}
    (env : Environment) (names : env.names.Perm scope) {p : Expr} (arg : JumpArgument scope T p) :
    (∃ v : Value, evalPath (env.close p) = some v) ∨
      (∃ own, .hasty (env.close p) own ∈ Context.interp (GF := GF) env T) := by
  cases arg with
  | var bound =>
    obtain ⟨v, closed⟩ := close_var_value env _ (names.mem_iff.mpr bound)
    exact Or.inl ⟨v, by rw [closed]; exact term_value_eval v⟩
  | value v => exact Or.inl ⟨v, by rw [close_value]; exact term_value_eval v⟩
  | @offset base delta slot _ member hasty =>
    apply Or.inr
    refine ⟨slot.own, ?_⟩
    have interp := List.mem_map_of_mem (f := fun a : Expr × Slot => a.2.entry (GF := GF) (env.close a.1)) member
    change slot.entry (GF := GF) (env.close _) ∈ Context.interp env T at interp
    rw [slot_entry_hasty slot _ hasty] at interp
    exact interp

private theorem template_path_rename {n : Nat} (left right : Expr → Expr) (args : Vector Expr n)
    (path : TemplatePath n) (captures : ∀ p, path.captured = some p → left p = right p) :
    path.instantiate left args = path.instantiate right args := by
  induction path with
  | capture p => exact captures p rfl
  | argument i => rfl
  | offset path delta ih => simp only [TemplatePath.instantiate, ih captures]

private theorem template_interp_extend {n : Nat} (template : ContextTemplate n) (env bindings : Environment)
    (args : Vector Value n) (captures : ∀ path ∈ template.captures, PathBound env.names path) :
    template.interp (GF := GF) (env ++ bindings) args = template.interp env args := by
  unfold ContextTemplate.interp
  apply List.map_congr_left
  rintro ⟨path, slot⟩ member
  refine congrArg (slot.entry (GF := GF)) (template_path_rename _ _ _ path ?_)
  intro p pCapture
  rw [close_append]
  exact close_closed bindings _ (scope_after env (.refl _) (path_closed
    (captures p (List.mem_filterMap.mpr ⟨(path, slot), member, pCapture⟩))))

theorem result_template_interp (template : ContextTemplate 1) (env : Environment)
    (name : String) (result : Value) (fresh : name ∉ env.names)
    (captures : ∀ path ∈ template.captures, PathBound env.names path) :
    Context.interp (GF := GF) (env ++ [(name, result)]) (template.plug #v[.var name]) =
      template.interp env #v[result] := by
  apply context_template_interp
  · intro path mem
    rw [close_append]
    exact close_closed _ _ (scope_after env (.refl _) (path_closed (captures path mem)))
  · intro i
    have inside := i.isLt
    have zero : i.val = 0 := by omega
    simp only [zero]
    change (env ++ [(name, result)] : Environment).close (.var name) = result.toExpr
    rw [close_extend, close_var_fresh env name fresh]
    simp [Expr.subst]

private theorem template_path_bound {n : Nat} {scope : List String} (args : Vector Expr n) (path : TemplatePath n)
    (captures : ∀ p, path.captured = some p → PathBound scope p)
    (arguments : ∀ i : Fin n, PathBound scope args[i.val]) :
    PathBound scope (path.instantiate id args) := by
  induction path with
  | capture p => exact captures p rfl
  | argument i => exact arguments i
  | offset path delta ih => exact .offset (ih captures)

private theorem contract_paths {n : Nat} {scope : List String} (params : Vector String n) (contract : LocalContract n)
    (captures : ∀ p ∈ contract.captures, PathBound scope p) :
    ∀ entry ∈ contract.bind params, PathBound (params.toList ++ scope) entry.1 := by
  cases contract with
  | framed slots frame =>
    intro a mem
    rcases List.mem_append.mp mem with frameMem | argMem
    · exact path_weaken (captures a.1 (List.mem_map_of_mem frameMem)) (fun _ found => List.mem_append_right _ found)
    · exact argument_paths params slots (fun _ found => List.mem_append_left _ found) a argMem
  | template template =>
    intro a mem
    obtain ⟨⟨path, slot⟩, member, rfl⟩ := List.mem_map.mp mem
    apply template_path_bound
    · intro p found
      exact path_weaken (captures p (List.mem_filterMap.mpr ⟨(path, slot), member, found⟩))
        (fun _ bound => List.mem_append_right _ bound)
    · intro i
      rw [Vector.getElem_map]
      apply PathBound.var
      have inside : i.val < params.toList.length := by rw [Vector.length_toList]; exact i.isLt
      have member := List.getElem_mem (l := params.toList) inside
      rw [Vector.getElem_toList] at member
      exact List.mem_append_left _ member

private theorem contract_bind_interp {n : Nat} {scope : List String}
    (env bindings : Environment) (params : Vector String n) (args : Vector Value n) (contract : LocalContract n)
    (names : env.names.Perm scope) (captures : ∀ path ∈ contract.captures, PathBound scope path)
    (arguments : ∀ i (hi : i < n), (env ++ bindings : Environment).close (.var params[i]) = args[i].toExpr) :
    Context.interp (GF := GF) (env ++ bindings) (contract.bind params) = contract.interp env args := by
  cases contract with
  | framed slots frame =>
    rw [LocalContract.bind, LocalContract.interp, interp_append,
      interp_extend_env env bindings frame scope names
        (fun a mem => captures a.1 (List.mem_map_of_mem mem)), argument_context_interp _ params slots args arguments]
  | template template =>
    apply context_template_interp
    · intro path mem
      rw [close_append]
      exact close_closed bindings _ (scope_after env names (path_closed (captures path mem)))
    · intro i
      simpa only [Vector.getElem_map] using arguments i.val i.isLt

private theorem continuation_return {returnTy : FunctionArgument} {returnL : LocalCtx} {ret : String} {env : Environment}
    {K : LocalTargets} {C : ContCtx GF} (matching : ContinuationsInterp returnL ret env K C returnTy) :
    ∃ k : Value, env.close (.var ret) = k.toExpr ∧ returnEntry returnL k returnTy ∈ C := by
  induction matching with
  | @nil k _ resolved => exact ⟨k, resolved, List.mem_cons_self⟩
  | cons _ _ _ ih =>
    obtain ⟨k, resolved, member⟩ := ih
    exact ⟨k, resolved, List.mem_cons_of_mem _ member⟩

theorem continuation_member {returnTy : FunctionArgument} {returnL : LocalCtx} {ret : String} {env : Environment}
    {K : LocalTargets} {C : ContCtx GF} (matching : ContinuationsInterp returnL ret env K C returnTy)
    {target : LocalTarget} (member : target ∈ K) :
    ∃ k : Value, env.close (.var target.name) = k.toExpr ∧
      (∀ path ∈ target.contract.captures, PathBound env.names path) ∧ targetEntry env target k ∈ C := by
  induction matching with
  | nil => cases member
  | @cons head K k C _ resolved frameBound _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨k, resolved, frameBound, List.mem_cons_self⟩
    · obtain ⟨v, value, paths, found⟩ := ih tail
      exact ⟨v, value, paths, List.mem_cons_of_mem _ found⟩

theorem continuation_lookup_interp {returnTy : FunctionArgument} {returnL : LocalCtx} {ret name : String} {env : Environment}
    {K : LocalTargets} {C : ContCtx GF} {entryL : LocalCtx} {n : Nat} {slots : Vector Slot n}
    (matching : ContinuationsInterp returnL ret env K C returnTy) (lookup : K.Lookup name entryL slots) :
    ∃ k : Value, env.close (.var name) = k.toExpr ∧ ownedEntry entryL slots k ∈ C := by
  obtain ⟨k, resolved, _, member⟩ :=
    continuation_member matching (target := LocalTarget.framed name entryL slots) lookup
  exact ⟨k, resolved, member⟩

private theorem target_entry_extend (env bindings : Environment) (target : LocalTarget) (k : Value)
    (frameBound : ∀ path ∈ target.contract.captures, PathBound env.names path) :
    targetEntry (GF := GF) (env ++ bindings) target k = targetEntry env target k := by
  rcases target with ⟨name, entryL, n, contract⟩
  unfold targetEntry
  congr 1
  funext args
  cases contract with
  | fixed contract =>
    cases contract with
    | framed slots frame =>
      simp only [TargetContract.interp, LocalContract.interp]
      rw [interp_extend_env env bindings frame env.names (.refl _)
        (fun a mem => frameBound a.1 (List.mem_map_of_mem mem))]
    | template template => exact template_interp_extend template env bindings args frameBound
  | selectBool position branches =>
    simp only [TargetContract.interp]
    cases chosen : decodeBool args[position.val] with
    | none => rfl
    | some b =>
      apply template_interp_extend
      intro path mem
      cases b with
      | false => exact frameBound path (List.mem_append_left _ mem)
      | true => exact frameBound path (List.mem_append_right _ mem)

private theorem paths_extend_env (env bindings : Environment) {paths : List Expr}
    (bound : ∀ p ∈ paths, PathBound env.names p) :
    ∀ p ∈ paths, PathBound (env ++ bindings : Environment).names p := by
  intro a mem
  apply path_weaken (bound a mem)
  intro x found
  simpa only [Environment.names, List.map_append] using List.mem_append_left bindings.names found

private theorem continuations_extend {returnTy : FunctionArgument} {returnL : LocalCtx} {ret : String}
    {K : LocalTargets} {env : Environment} {C : ContCtx GF}
    (matching : ContinuationsInterp returnL ret env K C returnTy) (bindings : Environment) :
    ContinuationsInterp returnL ret (env ++ bindings) K C returnTy := by
  induction matching with
  | nil resolved => exact .nil (by rw [close_append, resolved, close_value])
  | @cons target _ k _ _ resolved bound _ ih =>
    rw [← target_entry_extend env bindings target k bound]
    exact .cons (by rw [close_append, resolved, close_value]) (paths_extend_env env bindings bound) ih

private theorem continuations_bind {returnTy : FunctionArgument} {returnL : LocalCtx} {ret : String}
    {K : LocalTargets} {env : Environment} {C : ContCtx GF}
    (matching : ContinuationsInterp returnL ret env K C returnTy) (target : LocalTarget) (k : Value)
    (fresh : target.name ∉ env.names) (bound : ∀ path ∈ target.contract.captures, PathBound env.names path) :
    ContinuationsInterp returnL ret (env ++ [(target.name, k)]) (target :: K)
      (targetEntry env target k :: C) returnTy := by
  rw [← target_entry_extend env [(target.name, k)] target k bound]
  refine .cons ?_ (paths_extend_env env [(target.name, k)] bound)
    (continuations_extend matching [(target.name, k)])
  rw [close_extend, close_var_fresh env target.name fresh]
  simp [Expr.subst]

theorem continuation_context_interp {returnTy : FunctionArgument} {returnL : LocalCtx} {ret : String} {env : Environment}
    {available required : LocalTargets} {C : ContCtx GF}
    (matching : ContinuationsInterp returnL ret env available C returnTy) (incl : available.Incl required) :
    ∃ D : ContCtx GF, ContinuationsInterp returnL ret env required D returnTy ∧ D ⊆ C := by
  induction required with
  | nil =>
    obtain ⟨k, resolved, member⟩ := continuation_return matching
    refine ⟨[returnEntry returnL k returnTy], .nil resolved, ?_⟩
    intro entry found
    rcases List.mem_singleton.mp found with rfl
    exact member
  | cons target tail ih =>
    have subset : target :: tail ⊆ available := incl
    obtain ⟨head, tailSubset⟩ := List.cons_subset.mp subset
    obtain ⟨k, resolved, bound, member⟩ := continuation_member matching head
    obtain ⟨D, interpreted, included⟩ := ih tailSubset
    exact ⟨targetEntry env target k :: D, .cons resolved bound interpreted,
      List.cons_subset.mpr ⟨member, included⟩⟩

mutual
  theorem unfold_body_interp (self : CoreType) (body : RecursiveBody) :
      (unfoldBody self body).interp (GF := GF) = body.interp self.interp := by
    cases body with
    | self | unit | integer | boolean => rfl
    | owned n body => exact congrArg (Shared.OwnedPointer.packedOwnPtr n) (unfold_body_interp self body)
    | unique κ body => exact congrArg (Shared.UniqueRef.packedUniqueRef κ) (unfold_body_interp self body)
    | shared κ body => exact congrArg (sharedRef κ) (unfold_body_interp self body)
    | product fields => exact congrArg packedProduct (unfold_bodies_interp self fields)
    | sum variants => exact congrArg packedSum (unfold_bodies_interp self variants)

  private theorem unfold_bodies_interp (self : CoreType) (types : List RecursiveBody) :
      CoreType.interpList (GF := GF) (unfoldBodies self types) = RecursiveBody.interpList self.interp types := by
    cases types with
    | nil => rfl
    | cons ty types =>
      simp only [unfoldBodies, CoreType.interpList, RecursiveBody.interpList,
        unfold_body_interp self ty, unfold_bodies_interp self types]
end

/-- Interpret structural inclusion without assuming a semantic subtype at any node. -/
theorem core_subtype_interp (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {a b : CoreType} (sub : CoreSubtype L required a b) :
    subtype E L (a.interp (GF := GF)) b.interp := by
  refine CoreSubtype.rec (motive_1 := fun a b _ => subtype E L (a.interp (GF := GF)) b.interp)
    (motive_2 := fun sources bs _ => List.Forall₂ (subtype E L) (CoreType.interpList (GF := GF) sources)
      (CoreType.interpList bs)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ sub
  · intro ty
    exact subtype_refl E L ty.interp
  · intro a b c _ _ first second
    exact subtype_trans E L a.interp b.interp c.interp first second
  · intro _ _ sub
    exact layout_incl_interp E L sub
  · intro n a b _ sub
    exact Shared.OwnedPointer.own_mono E L n a.interp b.interp sub
  · intro a b source target incl _ sub
    exact Packed.shr_mono E L source target a.interp b.interp (lifetime_inclusion_interp E available incl) sub
  · intro a b source target incl _ _ forward backward
    exact Shared.UniqueRef.uniq_mono E L source target a.interp b.interp
      (lifetime_inclusion_interp E available incl) ⟨forward, backward⟩
  · intro a b guardA guardB sub
    exact RecursiveBody.fixed_subtype E L available guardA guardB sub
  · intro body guarded
    rw [unfold_body_interp]
    exact (body.fixed_unfold_eqtype E L guarded).2
  · intro body guarded
    rw [unfold_body_interp]
    exact (body.fixed_unfold_eqtype E L guarded).1
  · intro sources bs _ fields
    exact product_mono' E L (CoreType.interpList sources) (CoreType.interpList bs) fields
  · intro sources bs _ variants
    exact sum_mono' E L (CoreType.interpList sources) (CoreType.interpList bs) variants
  · exact .nil
  · intro _ _ _ _ _ _ head tail
    exact .cons head tail

private theorem argument_data_type_interp {arg : FunctionArgument} {ty : CoreType}
    (data : arg.dataType = some ty) : arg.interp (GF := GF) = ty.interp := by
  cases arg with
  | owned | unique | core => cases Option.some.inj data; rfl
  | callback => cases data
  | scopedPayload payload => exact scoped_data_core_interp payload data

theorem callback_subtype_arity {L : LocalCtx} {E : ExternalCtx} {source target : CallbackScheme}
    (sub : ArgumentSubtype L E (.callback source) (.callback target)) : source.arity = target.arity := by
  cases sub with
  | refl => rfl
  | data source _ _ => cases source
  | callback arity _ => exact arity

private theorem packed_function_cast {n m : Nat} (arity : n = m) (scheme : FunctionScheme n) :
    packedFunction (GF := GF) (arity ▸ scheme : FunctionScheme m).interp = packedFunction scheme.interp := by
  cases arity
  rfl

private def ArgumentSound (L : LocalCtx) (required : ExternalCtx) (a b : FunctionArgument) : Prop :=
  ∀ E, required ⊆ E → subtype (GF := GF) E L a.interp b.interp

private def ArgumentsSound (L : LocalCtx) (required : ExternalCtx) (a b : List FunctionArgument) : Prop :=
  ∀ E, required ⊆ E → List.Forall₂ (subtype E L)
    (a.map (SignatureArgument.interp (GF := GF))) (b.map SignatureArgument.interp)

private def FunctionSound (L : LocalCtx) (required : ExternalCtx) {n : Nat}
    (source target : FunctionScheme n) : Prop :=
  ∀ E, required ⊆ E → subtype E L
    (packedFunction (source.interp (GF := GF))) (packedFunction target.interp)

private theorem function_and_argument_sound (L : LocalCtx) :
    (∀ {E a b}, ArgumentSubtype L E a b → ArgumentSound (GF := GF) L E a b) ∧
    (∀ {E n} {source target : FunctionScheme n}, FunctionSubtype L E source target →
      FunctionSound (GF := GF) L E source target) := by
  have reflexive {required} (ty : FunctionArgument) : ArgumentSound (GF := GF) L required ty ty :=
    fun E _ => subtype_refl E L _
  have data {required} {source target : FunctionArgument} {a b : CoreType}
      (src : source.dataType = some a) (dst : target.dataType = some b) (sub : CoreSubtype L required a b) :
      ArgumentSound (GF := GF) L required source target := by
    intro E available
    rw [argument_data_type_interp src, argument_data_type_interp dst]
    exact core_subtype_interp E L available sub
  have callback {required} {source target : CallbackScheme} (arity : source.arity = target.arity)
      (_ : FunctionSubtype L required (arity ▸ source.toScheme) target.toScheme)
      (sound : FunctionSound (GF := GF) L required (arity ▸ source.toScheme) target.toScheme) :
      ArgumentSound (GF := GF) L required (.callback source) (.callback target) := by
    intro E available
    change subtype E L (source.interp (GF := GF)) target.interp
    rw [callback_interp, callback_interp, ← packed_function_cast arity source.toScheme]
    exact sound E available
  have empty {required} : ArgumentsSound (GF := GF) L required [] [] :=
    fun _ _ => .nil
  have cons {required a b as₁ as₂} (_ : ArgumentSubtype L required a b) (_ : ArgumentSubtypes L required as₁ as₂)
      (head : ArgumentSound (GF := GF) L required a b) (tail : ArgumentsSound (GF := GF) L required as₁ as₂) :
      ArgumentsSound (GF := GF) L required (a :: as₁) (b :: as₂) :=
    fun E available => .cons (head E available) (tail E available)
  have variance {required n} {source target : FunctionScheme n} (selection : SignatureSelection source target)
      (constraints : ∀ (chosen : target.Parameter) (call : Lft),
        let src := source.instantiate (selection.select chosen)
        CallOutlives L (required ++ (target.instantiate chosen).external call) (src.external call))
      (_ : ∀ (chosen : target.Parameter) (call : Lft),
        let src := source.instantiate (selection.select chosen)
        let dst := target.instantiate chosen
        ArgumentSubtypes L (required ++ dst.external call) dst.args.toList src.args.toList)
      (_ : ∀ (chosen : target.Parameter) (call : Lft),
        let src := source.instantiate (selection.select chosen)
        let dst := target.instantiate chosen
        ArgumentSubtype L (required ++ dst.external call) src.result dst.result)
      (args : ∀ (chosen : target.Parameter) (call : Lft),
        let src := source.instantiate (selection.select chosen)
        let dst := target.instantiate chosen
        ArgumentsSound (GF := GF) L (required ++ dst.external call) dst.args.toList src.args.toList)
      (result : ∀ (chosen : target.Parameter) (call : Lft),
        let src := source.instantiate (selection.select chosen)
        let dst := target.instantiate chosen
        ArgumentSound (GF := GF) L (required ++ dst.external call) src.result dst.result) :
      FunctionSound (GF := GF) L required source target := by
    intro E available
    apply fn_subtype_map E L source.interp target.interp selection.select
    intro x call
    let src := source.instantiate (selection.select x)
    let dst := target.instantiate x
    let EE := E ++ dst.external call
    have includes : required ++ dst.external call ⊆ EE := by
      intro edge mem
      rcases List.mem_append.mp mem with inherited | declared
      · exact List.mem_append_left _ (available inherited)
      · exact List.mem_append_right _ declared
    refine ⟨external_sat_of_inclusions EE L (src.external call)
      (fun edge mem => lifetime_inclusion_interp EE includes (constraints x call edge mem)), ?_,
      result x call EE includes⟩
    change List.Forall₂ (subtype EE L) (dst.args.map (SignatureArgument.interp (GF := GF))).toList
      (src.args.map SignatureArgument.interp).toList
    rw [Vector.toList_map, Vector.toList_map]
    exact args x call EE includes
  have recursive {required scope binders n} {env : Vector Lft scope}
      {args₁ args₂ : ScopedArguments (scope + binders) n} {result₁ result₂ : ScopedType (scope + binders)}
      {edges₁ edges₂ : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))}
      (sub : ScopedType.Subtype L ⟨[], []⟩ env required .positive
        (.function binders args₁ result₁ edges₁) (.function binders args₂ result₂ edges₂)) :
      FunctionSound (GF := GF) L required
        (.recursiveCallable ⟨scope, env, binders, args₁, result₁, edges₁⟩)
        (.recursiveCallable ⟨scope, env, binders, args₂, result₂, edges₂⟩) := by
    intro E available
    rw [← recursive_callable_scheme_interp, ← recursive_callable_scheme_interp]
    exact ScopedType.fixed_function_subtype E L available sub
  have specializeRecursive {required n} {source target : RecursiveCallable n}
      (sub : RecursiveCallable.Specializes L required source target) :
      FunctionSound (GF := GF) L required (.recursiveCallable source) (.recursiveCallable target) := by
    intro E available
    rw [← recursive_callable_scheme_interp source, ← recursive_callable_scheme_interp target]
    exact RecursiveCallable.specialization_interp E L available sub
  have functionRefl {required n} (scheme : FunctionScheme n) : FunctionSound (GF := GF) L required scheme scheme :=
    fun E _ => subtype_refl E L _
  have functionTrans {required n} {a b c : FunctionScheme n}
      (_ : FunctionSubtype L required a b) (_ : FunctionSubtype L required b c)
      (first : FunctionSound (GF := GF) L required a b) (second : FunctionSound (GF := GF) L required b c) :
      FunctionSound (GF := GF) L required a c :=
    fun E available => subtype_trans E L _ _ _ (first E available) (second E available)
  constructor
  · exact ArgumentSubtype.rec (motive_1 := fun E a b _ => ArgumentSound (GF := GF) L E a b)
      (motive_2 := fun E a b _ => ArgumentsSound (GF := GF) L E a b)
      (motive_3 := fun E _ a b _ => FunctionSound (GF := GF) L E a b)
      reflexive data callback empty cons variance recursive specializeRecursive functionRefl functionTrans
  · exact FunctionSubtype.rec (motive_1 := fun E a b _ => ArgumentSound (GF := GF) L E a b)
      (motive_2 := fun E a b _ => ArgumentsSound (GF := GF) L E a b)
      (motive_3 := fun E _ a b _ => FunctionSound (GF := GF) L E a b)
      reflexive data callback empty cons variance recursive specializeRecursive functionRefl functionTrans

theorem argument_subtype_interp (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {a b : FunctionArgument} (sub : ArgumentSubtype L required a b) :
    subtype E L (a.interp (GF := GF)) b.interp :=
  (function_and_argument_sound (GF := GF) L).1 sub E available

theorem function_subtype_interp (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx} {n : Nat}
    (available : required ⊆ E) {source target : FunctionScheme n} (sub : FunctionSubtype L required source target) :
    subtype E L (packedFunction (source.interp (GF := GF))) (packedFunction target.interp) :=
  (function_and_argument_sound (GF := GF) L).2 sub E available

private theorem packed_unique_incl (E : ExternalCtx) {L : LocalCtx} {required : ExternalCtx}
    (available : required ⊆ E) {a b : Layout} {source target : Lft}
    (incl : LifetimeInclusion L required target source) (same : LayoutEq a b) :
    subtype E L (Shared.UniqueRef.packedUniqueRef source (a.interp (GF := GF)))
      (Shared.UniqueRef.packedUniqueRef target b.interp) :=
  Shared.UniqueRef.uniq_mono E L source target a.interp b.interp (lifetime_inclusion_interp E available incl)
    ⟨layout_incl_interp E L same.1, layout_incl_interp E L same.2⟩

theorem slot_incl_interp (E : ExternalCtx) (L : LocalCtx) (p : Expr) {required : ExternalCtx}
    (available : required ⊆ E) {source target : Slot} (sub : ContinuationSlotIncl L required source target) :
    TypeCtxIncl E L [source.entry (GF := GF) p] [target.entry p] := by
  induction sub with
  | refl => exact tctx_incl_perm E L (.refl _)
  | trans _ _ first second => exact tctx_incl_trans E L first second
  | @typed a b sub =>
    exact subtype_tctx_incl E L p a.interp.own b.interp.own
      (subtype_ownership E L a.interp b.interp (core_subtype_interp E L available sub))
  | @wholeType a b sub =>
    let src := Shared.OwnedPointer.packedBox (a.interp (GF := GF))
    let dst := Shared.OwnedPointer.packedBox (b.interp (GF := GF))
    have boxed := Shared.OwnedPointer.box_mono E L a.interp b.interp (core_subtype_interp (GF := GF) E L available sub)
    have convert := subtype_tctx_incl E L p src.own dst.own (subtype_ownership E L src dst boxed)
    rw [Shared.OwnedPointer.packedBox_own, Shared.OwnedPointer.packedBox_own, core_type_width, core_type_width] at convert
    simpa only [Slot.entry, Slot.own, core_contents_width, core_contents_own] using convert
  | @borrowedType kind a b source target sub =>
    rw [core_slot_entry, core_slot_entry]
    exact subtype_tctx_incl E L p _ _ (subtype_ownership E L _ _ (core_subtype_interp E L available sub))
  | @function n source target sub =>
    let src := packedFunction (source.interp (GF := GF))
    let dst := packedFunction (target.interp (GF := GF))
    exact subtype_tctx_incl E L p src.own dst.own
      (subtype_ownership E L src dst (function_subtype_interp E L available sub))
  | @boxedFunction source target sub =>
    let sourceType : PackedType GF := source.interp
    let targetType : PackedType GF := target.interp
    let src := Shared.OwnedPointer.packedBox sourceType
    let dst := Shared.OwnedPointer.packedBox targetType
    have incl := argument_subtype_interp (GF := GF) E L available sub
    change subtype E L sourceType targetType at incl
    have boxed : subtype E L src dst := Shared.OwnedPointer.box_mono E L sourceType targetType incl
    have convert := subtype_tctx_incl E L p src.own dst.own (subtype_ownership E L src dst boxed)
    change TypeCtxIncl E L [.hasty p (Shared.OwnedPointer.packedBox sourceType).own]
      [.hasty p (Shared.OwnedPointer.packedBox targetType).own] at convert
    rw [Shared.OwnedPointer.packedBox_own, Shared.OwnedPointer.packedBox_own,
      callback_width, callback_width] at convert
    exact convert
  | @value a b sub =>
    exact subtype_tctx_incl E L p a.interp.own b.interp.own
      (subtype_ownership E L a.interp b.interp (layout_incl_interp E L sub))
  | whole sub => exact whole_layout_incl E L p sub
  | @slice n a b sub =>
    let source := Shared.OwnedPointer.packedOwnPtr n (a.interp (GF := GF))
    let target := Shared.OwnedPointer.packedOwnPtr n (b.interp (GF := GF))
    have lifted := Shared.OwnedPointer.own_mono (GF := GF) E L n a.interp b.interp (layout_incl_interp E L sub)
    have converted := subtype_tctx_incl E L p source.own target.own
      (subtype_ownership E L source target lifted)
    change TypeCtxIncl E L [.hasty p (Borrow.ownPtrOwnership n a.interp.size a.interp.own)]
      [.hasty p (Borrow.ownPtrOwnership n b.interp.size b.interp.own)] at converted
    rw [interp_width, interp_width] at converted
    exact converted
  | packUnit ty => exact whole_layout_incl E L p (.packUnit ty)
  | unique ty incl =>
    exact tctx_incl_unique_lifetime E L p ty.interp (lifetime_inclusion_interp E available incl)
  | @uniqueInvariant a b source target incl same =>
    let src := Shared.UniqueRef.packedUniqueRef source (a.interp (GF := GF))
    let dst := Shared.UniqueRef.packedUniqueRef target (b.interp (GF := GF))
    exact subtype_tctx_incl E L p src.own dst.own
      (subtype_ownership E L src dst (packed_unique_incl E available incl same))
  | @boxedUnique a b source target incl same =>
    let src := Shared.UniqueRef.packedUniqueRef source (a.interp (GF := GF))
    let dst := Shared.UniqueRef.packedUniqueRef target (b.interp (GF := GF))
    have boxed := Shared.OwnedPointer.box_mono (GF := GF) E L src dst (packed_unique_incl E available incl same)
    have converted := subtype_tctx_incl E L p (Shared.OwnedPointer.packedBox src).own
      (Shared.OwnedPointer.packedBox dst).own (subtype_ownership E L _ _ boxed)
    rw [Shared.OwnedPointer.packedBox_own, Shared.OwnedPointer.packedBox_own] at converted
    exact converted
  | shared ty incl =>
    exact tctx_incl_shared_lifetime E L p ty.interp ty.interp
      (lifetime_inclusion_interp E available incl) (subtype_refl E L ty.interp)
  | @sharedCovariant a b source target incl sub =>
    exact tctx_incl_shared_lifetime E L p a.interp b.interp
      (lifetime_inclusion_interp E available incl) (layout_incl_interp E L sub)
  | @blockedBox ty source target incl =>
    exact tctx_incl_blocked_lifetime E L p ((Slot.blockedBox source ty).own (GF := GF))
      (lifetime_inclusion_interp E available incl)

private theorem continuation_slots_interp (E : ExternalCtx) (L : LocalCtx)
    {required : ExternalCtx} (available : required ⊆ E) (args : List Value) {offered expected : List Slot}
    (incl : List.Forall₂ (ContinuationSlotIncl L required) offered expected) :
    TypeCtxIncl E L
      (args.zipWith (fun v slot => Slot.entry (GF := GF) slot v.toExpr) offered)
      (args.zipWith (fun v slot => Slot.entry (GF := GF) slot v.toExpr) expected) := by
  induction incl generalizing args with
  | nil =>
    exact tctx_incl_perm E L (by cases args <;> exact .refl _)
  | @cons source target offered expected step _ ih =>
    cases args with
    | nil => exact tctx_incl_perm E L (.refl _)
    | cons v args =>
      exact tctx_incl_app E L (slot_incl_interp E L v.toExpr available step) (ih args)

theorem continuation_inputs_interp (E : ExternalCtx) (L : LocalCtx) {n : Nat}
    {required : ExternalCtx} (available : required ⊆ E) {offered expected : Vector Slot n}
    (incl : List.Forall₂ (ContinuationSlotIncl L required) offered.toList expected.toList)
    (args : Vector Value n) :
    TypeCtxIncl E L (ownedInputs (GF := GF) offered args) (ownedInputs expected args) := by
  simpa only [ownedInputs, Vector.toList_zipWith] using continuation_slots_interp (GF := GF) E L available args.toList incl

theorem continuation_consequence_interp (E : ExternalCtx) {returnTy : FunctionArgument}
    {returnL : LocalCtx} {ret : String} {env : Environment}
    {available offered : LocalTargets} {C : ContCtx GF} {required : ExternalCtx}
    (edges : required ⊆ E) (matching : ContinuationsInterp returnL ret env available C returnTy)
    (incl : LocalTargets.Consequence available offered required) :
    ∃ D : ContCtx GF, ContinuationsInterp returnL ret env offered D returnTy ∧ ContCtxIncl E C D := by
  induction offered with
  | nil =>
    obtain ⟨k, resolved, member⟩ := continuation_return matching
    refine ⟨[returnEntry returnL k returnTy], .nil resolved, incl_cctx_incl E ?_⟩
    intro entry found
    rcases List.mem_singleton.mp found with rfl
    exact member
  | cons target tail ih =>
    obtain ⟨D, interpreted, included⟩ := ih (fun x mem => incl x (List.mem_cons_of_mem _ mem))
    have offered := incl target List.mem_cons_self
    rcases target with ⟨label, entryL, n, contract⟩
    cases contract with
    | fixed contract =>
      cases contract with
      | framed slots frame =>
        obtain ⟨expected, found, inputs⟩ := offered
        let source := LocalTarget.framed label entryL expected frame
        let target := LocalTarget.framed label entryL slots frame
        obtain ⟨k, resolved, bound, member⟩ := continuation_member matching (target := source) found
        refine ⟨targetEntry env target k :: D, .cons resolved bound interpreted, ?_⟩
        apply cctx_incl_cons E k entryL (targetEntry env source k).inputs (targetEntry env target k).inputs
          member _ included
        intro args
        exact tctx_incl_app E entryL (tctx_incl_perm E entryL (.refl _))
          (continuation_inputs_interp E entryL edges inputs args)
      | template input =>
        let target := LocalTarget.withTemplate label entryL input
        obtain ⟨k, resolved, bound, member⟩ := continuation_member matching (target := target) offered
        refine ⟨targetEntry env target k :: D, .cons resolved bound interpreted, ?_⟩
        exact cctx_incl_cons E k entryL _ _ member
          (fun args => tctx_incl_perm E entryL (.refl _)) included
    | selectBool position branches =>
      let target := LocalTarget.selectBool label entryL position branches
      obtain ⟨k, resolved, bound, member⟩ := continuation_member matching (target := target) offered
      refine ⟨targetEntry env target k :: D, .cons resolved bound interpreted, ?_⟩
      exact cctx_incl_cons E k entryL _ _ member
        (fun args => tctx_incl_perm E entryL (.refl _)) included

theorem cont_ctx_subset (tid : NaInvPoolName) {C D : ContCtx GF} (included : D ⊆ C) :
    contCtx tid C ⊢ contCtx tid D :=
  cctx_interp_subset tid included

theorem local_lifetime_interp {L U : LocalCtx} (incl : LocalLifetimeIncl L U) :
    localCtx (GF := GF) L ⊣⊢ localCtx U :=
  local_ctx_perm incl

theorem typed_body_lifetime_incl (E : ExternalCtx) {L U : LocalCtx} (incl : LocalLifetimeIncl L U)
    (C : ContCtx GF) (T : TypeCtx GF) (e : Expr) :
    typedBody E U C T e ⊢ typedBody E L C T e :=
  typed_body_llctx_permut E incl C T e

theorem unblock_context_interp (κ : Lft) (env : Environment) (T : OwnedDerivation.Context) :
    Context.interp (GF := GF) env (unblockContext κ T) = unblockEntries κ (Context.interp env T) := by
  induction T with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨p, slot⟩ := entry
    cases slot with
    | blockedBox κ' ty =>
      by_cases h : intersectionKey κ' = intersectionKey κ <;>
        simp [unblockContext, Slot.unblock, Context.interp, Slot.entry, Slot.own, Contents.width,
          Contents.own, unblockEntries, h] at ih ⊢ <;> rw [ih]
    | blockedUnique blocker parent ty =>
      by_cases h : intersectionKey blocker = intersectionKey κ <;>
        simp [unblockContext, Slot.unblock, Context.interp, Slot.entry, Slot.own,
          unblockEntries, h] at ih ⊢ <;> rw [ih]
    | blockedShared blocker ty =>
      by_cases h : intersectionKey blocker = intersectionKey κ <;>
        simp [unblockContext, Slot.unblock, Context.interp, Slot.entry, Slot.own,
          unblockEntries, h] at ih ⊢ <;> rw [ih]
    | blockedNestedBox blocker pointer =>
      by_cases h : intersectionKey blocker = intersectionKey κ <;>
        simp [unblockContext, Slot.unblock, Context.interp, Slot.entry, Slot.own,
          unblockEntries, h] at ih ⊢ <;> rw [ih]
    | whole | slice | value | typed | unique | shared | uniqueNested | sharedNested | function =>
      exact congrArg (_ :: ·) ih

private theorem unblocked_paths {scope : List String} {T : OwnedDerivation.Context} (κ : Lft)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    ∀ a ∈ unblockContext κ T, PathBound scope a.1 := by
  intro a mem
  obtain ⟨original, member, rfl⟩ := List.mem_map.mp mem
  exact pathsBound original member

theorem borrow_box_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {p : Expr} {ty : Layout} {T rest : OwnedDerivation.Context} (κ : Lft)
    (take : Extract p (.whole (.initialized ty)) T rest) :
    TypeCtxIncl E L (Context.interp (GF := GF) env T)
      (Context.interp env ((p, .unique κ ty) :: (p, .blockedBox κ ty) :: rest)) := by
  have borrow := Borrow.tctx_borrow (GF := GF) E L (env.close p) ty.width ty.width ty.interp.own κ
  rw [Borrow.own_ptr_box] at borrow
  exact tctx_incl_trans E L (extract_interp E L env take)
    (tctx_incl_frame_r E L (Context.interp env rest) borrow)

private theorem tctx_drop_head (E : ExternalCtx) (L : LocalCtx)
    (entry : TypeCtxEntry GF) (T : TypeCtx GF) : TypeCtxIncl E L (entry :: T) T := by
  intro tid q
  have peel : typeCtx tid (entry :: T) = iprop(typeCtxEntry tid entry ∗ typeCtx tid T) := rfl
  isimp only [peel]
  iintro _ _ HL ⟨_, HT⟩
  imodintro
  iframe

private theorem packed_box_layout (ty : Layout) :
    packedBox (ty.interp (GF := GF)) = (Slot.whole (.initialized ty)).own := by
  unfold packedBox
  rw [interp_width]
  rfl

private theorem packed_box_argument (arg : FunctionArgument) :
    packedBox (arg.interp (GF := GF)) = (Slot.whole arg.contents).own := by
  cases arg with
  | owned ty => exact packed_box_layout ty
  | unique => rfl
  | callback scheme =>
    change packedBox (GF := GF) scheme.interp = boxOwnership 1 scheme.interp.own
    rw [packedBox, callback_width]
  | scopedPayload payload =>
    change packedBox (payload.interp (GF := GF)) = (Slot.whole (scopedContents payload)).own
    unfold scopedContents
    split
    next ty lowered =>
      rw [scoped_data_core_interp payload lowered, Slot.own, core_contents_own, core_contents_width,
        packedBox, core_type_width]
    next =>
      rw [packedBox, payload.interp_width]
      rfl
  | core ty =>
    change packedBox (GF := GF) ty.toCore.interp =
      boxOwnership (Contents.ofCore ty.toCore).width (Contents.ofCore ty.toCore).own
    rw [core_contents_width, core_contents_own, packedBox, core_type_width]

private theorem function_inputs_interp {n : Nat} (signature : FunctionSignature n)
    (args : Vector Value n) :
    functionInputs (signature.interp (GF := GF)) args = ownedInputs signature.slots args := by
  simp only [functionInputs, Signature.interp, Signature.slots, ownedInputs,
    Vector.toList_zipWith, Vector.toList_map, List.zipWith_map_right]
  simp only [packed_box_argument, Slot.entry]

private theorem call_paths_interp {n : Nat} (signature : FunctionSignature n) (env : Environment)
    (args : Vector Expr n) :
    callPathInputs (signature.interp (GF := GF)) (args.toList.map env.close) =
      Context.interp env (pathArgumentContext args signature.slots) := by
  simp only [callPathInputs, Signature.interp, Signature.slots, Context.interp, pathArgumentContext,
    Vector.toList_zipWith, Vector.toList_map, List.map_zipWith, List.zipWith_map_left, List.zipWith_map_right]
  simp only [packed_box_argument, Slot.entry]

private theorem named_call_paths_interp {n : Nat} (signature : FunctionSignature n) (env : Environment)
    (args : Vector String n) :
    callPathInputs (signature.interp (GF := GF)) ((args.toList.map Expr.var).map env.close) =
      Context.interp env (argumentContext args signature.slots) := by
  simpa only [pathArgumentContext, argumentContext, Vector.toList_zipWith, Vector.toList_map,
    List.zipWith_map_left] using call_paths_interp (GF := GF) signature env (args.map Expr.var)

theorem call_target_interp {ret : String} {returnL L : LocalCtx} {returnTy : FunctionArgument}
    {K : LocalTargets} {C : ContCtx GF} {env : Environment} {label : String} {input : ContextTemplate 1}
    (matching : ContinuationsInterp returnL ret env K C returnTy)
    (target : CallTarget ret returnL returnTy K label L input) :
    ∃ (k : Value) (out : Vector Value 1 → TypeCtx GF),
      env.close (.var label) = k.toExpr ∧ (⟨k, L, 1, out⟩ : ContCtxEntry GF) ∈ C ∧
      (∀ path ∈ input.captures, PathBound env.names path) ∧
      (∀ r, out (Vector.singleton r) = input.interp env (Vector.singleton r)) := by
  cases target with
  | @lexical label L slot frame lookup =>
    let target := LocalTarget.framed label L #v[slot] frame
    obtain ⟨k, resolved, bound, member⟩ := continuation_member matching (target := target) lookup
    refine ⟨k, (targetEntry env target k).inputs, resolved, member, ?_, ?_⟩
    · simpa [target, LocalTarget.framed, TargetContract.captures, LocalContract.captures, ContextTemplate.single,
        ContextTemplate.captures, TemplatePath.captured, List.filterMap_map, Function.comp_def] using bound
    · intro r
      simp [target, targetEntry, LocalTarget.framed, TargetContract.interp, LocalContract.interp, ownedInputs, ContextTemplate.single,
        ContextTemplate.interp, TemplatePath.instantiate, Context.interp, List.map_map, Function.comp_def]
  | @template label L input lookup =>
    let target := LocalTarget.withTemplate label L input
    obtain ⟨k, resolved, bound, member⟩ := continuation_member matching (target := target) lookup
    exact ⟨k, (targetEntry env target k).inputs, resolved, member, bound, fun _ => rfl⟩
  | outer =>
    obtain ⟨k, resolved, member⟩ := continuation_return matching
    refine ⟨k, (returnEntry returnL k returnTy).inputs, resolved, member, ?_, ?_⟩
    · simp [ContextTemplate.single, ContextTemplate.captures, TemplatePath.captured]
    · intro r
      simp [returnEntry, ContextTemplate.single, ContextTemplate.interp, TemplatePath.instantiate,
        Slot.entry, packed_box_argument]

theorem reborrow_unique_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {p : Expr} {ty : Layout} {T rest : OwnedDerivation.Context} {short long : Lft} {required : ExternalCtx}
    (available : required ⊆ E) (incl : LifetimeInclusion L required short long)
    (take : Extract p (.unique long ty) T rest) :
    TypeCtxIncl E L (Context.interp (GF := GF) env T)
      (Context.interp env ((p, .unique short ty) :: (p, .blockedUnique short long ty) :: rest)) :=
  tctx_incl_trans E L (extract_interp E L env take)
    (tctx_incl_frame_r E L (Context.interp env rest)
      (Borrow.tctx_reborrow_uniq E L (env.close p) ty.interp.own long short
        (lifetime_inclusion_interp E available incl)))

theorem call_lifetime_interp (E : ExternalCtx) {required : ExternalCtx} {L : LocalCtx} {κ : Lft}
    (available : required ⊆ E) (proof : CallLifetime L κ required) :
    LocalLifetimeAlive (GF := GF) E L κ := by
  induction proof with
  | fromParents mem _ ih =>
    exact lctx_lft_alive_local E L _ _ mem (fun parent member => ih parent member available)
  | @fromExternal short long _ edge _ ih =>
    exact lctx_lft_alive_incl E L (ih available)
      (lctx_lft_incl_external E L (available edge))

mutual
  private theorem signature_type_requirements_map {α β : Type} (f : α → β) (ty : SignatureType α) :
      (ty.mapLifetime f).requirements =
        (ty.requirements.1.map f, ty.requirements.2.map fun (κ, target) => (f κ, f target)) := by
    cases ty with
    | layout => rfl
    | owned _ ty => exact signature_type_requirements_map f ty
    | unique κ ty | shared κ ty =>
      simp only [SignatureType.mapLifetime, SignatureType.requirements, signature_type_requirements_map f ty,
        List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]
    | product fields | sum fields => exact signature_fields_requirements_map f fields

  private theorem signature_fields_requirements_map {α β : Type} (f : α → β)
      (fields : List (SignatureType α)) :
      (SignatureType.fieldRequirements (SignatureType.mapFields f fields)) =
        ((SignatureType.fieldRequirements fields).1.map f,
         (SignatureType.fieldRequirements fields).2.map fun (κ, target) => (f κ, f target)) := by
    cases fields with
    | nil => rfl
    | cons ty fields =>
      simp only [SignatureType.mapFields, SignatureType.fieldRequirements,
        signature_type_requirements_map f ty, signature_fields_requirements_map f fields, List.map_append]
end

private theorem signature_argument_lifetimes_map {m : Nat} (selected : Vector Lft m)
    (arg : SignatureArgument (.indexed m)) :
    (arg.mapLifetime (target := .concrete) (LifetimeRef.resolve selected)).lifetimes =
      arg.lifetimes.map (LifetimeRef.resolve selected) := by
  cases arg with
  | owned | unique | callback => rfl
  | core ty => exact congrArg Prod.fst (signature_type_requirements_map (LifetimeRef.resolve selected) ty)
  | scopedPayload payload =>
    simp only [SignatureArgument.mapLifetime, SignatureArgument.lifetimes, SignatureBinder.fixedRef,
      List.map_map, Function.comp_def, LifetimeRef.resolve, List.map_id', List.map_id]

private theorem signature_argument_wf_map {m : Nat} (selected : Vector Lft m)
    (arg : SignatureArgument (.indexed m)) :
    (arg.mapLifetime (target := .concrete) (LifetimeRef.resolve selected)).wfEdges =
      arg.wfEdges.map (fun (κ, target) => (κ.resolve selected, target.resolve selected)) := by
  cases arg with
  | owned | unique | callback => rfl
  | core ty => exact congrArg Prod.snd (signature_type_requirements_map (LifetimeRef.resolve selected) ty)
  | scopedPayload payload =>
    simp only [SignatureArgument.mapLifetime, SignatureArgument.wfEdges, SignatureBinder.fixedRef,
      List.map_map, Function.comp_def, Prod.map, LifetimeRef.resolve, Prod.eta, List.map_id']
    exact List.map_id _

theorem instantiated_borrow_lifetimes {n m : Nat}
    (signature : FunctionSignature n (.indexed m)) (selected : Vector Lft m) :
    ((FunctionScheme.forLifetimes signature).instantiate selected).borrowLifetimes =
      signature.borrowLifetimes.map (LifetimeRef.resolve selected) := by
  simp only [SignatureScheme.instantiate, Signature.borrowLifetimes, Signature.argLifetimes,
    Vector.toList_map, List.flatMap_map, List.map_flatMap, List.map_append,
    signature_argument_lifetimes_map]

theorem instantiated_external {n m : Nat} (signature : FunctionSignature n (.indexed m))
    (selected : Vector Lft m) (call : Lft) :
    ((FunctionScheme.forLifetimes signature).instantiate selected).external call =
      let resolve := LifetimeRef.resolve selected
      let edge := fun (κ, target) => (resolve κ, resolve target)
      signature.declaredOutlives.map edge ++ signature.argWf.map edge ++
        signature.argLifetimes.map (fun ref => (call, resolve ref)) ++ signature.result.wfEdges.map edge ++
        signature.result.lifetimes.map (fun ref => (call, resolve ref)) := by
  simp only [Signature.external, SignatureScheme.instantiate, Signature.argWf, Signature.argLifetimes,
    Vector.toList_map, List.flatMap_map, List.map_flatMap, Function.comp_def, signature_argument_lifetimes_map,
    signature_argument_wf_map, List.map_map]

theorem instantiated_result_rejects_mismatch {n m : Nat} {signature : FunctionSignature n (.indexed m)}
    (selected : Vector Lft m) {p : Expr} {i j : Fin m} {ty : Layout}
    (result : signature.result = .unique (.bound i) ty) (different : selected[i] ≠ selected[j]) :
    ¬ Extract p (.whole ((FunctionScheme.forLifetimes signature).instantiate selected).result.contents)
      [(p, .whole (.unique selected[j] ty))] [] := by
  intro take
  simp only [SignatureScheme.instantiate, result, SignatureArgument.mapLifetime, LifetimeRef.resolve,
    SignatureArgument.contents] at take
  have member := extract_boxed_unique_mem take
  have same : selected[i] = selected[j] := by simpa using member
  exact different same

private theorem lifetime_inclusion_weaken {E E' : ExternalCtx} {L : LocalCtx} {short long : Lft}
    (available : E ⊆ E') (incl : LifetimeInclusion L E short long) :
    LifetimeInclusion L E' short long := by
  induction incl with
  | refl κ => exact .refl κ
  | localParent entry mem => exact .localParent entry mem
  | externalEdge edge => exact .externalEdge (available edge)
  | trans _ _ left right => exact .trans left right

theorem call_external_sat_with_inclusion {n : Nat} (signature : FunctionSignature n) (E : ExternalCtx) (L : LocalCtx)
    {required : ExternalCtx} (available : required ⊆ E)
    (borrowsLive : CallBorrowLifetimes L required signature.borrowLifetimes)
    (declared : CallOutlives L required signature.requiredOutlives) (fresh : Lft) :
    ExternalCtxSat (GF := GF) (callExternal E (L.map Prod.fst) fresh) L (signature.external fresh) := by
  let caller := callExternal E (L.map Prod.fst) fresh
  have inherited : required ⊆ caller := fun _ member => List.mem_append_right _ (available member)
  apply external_sat_of_inclusions
  intro edge mem
  have split : edge ∈ signature.requiredOutlives ∨
      edge ∈ signature.borrowLifetimes.map (fun κ => (fresh, κ)) := by
    simp only [Signature.external, Signature.requiredOutlives, Signature.borrowLifetimes,
      List.map_append, List.mem_append] at *
    rcases mem with (((known | argWf) | argOutlives) | resultWf) | resultOutlives
    · exact .inl (.inl (.inl known))
    · exact .inl (.inl (.inr argWf))
    · exact .inr (.inl argOutlives)
    · exact .inl (.inr resultWf)
    · exact .inr (.inr resultOutlives)
  rcases split with requiredEdge | generatedEdge
  · exact lifetime_inclusion_interp caller inherited (declared edge requiredEdge)
  · obtain ⟨κ, member, rfl⟩ := List.mem_map.mp generatedEdge
    obtain ⟨lender, localMember, reaches⟩ := borrowsLive κ member
    have provided : (fresh, lender) ∈ caller :=
      List.mem_append_left _ (List.mem_map_of_mem localMember)
    exact lifetime_inclusion_interp caller (fun _ h => h)
      (.trans (.externalEdge provided) (lifetime_inclusion_weaken inherited reaches))

theorem recursive_callable_external_sat {n : Nat} (signature : RecursiveCallable n)
    (selected : Vector Lft signature.binders) (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E)
    (borrows : CallBorrowLifetimes L required
      ((SignatureScheme.recursiveCallable signature).instantiate selected).borrowLifetimes)
    (declared : CallOutlives L required
      ((SignatureScheme.recursiveCallable signature).instantiate selected).requiredOutlives) (fresh : Lft) :
    ExternalCtxSat (GF := GF) (callExternal E (L.map Prod.fst) fresh) L
      (scopedFunctionExternal (signature.ambient ++ selected) ⟨[], []⟩ signature.inputs signature.result
        signature.declared fresh) := by
  have ext := congrArg (fun params : FunctionParams GF n => params.external fresh)
    (recursive_callable_instantiation_interp signature selected)
  change ((SignatureScheme.recursiveCallable signature).instantiate selected).external fresh =
    scopedFunctionExternal (signature.ambient ++ selected) ⟨[], []⟩ signature.inputs signature.result
      signature.declared fresh at ext
  rw [← ext]
  exact call_external_sat_with_inclusion _ E L available borrows declared fresh

theorem call_external_sat {n : Nat} (signature : FunctionSignature n) (E : ExternalCtx) (L : LocalCtx)
    {required : ExternalCtx} (available : required ⊆ E)
    (borrowsLive : signature.borrowLifetimes ⊆ L.map Prod.fst)
    (declared : CallOutlives L required signature.requiredOutlives) (fresh : Lft) :
    ExternalCtxSat (GF := GF) (callExternal E (L.map Prod.fst) fresh) L (signature.external fresh) :=
  call_external_sat_with_inclusion signature E L available (call_borrows_from_membership borrowsLive) declared fresh

private theorem closed_function_instruction {n : Nat} (E : ExternalCtx) (L : LocalCtx)
    (scheme : FunctionScheme n) (ret : String) (params : Vector String n) (body : Expr)
    (closed : body.Closed (Binder.names (.anon :: .named ret :: (params.map Binder.named).toList)))
    (checked : ∀ (x : scheme.Parameter) (κ : Lft) (k : Value) (args : Vector Value n),
      let signature := scheme.instantiate x;
      ⊢ typedBody (signature.external κ) [(κ, [])] [returnEntry [(κ, [])] k signature.result]
        (ownedInputs (GF := GF) signature.slots args)
        (functionBody .anon (.named ret) (params.map Binder.named) body closed k args)) :
    ⊢ typedInstruction E L []
      (.recursive .anon (.named ret :: (params.map Binder.named).toList) body)
      (fun v => [.hasty v.toExpr (Slot.function scheme).own]) := by
  let f := Value.recursive .anon (.named ret :: (params.map Binder.named).toList) body closed
  let fp := scheme.interp (GF := GF)
  have checked' (x : scheme.Parameter) (κ : Lft) (k : Value) (args : Vector Value n) :
      ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (functionInputs (fp x) args)
        (functionBody .anon (.named ret) (params.map Binder.named) body closed k args) := by
    change ⊢ typedBody _ _ _ (functionInputs (scheme.instantiate x).interp args) _
    rw [function_inputs_interp]
    exact checked x κ k args
  iunfold typedInstruction
  iintro %tid _ _ Hpool HL _
  iapply wp_value (show Language.IntoVal
    (Expr.recursive .anon (.named ret :: (params.map Binder.named).toList) body) f from ⟨rfl⟩)
  iframe Hpool HL
  iapply (type_ctx_value tid f (Slot.function scheme).own).mpr
  have own : ⊢ (Slot.function scheme).own tid [f] :=
    function_value_own fp .anon (.named ret) (params.map Binder.named) body closed checked' tid
  iapply own

private theorem typed_raw_call {n : Nat} (E : ExternalCtx) {required : ExternalCtx} (L : LocalCtx)
    (C : ContCtx GF) (T rest : TypeCtx GF) (p : Expr) (ps : List Expr) (length : n = ps.length)
    (scheme : FunctionScheme n) (x : scheme.Parameter) (k : Value) (out : Vector Value 1 → TypeCtx GF)
    (known : .hasty p (Slot.function scheme).own ∈ T) (available : required ⊆ E)
    (alive : ∀ κ ∈ L.map Prod.fst, CallLifetime L κ required)
    (borrowsLive : CallBorrowLifetimes L required (scheme.instantiate x).borrowLifetimes)
    (declared : CallOutlives L required (scheme.instantiate x).requiredOutlives)
    (extract : TypeCtxExtractCtx E L (callPathInputs (scheme.instantiate x).interp ps) T rest)
    (member : (⟨k, L, 1, out⟩ : ContCtxEntry GF) ∈ C)
    (result : ∀ r : Value, TypeCtxIncl E L
      (.hasty r.toExpr (Slot.whole (scheme.instantiate x).result.contents).own :: rest)
      (out (Vector.singleton r))) :
    ⊢ typedBody E L C T (callPaths p ps k) := by
  subst n
  simp only [← packed_box_argument] at result
  exact type_call x E L C T rest p ps scheme.interp k out known
    (fun κ mem => call_lifetime_interp E available (alive κ mem))
    (call_external_sat_with_inclusion (scheme.instantiate x) E L available borrowsLive declared) extract member result

private theorem typed_let_call {n : Nat} (E : ExternalCtx) {required : ExternalCtx} (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (p : Expr) (ps : List Expr) (length : n = ps.length)
    (scheme : FunctionScheme n) (x : scheme.Parameter) (out : String) (next : Expr)
    (closed : next.Closed [out]) (closedP : p.Closed [])
    (closedPs : ∀ path ∈ ps, path.Closed [])
    (known : .hasty p (Slot.function scheme).own ∈ T)
    (available : required ⊆ E)
    (alive : ∀ κ ∈ L.map Prod.fst, CallLifetime L κ required)
    (borrowsLive : CallBorrowLifetimes L required (scheme.instantiate x).borrowLifetimes)
    (declared : CallOutlives L required (scheme.instantiate x).requiredOutlives)
    (extract : TypeCtxExtractCtx E L (callPathInputs (scheme.instantiate x).interp ps) T rest) :
    (∀ r : Value, typedBody E L C (.hasty r.toExpr (Slot.whole (scheme.instantiate x).result.contents).own :: rest)
      (Expr.substBinder (.named out) r.toExpr next)) ⊢
      typedBody E L C T (Typing.letCall p ps (.named out) next) := by
  subst n
  rw [← packed_box_argument]
  exact type_letcall x E L C T rest p ps scheme.interp
    (.named out) next closed closedP closedPs known (fun κ mem => call_lifetime_interp E available (alive κ mem))
    (call_external_sat_with_inclusion (scheme.instantiate x) E L available borrowsLive declared) extract

private theorem typed_under_binder {returnTy : FunctionArgument} (E : ExternalCtx) (L : LocalCtx) {returnL : LocalCtx} (ret : String)
    (localCont : LocalTargets) (C : ContCtx GF)
    (env : Environment) (scope : List String) (x : String) (T : OwnedDerivation.Context) (slot : Slot) (next : Expr)
    (names : env.names.Perm scope) (matching : ContinuationsInterp returnL ret env localCont C returnTy)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1) (fresh : x ∉ scope) (hasty : slot.isHasty)
    (ih : ∀ (env' : Environment), env'.names.Perm (x :: scope) → ContinuationsInterp returnL ret env' localCont C returnTy →
      (∀ a ∈ (.var x, slot) :: T, PathBound (x :: scope) a.1) →
      ⊢ typedBody E L C (Context.interp env' ((.var x, slot) :: T)) (env'.close next)) :
    ⊢ ∀ v : Value, typedBody E L C
      (.hasty v.toExpr slot.own :: Context.interp env T)
      (Expr.substBinder (.named x) v.toExpr (env.close next)) := by
  iintro %v
  have context : ∀ a ∈ (.var x, slot) :: T, PathBound (x :: scope) a.1 :=
    scoped_with_head (.var List.mem_cons_self)
      (fun a mem => path_weaken (pathsBound a mem) (fun _ h => List.mem_cons_of_mem _ h))
  have typed := ih (env ++ [(x, v)]) (extended_names env x v names) (continuations_extend matching [(x, v)]) context
  rw [interp_extend_cons env x v T slot scope names fresh pathsBound hasty, close_extend] at typed
  exact typed

private theorem typed_continuation_tail {returnTy : FunctionArgument} {ret : String} {K : LocalTargets} {returnL : LocalCtx}
    (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (env : Environment) {scope : List String}
    (target : LocalTarget) (T : OwnedDerivation.Context) (next : Expr)
    (names : env.names.Perm scope) (matching : ContinuationsInterp returnL ret env K C returnTy)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1) (fresh : target.name ∉ scope)
    (frameBound : ∀ path ∈ target.contract.captures, PathBound scope path)
    (ih : ∀ (D : ContCtx GF) (env' : Environment), env'.names.Perm (target.name :: scope) →
      ContinuationsInterp returnL ret env' (target :: K) D returnTy →
      (∀ a ∈ T, PathBound (target.name :: scope) a.1) →
      ⊢ typedBody E L D (Context.interp env' T) (env'.close next)) :
    ⊢ ∀ k : Value, typedBody E L (targetEntry env target k :: C) (Context.interp env T)
      (Expr.substBinder (.named target.name) k.toExpr (env.close next)) := by
  iintro %k
  have provides := continuations_bind matching target k (fun mem => fresh (names.mem_iff.mp mem))
    (fun a mem => path_weaken (frameBound a mem) (fun _ found => names.mem_iff.mpr found))
  have typed := ih _ (env ++ [(target.name, k)]) (extended_names env target.name k names) provides
    (fun a mem => path_weaken (pathsBound a mem) (fun _ h => List.mem_cons_of_mem _ h))
  rw [interp_extend env target.name k T scope names pathsBound, close_extend] at typed
  exact typed

theorem share_unique_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {required : ExternalCtx} {p : Expr} {κ : Lft} {ty : Layout} {T rest : OwnedDerivation.Context}
    (available : required ⊆ E) (live : CallLifetime L κ required)
    (take : Extract p (.unique κ ty) T rest) :
    TypeCtxIncl E L (Context.interp (GF := GF) env T)
      (Context.interp env ((p, .shared κ ty) :: rest)) := by
  have share := Borrow.tctx_share E L (env.close p) κ (ty.interp (GF := GF)) (call_lifetime_interp E available live)
  exact tctx_incl_trans E L (extract_interp E L env take)
    (tctx_incl_frame_r E L (Context.interp env rest) share)

/-- Type-context inclusion transforms the actual ordered slots at their
evaluated paths and returns the caller's original local fraction. -/
theorem context_incl_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment) {required : ExternalCtx}
    (available : required ⊆ E) {T U : OwnedDerivation.Context} (incl : ContextIncl L required T U) :
    TypeCtxIncl E L (Context.interp (GF := GF) env T) (Context.interp env U) := by
  induction incl with
  | perm order => exact tctx_incl_perm E L (interp_perm env order)
  | trans _ _ first second => exact tctx_incl_trans E L first second
  | drop entry => exact tctx_drop_head E L (entry.2.entry (env.close entry.1)) []
  | frame suffix _ ih =>
    rw [interp_append, interp_append]
    exact tctx_incl_frame_r E L (Context.interp env suffix) ih
  | slot p sub => exact slot_incl_interp E L (env.close p) available sub
  | copy p copy =>
    rw [hasty_interp_cons _ _ _ _ (copy_slot_hasty copy),
      hasty_interp_cons _ _ _ _ (copy_slot_hasty copy), hasty_interp_cons _ _ _ _ (copy_slot_hasty copy)]
    exact copy_tctx_incl E L (env.close p) _ (copy_slot_own copy)
  | product changeCtx => exact product_context_interp E L env changeCtx
  | splitUnique p κ fields =>
    rw [product_unique_parts_interp]
    exact tctx_split_uniq_prod E L (env.close p) κ (interpVariants fields)
  | mergeUnique p κ fields nonempty =>
    rw [product_unique_parts_interp]
    exact tctx_merge_uniq_prod E L (env.close p) κ (interpVariants fields)
      (by cases fields with
          | nil => exact (nonempty rfl).elim
          | cons => simp [interpVariants])
  | splitShared p κ fields =>
    rw [product_shared_parts_interp]
    exact tctx_split_shr_prod E L (env.close p) κ (interpVariants fields)
  | mergeShared p κ fields nonempty =>
    rw [product_shared_parts_interp]
    exact tctx_merge_shr_prod E L (env.close p) κ (interpVariants fields) (interp_nonempty nonempty)
  | borrow p κ ty => exact borrow_box_interp E L env κ (.perm (.refl _))
  | share p κ ty live => exact share_unique_interp E L env available live (.perm (.refl _))
  | borrowNested p κ pointer =>
    have borrow := Borrow.tctx_borrow (GF := GF) E L (env.close p) pointer.contents.width
      pointer.contents.width pointer.contents.own κ
    rw [Borrow.own_ptr_box] at borrow
    exact borrow
  | shareNested p κ pointer live =>
    have share := Borrow.tctx_share (GF := GF) E L (env.close p) κ pointer.interp
      (call_lifetime_interp E available live)
    change TypeCtxIncl E L [.hasty (env.close p) (uniqOwnership κ (pointer.interp (GF := GF)).own)]
      [.hasty (env.close p) (sharedRef κ pointer.interp).own] at share
    rw [nested_pointer_own] at share
    exact share
  | reborrow p ty incl => exact reborrow_unique_interp E L env available incl (.perm (.refl _))
  | reborrowShared p ty incl =>
    exact Typing.Shared.tctx_reborrow_shr E L (env.close p) ty.interp (lifetime_inclusion_interp E available incl)

theorem context_incl_bound {scope L E T U} (incl : ContextIncl L E T U)
    (bound : ∀ a ∈ T, PathBound scope a.1) : ∀ a ∈ U, PathBound scope a.1 := by
  induction incl with
  | perm order => exact fun a mem => bound a (order.mem_iff.mpr mem)
  | trans _ _ first second => exact second (first bound)
  | drop => simp
  | frame suffix _ ih =>
    intro a mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ih (fun b hit => bound b (List.mem_append_left suffix hit)) a mem
    · exact bound a (List.mem_append_right _ mem)
  | slot p sub =>
    exact scoped_with_head (bound _ List.mem_cons_self) (by simp)
  | copy p copy =>
    have base := bound _ List.mem_cons_self
    exact scoped_with_head base (scoped_with_head base (by simp))
  | product step => exact product_context_bound step bound
  | splitUnique p κ fields => exact product_unique_parts_bound fields 0 (bound _ List.mem_cons_self)
  | mergeUnique p κ fields nonempty =>
    cases fields with
    | nil => exact (nonempty rfl).elim
    | cons field fields =>
      have first : PathBound scope (productOffsetPath p 0) := bound _ List.mem_cons_self
      cases first with
      | offset base => exact scoped_with_head base (by simp)
  | splitShared p κ fields => exact product_shared_parts_bound fields 0 (bound _ List.mem_cons_self)
  | mergeShared p κ fields nonempty =>
    cases fields with
    | nil => exact (nonempty rfl).elim
    | cons field fields =>
      have first : PathBound scope (productOffsetPath p 0) := bound _ List.mem_cons_self
      cases first with
      | offset base => exact scoped_with_head base (by simp)
  | borrow p κ ty =>
    have base := bound _ List.mem_cons_self
    exact scoped_with_head base (scoped_with_head base (by simp))
  | share p κ ty live =>
    exact scoped_with_head (bound _ List.mem_cons_self) (by simp)
  | borrowNested p κ pointer =>
    have base := bound _ List.mem_cons_self
    exact scoped_with_head base (scoped_with_head base (by simp))
  | shareNested p κ pointer live =>
    exact scoped_with_head (bound _ List.mem_cons_self) (by simp)
  | reborrow p ty incl =>
    have base := bound _ List.mem_cons_self
    exact scoped_with_head base (scoped_with_head base (by simp))
  | reborrowShared p ty incl =>
    have base := bound _ List.mem_cons_self
    exact scoped_with_head base (scoped_with_head base (by simp))

private theorem read_output_hasty {L : LocalCtx} {E : ExternalCtx} {src out : Slot} {ty : Contents}
    (read : ReadAccess L E src ty out) : out.isHasty := by
  cases read <;> rfl

private theorem write_output_hasty {L : LocalCtx} {E : ExternalCtx} {dst out : Slot} {ty : Contents}
    (write : WriteAccess L E dst ty out) : out.isHasty := by
  cases write <;> rfl

theorem read_access_interp (E : ExternalCtx) {required : ExternalCtx} {L : LocalCtx}
    {src out : Slot} {ty : Contents} (available : required ⊆ E) (read : ReadAccess L required src ty out) :
    ⊢ typedRead E L (src.own (GF := GF)) ty.own out.own := by
  cases read with
  | moveWhole ty => exact read_box_move E L ty.width ty.own (sized ty)
  | moveSlice n ty => exact read_own_move E L n ty.width ty.own (sized ty)
  | copyWhole ty =>
    rw [show (Slot.whole (.initialized ty)).own (GF := GF) = Borrow.ownPtrOwnership ty.width ty.width
      ty.interp.own from (Borrow.own_ptr_box _ _).symm]
    exact read_own_copy E L ty.width ty.width ty.interp.own (layout_copy ty).own_copy
  | copySlice n ty => exact read_own_copy E L n ty.width ty.interp.own (layout_copy ty).own_copy
  | copyUnique κ ty live =>
    exact read_uniq E L κ ty.interp.own (layout_copy ty).own_copy (call_lifetime_interp E available live)
  | copyShared κ ty live =>
    exact Packed.read_shr E L κ ty.interp (layout_copy ty) (call_lifetime_interp E available live)

theorem write_access_interp (E : ExternalCtx) {required : ExternalCtx} {L : LocalCtx}
    {dst out : Slot} {ty : Contents} (available : required ⊆ E) (write : WriteAccess L required dst ty out) :
    ⊢ typedWrite E L (dst.own (GF := GF)) ty.width ty.own out.own := by
  cases write with
  | whole before _ width =>
    have beforeSize : OwnershipHasSize (before.own (GF := GF)) ty.width := width ▸ sized before
    simpa only [Slot.own, width] using write_box E L ty.width before.own ty.own beforeSize (sized ty)
  | slice n before _ width =>
    have beforeSize : OwnershipHasSize (before.own (GF := GF)) ty.width := width ▸ sized before
    simpa only [Slot.own, width] using Borrow.write_own_sized E L n ty.width before.own ty.own beforeSize
  | unique κ ty live =>
    exact write_uniq E L κ ty.width ty.interp.own (sized (.initialized ty)) (call_lifetime_interp E available live)

private theorem core_interp_list_map (types : List CoreType) :
    CoreType.interpList (GF := GF) types = types.map (fun ty => ty.interp) := by
  induction types with
  | nil => rfl
  | cons ty rest ih => exact congrArg (ty.interp :: ·) ih

private theorem borrowed_type_result (env : Environment) (kind : BorrowKind) (κ : Lft) (ty : CoreType) :
    (⟨[], some (kind.coreSlot κ ty)⟩ : InstructionOutput).interp (GF := GF) env =
      fun v => [.hasty v.toExpr (kind.type κ ty).interp.own] :=
  funext fun v => congrArg List.singleton (core_slot_entry kind κ ty v.toExpr)

/-- Interpret the syntax-directed input/output judgment with the original
operand order and exact Read and Write transitions. -/
theorem primitive_instruction_typed {scope L required input rhs output}
    (instr : PrimitiveInstruction scope L required input rhs output) (E : ExternalCtx)
    (available : required ⊆ E) (env : Environment) :
    ⊢ typedInstruction E L (Context.interp (GF := GF) env input) (env.close rhs) (output.interp env) := by
  cases instr with
  | new n =>
    rw [close_new]
    have eq : (⟨[], some (.whole (.uninit n))⟩ : InstructionOutput).interp (GF := GF) env =
        fun v => [.hasty v.toExpr (boxOwnership (n : Int).toNat (uninitOwnership (n : Int).toNat))] := by
      funext v
      rw [Int.toNat_natCast]
      rfl
    rw [eq]
    exact type_new_instr (GF := GF) E L (n : Int) (Int.natCast_nonneg n)
  | intLiteral z =>
    rw [close_closed env (.lit (.int z)) (by rfl)]
    exact type_int_instr z E L
  | boolLiteral b =>
    rw [close_closed env _ (value_closed (Typing.boolLiteral b) [])]
    exact type_bool_instr b E L
  | path bound hasty =>
    rename_i slot
    rw [hasty_interp_cons env rhs slot [] hasty]
    have result (v : Value) : (⟨[], some slot⟩ : InstructionOutput).interp (GF := GF) env v =
        [.hasty v.toExpr slot.own] := congrArg List.singleton (slot_entry_hasty slot v.toExpr hasty)
    rw [funext result]
    exact type_path_instr E L (env.close rhs) slot.own
  | @intOp p q op _ _ =>
    rw [close_bin_op]
    cases op
    · exact type_plus_instr E L (env.close p) (env.close q)
    · exact type_minus_instr E L (env.close p) (env.close q)
    · exact type_le_instr E L (env.close p) (env.close q)
  | delete ty _ =>
    rw [close_delete]
    exact type_delete_instr E L ty.width ty.own (sized ty) _
  | @assign dst src dstIn dstOut slot ty value _ _ write =>
    rw [close_write, hasty_interp_cons env dst dstIn _ (by cases write <;> rfl),
      hasty_interp_cons env src slot [] value.hasty, boxable_own value]
    have access := write_access_interp (GF := GF) E available write
    rw [value.width_eq] at access
    have output (v : Value) : (⟨[(dst, dstOut)], none⟩ : InstructionOutput).interp (GF := GF) env v =
        [.hasty (env.close dst) dstOut.own] := by
      simp only [InstructionOutput.interp, Option.toList_none, List.map_nil, List.append_nil]
      exact hasty_interp_cons env dst dstOut [] (write_output_hasty write)
    rw [funext output]
    exact type_assign_one_instr E L dstIn.own ty.own dstOut.own access (env.close dst) (env.close src)
  | @deref p slot ty srcIn srcOut value _ read =>
    rw [close_read, hasty_interp_cons env p srcIn [] (by cases read <;> rfl)]
    have access := read_access_interp (GF := GF) E available read
    have output (v : Value) : (⟨[(p, srcOut)], some slot⟩ : InstructionOutput).interp (GF := GF) env v =
        [.hasty (env.close p) srcOut.own, .hasty v.toExpr slot.own] := by
      unfold InstructionOutput.interp
      simp only [Option.toList_some, List.map_cons, List.map_nil]
      rw [hasty_interp_cons _ _ _ _ (read_output_hasty read), slot_entry_hasty _ _ value.hasty]
      rfl
    rw [funext output, boxable_own value]
    exact type_deref_one_instr E L srcIn.own ty.own srcOut.own (value.width_eq ▸ sized ty) access (env.close p)
  | @derefCoreOwner p κ allocation ty kind _ live =>
    rw [close_read, borrowed_type_result]
    simp only [Context.interp, List.map_cons, List.map_nil, nested_slot_entry]
    have alive := call_lifetime_interp (GF := GF) E available live
    cases kind with
    | unique =>
      exact Borrow.type_deref_uniq_own_instr E L κ (env.close p) allocation ty.interp.size ty.interp.own alive
    | shared =>
      exact Shared.OwnedPointer.type_deref_shr_own_instr allocation ty.interp E L κ (env.close p) alive
  | @derefCoreUnique p outer inner ty kind _ live incl =>
    rw [close_read, borrowed_type_result]
    simp only [Context.interp, List.map_cons, List.map_nil, nested_slot_entry]
    have alive := call_lifetime_interp (GF := GF) E available live
    have included := lifetime_inclusion_interp (GF := GF) E available incl
    cases kind with
    | unique =>
      exact Borrow.type_deref_uniq_uniq_instr E L outer inner (env.close p) ty.interp.own alive included
    | shared =>
      exact Shared.type_deref_shr_uniq_instr ty.interp.toPointee E L outer inner (env.close p) alive included
  | @memcpy dst src dstIn dstOut srcIn srcOut ty _ _ write read =>
    rw [close_copy, hasty_interp_cons env dst dstIn _ (by cases write <;> rfl),
      hasty_interp_cons env src srcIn [] (by cases read <;> rfl)]
    have output (v : Value) : (⟨[(dst, dstOut), (src, srcOut)], none⟩ : InstructionOutput).interp (GF := GF) env v =
        [.hasty (env.close dst) dstOut.own, .hasty (env.close src) srcOut.own] := by
      unfold InstructionOutput.interp
      rw [hasty_interp_cons _ _ _ _ (write_output_hasty write), hasty_interp_cons _ _ _ _ (read_output_hasty read)]
      rfl
    rw [funext output]
    exact type_memcpy_instr E L ty.width ty.own dstIn.own dstOut.own srcIn.own srcOut.own (sized ty)
      (write_access_interp E available write) (read_access_interp E available read)
      (ty.width : Int) rfl (env.close dst) (env.close src)
  | @sumUnit dst dstIn dstOut variants tag _ lookup write =>
    rw [close_sum_unit, hasty_interp_cons env dst dstIn [] (by cases write <;> rfl)]
    have access := write_access_interp (GF := GF) E available write
    have width := interp_width (GF := GF) (.sum variants)
    change ⊢ typedWrite E L dstIn.own (Layout.sum variants).width (packedSum (interpVariants variants)).own dstOut.own at access
    rw [← width] at access
    have output (v : Value) : (⟨[(dst, dstOut)], none⟩ : InstructionOutput).interp (GF := GF) env v =
        [.hasty (env.close dst) dstOut.own] := by
      simp only [InstructionOutput.interp, Option.toList_none, List.map_nil, List.append_nil]
      exact hasty_interp_cons env dst dstOut [] (write_output_hasty write)
    rw [funext output]
    exact type_sum_unit_instr E L tag (interpVariants variants) dstIn.own dstOut.own (env.close dst)
      (interp_variant lookup) access
  | @coreSumUnit dst dstIn dstOut variants tag _ lookup write =>
    rw [close_sum_unit, hasty_interp_cons env dst dstIn [] (by cases write <;> rfl)]
    let types := CoreType.interpList (GF := GF) variants
    have access := write_access_interp (GF := GF) E available write
    have width := core_type_width (GF := GF) (.sum variants)
    change ⊢ typedWrite E L dstIn.own (CoreType.sum variants).width (packedSum types).own dstOut.own at access
    rw [← width] at access
    have result (v : Value) : (⟨[(dst, dstOut)], none⟩ : InstructionOutput).interp (GF := GF) env v =
        [.hasty (env.close dst) dstOut.own] := by
      simp only [InstructionOutput.interp, Option.toList_none, List.map_nil, List.append_nil]
      exact hasty_interp_cons env dst dstOut [] (write_output_hasty write)
    have selected : types[tag]? = some packedUnit := by
      change (CoreType.interpList (GF := GF) variants)[tag]? = some packedUnit
      rw [core_interp_list_map, List.getElem?_map, lookup]
      rfl
    rw [funext result]
    exact type_sum_unit_instr E L tag types dstIn.own dstOut.own (env.close dst) selected access
  | @sumAssign dst src dstIn dstOut slot payload variants tag value _ _ lookup write =>
    rw [close_sum_assign, hasty_interp_cons env dst dstIn _ (by cases write <;> rfl),
      hasty_interp_cons env src slot [] value.hasty, boxable_own value]
    have access := write_access_interp (GF := GF) E available write
    have width := interp_width (GF := GF) (.sum variants)
    change ⊢ typedWrite E L dstIn.own (Layout.sum variants).width (packedSum (interpVariants variants)).own dstOut.own at access
    rw [← width] at access
    have output (v : Value) : (⟨[(dst, dstOut)], none⟩ : InstructionOutput).interp (GF := GF) env v =
        [.hasty (env.close dst) dstOut.own] := by
      simp only [InstructionOutput.interp, Option.toList_none, List.map_nil, List.append_nil]
      exact hasty_interp_cons env dst dstOut [] (write_output_hasty write)
    rw [funext output]
    exact type_sum_assign_instr E L tag (interpVariants variants) payload.interp dstIn.own dstOut.own
      (env.close dst) (env.close src) (interp_variant lookup) access
  | @sumMemcpy dst src dstIn dstOut srcIn srcOut payload variants tag _ _ lookup write read =>
    rw [close_sum_move, hasty_interp_cons env dst dstIn _ (by cases write <;> rfl),
      hasty_interp_cons env src srcIn [] (by cases read <;> rfl), ← interp_width (GF := GF) payload]
    have access := write_access_interp (GF := GF) E available write
    have width := interp_width (GF := GF) (.sum variants)
    change ⊢ typedWrite E L dstIn.own (Layout.sum variants).width (packedSum (interpVariants variants)).own dstOut.own at access
    rw [← width] at access
    have output (v : Value) : (⟨[(dst, dstOut), (src, srcOut)], none⟩ : InstructionOutput).interp (GF := GF) env v =
        [.hasty (env.close dst) dstOut.own, .hasty (env.close src) srcOut.own] := by
      unfold InstructionOutput.interp
      rw [hasty_interp_cons _ _ _ _ (write_output_hasty write), hasty_interp_cons _ _ _ _ (read_output_hasty read)]
      rfl
    rw [funext output]
    have srcAccess := read_access_interp (GF := GF) E available read
    change ⊢ typedRead E L srcIn.own payload.interp.own srcOut.own at srcAccess
    exact type_sum_memcpy_instr (GF := GF) E L tag (interpVariants variants) payload.interp dstIn.own dstOut.own
      srcIn.own srcOut.own (env.close dst) (env.close src) (interp_variant lookup) access srcAccess

private theorem fork_child_typed (E : ExternalCtx) (T : TypeCtx GF) (ret : String)
    (result : Layout) (child : Expr) (closed : child.Closed [ret])
    (typed : ∀ k : Value, ⊢ typedBody E [] [returnEntry [] k (.owned result)] T
      (child.subst ret k.toExpr)) :
    ⊢ typedBody E [] [] T (forkChild ret result.width child) := by
  let params : Vector Binder 1 := #v[.named "result"]
  let finish := Expr.letIn .anon (deleteExpr (result.width : Int) (.var "result")) (.lit .poison)
  let inputs : Vector Value 1 → TypeCtx GF := (returnEntry (GF := GF) [] exitCont (.owned result)).inputs
  have finishClosed : finish.Closed (Binder.names (.named ret :: params.toList)) := by
    simp [finish, params, Expr.Closed, Expr.letIn, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, deleteExpr, value_closed]
  change ⊢ typedBody E [] [] T (.letCont (.named ret) params.toList finish child)
  iapply type_cont_norec E [] [] [] T inputs (.named ret) params finish child finishClosed closed $$ [] []
  · iintro %k
    exact typed k
  · iintro %k %args
    have step : continuationBody (.named ret) params finish k args =
        .letIn .anon (deleteExpr (result.width : Int) args[0].toExpr) (.lit .poison) := by
      have singleton : args.toList = [args[0]] := by
        apply List.ext_getElem (by simp)
        intro i hi hj
        have zero : i = 0 := by simpa using hi
        subst i
        simp
      unfold continuationBody
      rw [singleton]
      simp [params, finish, Expr.substValues, Expr.substList, Expr.substBinder, Expr.letIn,
        Expr.subst, Expr.substEach, deleteExpr, value_fixed]
    rw [step]
    have size := interp_width (GF := GF) result
    have ownSize := sized (GF := GF) (.initialized result)
    have perm : (inputs args).Perm
        [.hasty args[0].toExpr (boxOwnership result.width result.interp.own)] := by
      change [TypeCtxEntry.hasty args[0].toExpr (boxOwnership result.interp.size result.interp.own)].Perm _
      rw [size]
    iapply type_delete E [] [] _ [] result.width result.interp.own ownSize _ _ (by rfl) perm
    iunfold typedBody
    iintro %tid _ _ _ _ _ _
    iapply wp_value (show Language.IntoVal (.lit .poison) (.lit .poison : Value) from ⟨rfl⟩)
    itrivial

private noncomputable def borrowed_own (kind : BorrowKind) (κ : Lft) (ty : PackedType GF) : Ownership GF :=
  match kind with
  | .unique => uniqOwnership κ ty.own
  | .shared => (sharedRef κ ty).own

private theorem borrowed_slot_own (kind : BorrowKind) (κ : Lft) (ty : Layout) :
    (kind.slot κ ty).own (GF := GF) = borrowed_own kind κ ty.interp := by
  cases kind <;> rfl

private theorem borrowed_entry (kind : BorrowKind) (κ : Lft) (ty : Layout) (p : Expr) :
    (kind.slot κ ty).entry (GF := GF) p = .hasty p (borrowed_own kind κ ty.interp) := by
  cases kind <;> rfl

private theorem borrowed_case_dispatch (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (p : Expr) (kind : BorrowKind) (κ : Lft) (types : List (PackedType GF))
    (branches : List Expr) (take : TypeCtxExtractHasty E L p (borrowed_own kind κ (packedSum types)) T rest)
    (live : LocalLifetimeAlive (GF := GF) E L κ)
    (checked : List.Forall₂ (fun ty e =>
      (⊢ typedBody E L C (.hasty (sumPayloadPath p) (borrowed_own kind κ ty) :: rest) e) ∨
      (⊢ typedBody E L C (.hasty p (borrowed_own kind κ (packedSum types)) :: rest) e)) types branches) :
    ⊢ typedBody E L C T (.case (.read .na1 p) branches) := by
  cases kind with
  | unique => exact type_case_uniq E L C T rest p κ types branches take live checked
  | shared =>
    iapply typed_body_tctx_incl E L C take
    exact type_case_shr' E L C rest p κ types branches live checked

private theorem typed_function_intro {n : Nat} {scope : List String} {input : OwnedDerivation.Context}
    (fn : FunctionIntro n) (distinct : fn.params.toList.Nodup)
    (returnFresh : fn.ret ∉ fn.params.toList) (selfFresh : fn.self ∉ fn.ret :: fn.params.toList)
    (captures : CaptureContext (visibleScope scope fn.binders) input)
    (bodyClosed : fn.body.Closed (fn.bodyScope scope))
    (checked : ∀ (x : fn.scheme.Parameter) (κ : Lft) (k : Value) (bodyEnv : Environment),
      let sig := fn.scheme.instantiate x
      bodyEnv.names.Perm (fn.bodyScope scope) → bodyEnv.close (.var fn.ret) = k.toExpr →
      (∀ a ∈ fn.bodyContext sig input, PathBound (fn.bodyScope scope) a.1) →
      ⊢ typedBody (sig.external κ) [(κ, [])] [returnEntry [(κ, [])] k sig.result]
        (Context.interp bodyEnv (fn.bodyContext sig input)) (bodyEnv.close fn.body))
    (E : ExternalCtx) (L : LocalCtx) (env : Environment) (names : env.names.Perm scope) :
    ⊢ typedInstruction E L (Context.interp env input) (env.close fn.expr)
      ((⟨[], some (.function fn.scheme)⟩ : InstructionOutput).interp env) := by
  let outer := visibleEnv env fn.binders
  let outerScope := visibleScope scope fn.binders
  have outerNames : outer.names.Perm outerScope := by
    rw [visible_env_names]
    exact names.filter (fun x => !fn.binders.contains x)
  have binderFresh : ∀ p ∈ fn.binders, p ∉ outerScope := by
    intro p binder mem
    have keep := (List.mem_filter.mp mem).2
    simp [binder] at keep
  let code := outer.close fn.body
  have closed : code.Closed (Binder.names (.named fn.self :: .named fn.ret :: (fn.params.map Binder.named).toList)) := by
    rw [function_binder_names]
    exact close_for_params outer outerNames bodyClosed
  let f := Value.recursive (.named fn.self) (.named fn.ret :: (fn.params.map Binder.named).toList) code closed
  let closedCaptures := Context.interp (GF := GF) env input
  have lowered (x : fn.scheme.Parameter) (κ : Lft) (k : Value) (args : Vector Value n) :
      let fp := fn.scheme.interp (GF := GF);
      ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (.hasty f.toExpr (functionOwnership fp) :: (functionInputs (fp x) args ++ closedCaptures))
        (functionBody (.named fn.self) (.named fn.ret) (fn.params.map Binder.named) code closed k args) := by
    let sig := fn.scheme.instantiate x
    let bindings : Environment := (((fn.params.zip args).toList.reverse ++ [(fn.ret, k)]) ++ [(fn.self, f)])
    let bodyEnv : Environment := ((outer ++ (fn.params.zip args).toList.reverse) ++ [(fn.ret, k)]) ++ [(fn.self, f)]
    have append : bodyEnv = outer ++ bindings := by simp [bodyEnv, bindings, List.append_assoc]
    obtain ⟨bodyNames, retValue, selfValue, values⟩ :=
      close_recursive_binders outer outerNames fn.self fn.ret fn.params distinct returnFresh selfFresh binderFresh f k args
    have context : Context.interp (GF := GF) bodyEnv input = closedCaptures := by
      rw [append, interp_extend_env outer bindings input outerScope outerNames captures.paths]
      unfold closedCaptures Context.interp
      apply List.map_congr_left
      intro a member
      obtain ⟨p, slot⟩ := a
      change slot.entry (GF := GF) ((visibleEnv env fn.binders).close p) = slot.entry (env.close p)
      rw [close_visible_path env (captures.paths (p, slot) member)]
    have bodyCode : bodyEnv.close fn.body =
        functionBody (.named fn.self) (.named fn.ret) (fn.params.map Binder.named) code closed k args := by
      rw [append, close_append, instantiate_recursive_function fn.self fn.ret fn.params code closed k args]
    have tailBound : ∀ a ∈ argumentContext fn.params sig.slots ++ input, PathBound (fn.bodyScope scope) a.1 := by
      intro a mem
      rcases List.mem_append.mp mem with arg | capture
      · exact argument_paths fn.params sig.slots
          (fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hp))) a arg
      · exact path_weaken (captures.paths a capture)
          (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hp)))
    have typed := checked x κ k bodyEnv bodyNames retValue (scoped_with_head (.var List.mem_cons_self) tailBound)
    change ⊢ typedBody (sig.external κ) [(κ, [])] [returnEntry [(κ, [])] k sig.result]
      (.hasty f.toExpr (Slot.function fn.scheme).own :: (functionInputs sig.interp args ++ closedCaptures))
      (functionBody (.named fn.self) (.named fn.ret) (fn.params.map Binder.named) code closed k args)
    rw [function_inputs_interp]
    change ⊢ typedBody _ _ _ (Context.interp bodyEnv
      ((.var fn.self, .function fn.scheme) :: (argumentContext fn.params sig.slots ++ input))) _ at typed
    rw [hasty_interp_cons bodyEnv (.var fn.self) (.function fn.scheme) _ rfl, selfValue, interp_append,
      argument_context_interp _ _ _ _ values, context, bodyCode] at typed
    exact typed
  rw [FunctionIntro.expr, ← Vector.toList_map, close_rec_visible, function_binder_names]
  exact type_rec_captures E L fn.scheme.interp fn.self fn.ret (fn.params.map Binder.named) code closed closedCaptures
    (capture_context_copy env input captures.copy) (send_context_interp env input captures.send) lowered

private theorem source_new_lifetime_typed (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (env : Environment) {scope T next} (parents : List Lft) (names : env.names.Perm scope)
    (closed : next.Closed scope)
    (tail : ∀ κ : Lft, ⊢ typedBody E ((κ, parents) :: L) C (Context.interp env T) (env.close next)) :
    ⊢ typedBody E L C (Context.interp env T) (env.close (.letIn .anon newLifetimeExpr next)) := by
  rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]),
    close_closed env newLifetimeExpr (by rfl)]
  iapply type_newlft E L C (Context.interp env T) parents (env.close next) (scope_after env names closed)
  iintro %κ
  exact tail κ

private theorem source_end_lifetime_typed (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (env : Environment) {scope T next} (κ : Lft) (parents : List Lft) (names : env.names.Perm scope)
    (closed : next.Closed scope)
    (tail : ⊢ typedBody E L C (Context.interp env (unblockContext κ T)) (env.close next)) :
    ⊢ typedBody E ((κ, parents) :: L) C (Context.interp env T)
      (env.close (.letIn .anon endLifetimeExpr next)) := by
  rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]),
    close_closed env endLifetimeExpr (by rfl)]
  iapply type_endlft_unblock_entries E L C _ κ parents (env.close next) (scope_after env names closed)
  isimp only [← unblock_context_interp κ env T]
  exact tail

private theorem source_if_typed (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (env : Environment) {T : OwnedDerivation.Context} {p yes no : Expr}
    (condition : (p, .value .boolean) ∈ T)
    (whenTrue : ⊢ typedBody E L C (Context.interp env T) (env.close yes))
    (whenFalse : ⊢ typedBody E L C (Context.interp env T) (env.close no)) :
    ⊢ typedBody E L C (Context.interp env T) (env.close (.case p [no, yes])) := by
  rw [close_case_path]
  simp only [List.map_cons, List.map_nil]
  have mem : TypeCtxEntry.hasty (env.close p) boolOwnership ∈ Context.interp (GF := GF) env T :=
    List.mem_map.mpr ⟨(p, .value .boolean), condition, rfl⟩
  iapply type_if E L C (Context.interp (GF := GF) env T) (env.close p) (env.close yes) (env.close no) mem
  · exact whenTrue
  · exact whenFalse

private theorem source_case_own_typed (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (env : Environment) {scope : List String} {T rest : OwnedDerivation.Context}
    {p : Expr} {owner : Slot} {variants : List Layout} {arms : List (Expr × CaseMode)}
    (bound : PathBound scope p) (sum : owner.contents = .initialized (.sum variants))
    (take : Extract p owner T rest) (length : variants.length = arms.length)
    (owning : owner.isOwner) (pathsBound : ∀ a ∈ T, PathBound scope a.1)
    (branches : ∀ (i : Nat) (payload : Layout) (e : Expr) (mode : CaseMode), variants[i]? = some payload → arms[i]? = some (e, mode) →
      (∀ a ∈ caseContext p owner variants payload rest mode, PathBound scope a.1) →
      ⊢ typedBody E L C (Context.interp env (caseContext p owner variants payload rest mode)) (env.close e)) :
    ⊢ typedBody E L C (Context.interp env T) (env.close (.case (.read .na1 p) (arms.map Prod.fst))) := by
  rw [close_case, List.map_map]
  let types := interpVariants (GF := GF) variants
  let rest' := Context.interp (GF := GF) env rest
  let sumOwn := Borrow.ownPtrOwnership owner.allocation (packedSum types).size (packedSum types).own
  have sizeEq : (packedSum types).size = (Layout.sum variants).width := interp_width (.sum variants)
  have ownEq : owner.own (GF := GF) = sumOwn := by
    rw [slot_own_ptr owner owning, sum, show sumOwn = Borrow.ownPtrOwnership owner.allocation
      (packedSum types).size (packedSum types).own from rfl, sizeEq]
    rfl
  have extract : TypeCtxExtractHasty E L (env.close p) sumOwn (Context.interp (GF := GF) env T) rest' := by
    rw [← ownEq]
    exact extract_interp E L env take
  let accepts : PackedType GF → Expr → Prop := fun ty e =>
    (⊢ typedBody E L C (ownedSumParts (env.close p) owner.allocation types ty rest') e) ∨
    (⊢ typedBody E L C (.hasty (env.close p) sumOwn :: rest') e)
  have checked : List.Forall₂ accepts (variants.map (fun ty => ty.interp))
      (arms.map (env.close ∘ Prod.fst)) := by
    apply forall2_mapped_of_lookup _ _ _ length
    rintro i payload ⟨e, mode⟩ lookup arm
    have restBound := extract_rest_bound take pathsBound
    have branch := branches i payload e mode lookup arm
      (case_context_paths bound restBound mode)
    cases mode with
    | split =>
      change ⊢ typedBody E L C (Context.interp (GF := GF) env
        (caseParts p owner.allocation variants payload ++ rest)) (env.close e) at branch
      rw [case_parts_interp] at branch
      exact Or.inl branch
    | whole =>
      rw [caseContext, hasty_interp_cons _ _ _ _ (owner_hasty owning), ownEq] at branch
      exact Or.inr branch
  rw [← interp_variants_map] at checked
  exact type_case_own E L C _ rest' (env.close p) owner.allocation types _ extract checked

private theorem source_case_borrow_typed (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (env : Environment) {scope : List String} {T rest : OwnedDerivation.Context}
    {p : Expr} {κ : Lft} {variants : List Layout} {kind : BorrowKind} {arms : List (Expr × CaseMode)}
    (bound : PathBound scope p) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (take : Extract p (kind.slot κ (.sum variants)) T rest) (length : variants.length = arms.length)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1)
    (branches : ∀ (i : Nat) (payload : Layout) (e : Expr) (mode : CaseMode), variants[i]? = some payload → arms[i]? = some (e, mode) →
      (∀ a ∈ borrowCaseContext kind p κ variants payload rest mode, PathBound scope a.1) →
      ⊢ typedBody E L C (Context.interp env (borrowCaseContext kind p κ variants payload rest mode))
        (env.close e)) :
    ⊢ typedBody E L C (Context.interp env T) (env.close (.case (.read .na1 p) (arms.map Prod.fst))) := by
  rw [close_case, List.map_map]
  let types := interpVariants (GF := GF) variants
  let rest' := Context.interp (GF := GF) env rest
  let own := borrowed_own (GF := GF) kind κ
  have extract : TypeCtxExtractHasty E L (env.close p) (own (packedSum types))
      (Context.interp env T) rest' := by
    have extracted := extract_interp (GF := GF) E L env take
    rw [borrowed_slot_own] at extracted
    exact extracted
  let accepts : PackedType GF → Expr → Prop := fun ty e =>
    (⊢ typedBody E L C (.hasty (sumPayloadPath (env.close p)) (own ty) :: rest') e) ∨
    (⊢ typedBody E L C (.hasty (env.close p) (own (packedSum types)) :: rest') e)
  have checked : List.Forall₂ accepts (variants.map (fun ty => ty.interp)) (arms.map (env.close ∘ Prod.fst)) := by
    apply forall2_mapped_of_lookup _ _ _ length
    intro i payload armExpr lookup arm
    rcases armExpr with ⟨e, mode⟩
    have prove := branches i payload e mode lookup arm
    have restBound := extract_rest_bound take pathsBound
    cases mode with
    | split =>
      apply Or.inl
      have branch := prove (scoped_with_head (.offset bound) restBound)
      change ⊢ typedBody E L C
        ((kind.slot κ payload).entry (env.close (sumPayloadPath p)) :: rest') (env.close e) at branch
      rw [borrowed_entry, show env.close (sumPayloadPath p) = sumPayloadPath (env.close p) from
        close_offset env p 1] at branch
      exact branch
    | whole =>
      apply Or.inr
      have branch := prove (scoped_with_head bound restBound)
      change ⊢ typedBody E L C
        ((kind.slot κ (.sum variants)).entry (env.close p) :: rest') (env.close e) at branch
      rw [borrowed_entry] at branch
      exact branch
  rw [← interp_variants_map] at checked
  exact borrowed_case_dispatch E L C _ rest' (env.close p) kind κ types _ extract
    alive checked

private theorem source_consequence_typed (E : ExternalCtx) (C : ContCtx GF) (env : Environment)
    {ret returnL returnTy L entryL localCont offered scope T U e required}
    (available : required ⊆ E) (lifetimes : LocalLifetimeIncl L entryL)
    (continuations : LocalTargets.Consequence localCont offered required)
    (resources : ContextIncl L required T U)
    (matching : ContinuationsInterp returnL ret env localCont C returnTy)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1)
    (tail : ∀ D, ContinuationsInterp returnL ret env offered D returnTy →
      (∀ a ∈ U, PathBound scope a.1) → ⊢ typedBody E entryL D (Context.interp env U) (env.close e)) :
    ⊢ typedBody E L C (Context.interp env T) (env.close e) := by
  obtain ⟨D, interpreted, included⟩ := continuation_consequence_interp E available matching continuations
  iapply type_consequence E lifetimes included (context_incl_interp E L env available resources)
  exact tail D interpreted (context_incl_bound resources pathsBound)

private theorem source_letcont_typed (E : ExternalCtx) (L entryL : LocalCtx) (C : ContCtx GF)
    (env : Environment) {ret returnL returnTy localCont scope T label cont next n}
    (params : Vector String n) (contract : LocalContract n)
    (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
    (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
    (capturesBound : ∀ p ∈ contract.captures, PathBound scope p)
    (closedBody : cont.Closed (params.toList ++ scope)) (closedTail : next.Closed (label :: scope))
    (names : env.names.Perm scope) (matching : ContinuationsInterp returnL ret env localCont C returnTy)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1)
    (contIH : ∀ D (bodyEnv : Environment), bodyEnv.names.Perm (params.toList ++ scope) →
      ContinuationsInterp returnL ret bodyEnv localCont D returnTy →
      (∀ a ∈ contract.bind params, PathBound (params.toList ++ scope) a.1) →
      ⊢ typedBody E entryL D (Context.interp bodyEnv (contract.bind params)) (bodyEnv.close cont))
    (nextIH : ∀ D (tailEnv : Environment), tailEnv.names.Perm (label :: scope) →
      ContinuationsInterp returnL ret tailEnv (⟨label, entryL, n, contract⟩ :: localCont) D returnTy →
      (∀ a ∈ T, PathBound (label :: scope) a.1) →
      ⊢ typedBody E L D (Context.interp tailEnv T) (tailEnv.close next)) :
    ⊢ typedBody E L C (Context.interp env T)
      (env.close (.letCont (.named label) (params.toList.map Binder.named) cont next)) := by
  rw [close_let_cont env label params.toList cont next names labelFresh paramFresh, ← Vector.toList_map]
  have closedParam := close_for_params env names closedBody
  have closedCont : (env.close cont).Closed (Binder.names (.named label :: (params.map Binder.named).toList)) := by
    rw [Vector.toList_map, named_cont_binders]
    exact closed_weaken _ closedParam (fun _ mem => List.mem_cons_of_mem _ mem)
  let target : LocalTarget := ⟨label, entryL, n, contract⟩
  iapply type_cont_norec E entryL L C (Context.interp env T)
    (contract.interp env) (.named label) (params.map Binder.named) (env.close cont) (env.close next) closedCont
    (close_for_binder env label names closedTail) $$ [] []
  · exact typed_continuation_tail E L C env target T next names matching pathsBound labelFresh
      capturesBound nextIH
  · iintro %k %args
    let bindings : Environment := (params.zip args).toList.reverse
    have fresh : ∀ p ∈ params.toList, p ∉ env.names :=
      fun p hp mem => paramFresh p hp (List.mem_cons_of_mem _ (names.mem_iff.mp mem))
    have typed := contIH C (env ++ bindings) (extended_argument_names env params args names)
      (continuations_extend matching bindings) (contract_paths params contract capturesBound)
    rw [contract_bind_interp env bindings params args contract names capturesBound
      (close_parameter env params args distinct fresh),
      ← instantiate_continuation_norec env label params cont k args closedParam] at typed
    exact typed

private theorem source_letcont_rec_contract_typed (E : ExternalCtx) (L entryL : LocalCtx) (C : ContCtx GF)
    (env : Environment) {ret returnL returnTy localCont scope T label cont next n}
    (params : Vector String n) (contract : TargetContract n)
    (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
    (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
    (capturesBound : ∀ p ∈ contract.captures, PathBound scope p)
    (closedBody : cont.Closed (label :: (params.toList ++ scope))) (closedTail : next.Closed (label :: scope))
    (names : env.names.Perm scope) (matching : ContinuationsInterp returnL ret env localCont C returnTy)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1)
    (contIH : ∀ (args : Vector Value n) (bindings : Environment) (D : ContCtx GF),
      (env ++ bindings : Environment).names.Perm (label :: (params.toList ++ scope)) →
      ContinuationsInterp returnL ret (env ++ bindings) (⟨label, entryL, n, contract⟩ :: localCont) D returnTy →
      (∀ i (hi : i < n), (env ++ bindings : Environment).close (.var params[i]) = args[i].toExpr) →
      ⊢ typedBody E entryL D (contract.interp env args) ((env ++ bindings : Environment).close cont))
    (nextIH : ∀ D (tailEnv : Environment), tailEnv.names.Perm (label :: scope) →
      ContinuationsInterp returnL ret tailEnv (⟨label, entryL, n, contract⟩ :: localCont) D returnTy →
      (∀ a ∈ T, PathBound (label :: scope) a.1) →
      ⊢ typedBody E L D (Context.interp tailEnv T) (tailEnv.close next)) :
    ⊢ typedBody E L C (Context.interp env T)
      (env.close (.letCont (.named label) (params.toList.map Binder.named) cont next)) := by
  rw [close_let_cont env label params.toList cont next names labelFresh paramFresh, ← Vector.toList_map]
  have closedCont : (env.close cont).Closed (Binder.names (.named label :: (params.map Binder.named).toList)) := by
    rw [Vector.toList_map, named_cont_binders]
    exact close_for_params env names closedBody
  let target : LocalTarget := ⟨label, entryL, n, contract⟩
  iapply type_cont E entryL L C (Context.interp env T) (contract.interp env) (.named label)
    (params.map Binder.named) (env.close cont) (env.close next) closedCont
    (close_for_binder env label names closedTail) $$ [] []
  · exact typed_continuation_tail E L C env target T next names matching pathsBound labelFresh
      capturesBound nextIH
  · iintro !> %k %args
    let bindings : Environment := (params.zip args).toList.reverse
    have argNames := extended_argument_names env params args names
    have selfFresh : label ∉ (env ++ bindings : Environment).names := by
      intro mem
      rcases List.mem_append.mp (argNames.mem_iff.mp mem) with param | outer
      · exact paramFresh label param List.mem_cons_self
      · exact labelFresh outer
    have captured : ∀ p ∈ target.contract.captures, PathBound env.names p :=
      fun p mem => path_weaken (capturesBound p mem) (fun _ found => names.mem_iff.mpr found)
    have provides := continuations_bind (continuations_extend matching bindings) target k selfFresh
      (paths_extend_env env bindings captured)
    rw [target_entry_extend env bindings target k captured] at provides
    have fresh : ∀ p ∈ params.toList, p ∉ env.names :=
      fun p hp mem => paramFresh p hp (List.mem_cons_of_mem _ (names.mem_iff.mp mem))
    have values (i : Nat) (hi : i < n) :
        (env ++ bindings ++ [(label, k)] : Environment).close (.var params[i]) = args[i].toExpr := by
      rw [close_extend, close_parameter env params args distinct fresh i hi, value_fixed]
    have typed := contIH args (bindings ++ [(label, k)]) (targetEntry env target k :: C)
      (by rw [← List.append_assoc]; exact extended_names (env ++ bindings) label k argNames)
      (by rw [← List.append_assoc]; exact provides) (by rw [← List.append_assoc]; exact values)
    rw [← List.append_assoc, ← instantiate_continuation env label params cont k args] at typed
    exact typed

private theorem source_letcont_rec_typed (E : ExternalCtx) (L entryL : LocalCtx) (C : ContCtx GF)
    (env : Environment) {ret returnL returnTy localCont scope T label cont next n}
    (params : Vector String n) (contract : LocalContract n)
    (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
    (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
    (capturesBound : ∀ p ∈ contract.captures, PathBound scope p)
    (closedBody : cont.Closed (label :: (params.toList ++ scope))) (closedTail : next.Closed (label :: scope))
    (names : env.names.Perm scope) (matching : ContinuationsInterp returnL ret env localCont C returnTy)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1)
    (contIH : ∀ D (bodyEnv : Environment), bodyEnv.names.Perm (label :: (params.toList ++ scope)) →
      ContinuationsInterp returnL ret bodyEnv (⟨label, entryL, n, contract⟩ :: localCont) D returnTy →
      (∀ a ∈ contract.bind params, PathBound (label :: (params.toList ++ scope)) a.1) →
      ⊢ typedBody E entryL D (Context.interp bodyEnv (contract.bind params)) (bodyEnv.close cont))
    (nextIH : ∀ D (tailEnv : Environment), tailEnv.names.Perm (label :: scope) →
      ContinuationsInterp returnL ret tailEnv (⟨label, entryL, n, contract⟩ :: localCont) D returnTy →
      (∀ a ∈ T, PathBound (label :: scope) a.1) →
      ⊢ typedBody E L D (Context.interp tailEnv T) (tailEnv.close next)) :
    ⊢ typedBody E L C (Context.interp env T)
      (env.close (.letCont (.named label) (params.toList.map Binder.named) cont next)) := by
  refine source_letcont_rec_contract_typed E L entryL C env params (.fixed contract) labelFresh distinct
    paramFresh capturesBound closedBody closedTail names matching pathsBound ?_ nextIH
  intro args bindings D bodyNames bodyMatching values
  have paths : ∀ a ∈ contract.bind params, PathBound (label :: (params.toList ++ scope)) a.1 :=
    fun a mem => path_weaken (contract_paths params contract capturesBound a mem)
      (fun _ found => List.mem_cons_of_mem _ found)
  have typed := contIH D (env ++ bindings) bodyNames bodyMatching paths
  rw [contract_bind_interp env bindings params args contract names capturesBound values] at typed
  exact typed

private theorem decode_bool_literal (b : Bool) : decodeBool (boolLiteral b) = some b := by
  cases b <;> rfl

private theorem decoded_bool_value {v : Value} {b : Bool} (decoded : decodeBool v = some b) :
    v = boolLiteral b := by
  unfold decodeBool at decoded
  split at decoded <;> simp_all [boolLiteral]

omit [TypeG GF] in
private theorem invalid_boolean_ownership (tid : NaInvPoolName) (v : Value)
    (invalid : decodeBool v = none) : boolOwnership (GF := GF) tid [v] ⊢ iprop(False) := by
  iunfold boolOwnership
  iintro %shape
  rcases shape with zero | one
  · have eq := (List.cons.inj zero).1
    subst v
    cases invalid
  · have eq := (List.cons.inj one).1
    subst v
    cases invalid

private theorem typed_invalid_bool (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (v : Value) (invalid : decodeBool v = none) (e : Expr) :
    ⊢ typedBody E L C [.hasty v.toExpr boolOwnership] e := by
  iunfold typedBody
  iintro %tid _ _ _ _ _ HT
  ihave Hbool := (type_ctx_value tid v boolOwnership).mp $$ HT
  iapply false_elim
  iapply invalid_boolean_ownership tid v invalid $$ Hbool

private theorem typed_case_selected (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (arms : Bool → Expr) (b : Bool) :
    typedBody E L C T (arms b) ⊢ typedBody E L C T (.case (boolLiteral b).toExpr [arms false, arms true]) := by
  have nonnegative : 0 ≤ (if b then 1 else 0 : Int) := by cases b <;> decide
  have lookup : [arms false, arms true][(if b then 1 else 0 : Int).toNat]? = some (arms b) := by
    cases b <;> rfl
  iunfold typedBody
  iintro Hbranch %tid HLft HE Hpool HL HC HT
  isimp only [boolLiteral, Value.toExpr]
  iapply wp_case_literal nonnegative lookup
  inext
  iapply Hbranch $$ %tid HLft HE Hpool HL HC HT

private theorem source_letcont_rec_select_typed (E : ExternalCtx) (L entryL : LocalCtx) (C : ContCtx GF)
    (env : Environment) {ret returnL returnTy localCont scope T label next n}
    (params : Vector String n) (position : Fin n) (branches : Bool → ContextTemplate n) (arms : Bool → Expr)
    (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
    (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
    (capturesBound : ∀ p ∈ (TargetContract.selectBool position branches).captures, PathBound scope p)
    (closedArms : ∀ b, (arms b).Closed (label :: (params.toList ++ scope)))
    (closedTail : next.Closed (label :: scope)) (names : env.names.Perm scope)
    (matching : ContinuationsInterp returnL ret env localCont C returnTy)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1)
    (branchIH : ∀ b D (bodyEnv : Environment), bodyEnv.names.Perm (label :: (params.toList ++ scope)) →
      ContinuationsInterp returnL ret bodyEnv (LocalTarget.selectBool label entryL position branches :: localCont)
        D returnTy →
      (∀ a ∈ (branches b).plug (params.map Expr.var), PathBound (label :: (params.toList ++ scope)) a.1) →
      ⊢ typedBody E entryL D (Context.interp bodyEnv ((branches b).plug (params.map Expr.var))) (bodyEnv.close (arms b)))
    (nextIH : ∀ D (tailEnv : Environment), tailEnv.names.Perm (label :: scope) →
      ContinuationsInterp returnL ret tailEnv (LocalTarget.selectBool label entryL position branches :: localCont)
        D returnTy → (∀ a ∈ T, PathBound (label :: scope) a.1) →
      ⊢ typedBody E L D (Context.interp tailEnv T) (tailEnv.close next)) :
    ⊢ typedBody E L C (Context.interp env T)
      (env.close (.letCont (.named label) (params.toList.map Binder.named)
        (.case (.var params[position.val]) [arms false, arms true]) next)) := by
  refine source_letcont_rec_contract_typed E L entryL C env params (.selectBool position branches) labelFresh
    distinct paramFresh capturesBound (selected_case_closed params position arms closedArms) closedTail
    names matching pathsBound ?_ nextIH
  intro args bindings D bodyNames bodyMatching values
  cases selected : decodeBool args[position.val] with
  | none =>
    rw [TargetContract.interp, selected]
    exact typed_invalid_bool E entryL D _ selected _
  | some b =>
    have captures : ∀ p ∈ (branches b).captures, PathBound scope p := by
      intro p mem
      apply capturesBound p
      cases b with
      | false => exact List.mem_append_left _ mem
      | true => exact List.mem_append_right _ mem
    have paths : ∀ a ∈ (branches b).plug (params.map Expr.var),
        PathBound (label :: (params.toList ++ scope)) a.1 :=
      fun a mem => path_weaken (contract_paths params (.template (branches b)) captures a mem)
        (fun _ found => List.mem_cons_of_mem _ found)
    have typed := branchIH b D (env ++ bindings) bodyNames bodyMatching paths
    have input := contract_bind_interp (GF := GF) env bindings params args (.template (branches b)) names captures values
    simp only [LocalContract.bind, LocalContract.interp] at input
    rw [input] at typed
    rw [TargetContract.interp, selected, close_case_path, values position.val position.isLt, decoded_bool_value selected]
    exact typed.trans (typed_case_selected E entryL D _ (fun choice => (env ++ bindings : Environment).close (arms choice)) b)

private theorem source_jump_paths_typed (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (env : Environment)
    {ret returnL returnTy localCont scope T} (target : LocalTarget) (paths : Vector Expr target.arity)
    (names : env.names.Perm scope) (matching : ContinuationsInterp returnL ret env localCont C returnTy)
    (args : ∀ i : Fin target.arity, JumpArgument scope T paths[i.val])
    (lookup : target ∈ localCont) (lifetimes : LocalLifetimeIncl L target.entryL)
    (inputs : ∀ (values : Vector Value target.arity),
      (∀ i : Fin target.arity, evalPath (env.close paths[i.val]) = some values[i.val]) →
      TypeCtxIncl E target.entryL (Context.interp (GF := GF) env T) (target.contract.interp env values)) :
    ⊢ typedBody E L C (Context.interp env T) (env.close (.app (.var target.name) paths.toList)) := by
  obtain ⟨k, resolved, _, member⟩ := continuation_member matching lookup
  rw [close_app, resolved, ← Vector.toList_map]
  refine type_jump_paths_permute E L C (targetEntry env target k) (paths.map env.close) lifetimes ?_ member ?_
  · intro i
    change Fin target.arity at i
    change (∃ v, evalPath (paths.map env.close)[i.val] = some v) ∨
      (∃ own, .hasty (paths.map env.close)[i.val] own ∈ Context.interp (GF := GF) env T)
    rw [Vector.getElem_map]
    exact jump_argument_interp env names (args i)
  · intro values evaluated
    change Vector Value target.arity at values
    change ∀ i : Fin target.arity, evalPath (paths.map env.close)[i.val] = some values[i.val] at evaluated
    exact inputs values (fun i => by simpa only [Vector.getElem_map] using evaluated i)

private theorem captured_output_interp (env : Environment) (T : OwnedDerivation.Context) (v : Value) :
    (capturedOutput T).interp (GF := GF) env #v[v] = Context.interp env T := by
  simp [capturedOutput, ContextTemplate.interp, Context.interp, List.map_map, Function.comp_def,
    TemplatePath.instantiate]

private theorem instruction_output_template_interp (env : Environment) (output : InstructionOutput)
    (v : Value) : output.toTemplate.interp (GF := GF) env #v[v] = output.interp env v := by
  simp only [InstructionOutput.toTemplate, InstructionOutput.interp, ContextTemplate.interp,
    List.map_append]
  change (capturedOutput output.retained).interp env #v[v] ++ _ = _
  rw [captured_output_interp]
  cases output.result <;> simp [TemplatePath.instantiate, Option.toList]

private theorem instruction_output_captures {scope : List String} (output : InstructionOutput)
    (bound : ∀ a ∈ output.retained, PathBound scope a.1) :
    ∀ path ∈ output.toTemplate.captures, PathBound scope path := by
  intro path found
  obtain ⟨entry, member, captured⟩ := List.mem_filterMap.mp found
  rcases List.mem_append.mp member with retained | result
  · obtain ⟨a, mem, rfl⟩ := List.mem_map.mp retained
    change some a.1 = some path at captured
    have eq := Option.some.inj captured
    subst path
    exact bound a mem
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp result
    cases captured

private theorem invalid_boolean_inclusion (E : ExternalCtx) (L : LocalCtx) (v : Value)
    (invalid : decodeBool v = none) {T U : TypeCtx GF} (member : .hasty v.toExpr boolOwnership ∈ T) :
    TypeCtxIncl E L T U := by
  have impossible (tid : NaInvPoolName) : typeCtx tid T ⊢ iprop(False) := by
    induction T with
    | nil => cases member
    | cons entry rest ih =>
      iunfold typeCtx
      iintro ⟨Hhead, Hrest⟩
      rcases List.mem_cons.mp member with rfl | tail
      · have owns : typeCtxEntry tid (.hasty v.toExpr boolOwnership) ⊢ boolOwnership tid [v] :=
          (tctx_hasty_val' tid v.toExpr v boolOwnership (term_value_eval v)).mp
        ihave Hbool := owns $$ Hhead
        iapply invalid_boolean_ownership tid v invalid $$ Hbool
      · iapply ih tail $$ Hrest
  intro tid q
  iintro _ _ _ HT
  iapply false_elim
  iapply impossible tid $$ HT

private theorem source_let_jump_select_typed (E : ExternalCtx) (L entryL : LocalCtx) (C : ContCtx GF)
    (env : Environment) {scope ret returnL returnTy required localCont T input rest output x rhs label n}
    (position : Fin n) (branches : Bool → ContextTemplate n) (paths : Vector Expr n)
    (available : required ⊆ E) (names : env.names.Perm scope)
    (matching : ContinuationsInterp returnL ret env localCont C returnTy)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1)
    (fresh : x ∉ scope) (take : ExtractInputs T input rest)
    (jump : BoolResultJump scope L entryL required localCont output rest x label position branches paths)
    (outputScoped : ∀ p ∈ output.captures, PathBound scope p)
    (instruction : ⊢ typedInstruction E L (Context.interp env input) (env.close rhs)
      (fun v => output.interp env #v[v])) :
    ⊢ typedBody E L C (Context.interp env T)
      (env.close (.letIn (.named x) rhs (.app (.var label) paths.toList))) := by
  let target := LocalTarget.selectBool label entryL position branches
  obtain ⟨k, resolved, captures, member⟩ := continuation_member matching (target := target) jump.target
  change env.close (.var label) = k.toExpr at resolved
  have closed := close_for_binder env x names
    (jump_paths_closed paths jump.arguments (List.mem_cons_of_mem _ jump.targetBound))
  rw [close_app, resolved, ← Vector.toList_map] at closed
  rw [close_let env _ _ _ (fresh_for_let env names fresh), close_app, resolved, ← Vector.toList_map]
  let post := output.plug #v[.var x] ++ rest
  have freshEnv : x ∉ env.names := fun mem => fresh (names.mem_iff.mp mem)
  have postInterp (v : Value) : Context.interp (GF := GF) (env ++ [(x, v)]) post =
      output.interp env #v[v] ++ Context.interp env rest := by
    unfold post
    rw [interp_append, result_template_interp output env x v freshEnv
      (fun p mem => path_weaken (outputScoped p mem) (fun _ found => names.mem_iff.mpr found)),
      interp_extend env x v rest scope names (inputs_frame_bound take pathsBound)]
  have substituted (v : Value) (i : Fin n) :
      Expr.substBinder (.named x) v.toExpr (paths.map env.close)[i.val] =
        (env ++ [(x, v)] : Environment).close paths[i.val] := by
    rw [Vector.getElem_map, close_extend]
    rfl
  refine type_let_jump E L C (targetEntry env target k) _ _ _ (fun v => output.interp env #v[v])
    (.named x) (env.close rhs) (paths.map env.close) closed instruction
    (extract_inputs_frame_interp E L env take) jump.lifetimes member ?_ ?_
  · intro v i
    change Fin n at i
    let p := Expr.substBinder (.named x) v.toExpr (paths.map env.close)[i.val]
    change (∃ w : Value, evalPath p = some w) ∨
      (∃ own, .hasty p own ∈ output.interp (GF := GF) env #v[v] ++ Context.interp env rest)
    dsimp only [p]
    rw [substituted v i, ← postInterp v]
    exact jump_argument_interp (env ++ [(x, v)]) (extended_names env x v names) (jump.arguments i)
  · intro v args eval
    change Vector Value n at args
    change ∀ i : Fin n, evalPath (Expr.substBinder (.named x) v.toExpr (paths.map env.close)[i.val]) =
      some args[i.val] at eval
    have actual (i : Fin n) : evalPath ((env ++ [(x, v)] : Environment).close paths[i.val]) =
        some args[i.val] := by rw [← substituted]; exact eval i
    have selectedValue : args[position.val] = v := by
      have selected := actual position
      rw [jump.resultPath, close_extend, close_var_fresh env x freshEnv] at selected
      rw [Expr.subst, ite_eq_left rfl, term_value_eval] at selected
      exact (Option.some.inj selected).symm
    change TypeCtxIncl E entryL (output.interp env #v[v] ++ Context.interp env rest)
      ((TargetContract.selectBool position branches).interp env args)
    simp only [TargetContract.interp, selectedValue]
    cases decoded : decodeBool v with
    | none =>
      apply invalid_boolean_inclusion E entryL v decoded
      apply List.mem_append_left
      apply List.mem_map.mpr
      refine ⟨(.argument 0, .value .boolean), jump.boolean, ?_⟩
      change (Slot.value .boolean).entry (GF := GF)
        ((#v[v].map Value.toExpr)[0]) = .hasty v.toExpr boolOwnership
      rw [Vector.getElem_map, Vector.getElem_singleton]
      rfl
    | some b =>
      change TypeCtxIncl E entryL (output.interp (GF := GF) env #v[v] ++ Context.interp env rest)
        ((branches b).interp env args)
      rw [← postInterp v]
      have selectedCaptures : ∀ p ∈ (branches b).captures, PathBound env.names p := by
        intro p mem
        apply captures p
        cases b with
        | false => exact List.mem_append_left _ mem
        | true => exact List.mem_append_right _ mem
      rw [← template_interp_extend (branches b) env [(x, v)] args selectedCaptures]
      exact tctx_incl_trans E entryL (context_incl_interp E entryL (env ++ [(x, v)]) available (jump.take b))
        (context_template_eval_incl E entryL (branches b) (env ++ [(x, v)]) paths args actual)


private theorem source_fork_send_typed (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (env : Environment) {scope T rest childRet child next n}
    (selected : Vector String n) (slots : Vector Slot n) (result : Layout)
    (distinct : (childRet :: selected.toList).Nodup)
    (bound : ∀ name ∈ selected.toList, name ∈ scope)
    (send : ∀ entry ∈ argumentContext selected slots, SendSlot entry.2)
    (take : ExtractInputs T (argumentContext selected slots) rest)
    (workerClosed : child.Closed (childRet :: selected.toList)) (tailClosed : next.Closed scope)
    (names : env.names.Perm scope) (pathsBound : ∀ a ∈ T, PathBound scope a.1)
    (workerTyped : ∀ (D : ContCtx GF) (workerEnv : Environment),
      workerEnv.names.Perm (childRet :: selected.toList) →
      ContinuationsInterp [] childRet workerEnv [] D (.owned result) →
      (∀ a ∈ argumentContext selected slots, PathBound (childRet :: selected.toList) a.1) →
      ⊢ typedBody E [] D (Context.interp workerEnv (argumentContext selected slots)) (workerEnv.close child))
    (tailTyped : (∀ a ∈ rest, PathBound scope a.1) →
      ⊢ typedBody E L C (Context.interp env rest) (env.close next)) :
    ⊢ typedBody E L C (Context.interp env T)
      (env.close (.letIn .anon (.fork (forkChild childRet result.width child)) next)) := by
  let inputs := argumentContext selected slots
  let bindings := restrictEnv env selected.toList
  have chosen := List.nodup_cons.mp distinct
  have bindingNames : bindings.names.Perm selected.toList :=
    restrict_env_names env _ chosen.2 (fun _ mem => names.mem_iff.mpr (bound _ mem))
  have childClosed := close_for_binder bindings childRet bindingNames workerClosed
  have closedFork : (Expr.fork (forkChild childRet result.width child)).Closed selected.toList :=
    fork_child_closed workerClosed
  have closeFork : env.close (.fork (forkChild childRet result.width child)) =
      .fork (forkChild childRet result.width (bindings.close child)) := by
    rw [close_restrict env _ chosen.2 _ closedFork]
    have close_fork (e : Expr) (env : Environment) : env.close (.fork e) = .fork (env.close e) := by
      induction env generalizing e with
      | nil => rfl
      | cons binding env ih =>
        obtain ⟨name, value⟩ := binding
        simp only [close_cons, Expr.subst, ih]
    change bindings.close (.fork (forkChild childRet result.width child)) = _
    rw [close_fork]
    apply congrArg Expr.fork
    let exit := Expr.recursive (.named childRet) [.named "result"]
      (.letIn .anon (deleteExpr (result.width : Int) (.var "result")) (.lit .poison))
    have fixed : exit.Closed [] := by
      simp [exit, Expr.Closed, Expr.isClosed, Expr.areClosed, Expr.letIn, Binder.names, Binder.name?,
        deleteExpr, value_closed]
    change bindings.close (.letIn (.named childRet) exit child) =
      .letIn (.named childRet) exit (bindings.close child)
    rw [close_let bindings _ _ _ (fresh_for_let bindings bindingNames chosen.1), close_closed _ _ fixed]
  have inputPaths := argument_paths selected slots (fun _ mem => mem)
  have sameInput : Context.interp (GF := GF) env inputs = Context.interp bindings inputs := by
    unfold Context.interp
    apply List.map_congr_left
    intro entry mem
    obtain ⟨path, slot⟩ := entry
    change slot.entry (env.close path) = slot.entry (bindings.close path)
    rw [close_restrict env _ chosen.2 _ (path_closed (inputPaths (path, slot) mem))]
  have childTyped : ⊢ typedBody E [] [] (Context.interp bindings inputs)
      (forkChild childRet result.width (bindings.close child)) := by
    apply fork_child_typed E _ childRet result _ childClosed
    intro k
    let childEnv : Environment := bindings ++ [(childRet, k)]
    have retValue : childEnv.close (.var childRet) = k.toExpr := by
      rw [close_extend, close_var_fresh bindings _ (fun mem => chosen.1 (bindingNames.mem_iff.mp mem))]
      simp [Expr.subst]
    have bodyTyped := workerTyped [returnEntry [] k (.owned result)] childEnv
      (extended_names bindings childRet k bindingNames) (.nil retValue)
      (fun a mem => path_weaken (inputPaths a mem) (fun _ h => List.mem_cons_of_mem _ h))
    rw [interp_extend bindings childRet k inputs _ bindingNames inputPaths, close_extend] at bodyTyped
    exact bodyTyped
  have fork := type_fork_ctx_instr E L (Context.interp bindings inputs) [] _
    (send_context_interp bindings inputs send) childTyped
  rw [← sameInput, List.append_nil] at fork
  rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]), closeFork]
  iapply type_seq E L C _ (Context.interp env rest) (Context.interp env inputs) []
    (.fork _) (env.close next) (scope_after env names tailClosed) fork
    (extract_inputs_frame_interp E L env take)
  exact tailTyped (inputs_frame_bound take pathsBound)

private theorem source_function_let_typed (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (env : Environment) {n : Nat} {scope : List String} {T input rest : OwnedDerivation.Context}
    {ret returnL returnTy localCont name next} (fn : FunctionIntro n)
    (names : env.names.Perm scope) (matching : ContinuationsInterp returnL ret env localCont C returnTy)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1) (fresh : name ∉ scope) (take : ExtractInputs T input rest)
    (closedTail : next.Closed (name :: scope))
    (instruction : ⊢ typedInstruction E L (Context.interp env input) (env.close fn.expr)
      ((⟨[], some (.function fn.scheme)⟩ : InstructionOutput).interp env))
    (tail : ∀ (bodyEnv : Environment), bodyEnv.names.Perm (name :: scope) →
      ContinuationsInterp returnL ret bodyEnv localCont C returnTy →
      (∀ a ∈ (.var name, .function fn.scheme) :: rest, PathBound (name :: scope) a.1) →
      ⊢ typedBody E L C (Context.interp bodyEnv ((.var name, .function fn.scheme) :: rest)) (bodyEnv.close next)) :
    ⊢ typedBody E L C (Context.interp env T) (env.close (.letIn (.named name) fn.expr next)) := by
  rw [close_let env _ _ _ (fresh_for_let env names fresh)]
  iapply type_let E L C (Context.interp env T) (Context.interp env rest) (Context.interp env input)
    (fun v => [.hasty v.toExpr (Slot.function fn.scheme).own]) (.named name) (env.close fn.expr) (env.close next)
    (close_for_binder env name names closedTail) instruction (extract_inputs_frame_interp E L env take)
  exact typed_under_binder E L ret localCont C env scope name rest (.function fn.scheme)
    next names matching (inputs_frame_bound take pathsBound) fresh rfl tail

theorem body_typed_with_locals {ret returnL scope T e localCont L returnTy required} (derivation : Body ret returnL scope T e localCont L returnTy required)
    (E : ExternalCtx) (available : required ⊆ E) (C : ContCtx GF) (env : Environment) (names : env.names.Perm scope)
    (matching : ContinuationsInterp returnL ret env localCont C returnTy) (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    ⊢ typedBody E L C (Context.interp env T) (env.close e) := by
  induction derivation generalizing E env C with
  | @letInstr ret returnL returnTy required L localCont scope T input rest output x rhs next
      instr fresh take tail ih =>
    rw [close_let env _ _ _ (fresh_for_let env names fresh)]
    iapply type_let E L C (Context.interp env T) (Context.interp env rest)
      (Context.interp env input) (output.interp env) (.named x) (env.close rhs) (env.close next)
      (close_for_binder env x names (body_closed tail)) (primitive_instruction_typed instr E available env)
      (extract_inputs_frame_interp E L env take)
    iintro %v
    have restBound := inputs_frame_bound take pathsBound
    have outBound := instruction_retained_bound instr
    have context : ∀ a ∈ output.bind x ++ rest, PathBound (x :: scope) a.1 := by
      intro a mem
      rcases List.mem_append.mp mem with mem | mem
      · exact output_bind_bound outBound a mem
      · exact path_weaken (restBound a mem) (fun _ h => List.mem_cons_of_mem _ h)
    have typed := ih E available C (env ++ [(x, v)]) (extended_names env x v names)
      (continuations_extend matching [(x, v)]) context
    rw [interp_append, output_bind_interp env names output x fresh outBound v,
      interp_extend env x v rest scope names restBound, close_extend] at typed
    exact typed
  | @letFunctionInstr ret returnL returnTy required L localCont scope T input rest name next n
      fn distinct returnFresh selfFresh captures callee fresh take tail calleeIH tailIH =>
    have instruction := typed_function_intro fn distinct returnFresh selfFresh captures
      (body_closed (callee (closureParameter fn.scheme) static))
      (fun x κ k bodyEnv bodyNames retValue bound =>
        calleeIH x κ _ (fun _ h => h) _ bodyEnv bodyNames (.nil retValue) bound)
      E L env names
    exact source_function_let_typed E L C env fn names matching pathsBound fresh take
      (body_closed tail) instruction (tailIH E available C)
  | @seqInstr ret returnL returnTy required L localCont scope T input rest output rhs next
      instr take tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?])]
    iapply type_seq E L C (Context.interp env T) (Context.interp env rest)
      (Context.interp env input) (Context.interp env output) (env.close rhs) (env.close next)
      (scope_after env names (body_closed tail))
      (by
        have eq : (⟨output, none⟩ : InstructionOutput).interp (GF := GF) env = fun _ => Context.interp env output := by
          funext v
          exact List.append_nil _
        rw [← eq]
        exact primitive_instruction_typed instr E available env)
      (extract_inputs_frame_interp E L env take)
    have context : ∀ a ∈ output ++ rest, PathBound scope a.1 := by
      intro a mem
      rcases List.mem_append.mp mem with mem | mem
      · exact instruction_retained_bound instr a mem
      · exact inputs_frame_bound take pathsBound a mem
    have typed := ih E available C env names matching context
    rw [interp_append] at typed
    exact typed
  | @permute ret returnL returnTy required L localCont scope T U e perm _ ih =>
    iapply typed_body_tctx_incl E L C (tctx_incl_perm E L (interp_perm env perm))
    exact ih E available C env names matching (fun a mem => pathsBound a (perm.mem_iff.mpr mem))
  | @ifBool ret returnL returnTy required L localCont scope T p yes no _ condition _ _ ihYes ihNo =>
    exact source_if_typed E L C env condition (ihYes E available C env names matching pathsBound)
      (ihNo E available C env names matching pathsBound)
  | @releaseValue ret returnL returnTy required L localCont scope T rest p ty e take _ ih =>
    have extract := extract_interp (GF := GF) E L env take
    iapply typed_body_tctx_incl E L C (tctx_incl_trans E L extract (tctx_drop_head E L _ _))
    exact ih E available C env names matching (extract_rest_bound take pathsBound)
  | @letpath ret returnL returnTy required L localCont scope T rest x p slot next fresh _ take tail ih =>
    rw [close_let env _ _ _ (fresh_for_let env names fresh)]
    let p' := env.close p
    let own := slot.own (GF := GF)
    have extract : TypeCtxExtractHasty E L p' own (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest) :=
      extract_interp E L env take
    iapply type_letpath E L C (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest) p' own
      (.named x) (env.close next) (close_for_binder env x names (body_closed tail)) extract
    exact typed_under_binder E L ret localCont C env scope x rest slot next names matching
      (extract_rest_bound take pathsBound) fresh (extract_hasty take) (ih E available C)
  | @caseOwn ret returnL returnTy required L localCont scope T rest p owner variants arms bound sum take length _ owning ih =>
    exact source_case_own_typed E L C env bound sum take length owning pathsBound
      (fun i payload e mode lookup arm => ih i payload e mode lookup arm E available C env names matching)
  | @borrowBox ret returnL returnTy required L localCont scope T rest p ty κ e bound take _ ih =>
    iapply typed_body_tctx_incl E L C (borrow_box_interp E L env κ take)
    exact ih E available C env names matching (scoped_with_head bound
      (scoped_with_head bound (extract_rest_bound take pathsBound)))
  | @reborrowUnique ret returnL returnTy required L localCont scope T rest p ty short long e
      bound incl take _ ih =>
    iapply typed_body_tctx_incl E L C (reborrow_unique_interp E L env available incl take)
    exact ih E available C env names matching (scoped_with_head bound
      (scoped_with_head bound (extract_rest_bound take pathsBound)))
  | @releaseUnique ret returnL returnTy required L localCont scope T rest p κ ty e take _ ih =>
    have extract := extract_interp (GF := GF) E L env take
    iapply typed_body_tctx_incl E L C (tctx_incl_trans E L extract (tctx_drop_head E L _ _))
    exact ih E available C env names matching (extract_rest_bound take pathsBound)
  | @shareUnique ret returnL returnTy required L localCont scope T rest p ty κ e bound live take _ ih =>
    iapply typed_body_tctx_incl E L C (share_unique_interp E L env available live take)
    exact ih E available C env names matching (scoped_with_head bound (extract_rest_bound take pathsBound))
  | @aliasShared ret returnL returnTy required L localCont scope T p x ty κ next fresh _ known tail ih =>
    rw [close_let env _ _ _ (fresh_for_let env names fresh)]
    let own := (Slot.shared κ ty).own (GF := GF)
    have take := extract_interp (GF := GF) E L env (.copyShared known)
    iapply type_letpath E L C (Context.interp env T) (Context.interp env T) (env.close p) own
      (.named x) (env.close next) (close_for_binder env x names (body_closed tail)) take
    exact typed_under_binder E L ret localCont C env scope x T (.shared κ ty)
      next names matching pathsBound fresh rfl (ih E available C)
  | @releaseShared ret returnL returnTy required L localCont scope T rest p κ ty e take _ ih =>
    have extract := extract_interp (GF := GF) E L env take
    iapply typed_body_tctx_incl E L C (tctx_incl_trans E L extract (tctx_drop_head E L _ _))
    exact ih E available C env names matching (extract_rest_bound take pathsBound)
  | @caseUnique ret returnL returnTy required L localCont scope T rest p κ variants arms bound live take length _ ih =>
    rw [close_case]
    let types := interpVariants (GF := GF) variants
    let rest' := Context.interp (GF := GF) env rest
    let sumOwn : Ownership GF := (Slot.unique κ (.sum variants)).own
    have extract : TypeCtxExtractHasty E L (env.close p) sumOwn (Context.interp (GF := GF) env T) rest' :=
      extract_interp (GF := GF) E L env take
    have alive : LocalLifetimeAlive (GF := GF) E L κ := call_lifetime_interp E available live
    let accepts : PackedType GF → Expr → Prop := fun ty e =>
      (⊢ typedBody E L C (.hasty (sumPayloadPath (env.close p)) (uniqOwnership κ ty.own) :: rest') e) ∨
      (⊢ typedBody E L C (.hasty (env.close p) sumOwn :: rest') e)
    have checked : List.Forall₂ accepts (variants.map (fun ty => ty.interp)) (arms.map env.close) := by
      apply forall2_mapped_of_lookup _ _ _ length
      intro i payload e lookup arm
      exact Or.inr (ih i payload e lookup arm E available C env names matching
        (scoped_with_head bound (extract_rest_bound take pathsBound)))
    rw [← interp_variants_map] at checked
    exact type_case_uniq E L C _ rest' (env.close p) κ types _ extract alive checked
  | @caseBorrow ret returnL returnTy required L localCont scope T rest p κ variants kind arms bound live take length _ ih =>
    exact source_case_borrow_typed E L C env bound (call_lifetime_interp E available live) take length pathsBound
      (fun i payload e mode lookup arm => ih i payload e mode lookup arm E available C env names matching)
  | @deleteParts ret returnL returnTy required L localCont scope T rest p variants payload next _ variant take tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]), close_delete]
    let types := interpVariants (GF := GF) variants
    let width := (Layout.sum variants).width
    let rest' := Context.interp (GF := GF) env rest
    have sizeEq : (packedSum types).size = width := interp_width (.sum variants)
    obtain ⟨i, lookup⟩ := List.mem_iff_getElem?.mp variant
    have fits := sum_payload_fits types i payload.interp (interp_variant lookup)
    have rejoin := owned_sum_parts_rejoin_uninit E L (env.close p) width types payload.interp fits rest'
    rw [← case_parts_interp env p width variants payload rest, sizeEq, Borrow.own_ptr_box] at rejoin
    have perm : TypeCtxIncl E L (Context.interp (GF := GF) env T)
        (Context.interp (GF := GF) env (caseParts p width variants payload ++ rest)) :=
      tctx_incl_perm E L (take.map _)
    iapply typed_body_tctx_incl E L C (tctx_incl_trans E L perm rejoin)
    iapply type_delete E L C _ rest' width (uninitOwnership width) (uninit_ownership_has_size width)
      (env.close p) (env.close next) (scope_after env names (body_closed tail)) (.refl _)
    exact ih E available C env names matching (scoped_remainder (input := caseParts p width variants payload) take pathsBound)
  | @productContext ret returnL returnTy required L localCont scope T U e step _ ih =>
    iapply typed_body_tctx_incl E L C (product_context_interp E L env step)
    exact ih E available C env names matching (product_context_bound step pathsBound)
  | @consequence ret returnL returnTy required L entryL localCont offered scope T U e
      lifetimes continuations resources _ ih =>
    exact source_consequence_typed E C env available lifetimes continuations resources matching pathsBound
      (fun D => ih E available D env names)
  | @contContext ret returnL returnTy required L localCont targets scope T e incl _ ih =>
    obtain ⟨D, interpreted, included⟩ := continuation_context_interp matching incl
    iapply typed_body_mono E L (incl_cctx_incl E included) (tctx_incl_perm E L (.refl _))
    exact ih E available D env names interpreted pathsBound
  | @contConsequence ret returnL returnTy required L localCont offered scope T e incl _ ih =>
    obtain ⟨D, interpreted, included⟩ := continuation_consequence_interp E available matching incl
    iapply type_consequence E (.refl L) included (tctx_incl_perm E L (.refl _))
    exact ih E available D env names interpreted pathsBound
  | @lifetimeContext ret returnL returnTy required L U localCont scope T e incl _ ih =>
    iapply typed_body_lifetime_incl E incl C
    exact ih E available C env names matching pathsBound
  | @equalizeLifetime ret returnL returnTy required L localCont scope T e κ parent _ ih =>
    have edges : equalizedExternal required κ parent ⊆ equalizedExternal E κ parent := by
      intro edge mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp tail with rfl | tail
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (available tail))
    iapply typed_body_equalize_lft E L C (Context.interp env T) κ parent (env.close e)
    exact ih (equalizedExternal E κ parent) edges C env names matching pathsBound
  | @newLifetime ret returnL returnTy required L localCont scope T next parents tail ih =>
    exact source_new_lifetime_typed E L C env parents names (body_closed (tail static))
      (fun κ => ih κ E available C env names matching pathsBound)
  | @newLifetimeWithAtom ret returnL returnTy required L localCont scope T next parents tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]),
      close_closed env newLifetimeExpr (by rfl)]
    iapply type_newlft_with_atom E L C (Context.interp env T) parents (env.close next)
      (scope_after env names (body_closed (tail 1)))
    iintro %a
    exact ih a E available C env names matching pathsBound
  | @endLifetime ret returnL returnTy required L localCont scope T next κ parents tail ih =>
    exact source_end_lifetime_typed E L C env κ parents names (body_closed tail)
      (ih E available C env names matching (unblocked_paths κ pathsBound))
  | @jump ret returnL required localCont scope T p ty _ bound unit take =>
    obtain ⟨arg, argValue⟩ := close_var_value env p (names.mem_iff.mpr bound)
    have unitBox : boxOwnership ty.width (ty.own (GF := GF)) = boxOwnership 0 unitOwnership := by
      rcases unit with rfl | rfl
      · rfl
      · have own : uninitOwnership (GF := GF) 0 = unitOwnership := by
          funext tid vs
          have len : (vs.length = 0) = (vs = []) := propext List.length_eq_zero_iff
          simp only [uninitOwnership, unitOwnership, len]
        exact congrArg (boxOwnership 0) own
    obtain ⟨k, retValue, present⟩ := continuation_return matching
    rw [close_jump, retValue, argValue]
    let target : ContCtxEntry GF := returnEntry (GF := GF) returnL k
    let args : Vector Value target.arity := #v[arg]
    have perm : (Context.interp (GF := GF) env T).Perm (target.inputs args) := by
      have interp := interp_perm (GF := GF) env take
      change (Context.interp (GF := GF) env T).Perm
        [.hasty (env.close (.var p)) (boxOwnership ty.width ty.own)] at interp
      rw [argValue, unitBox] at interp
      exact interp
    iapply typed_body_tctx_incl E returnL C (tctx_incl_perm E returnL perm)
    exact typed_body_jump E C target args present
  | @letContWithContract ret returnL returnTy required L entryL localCont n scope T label cont next
      params contract labelFresh distinct paramFresh capturesBound contDeriv nextDeriv contIH nextIH =>
    exact source_letcont_typed E L entryL C env params contract labelFresh distinct paramFresh capturesBound
      (body_closed contDeriv) (body_closed nextDeriv) names matching pathsBound
      (contIH E available) (nextIH E available)
  | @letContRecWithContract ret returnL returnTy required L entryL localCont n scope T label cont next
      params contract labelFresh distinct paramFresh capturesBound contDeriv nextDeriv contIH nextIH =>
    exact source_letcont_rec_typed E L entryL C env params contract labelFresh distinct paramFresh capturesBound
      (body_closed contDeriv) (body_closed nextDeriv) names matching pathsBound
      (contIH E available) (nextIH E available)
  | @letContRecSelect ret returnL returnTy required L entryL localCont n scope T label next
      params position branches arms labelFresh distinct paramFresh capturesBound branchesDerived tail branchIH tailIH =>
    exact source_letcont_rec_select_typed E L entryL C env params position branches arms labelFresh distinct
      paramFresh capturesBound (fun b => body_closed (branchesDerived b))
      (body_closed tail) names matching pathsBound (fun b => branchIH b E available) (tailIH E available)
  | @letJumpSelect ret returnL returnTy required L entryL localCont n scope T input rest output x rhs label
      position branches paths instruction fresh take jump =>
    have typed := primitive_instruction_typed (GF := GF) instruction E available env
    rw [← funext (instruction_output_template_interp env output)] at typed
    exact source_let_jump_select_typed E L entryL C env position branches paths available names matching
      pathsBound fresh take jump (instruction_output_captures output (instruction_retained_bound instruction)) typed
  | @jumpSelect ret returnL returnTy required L entryL localCont n scope T label position branches
      paths choice tag args _ lookup lifetimes take =>
    refine source_jump_paths_typed E L C env (LocalTarget.selectBool label entryL position branches)
      paths names matching args lookup lifetimes ?_
    intro values evaluated
    change Vector Value n at values
    change ∀ i : Fin n, evalPath (env.close paths[i.val]) = some values[i.val] at evaluated
    have value : values[position.val] = boolLiteral choice := by
      have actual := evaluated position
      rw [tag, close_value, term_value_eval] at actual
      exact (Option.some.inj actual).symm
    change TypeCtxIncl E entryL (Context.interp (GF := GF) env T)
      ((TargetContract.selectBool position branches).interp env values)
    simp only [TargetContract.interp, value, decode_bool_literal]
    exact tctx_incl_trans E entryL (context_incl_interp E entryL env available take)
      (context_template_eval_incl E entryL (branches choice) env paths values evaluated)
  | @jumpTemplate ret returnL returnTy required L entryL localCont n scope T label input paths args _ lookup lifetimes take =>
    refine source_jump_paths_typed E L C env (LocalTarget.withTemplate label entryL input)
      paths names matching args lookup lifetimes ?_
    intro values evaluated
    exact tctx_incl_trans E entryL (context_incl_interp E entryL env available take)
      (context_template_eval_incl E entryL input env paths values evaluated)
  | @jumpLocal ret returnL returnTy required L entryL localCont n scope T label slots vars bound _ lookup lifetimes take =>
    obtain ⟨k, targetValue, present⟩ := continuation_lookup_interp matching lookup
    obtain ⟨args, values⟩ := close_named_args env vars (fun p mem => names.mem_iff.mpr (bound p mem))
    have code : (vars.toList.map Expr.var).map env.close = args.toList.map Value.toExpr := by
      simp only [← Vector.toList_map]
      congr 1
      apply Vector.ext
      intro i hi
      simpa using values i hi
    rw [close_app, targetValue, code]
    have extract := extract_inputs_interp (GF := GF) E entryL env take
    rw [argument_context_interp env vars slots args values] at extract
    iapply typed_body_lifetime_incl E lifetimes C
    have evaluated (vs : List Value) :
        List.Forall₂ (fun a v => a.toValue = some v ∨ a = v.toExpr) (vs.map Value.toExpr) vs := by
      induction vs with
      | nil => exact .nil
      | cons _ _ ih => exact .cons (Or.inr rfl) ih
    exact type_jump E C (ownedEntry entryL slots k) _ args (evaluated args.toList) present extract

  | @returnBox ret returnL returnTy required localCont scope T p _ bound take =>
    obtain ⟨arg, argValue⟩ := close_var_value env p (names.mem_iff.mpr bound)
    obtain ⟨k, retValue, present⟩ := continuation_return matching
    rw [close_jump, retValue, argValue]
    let target : ContCtxEntry GF := returnEntry returnL k returnTy
    let args : Vector Value target.arity := #v[arg]
    have extract := extract_interp (GF := GF) E returnL env take
    rw [argValue, ← packed_box_argument] at extract
    iapply typed_body_tctx_incl E returnL C extract
    exact typed_body_jump E C target args present
  | @letFunction ret returnL returnTy required L localCont n scope T name calleeRet fn next
      params scheme fresh distinct returnFresh callee tail calleeIH tailIH =>
    have closed : fn.Closed (Binder.names (.anon :: .named calleeRet :: (params.map Binder.named).toList)) := by
      rw [Vector.toList_map]
      change fn.Closed (Binder.names (.named calleeRet :: params.toList.map Binder.named))
      rw [named_cont_binders]
      exact body_closed (callee (closureParameter scheme) static)
    have checked (x : scheme.Parameter) (κ : Lft) (k : Value) (args : Vector Value n) :
        let signature := scheme.instantiate x;
        ⊢ typedBody (signature.external κ) [(κ, [])] [returnEntry [(κ, [])] k signature.result]
          (ownedInputs (GF := GF) signature.slots args)
          (functionBody .anon (.named calleeRet) (params.map Binder.named) fn closed k args) := by
      let signature := scheme.instantiate x
      let argEnv : Environment := (params.zip args).toList.reverse
      have argNames : argEnv.names.Perm params.toList := by
        rw [argument_names]
        exact List.reverse_perm _
      have kFresh : calleeRet ∉ argEnv.names := fun mem => returnFresh (argNames.mem_iff.mp mem)
      have continuation : (argEnv ++ [(calleeRet, k)] : Environment).close (.var calleeRet) = k.toExpr := by
        rw [close_extend, close_var_fresh _ _ kFresh]
        simp [Expr.subst]
      have values (i : Nat) (hi : i < n) :
          (argEnv ++ [(calleeRet, k)] : Environment).close (.var params[i]) = args[i].toExpr := by
        have argValue : argEnv.close (.var params[i]) = args[i].toExpr :=
          close_parameter [] params args distinct (by simp [Environment.names]) i hi
        rw [close_extend, argValue, value_fixed]
      have typed := calleeIH x κ (signature.external κ) (fun _ h => h) _ (argEnv ++ [(calleeRet, k)])
        (extended_names argEnv calleeRet k argNames) (.nil continuation)
        (argument_paths params signature.slots (fun p mem => List.mem_cons_of_mem _ mem))
      rw [argument_context_interp _ _ _ _ values, ← instantiate_function calleeRet params fn closed k args] at typed
      exact typed
    have closedValue : (Expr.recursive .anon (.named calleeRet :: (params.map Binder.named).toList) fn).Closed [] := by
      simpa [Expr.Closed, Expr.isClosed] using closed
    rw [close_let env _ _ _ (fresh_for_let env names fresh), ← Vector.toList_map, close_closed env _ closedValue]
    iapply type_let E L C (Context.interp env T) (Context.interp env T) []
      (fun v => [.hasty v.toExpr (Slot.function scheme).own]) (.named name) _ (env.close next)
      (close_for_binder env name names (body_closed tail))
      (closed_function_instruction E L scheme calleeRet params fn closed checked)
      (tctx_extract_ctx_nil E L _)
    exact typed_under_binder E L ret localCont C env scope name T (.function scheme)
      next names matching pathsBound fresh rfl (tailIH E available C)
  | @letRecFunction ret returnL returnTy required L localCont n scope T name self calleeRet fn next
      params scheme fresh distinct returnFresh selfFresh callee tail calleeIH tailIH =>
    have closed : fn.Closed (Binder.names (.named self :: .named calleeRet :: (params.map Binder.named).toList)) := by
      simpa [Vector.toList_map, Binder.names, Binder.name?, List.filterMap_map, Function.comp_def] using
        body_closed (callee (closureParameter scheme) static)
    let f := Value.recursive (.named self) (.named calleeRet :: (params.map Binder.named).toList) fn closed
    have checked (x : scheme.Parameter) (κ : Lft) (k : Value) (args : Vector Value n) :
        let fp := scheme.interp (GF := GF);
        ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
          (.hasty f.toExpr (functionOwnership fp) :: functionInputs (fp x) args)
          (functionBody (.named self) (.named calleeRet) (params.map Binder.named) fn closed k args) := by
      let signature := scheme.instantiate x
      let bodyEnv : Environment := ((params.zip args).toList.reverse ++ [(calleeRet, k)]) ++ [(self, f)]
      obtain ⟨bodyNames, retValue, selfValue, values⟩ :=
        close_recursive_binders [] (.refl []) self calleeRet params distinct returnFresh selfFresh (by simp) f k args
      simp only [List.nil_append, List.append_nil] at bodyNames retValue selfValue values
      have typed := calleeIH x κ (signature.external κ) (fun _ h => h) _ bodyEnv
        bodyNames (.nil retValue)
        (scoped_with_head (.var List.mem_cons_self)
          (argument_paths params signature.slots (fun p mem => List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ mem))))
      rw [hasty_interp_cons _ _ _ _ rfl, selfValue, argument_context_interp _ _ _ _ values,
        ← instantiate_recursive_function self calleeRet params fn closed k args] at typed
      change ⊢ typedBody (signature.external κ) [(κ, [])] [returnEntry [(κ, [])] k signature.result]
        (.hasty f.toExpr (Slot.function scheme).own :: functionInputs signature.interp args)
        (functionBody (.named self) (.named calleeRet) (params.map Binder.named) fn closed k args)
      rw [function_inputs_interp]
      exact typed
    have closedValue : (Expr.recursive (.named self) (.named calleeRet ::
        (params.map Binder.named).toList) fn).Closed [] := by
      simpa [Expr.Closed, Expr.isClosed] using closed
    rw [close_let env _ _ _ (fresh_for_let env names fresh), ← Vector.toList_map, close_closed env _ closedValue]
    iapply type_let E L C (Context.interp env T) (Context.interp env T) []
      (fun v => [.hasty v.toExpr (Slot.function scheme).own]) (.named name) _ (env.close next)
      (close_for_binder env name names (body_closed tail))
      (type_rec_closed E L scheme.interp self calleeRet (params.map Binder.named) fn closed checked)
      (tctx_extract_ctx_nil E L _)
    exact typed_under_binder E L ret localCont C env scope name T (.function scheme)
      next names matching pathsBound fresh rfl (tailIH E available C)
  | @letRecFunctionCapture ret returnL returnTy required L localCont n m scope T name self calleeRet capture fn next
      params scheme capturedScheme fresh distinct returnFresh selfFresh visible captured callee tail calleeIH tailIH =>
    let declaration : FunctionIntro n := ⟨self, calleeRet, params, scheme, fn⟩
    let input : OwnedDerivation.Context := [(.var capture, .function capturedScheme)]
    have capturePath := pathsBound _ captured
    have captureInScope : capture ∈ scope := by cases capturePath; assumption
    have traits : CaptureContext (visibleScope scope declaration.binders) input := by
      constructor
      · intro a mem
        rcases List.mem_singleton.mp mem with rfl
        exact .var (List.mem_filter.mpr ⟨captureInScope, by simpa [declaration, FunctionIntro.binders] using visible⟩)
      · intro a mem
        rcases List.mem_singleton.mp mem with rfl
        exact .function capturedScheme
      · intro a mem
        rcases List.mem_singleton.mp mem with rfl
        exact .function capturedScheme
    have instruction := typed_function_intro declaration distinct returnFresh selfFresh traits
      (body_closed (callee (closureParameter scheme) static))
      (fun x κ k bodyEnv bodyNames retValue bound =>
        calleeIH x κ _ (fun _ h => h) _ bodyEnv bodyNames (.nil retValue) bound)
      E L env names
    let own := (Slot.function capturedScheme).own (GF := GF)
    have member : .hasty (env.close (.var capture)) own ∈ Context.interp env T :=
      List.mem_map_of_mem (f := fun a : Expr × Slot => a.2.entry (env.close a.1)) captured
    have extract : TypeCtxExtractCtx E L (Context.interp env input) (Context.interp env T) (Context.interp env T) :=
      copy_elem_of_tctx_incl E L _ _ own (copy_slot_own (.function capturedScheme)) member
    rw [close_let env _ _ _ (fresh_for_let env names fresh)]
    change ⊢ typedBody E L C (Context.interp env T)
      (.letIn (.named name) (env.close declaration.expr) (env.close next))
    iapply type_let E L C (Context.interp env T) (Context.interp env T) (Context.interp env input)
      (fun v => [.hasty v.toExpr (Slot.function scheme).own]) (.named name) _ (env.close next)
      (close_for_binder env name names (body_closed tail)) instruction extract
    exact typed_under_binder E L ret localCont C env scope name T (.function scheme)
      next names matching pathsBound fresh rfl (tailIH E available C)
  | @callTemplate ret returnL returnTy required L localCont n scope T rest fn label resultName input
      scheme x args _ _ _ unshadowed resultFresh known alive borrowsLive declared take target result =>
    obtain ⟨k, out, resolved, member, capturesBound, output⟩ := call_target_interp matching target
    rw [close_call_to env fn args.toList label k unshadowed resolved]
    have memFn : .hasty (env.close fn) (Slot.function scheme).own ∈ Context.interp (GF := GF) env T :=
      List.mem_map_of_mem (f := fun a : Expr × Slot => a.2.entry (env.close a.1)) known
    have extract := extract_inputs_frame_interp (GF := GF) E L env take
    rw [← call_paths_interp] at extract
    apply typed_raw_call E L C _ _ _ _ (by simp) scheme x k out memFn available alive borrowsLive declared extract member
    intro r
    have fresh : resultName ∉ env.names := fun mem => resultFresh (names.mem_iff.mp mem)
    have incl := context_incl_interp (GF := GF) E L (env ++ [(resultName, r)]) available result
    rw [interp_extend_cons env resultName r rest _ scope names resultFresh (inputs_frame_bound take pathsBound) rfl,
      result_template_interp input env resultName r fresh capturesBound] at incl
    rw [output]
    exact incl
  | @letCallWithInclusion ret returnL returnTy required L localCont n scope T rest fn out next scheme x args
      fresh labelFresh distinct fnBound bound known alive borrowsLive declared take tail ih =>
    rw [close_let_call env _ _ _ _ names fresh labelFresh distinct]
    have closedP := scope_after env names (path_closed (.var fnBound))
    have closedPs : ∀ p ∈ (args.toList.map Expr.var).map env.close, p.Closed [] := by
      intro p mem
      rw [List.map_map] at mem
      obtain ⟨x, inArgs, rfl⟩ := List.mem_map.mp mem
      exact scope_after env names (path_closed (.var (bound x inArgs)))
    have memFn : .hasty (env.close (.var fn)) (Slot.function scheme).own ∈
        Context.interp (GF := GF) env T :=
      List.mem_map_of_mem (f := fun a : Expr × Slot => a.2.entry (env.close a.1)) known
    let signature := scheme.instantiate x
    have extract := extract_inputs_frame_interp (GF := GF) E L env take
    rw [← named_call_paths_interp signature env args] at extract
    iapply typed_let_call E L C _ _ _ _ (by simp) scheme x out (env.close next)
      (close_for_binder env out names (body_closed tail)) closedP closedPs memFn available alive borrowsLive declared extract
    exact typed_under_binder E L ret localCont C env scope out rest (.whole signature.result.contents)
      next names matching (inputs_frame_bound take pathsBound) fresh rfl (ih E available C)
  | @forkSend ret returnL returnTy required L localCont n scope T rest childRet child next
      selected slots result distinct bound send take worker tail workerIH tailIH =>
    exact source_fork_send_typed E L C env selected slots result distinct bound send take
      (body_closed worker) (body_closed tail) names pathsBound
      (workerIH E available) (tailIH E available C env names matching)
  | @forgetFunction ret returnL returnTy required L localCont n scope T rest p e scheme take tail ih =>
    have extract := extract_interp (GF := GF) E L env take
    iapply typed_body_tctx_incl E L C (tctx_incl_trans E L extract (tctx_drop_head E L _ _))
    exact ih E available C env names matching (extract_rest_bound take pathsBound)

/-- Soundness for an independent instruction, including source S-fn. -/
theorem instruction_typed {scope L required input rhs output}
    (instr : Instruction scope L required input rhs output) (E : ExternalCtx)
    (available : required ⊆ E) (env : Environment) (names : env.names.Perm scope) :
    ⊢ typedInstruction E L (Context.interp (GF := GF) env input) (env.close rhs) (output.interp env) := by
  cases instr with
  | primitive derivation => exact primitive_instruction_typed derivation E available env
  | function fn distinct returnFresh selfFresh captures callee =>
    exact typed_function_intro fn distinct returnFresh selfFresh captures
      (body_closed (callee (closureParameter fn.scheme) static))
      (fun x κ k bodyEnv bodyNames retValue bound =>
        body_typed_with_locals (callee x κ) _ (fun _ h => h) _ bodyEnv bodyNames (.nil retValue) bound)
      E L env names

theorem body_typed {ret scope T e L returnTy required}
    (derivation : Body ret L scope T e [] L returnTy required) (E : ExternalCtx)
    (k : Value) (env : Environment) (names : env.names.Perm scope)
    (retValue : env.close (.var ret) = k.toExpr) (pathsBound : ∀ a ∈ T, PathBound scope a.1)
    (available : required ⊆ E := by simp) :
    ⊢ typedBody E L [returnEntry (GF := GF) L k returnTy] (Context.interp env T) (env.close e) :=
  body_typed_with_locals derivation E available _ env names (.nil retValue) pathsBound

theorem main_typed {ret : String} {e : Expr} (derivation : MainDerivation ret e) :
    TypedVal (GF := GF) (.recursive .anon [.named ret] e (body_closed (derivation static))) mainType := by
  apply typed_val_nullary (A := Unit) (fun _ _ => []) (fun _ => 0) (fun _ => unitOwnership)
  intro _ κ k
  have bound : Environment.close [(ret, k)] (.var ret) = k.toExpr := by
    simp [Environment.close, Expr.subst]
  exact body_typed (derivation κ) [] k [(ret, k)] (.refl _) bound (by simp)

/-- Eliminate the imported entries from the client precondition using their
separate value typing proofs. -/
theorem body_typed_with_imports {ret returnL scope T e localCont L returnTy required}
    (bindings : List (ImportDecl × Value))
    (derivation : Body ret returnL scope (importContext (bindings.map Prod.fst) ++ T)
      e localCont L returnTy required)
    (E : ExternalCtx) (C : ContCtx GF) (env : Environment) (names : env.names.Perm scope)
    (matching : ContinuationsInterp returnL ret env localCont C returnTy)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1)
    (importsBound : ∀ binding ∈ bindings, binding.1.name ∈ scope)
    (resolved : ∀ binding ∈ bindings, env.close (.var binding.1.name) = binding.2.toExpr)
    (hasty : ∀ binding ∈ bindings, binding.1.slot.isHasty)
    (typed : TypedImports (GF := GF) bindings) (available : required ⊆ E) :
    ⊢ typedBody E L C (Context.interp env T) (env.close e) := by
  let values := bindings.map fun (decl, value) => (value, decl.slot.own (GF := GF))
  have entries : Context.interp (GF := GF) env (importContext (bindings.map Prod.fst)) =
      valueImportCtx values := by
    simp only [Context.interp, importContext, valueImportCtx, values, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro binding mem
    rcases binding with ⟨decl, value⟩
    change decl.slot.entry (env.close (.var decl.name)) = .hasty value.toExpr decl.slot.own
    rw [resolved (decl, value) mem, slot_entry_hasty _ _ (hasty (decl, value) mem)]
  have bound : ∀ a ∈ importContext (bindings.map Prod.fst) ++ T, PathBound scope a.1 := by
    intro a mem
    rcases List.mem_append.mp mem with imported | framed
    · obtain ⟨decl, member, rfl⟩ := List.mem_map.mp imported
      obtain ⟨binding, bindingMem, rfl⟩ := List.mem_map.mp member
      exact .var (importsBound binding bindingMem)
    · exact pathsBound a framed
  have rule := body_typed_with_locals derivation E available C env names matching bound
  have contexts : Context.interp (GF := GF) env (importContext (bindings.map Prod.fst) ++ T) =
      valueImportCtx values ++ Context.interp env T := by
    rw [← entries]
    simp only [Context.interp, List.map_append]
  rw [contexts] at rule
  have typedValues (entry : Value × Ownership GF) (mem : entry ∈ values) : TypedVal entry.1 entry.2 := by
    obtain ⟨binding, bindingMem, rfl⟩ := List.mem_map.mp mem
    exact typed binding bindingMem
  iapply typed_body_link_values E L C (Context.interp env T) (env.close e) values typedValues
  exact rule

private theorem import_environment_names (bindings : List (ImportDecl × Value)) :
    (importEnvironment bindings).names = (bindings.map Prod.fst).map ImportDecl.name := by
  simp [importEnvironment, Environment.names, List.map_map, Function.comp_def]

theorem linked_main_closed {bindings : List (ImportDecl × Value)} {ret : String} {e : Expr}
    (derivation : OpenMainDerivation (bindings.map Prod.fst) ret e) :
    ((importEnvironment bindings).close e).Closed [ret] :=
  close_for_binder (importEnvironment bindings) ret (import_environment_names bindings ▸ .refl _)
    (body_closed (derivation.body static))

theorem linked_main_typed {bindings : List (ImportDecl × Value)} {ret : String} {e : Expr}
    (derivation : OpenMainDerivation (bindings.map Prod.fst) ret e)
    (typed : TypedImports (GF := GF) bindings) :
    TypedVal (GF := GF) (.recursive .anon [.named ret] ((importEnvironment bindings).close e)
      (linked_main_closed derivation)) mainType := by
  apply typed_val_nullary (A := Unit) (fun _ _ => []) (fun _ => 0) (fun _ => unitOwnership)
  intro _ κ k
  let env := importEnvironment bindings ++ [(ret, k)]
  have importNames : (importEnvironment bindings).names.Perm ((bindings.map Prod.fst).map ImportDecl.name) := by
    rw [import_environment_names]
  have names := extended_names (importEnvironment bindings) ret k importNames
  have distinct : (Environment.names env).Nodup := names.nodup_iff.mpr derivation.distinct
  have retValue : Environment.close env (.var ret) = k.toExpr :=
    close_var_of_mem env distinct (List.mem_append_right _ List.mem_cons_self)
  have resolved (binding) (mem : binding ∈ bindings) :
      Environment.close env (.var binding.1.name) = binding.2.toExpr :=
    close_var_of_mem env distinct (List.mem_append_left _ (List.mem_map_of_mem mem))
  have code : unaryBody .anon (.named ret) ((importEnvironment bindings).close e) k =
      Environment.close env e := by
    rw [close_extend]
    rfl
  rw [code]
  exact body_typed_with_imports (T := []) bindings (by simpa using derivation.body κ)
    [] [returnEntry [(κ, [])] k (.owned .unit)] env names (.nil retValue) (by simp)
    (fun binding mem => List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem mem))) resolved
    (fun binding mem => derivation.hasty _ (List.mem_map_of_mem mem)) typed (by simp)

private theorem client_instruction_closed {imports scope L E input rhs output}
    (instruction : ClientInstruction imports scope L E input rhs output) : rhs.Closed scope := by
  cases instruction with
  | source derivation => exact instruction_closed derivation
  | imported decl _ captures _ _ => exact closed_weaken _ decl.closed (fun _ found => captures found)

theorem instruction_client_closed {imports ret returnL scope T e localCont L returnTy E}
    (client : InstructionClient imports ret returnL scope T e localCont L returnTy E) : e.Closed scope := by
  induction client with
  | body derivation => exact body_closed derivation
  | letInstr instruction _ _ _ ih =>
    simpa [Expr.Closed, Expr.letIn, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap,
      client_instruction_closed instruction] using ih
  | letJumpSelect paths instruction _ _ jump =>
    simpa [Expr.Closed, Expr.letIn, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap,
      client_instruction_closed instruction] using
      jump_paths_closed paths jump.arguments (List.mem_cons_of_mem _ jump.targetBound)
  | letFunctionInstr fn _ _ _ _ _ _ _ _ calleeIH tailIH =>
    simpa [Expr.Closed, Expr.letIn, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap,
      function_intro_closed fn (calleeIH (closureParameter fn.scheme) static)] using tailIH
  | seqInstr instruction _ _ ih =>
    simpa [Expr.Closed, Expr.letIn, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap,
      client_instruction_closed instruction] using ih

  | consequence _ _ _ _ ih => exact ih
  | newLifetime _ _ ih =>
    simpa [Expr.Closed, Expr.letIn, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?,
      List.filterMap, newLifetimeExpr] using ih static
  | endLifetime _ ih =>
    simpa [Expr.Closed, Expr.letIn, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?,
      List.filterMap, endLifetimeExpr] using ih
  | ifBool bound _ _ _ yes no =>
    simp [Expr.Closed, Expr.isClosed, Expr.areClosed, path_closed bound, yes, no]
  | caseOwn _ bound _ _ length _ _ ih => exact sum_case_closed bound length ih
  | caseBorrow _ _ bound _ _ length _ ih => exact sum_case_closed bound length ih
  | letContWithContract _ _ _ _ _ _ _ _ contIH tailIH =>
    exact let_cont_closed (closed_weaken _ contIH (fun _ mem => List.mem_cons_of_mem _ mem)) tailIH
  | letContRecWithContract _ _ _ _ _ _ _ _ contIH tailIH => exact let_cont_closed contIH tailIH
  | letContRecSelect params position _ arms _ _ _ _ _ _ contIH tailIH =>
    exact let_cont_closed (selected_case_closed params position arms contIH) tailIH
  | forkSend _ _ result _ bound _ _ _ _ workerIH tailIH =>
    have child := closed_weaken _ (fork_child_closed (size := result.width) workerIH) bound
    simpa [Expr.Closed, Expr.letIn, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap, child] using tailIH

private theorem client_instruction_captures {imports scope L E input rhs output}
    (instruction : ClientInstruction imports scope L E input rhs output) :
    ∀ path ∈ output.captures, PathBound scope path := by
  cases instruction with
  | imported decl _ captures _ _ =>
    exact fun path mem => path_weaken (decl.outputScoped path mem) (fun _ found => captures found)
  | @source input rhs output derivation =>
    apply instruction_output_captures output
    cases derivation with
    | primitive rule => exact instruction_retained_bound rule
    | function => simp

private theorem external_ctx_member {E : ExternalCtx} {edge : Lft × Lft} (member : edge ∈ E) :
    externalCtx (GF := GF) E ⊢ lifetimeIncl edge.1 edge.2 := by
  have rule := lctx_lft_incl_external (GF := GF) E [] member 1
  change iprop(True) ⊢ iprop(□ (externalCtx E -∗ lifetimeIncl edge.1 edge.2)) at rule
  iintro HE
  ihave #Hedge := rule $$ []
  · itrivial
  iapply Hedge $$ HE

private theorem instruction_external_weaken {required E : ExternalCtx} (available : required ⊆ E)
    {L input rhs output} (instruction : ⊢ typedInstruction (GF := GF) required L input rhs output) :
    ⊢ typedInstruction E L input rhs output := by
  have provides : externalCtx (GF := GF) E ⊢ externalCtx required := by
    clear instruction
    induction required with
    | nil =>
      iunfold externalCtx
      iintro _
      itrivial
    | cons edge rest ih =>
      obtain ⟨short, long⟩ := edge
      iintro #HE
      iunfold externalCtx
      isplit
      · iapply external_ctx_member (available List.mem_cons_self) $$ HE
      · iapply ih (fun _ found => available (List.mem_cons_of_mem _ found)) $$ HE
  ihave Hrule := instruction
  iunfold typedInstruction at Hrule
  iunfold typedInstruction
  iintro %tid HLft HE Hpool HL HT
  iapply Hrule $$ %tid HLft [HE] Hpool HL HT
  iapply provides $$ HE

private theorem client_instruction_typed {imports scope L required input rhs output}
    (instruction : ClientInstruction imports scope L required input rhs output)
    (certificates : InstructionCertificates (GF := GF) imports) (E : ExternalCtx)
    (available : required ⊆ E) (env : Environment) (names : env.names.Perm scope) :
    ⊢ typedInstruction E L (Context.interp env input) (env.close rhs)
      (fun v => output.interp env #v[v]) := by
  cases instruction with
  | @source input rhs output derivation =>
    rw [show (fun v => output.toTemplate.interp (GF := GF) env #v[v]) = output.interp env from
      funext (instruction_output_template_interp env output)]
    exact instruction_typed derivation E available env names
  | imported decl member captures locals externalBound =>
    rw [← locals]
    exact instruction_external_weaken (fun _ found => available (externalBound found))
      (certificates decl member env (fun _ found => names.mem_iff.mpr (captures found)))

private theorem template_bind_paths {scope : List String} (output : ContextTemplate 1) (x : String)
    (captures : ∀ p ∈ output.captures, PathBound scope p) :
    ∀ a ∈ output.plug #v[.var x], PathBound (x :: scope) a.1 := by
  intro a member
  obtain ⟨⟨path, slot⟩, found, rfl⟩ := List.mem_map.mp member
  apply template_path_bound
  · intro p capture
    exact path_weaken (captures p (List.mem_filterMap.mpr ⟨(path, slot), found, capture⟩))
      (fun _ mem => List.mem_cons_of_mem _ mem)
  · intro i
    have zero : i.val = 0 := by omega
    simp only [zero]
    exact .var List.mem_cons_self

private theorem captured_output_paths {scope : List String} {T : OwnedDerivation.Context}
    (bound : ∀ p ∈ (capturedOutput T).captures, PathBound scope p) :
    ∀ a ∈ T, PathBound scope a.1 :=
  fun a mem => bound a.1 (List.mem_filterMap.mpr ⟨(.capture a.1, a.2), List.mem_map_of_mem mem, rfl⟩)

theorem instruction_client_typed {imports ret returnL scope T e localCont L returnTy required}
    (client : InstructionClient imports ret returnL scope T e localCont L returnTy required)
    (certificates : InstructionCertificates (GF := GF) imports) (E : ExternalCtx)
    (available : required ⊆ E) (C : ContCtx GF) (env : Environment) (names : env.names.Perm scope)
    (matching : ContinuationsInterp returnL ret env localCont C returnTy)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    ⊢ typedBody E L C (Context.interp env T) (env.close e) := by
  induction client generalizing E C env with
  | body derivation => exact body_typed_with_locals derivation E available C env names matching pathsBound
  | @letInstr ret returnL scope T input rest rhs output x next localCont L returnTy required
      instr fresh take tail ih =>
    rw [close_let env _ _ _ (fresh_for_let env names fresh)]
    iapply type_let E L C (Context.interp env T) (Context.interp env rest) (Context.interp env input)
      (fun v => output.interp env #v[v]) (.named x) (env.close rhs) (env.close next)
      (close_for_binder env x names (instruction_client_closed tail))
      (client_instruction_typed instr certificates E available env names) (extract_inputs_frame_interp E L env take)
    iintro %v
    have restBound := inputs_frame_bound take pathsBound
    have captures := client_instruction_captures instr
    have context : ∀ a ∈ output.plug #v[.var x] ++ rest, PathBound (x :: scope) a.1 := by
      intro a mem
      rcases List.mem_append.mp mem with result | frame
      · exact template_bind_paths output x captures a result
      · exact path_weaken (restBound a frame) (fun _ found => List.mem_cons_of_mem _ found)
    have typed := ih E available C (env ++ [(x, v)]) (extended_names env x v names)
      (continuations_extend matching [(x, v)]) context
    rw [interp_append, result_template_interp output env x v
      (fun found => fresh (names.mem_iff.mp found))
      (fun p mem => path_weaken (captures p mem) (fun _ found => names.mem_iff.mpr found)),
      interp_extend env x v rest scope names restBound, close_extend] at typed
    exact typed
  | @letJumpSelect ret returnL returnTy required L entryL localCont n scope T input rest output x rhs label
      position branches paths instruction fresh take jump =>
    exact source_let_jump_select_typed E L entryL C env position branches paths available names matching
      pathsBound fresh take jump (client_instruction_captures instruction)
      (client_instruction_typed instruction certificates E available env names)
  | @letFunctionInstr ret returnL scope T input rest name next localCont L returnTy required n
      fn distinct returnFresh selfFresh captures callee fresh take tail calleeIH tailIH =>
    have instruction := typed_function_intro fn distinct returnFresh selfFresh captures
      (instruction_client_closed (callee (closureParameter fn.scheme) static))
      (fun x κ k bodyEnv bodyNames retValue bound =>
        calleeIH x κ _ (fun _ h => h) _ bodyEnv bodyNames (.nil retValue) bound)
      E L env names
    exact source_function_let_typed E L C env fn names matching pathsBound fresh take
      (instruction_client_closed tail) instruction (tailIH E available C)
  | @seqInstr ret returnL scope T input rest rhs output next localCont L returnTy required
      instr take tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?])]
    have instruction := client_instruction_typed instr certificates E available env names
    rw [show (fun v => (capturedOutput output).interp (GF := GF) env #v[v]) =
      (fun _ => Context.interp env output) from funext (captured_output_interp env output)] at instruction
    iapply type_seq E L C (Context.interp env T) (Context.interp env rest)
      (Context.interp env input) (Context.interp env output) (env.close rhs) (env.close next)
      (scope_after env names (instruction_client_closed tail)) instruction (extract_inputs_frame_interp E L env take)
    have context : ∀ a ∈ output ++ rest, PathBound scope a.1 := by
      intro a mem
      rcases List.mem_append.mp mem with result | frame
      · exact captured_output_paths (client_instruction_captures instr) a result
      · exact inputs_frame_bound take pathsBound a frame
    have typed := ih E available C env names matching context
    rw [interp_append] at typed
    exact typed

  | consequence lifetimes continuations resources _ ih =>
    exact source_consequence_typed E C env available lifetimes continuations resources matching pathsBound
      (fun D => ih E available D env names)
  | @newLifetime ret returnL scope T next localCont L returnTy required parents tail ih =>
    exact source_new_lifetime_typed E L C env parents names (instruction_client_closed (tail static))
      (fun κ => ih κ E available C env names matching pathsBound)
  | @endLifetime ret returnL scope T next localCont L returnTy required κ parents tail ih =>
    exact source_end_lifetime_typed E L C env κ parents names (instruction_client_closed tail)
      (ih E available C env names matching (unblocked_paths κ pathsBound))
  | @ifBool ret returnL scope T p yes no localCont L returnTy required _ condition _ _ ihYes ihNo =>
    exact source_if_typed E L C env condition (ihYes E available C env names matching pathsBound)
      (ihNo E available C env names matching pathsBound)
  | @caseOwn ret returnL scope T rest p owner variants localCont L returnTy required
      arms bound sum take length _ owning ih =>
    exact source_case_own_typed E L C env bound sum take length owning pathsBound
      (fun i payload e mode lookup arm => ih i payload e mode lookup arm E available C env names matching)
  | @caseBorrow ret returnL scope T rest p κ variants localCont L returnTy required
      kind arms bound live take length _ ih =>
    exact source_case_borrow_typed E L C env bound (call_lifetime_interp E available live) take length pathsBound
      (fun i payload e mode lookup arm => ih i payload e mode lookup arm E available C env names matching)
  | @letContWithContract ret returnL scope T label cont next localCont L entryL returnTy required n
      params contract labelFresh distinct paramFresh capturesBound contDeriv nextDeriv contIH nextIH =>
    exact source_letcont_typed E L entryL C env params contract labelFresh distinct paramFresh capturesBound
      (instruction_client_closed contDeriv) (instruction_client_closed nextDeriv) names matching pathsBound
      (contIH E available) (nextIH E available)
  | @letContRecWithContract ret returnL scope T label cont next localCont L entryL returnTy required n
      params contract labelFresh distinct paramFresh capturesBound contDeriv nextDeriv contIH nextIH =>
    exact source_letcont_rec_typed E L entryL C env params contract labelFresh distinct paramFresh capturesBound
      (instruction_client_closed contDeriv) (instruction_client_closed nextDeriv) names matching pathsBound
      (contIH E available) (nextIH E available)
  | @letContRecSelect ret returnL returnTy required L entryL localCont n scope T label next
      params position branches arms labelFresh distinct paramFresh capturesBound branchesDerived tail branchIH tailIH =>
    exact source_letcont_rec_select_typed E L entryL C env params position branches arms labelFresh distinct
      paramFresh capturesBound (fun b => instruction_client_closed (branchesDerived b))
      (instruction_client_closed tail) names matching pathsBound (fun b => branchIH b E available) (tailIH E available)
  | @forkSend ret returnL returnTy required L localCont n scope T rest childRet child next
      selected slots result distinct bound send take worker tail workerIH tailIH =>
    exact source_fork_send_typed E L C env selected slots result distinct bound send take
      (instruction_client_closed worker) (instruction_client_closed tail) names pathsBound
      (workerIH E available) (tailIH E available C env names matching)

theorem linked_function_instruction_typed {imports scope n input}
    (fn : FunctionIntro n) (distinct : fn.params.toList.Nodup)
    (returnFresh : fn.ret ∉ fn.params.toList) (selfFresh : fn.self ∉ fn.ret :: fn.params.toList)
    (captures : CaptureContext (visibleScope scope fn.binders) input)
    (callee : LinkedFunctionBody imports fn scope input)
    (certificates : InstructionCertificates (GF := GF) imports)
    (E : ExternalCtx) (L : LocalCtx) (env : Environment) (names : env.names.Perm scope) :
    ⊢ typedInstruction E L (Context.interp env input) (env.close fn.expr)
      ((⟨[], some (.function fn.scheme)⟩ : InstructionOutput).interp env) :=
  typed_function_intro fn distinct returnFresh selfFresh captures
    (instruction_client_closed (callee (closureParameter fn.scheme) static))
    (fun selected call _ bodyEnv bodyNames retValue bound =>
      instruction_client_typed (callee selected call) certificates _ (fun _ h => h) _
        bodyEnv bodyNames (.nil retValue) bound)
    E L env names

theorem instruction_main_typed {imports ret e}
    (derivation : InstructionMainDerivation imports ret e)
    (certificates : ∀ κ, InstructionCertificates (GF := GF) (imports κ)) :
    TypedVal (GF := GF) (.recursive .anon [.named ret] e (instruction_client_closed (derivation static))) mainType := by
  apply typed_val_nullary (A := Unit) (fun _ _ => []) (fun _ => 0) (fun _ => unitOwnership)
  intro _ κ k
  have bound : Environment.close [(ret, k)] (.var ret) = k.toExpr := by
    simp [Environment.close, Expr.subst]
  exact instruction_client_typed (derivation κ) (certificates κ) [] (by simp)
    [returnEntry [(κ, [])] k (.owned .unit)] [(ret, k)] (.refl _) (.nil bound) (by simp)

end Interpretation

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
