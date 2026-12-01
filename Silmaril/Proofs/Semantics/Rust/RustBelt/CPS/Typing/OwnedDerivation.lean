module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.LetCall.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.BoxAccess.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Inclusion.Thms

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

section Closure

attribute [local simp] Expr.letIn Expr.isClosed Expr.areClosed Binder.names Binder.name?
  List.filterMap newExpr deleteExpr memcpyExpr sumUnitExpr sumMemcpyExpr sumPayloadPath

private theorem let_cont_closed {label : String} {params scope : List String} {cont next : Expr}
    (closedCont : cont.Closed (label :: (params ++ scope))) (closedNext : next.Closed (label :: scope)) :
    (Expr.letCont (.named label) (params.map Binder.named) cont next).Closed scope := by
  simp only [Expr.letCont, Expr.Closed, Expr.letIn, Expr.isClosed, Expr.areClosed,
    named_cont_binders, List.cons_append, closedCont]
  simpa using closedNext

theorem body_closed {ret returnL scope T e localCont L returnTy required} (derivation : Body ret returnL scope T e localCont L returnTy required) : e.Closed scope := by
  induction derivation with
  | new _ _ ih => simpa [Expr.Closed, value_closed] using ih
  | letpath _ bound _ _ ih => simpa [Expr.Closed, path_closed bound] using ih
  | delete bound _ _ ih => simpa [Expr.Closed, bound, value_closed] using ih
  | sumUnit bound _ _ _ ih => simpa [Expr.Closed, bound] using ih
  | sumMove dstBound srcBound _ _ _ ih =>
    simpa [Expr.Closed, dstBound, srcBound, value_closed] using ih
  | move dstBound srcBound _ _ ih =>
    simpa [Expr.Closed, dstBound, srcBound, value_closed] using ih
  | @caseOwn ret returnL returnTy required L localCont scope T rest p owner variants arms bound _ _ length _ _ ih =>
    simp only [Expr.Closed, Expr.isClosed, path_closed bound, Bool.true_and]
    apply are_closed_of_members
    intro e mem
    obtain ⟨⟨branch, mode⟩, member, rfl⟩ := List.mem_map.mp mem
    obtain ⟨i, arm⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨payload, lookup⟩ := paired_lookup length arm
    exact ih i payload branch mode lookup arm
  | borrowBox _ _ _ ih => exact ih
  | releaseUnique _ _ ih => exact ih
  | @caseUnique ret returnL returnTy required L localCont scope T rest p κ variants arms bound _ _ length _ ih =>
    simp only [Expr.Closed, Expr.isClosed, path_closed bound, Bool.true_and]
    apply are_closed_of_members
    intro e mem
    obtain ⟨i, lookupArm⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨payload, lookup⟩ := paired_lookup length lookupArm
    exact ih i payload e lookup lookupArm
  | deleteParts bound _ _ _ ih => simpa [Expr.Closed, path_closed bound, value_closed] using ih
  | productContext _ _ ih => exact ih
  | contContext _ _ ih => exact ih
  | lifetimeContext _ _ ih => exact ih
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
  | letCont _ _ _ _ _ _ _ contIH tailIH =>
    exact let_cont_closed (closed_weaken _ contIH (fun _ mem => List.mem_cons_of_mem _ mem)) tailIH
  | letContRec _ _ _ _ _ _ _ contIH tailIH => exact let_cont_closed contIH tailIH
  | packUnique dstBound srcBound _ _ ih => simpa [Expr.Closed, dstBound, srcBound] using ih
  | unpackUnique _ bound _ _ ih => simpa [Expr.Closed, bound] using ih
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
  | @letCall _ _ _ _ _ _ _ scope _ _ fn out next _ _ args _ _ _ fnBound bound _ _ _ _ _ ih =>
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
  | forgetFunction _ _ ih => exact ih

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
  List.filterMap newExpr deleteExpr memcpyExpr sumUnitExpr sumMemcpyExpr sumPayloadPath value_fixed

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

private theorem close_case (env : Environment) (p : Expr) (es : List Expr) :
    env.close (.case (.read .na1 p) es) = .case (.read .na1 (env.close p)) (es.map env.close) := by
  induction env generalizing p es with
  | nil =>
    change Expr.case (.read .na1 p) es = .case (.read .na1 p) (es.map id)
    simp
  | cons pair env ih =>
    rcases pair with ⟨x, v⟩
    simp only [close_cons, Expr.subst, subst_each_map]
    rw [ih (p.subst x v.toExpr) (es.map (fun e => e.subst x v.toExpr)), List.map_map]
    rfl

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

end Substitution

section Interpretation

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

mutual
  private theorem interp_width (ty : Layout) : (ty.interp (GF := GF)).size = ty.width := by
    cases ty with
    | unit => rfl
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

private theorem interp_variant {types : List Layout} {tag : Nat} {ty : Layout}
    (lookup : types[tag]? = some ty) :
    (interpVariants (GF := GF) types)[tag]? = some ty.interp := by
  induction types generalizing tag with
  | nil => simp at lookup
  | cons head rest ih =>
    cases tag with
    | zero => cases Option.some.inj lookup; rfl
    | succ tag => exact ih lookup

private theorem sized (ty : Contents) : OwnershipHasSize (ty.own (GF := GF)) ty.width := by
  cases ty with
  | uninit n => exact uninit_ownership_has_size n
  | initialized ty =>
    change OwnershipHasSize (ty.interp (GF := GF)).own ty.width
    rw [← interp_width (GF := GF) ty]
    exact ty.interp.property.2.1
  | unique κ ty => exact (Shared.UniqueRef.packedUniqueRef κ (ty.interp (GF := GF))).property.2.1

private theorem interp_extend (env : Environment) (x : String) (v : Value)
    (T : OwnedDerivation.Context) (scope : List String) (names : env.names.Perm scope)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    Context.interp (GF := GF) (env ++ [(x, v)]) T = Context.interp (GF := GF) env T := by
  unfold Context.interp
  apply List.map_congr_left
  intro a mem
  obtain ⟨p, slot⟩ := a
  have closed := scope_after env names (path_closed (pathsBound (p, slot) mem))
  have fixed := subst_eq_self_of_closed _ x v.toExpr closed (by simp)
  simp only [close_extend, fixed]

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

private theorem slot_own_ptr (slot : Slot) (owning : slot.isOwner) :
    slot.own (GF := GF) = Borrow.ownPtrOwnership slot.allocation slot.contents.width slot.contents.own := by
  cases slot with
  | whole ty => exact (Borrow.own_ptr_box ty.width ty.own).symm
  | slice n ty => rfl
  | unique | blockedBox | function => contradiction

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

private theorem pack_leading_unit (E : ExternalCtx) (L : LocalCtx) (env : Environment) (p : Expr) (ty : Layout) :
    TypeCtxIncl E L (Context.interp (GF := GF) env [(p, .whole (.initialized ty))])
      (Context.interp env [(p, .whole (.initialized (.product [.unit, ty])))]) := by
  let source := ty.interp (GF := GF)
  let target := (Layout.product [.unit, ty]).interp (GF := GF)
  let tail := packedProduct2 source packedUnit
  have toTail : subtype E L source tail := (prod2_unit_rightid E L source).2
  have toProduct : subtype E L tail target := (prod2_unit_leftid E L tail).2
  have sub : subtype E L source target := subtype_trans E L source tail target toTail toProduct
  let sourceBox := Shared.OwnedPointer.packedBox source
  let targetBox := Shared.OwnedPointer.packedBox target
  have boxed := Shared.OwnedPointer.box_mono E L source target sub
  have conv := subtype_tctx_incl E L (env.close p) sourceBox.own targetBox.own
    (subtype_ownership E L sourceBox targetBox boxed)
  rw [Shared.OwnedPointer.packedBox_own, Shared.OwnedPointer.packedBox_own,
    interp_width (GF := GF) ty, interp_width (GF := GF) (.product [.unit, ty])] at conv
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
      (tctx_incl_frame_r E L (Context.interp env frame) (pack_leading_unit E L env p ty))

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

private theorem continuation_return {returnTy : FunctionArgument} {returnL : LocalCtx} {ret : String} {env : Environment}
    {K : LocalTargets} {C : ContCtx GF} (matching : ContinuationsInterp returnL ret env K C returnTy) :
    ∃ k : Value, env.close (.var ret) = k.toExpr ∧ returnEntry returnL k returnTy ∈ C := by
  induction matching with
  | @nil k _ resolved => exact ⟨k, resolved, List.mem_cons_self⟩
  | cons _ _ ih =>
    obtain ⟨k, resolved, member⟩ := ih
    exact ⟨k, resolved, List.mem_cons_of_mem _ member⟩

private theorem continuation_member {returnTy : FunctionArgument} {returnL : LocalCtx} {ret : String} {env : Environment}
    {K : LocalTargets} {C : ContCtx GF} (matching : ContinuationsInterp returnL ret env K C returnTy)
    {target : LocalTarget} (member : target ∈ K) :
    ∃ k : Value, env.close (.var target.name) = k.toExpr ∧ ownedEntry target.entryL target.slots k ∈ C := by
  induction matching with
  | nil => cases member
  | @cons head K k C _ resolved _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨k, resolved, List.mem_cons_self⟩
    · obtain ⟨v, value, found⟩ := ih tail
      exact ⟨v, value, List.mem_cons_of_mem _ found⟩

theorem continuation_lookup_interp {returnTy : FunctionArgument} {returnL : LocalCtx} {ret name : String} {env : Environment}
    {K : LocalTargets} {C : ContCtx GF} {entryL : LocalCtx} {n : Nat} {slots : Vector Slot n}
    (matching : ContinuationsInterp returnL ret env K C returnTy) (lookup : K.Lookup name entryL slots) :
    ∃ k : Value, env.close (.var name) = k.toExpr ∧ ownedEntry entryL slots k ∈ C :=
  continuation_member matching (target := ⟨name, entryL, n, slots⟩) lookup

private theorem continuations_extend {returnTy : FunctionArgument} {returnL : LocalCtx} {ret : String} {K : LocalTargets}
    {env : Environment} {C : ContCtx GF} (matching : ContinuationsInterp returnL ret env K C returnTy)
    (bindings : Environment) : ContinuationsInterp returnL ret (env ++ bindings) K C returnTy := by
  induction matching with
  | nil resolved => exact .nil (by rw [close_append, resolved, close_value])
  | cons resolved _ ih => exact .cons (by rw [close_append, resolved, close_value]) ih

private theorem continuations_bind {returnTy : FunctionArgument} {returnL : LocalCtx} {ret : String} {K : LocalTargets}
    {env : Environment} {C : ContCtx GF} (matching : ContinuationsInterp returnL ret env K C returnTy)
    (target : LocalTarget) (k : Value) (fresh : target.name ∉ env.names) :
    ContinuationsInterp returnL ret (env ++ [(target.name, k)]) (target :: K)
      (ownedEntry target.entryL target.slots k :: C) returnTy := by
  apply ContinuationsInterp.cons _ (continuations_extend matching [(target.name, k)])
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
    obtain ⟨k, resolved, member⟩ := continuation_member matching head
    obtain ⟨D, interpreted, included⟩ := ih tailSubset
    exact ⟨ownedEntry target.entryL target.slots k :: D, .cons resolved interpreted, List.cons_subset.mpr ⟨member, included⟩⟩

theorem cont_ctx_subset (tid : NaInvPoolName) {C D : ContCtx GF} (included : D ⊆ C) :
    contCtx tid C ⊢ contCtx tid D := by
  iunfold contCtx
  iintro HC %entry %member
  iapply HC $$ %entry %(included member)

private theorem typed_body_cont_subset (E : ExternalCtx) (L : LocalCtx) {C D : ContCtx GF}
    (included : D ⊆ C) (T : TypeCtx GF) (e : Expr) :
    typedBody E L D T e ⊢ typedBody E L C T e := by
  iunfold typedBody
  iintro Hbody %tid HLft HE Hpool HL HC HT
  iapply Hbody $$ %tid HLft HE Hpool HL [HC] HT
  iapply cont_ctx_subset tid included $$ HC

theorem local_lifetime_interp {L U : LocalCtx} (incl : LocalLifetimeIncl L U) :
    localCtx (GF := GF) L ⊣⊢ localCtx U := by
  induction incl with
  | nil => exact .rfl
  | cons entry _ ih =>
    obtain ⟨κ, parents⟩ := entry
    exact sep_congr .rfl ih
  | swap a b rest =>
    obtain ⟨κ, parents⟩ := a
    obtain ⟨κ', parents'⟩ := b
    change iprop(localLifetime κ' parents' ∗ localLifetime κ parents ∗ localCtx rest) ⊣⊢
      iprop(localLifetime κ parents ∗ localLifetime κ' parents' ∗ localCtx rest)
    constructor
    · iintro ⟨Hb, Ha, Hrest⟩
      iframe
    · iintro ⟨Ha, Hb, Hrest⟩
      iframe
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem typed_body_lifetime_incl (E : ExternalCtx) {L U : LocalCtx} (incl : LocalLifetimeIncl L U)
    (C : ContCtx GF) (T : TypeCtx GF) (e : Expr) :
    typedBody E U C T e ⊢ typedBody E L C T e := by
  iunfold typedBody
  iintro Hbody %tid HLft HE Hpool HL HC HT
  iapply Hbody $$ %tid HLft HE Hpool [HL] HC HT
  iapply (local_lifetime_interp incl).mp $$ HL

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
    | whole | slice | unique | function =>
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

private theorem function_inputs_interp {n : Nat} (signature : FunctionSignature n)
    (args : Vector Value n) :
    functionInputs (signature.interp (GF := GF)) args = ownedInputs signature.slots args := by
  simp only [functionInputs, FunctionSignature.interp, FunctionSignature.slots, ownedInputs,
    Vector.toList_zipWith, Vector.toList_map, List.zipWith_map_right]
  simp only [packed_box_argument, Slot.entry]

private theorem call_paths_interp {n : Nat} (signature : FunctionSignature n) (env : Environment)
    (args : Vector String n) :
    callPathInputs (signature.interp (GF := GF)) ((args.toList.map Expr.var).map env.close) =
      Context.interp env (argumentContext args signature.slots) := by
  simp only [callPathInputs, FunctionSignature.interp, FunctionSignature.slots, Context.interp,
    argumentContext, Vector.toList_zipWith, Vector.toList_map, List.map_zipWith,
    List.zipWith_map_left, List.zipWith_map_right]
  simp only [packed_box_argument, Slot.entry]

private theorem external_member (E : ExternalCtx) (short long : Lft) (edge : (short, long) ∈ E) :
    externalCtx E ⊢ lft_incl (GF := GF) (TypeG.atomicName GF) short long := by
  induction E with
  | nil => exact (List.not_mem_nil edge).elim
  | cons entry rest ih =>
    obtain ⟨κ, κ'⟩ := entry
    change iprop(lifetimeIncl κ κ' ∗ externalCtx rest) ⊢ _
    iintro ⟨Hedge, Hrest⟩
    rcases List.mem_cons.mp edge with head | tail
    · cases head
      have same : lifetimeIncl (GF := GF) short long = lft_incl (TypeG.atomicName GF) short long := rfl
      isimp only [same] at Hedge
      iexact Hedge
    · iapply ih tail $$ Hrest

private theorem external_subset {E required : ExternalCtx} (available : required ⊆ E) :
    externalCtx (GF := GF) E ⊢ externalCtx required := by
  induction required with
  | nil =>
    iintro _
    iunfold externalCtx
    itrivial
  | cons edge rest ih =>
    obtain ⟨short, long⟩ := edge
    change externalCtx E ⊢ iprop(lifetimeIncl short long ∗ externalCtx rest)
    iintro #HE
    isplitl []
    · have own : externalCtx E ⊢ lifetimeIncl (GF := GF) short long :=
        external_member E short long (available List.mem_cons_self)
      iapply own $$ HE
    · iapply ih (fun edge mem => available (List.mem_cons_of_mem _ mem)) $$ HE

theorem call_lifetime_interp (E : ExternalCtx) {required : ExternalCtx} {L : LocalCtx} {κ : Lft}
    (available : required ⊆ E) (proof : CallLifetime L κ required) :
    LocalLifetimeAlive (GF := GF) E L κ := by
  induction proof with
  | fromParents mem _ ih =>
    exact lctx_lft_alive_local E L _ _ mem (fun parent member => ih parent member available)
  | @fromExternal short long _ edge _ ih =>
    intro F qL hF
    iintro #HE HL
    ihave #Hincl := external_member (GF := GF) E short long (available edge) $$ HE
    imod ih available F qL hF $$ HE HL with ⟨%q, Htok, Hreturn⟩
    imod lft_incl_acc (TypeG.atomicName GF) short long q F hF $$ Hincl Htok with ⟨%r, Htok, Hback⟩
    imodintro
    iexists r
    iframe Htok
    iintro Htok
    imod Hback $$ Htok with Htok
    iapply Hreturn $$ Htok

theorem instantiated_borrow_lifetimes {n m : Nat}
    (signature : FunctionSignature n (LifetimeRef m)) (selected : Vector Lft m) :
    ((FunctionScheme.forLifetimes signature).instantiate selected).borrowLifetimes =
      signature.borrowLifetimes.map (LifetimeRef.resolve selected) := by
  have lifetime (arg : FunctionArgument (LifetimeRef m)) :
      (arg.mapLifetime (LifetimeRef.resolve selected)).lifetime =
        arg.lifetime.map (LifetimeRef.resolve selected) := by
    cases arg <;> rfl
  simp only [FunctionScheme.instantiate, FunctionSignature.borrowLifetimes, Vector.toList_map, List.filterMap_map,
    List.map_append, List.map_filterMap, Function.comp_def, lifetime, Option.toList_map]

theorem instantiated_result_rejects_mismatch {n m : Nat} {signature : FunctionSignature n (LifetimeRef m)}
    (selected : Vector Lft m) {p : Expr} {i j : Fin m} {ty : Layout}
    (result : signature.result = .unique (.bound i) ty) (different : selected[i] ≠ selected[j]) :
    ¬ Extract p (.whole ((FunctionScheme.forLifetimes signature).instantiate selected).result.contents)
      [(p, .whole (.unique selected[j] ty))] [] := by
  intro take
  simp only [FunctionScheme.instantiate, result, FunctionArgument.mapLifetime, LifetimeRef.resolve,
    FunctionArgument.contents] at take
  have member := extract_boxed_unique_mem take
  have same : selected[i] = selected[j] := by simpa using member
  exact different same

theorem call_external_sat {n : Nat} (signature : FunctionSignature n) (E : ExternalCtx) (L : LocalCtx)
    (borrowsLive : signature.borrowLifetimes ⊆ L.map Prod.fst) (fresh : Lft) :
    ExternalCtxSat (GF := GF) (callExternal E (L.map Prod.fst) fresh) L (signature.external fresh) := by
  have included : signature.external fresh ⊆ callExternal E (L.map Prod.fst) fresh := by
    intro edge mem
    obtain ⟨κ, member, rfl⟩ := List.mem_map.mp mem
    exact List.mem_append_left _ (List.mem_map_of_mem (borrowsLive member))
  intro q
  iintro _ !> HE
  iapply external_subset included $$ HE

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

private theorem typed_let_call {n : Nat} (E : ExternalCtx) {required : ExternalCtx} (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (p : Expr) (ps : List Expr) (length : n = ps.length)
    (scheme : FunctionScheme n) (x : scheme.Parameter) (out : String) (next : Expr)
    (closed : next.Closed [out]) (closedP : p.Closed [])
    (closedPs : ∀ path ∈ ps, path.Closed [])
    (known : .hasty p (Slot.function scheme).own ∈ T)
    (available : required ⊆ E)
    (alive : ∀ κ ∈ L.map Prod.fst, CallLifetime L κ required)
    (borrowsLive : (scheme.instantiate x).borrowLifetimes ⊆ L.map Prod.fst)
    (extract : TypeCtxExtractCtx E L (callPathInputs (scheme.instantiate x).interp ps) T rest) :
    (∀ r : Value, typedBody E L C (.hasty r.toExpr (Slot.whole (scheme.instantiate x).result.contents).own :: rest)
      (Expr.substBinder (.named out) r.toExpr next)) ⊢
      typedBody E L C T (Typing.letCall p ps (.named out) next) := by
  subst n
  rw [← packed_box_argument]
  exact type_letcall x E L C T rest p ps scheme.interp
    (.named out) next closed closedP closedPs known (fun κ mem => call_lifetime_interp E available (alive κ mem))
    (call_external_sat (scheme.instantiate x) E L borrowsLive) extract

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
    (ih : ∀ (D : ContCtx GF) (env' : Environment), env'.names.Perm (target.name :: scope) →
      ContinuationsInterp returnL ret env' (target :: K) D returnTy →
      (∀ a ∈ T, PathBound (target.name :: scope) a.1) →
      ⊢ typedBody E L D (Context.interp env' T) (env'.close next)) :
    ⊢ ∀ k : Value, typedBody E L (ownedEntry target.entryL target.slots k :: C) (Context.interp env T)
      (Expr.substBinder (.named target.name) k.toExpr (env.close next)) := by
  iintro %k
  have provides := continuations_bind matching target k (fun mem => fresh (names.mem_iff.mp mem))
  have typed := ih _ (env ++ [(target.name, k)]) (extended_names env target.name k names) provides
    (fun a mem => path_weaken (pathsBound a mem) (fun _ h => List.mem_cons_of_mem _ h))
  rw [interp_extend env target.name k T scope names pathsBound, close_extend] at typed
  exact typed

theorem body_typed_with_locals {ret returnL scope T e localCont L returnTy required} (derivation : Body ret returnL scope T e localCont L returnTy required)
    (E : ExternalCtx) (available : required ⊆ E) (C : ContCtx GF) (env : Environment) (names : env.names.Perm scope)
    (matching : ContinuationsInterp returnL ret env localCont C returnTy) (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    ⊢ typedBody E L C (Context.interp env T) (env.close e) := by
  induction derivation generalizing E env C with
  | @new ret returnL returnTy required L localCont scope T x n next fresh tail ih =>
    rw [close_let env _ _ _ (fresh_for_let env names fresh), close_new]
    iapply type_new E L C (Context.interp (GF := GF) env T) (.named x) (n : Int)
      (env.close next) (close_for_binder env x names (body_closed tail)) (Int.natCast_nonneg n)
    have width : (n : Int).toNat = n := Int.toNat_natCast n
    isimp only [width]
    exact typed_under_binder E L ret localCont C env scope x T (.whole (.uninit n)) next names matching pathsBound fresh rfl (ih E available C)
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
  | @delete ret returnL returnTy required L localCont scope T rest p ty next _ take tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]), close_delete]
    let rest' := Context.interp (GF := GF) env rest
    let place := env.close (.var p)
    have extract := extract_interp (GF := GF) E L env take
    change TypeCtxExtractHasty E L place (boxOwnership ty.width ty.own)
      (Context.interp (GF := GF) env T) rest' at extract
    iapply typed_body_tctx_incl E L C extract
    iapply type_delete E L C _ rest' ty.width ty.own (sized ty) place (env.close next)
      (scope_after env names (body_closed tail)) (.refl _)
    exact ih E available C env names matching (extract_rest_bound take pathsBound)
  | @sumUnit ret returnL returnTy required L localCont scope T rest p variants next tag bound lookup take tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]), close_sum_unit]
    let types := interpVariants (GF := GF) variants
    let sumTy := packedSum types
    let width := (Layout.sum variants).width
    let before := boxOwnership width (uninitOwnership (GF := GF) width)
    let after := boxOwnership width sumTy.own
    have sizeEq : sumTy.size = width := interp_width (.sum variants)
    have tagNat : (tag : Int).toNat = tag := Int.toNat_natCast tag
    have sumSized : OwnershipHasSize sumTy.own width := sized (.initialized (.sum variants))
    have write : ⊢ typedWrite E L before sumTy.size sumTy.own after := by
      rw [sizeEq]
      exact write_box E L width (uninitOwnership width) sumTy.own (uninit_ownership_has_size width) sumSized
    have takeDst : TypeCtxExtractHasty E L (env.close (.var p)) before
        (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest) :=
      tctx_incl_perm E L (take.map _)
    have lookup' : types[(tag : Int).toNat]? = some packedUnit := by
      rw [tagNat]
      exact interp_variant lookup
    iapply type_sum_unit E L C (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest)
      (tag : Int) types before after (env.close (.var p)) (env.close next)
      (scope_after env names (body_closed tail)) (Int.natCast_nonneg tag) sumTy rfl takeDst lookup' write
    exact ih E available C env names matching (scoped_with_head (.var bound)
      (scoped_remainder (input := [(.var p, .whole (.uninit width))]) take pathsBound))
  | @sumMove ret returnL returnTy required L localCont scope T rest dst src payload variants next tag dstBound srcBound lookup take tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]), close_sum_move]
    let types := interpVariants (GF := GF) variants
    let sumTy := packedSum types
    let width := (Layout.sum variants).width
    let payloadTy := payload.interp (GF := GF)
    let dstIn := boxOwnership width (uninitOwnership (GF := GF) width)
    let dstOut := boxOwnership width sumTy.own
    let srcIn := boxOwnership payload.width payloadTy.own
    let srcOut := boxOwnership payload.width (uninitOwnership (GF := GF) payload.width)
    have sizeEq : sumTy.size = width := interp_width (.sum variants)
    have payloadEq : payloadTy.size = payload.width := interp_width payload
    have tagNat : (tag : Int).toNat = tag := Int.toNat_natCast tag
    have sumSized : OwnershipHasSize sumTy.own width := sized (.initialized (.sum variants))
    have payloadSized : OwnershipHasSize payloadTy.own payload.width := sized (.initialized payload)
    have write : ⊢ typedWrite E L dstIn sumTy.size sumTy.own dstOut := by
      rw [sizeEq]
      exact write_box E L width (uninitOwnership width) sumTy.own (uninit_ownership_has_size width) sumSized
    have read := read_box_move E L payload.width payloadTy.own payloadSized
    have takeBoth : TypeCtxExtractCtx E L [.hasty (env.close (.var dst)) dstIn, .hasty (env.close (.var src)) srcIn]
        (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest) :=
      tctx_extract_ctx_perm E L (take.map _)
    have lookup' : types[(tag : Int).toNat]? = some payloadTy := by
      rw [tagNat]
      exact interp_variant lookup
    iapply type_sum_memcpy E L C (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest)
      (tag : Int) types payloadTy dstIn dstOut srcIn srcOut (env.close (.var dst)) (env.close (.var src))
      (env.close next) (payload.width : Int) (scope_after env names (body_closed tail))
      (Int.natCast_nonneg tag) sumTy rfl takeBoth lookup' write read (congrArg Int.ofNat payloadEq)
    exact ih E available C env names matching (scoped_with_head (.var dstBound) (scoped_with_head (.var srcBound)
      (scoped_remainder (input := [(.var dst, .whole (.uninit width)), (.var src, .whole (.initialized payload))]) take pathsBound)))
  | @move ret returnL returnTy required L localCont scope T rest dst src ty next dstBound srcBound take tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]), close_copy]
    let own := ty.own (GF := GF)
    let empty := boxOwnership ty.width (uninitOwnership (GF := GF) ty.width)
    let full := boxOwnership ty.width own
    iapply type_memcpy_extract E L C (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest)
      ty.width own empty full full empty (sized ty)
      (write_box E L ty.width (uninitOwnership ty.width) own (uninit_ownership_has_size ty.width) (sized ty))
      (read_box_move E L ty.width own (sized ty)) (ty.width : Int) rfl
      (env.close (.var dst)) (env.close (.var src)) (env.close next)
      (scope_after env names (body_closed tail)) (tctx_extract_ctx_perm E L (take.map _))
    exact ih E available C env names matching (scoped_with_head (.var dstBound) (scoped_with_head (.var srcBound)
      (scoped_remainder (input := [(.var dst, .whole (.uninit ty.width)), (.var src, .whole ty)]) take pathsBound)))
  | @caseOwn ret returnL returnTy required L localCont scope T rest p owner variants arms bound sum take length _ owning ih =>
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
      have branch := ih i payload e mode lookup arm E available C env names matching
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
  | @borrowBox ret returnL returnTy required L localCont scope T rest p ty κ e bound take _ ih =>
    iapply typed_body_tctx_incl E L C (borrow_box_interp E L env κ take)
    exact ih E available C env names matching (scoped_with_head bound
      (scoped_with_head bound (extract_rest_bound take pathsBound)))
  | @releaseUnique ret returnL returnTy required L localCont scope T rest p κ ty e take _ ih =>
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
  | @contContext ret returnL returnTy required L localCont targets scope T e incl _ ih =>
    obtain ⟨D, interpreted, included⟩ := continuation_context_interp matching incl
    iapply typed_body_cont_subset E L included
    exact ih E available D env names interpreted pathsBound
  | @lifetimeContext ret returnL returnTy required L U localCont scope T e incl _ ih =>
    iapply typed_body_lifetime_incl E incl C
    exact ih E available C env names matching pathsBound
  | @newLifetime ret returnL returnTy required L localCont scope T next parents tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]),
      close_closed env newLifetimeExpr (by rfl)]
    iapply type_newlft E L C (Context.interp env T) parents (env.close next)
      (scope_after env names (body_closed (tail static)))
    iintro %κ
    exact ih κ E available C env names matching pathsBound
  | @newLifetimeWithAtom ret returnL returnTy required L localCont scope T next parents tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]),
      close_closed env newLifetimeExpr (by rfl)]
    iapply type_newlft_with_atom E L C (Context.interp env T) parents (env.close next)
      (scope_after env names (body_closed (tail 1)))
    iintro %a
    exact ih a E available C env names matching pathsBound
  | @endLifetime ret returnL returnTy required L localCont scope T next κ parents tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]),
      close_closed env endLifetimeExpr (by rfl)]
    iapply type_endlft_unblock_entries E L C _ κ parents (env.close next)
      (scope_after env names (body_closed tail))
    isimp only [← unblock_context_interp κ env T]
    exact ih E available C env names matching (unblocked_paths κ pathsBound)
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
  | @letCont ret returnL returnTy required L entryL localCont n scope T label cont next params slots labelFresh distinct paramFresh contDeriv nextDeriv contIH nextIH =>
    rw [close_let_cont env label params.toList cont next names labelFresh paramFresh, ← Vector.toList_map]
    have closedParam := close_for_params env names (body_closed contDeriv)
    have closedCont : (env.close cont).Closed (Binder.names (.named label :: (params.map Binder.named).toList)) := by
      rw [Vector.toList_map, named_cont_binders]
      exact closed_weaken _ closedParam (fun _ mem => List.mem_cons_of_mem _ mem)
    iapply type_cont_norec E entryL L C (Context.interp env T) (ownedInputs slots) (.named label)
      (params.map Binder.named) (env.close cont) (env.close next) closedCont
      (close_for_binder env label names (body_closed nextDeriv)) $$ [] []
    · exact typed_continuation_tail E L C env ⟨label, entryL, n, slots⟩ T next names matching pathsBound labelFresh (nextIH E available)
    · iintro %k %args
      let bindings : Environment := (params.zip args).toList.reverse
      have fresh : ∀ p ∈ params.toList, p ∉ env.names :=
        fun p hp mem => paramFresh p hp (List.mem_cons_of_mem _ (names.mem_iff.mp mem))
      have typed := contIH E available C (env ++ bindings) (extended_argument_names env params args names)
        (continuations_extend matching bindings) (argument_paths params slots (fun p hp => List.mem_append_left _ hp))
      rw [argument_context_interp _ params slots args (close_parameter env params args distinct fresh)] at typed
      rw [← instantiate_continuation_norec env label params cont k args closedParam] at typed
      exact typed
  | @letContRec ret returnL returnTy required L entryL localCont n scope T label cont next params slots labelFresh distinct paramFresh contDeriv nextDeriv contIH nextIH =>
    rw [close_let_cont env label params.toList cont next names labelFresh paramFresh, ← Vector.toList_map]
    have closedCont : (env.close cont).Closed (Binder.names (.named label :: (params.map Binder.named).toList)) := by
      rw [Vector.toList_map, named_cont_binders]
      exact close_for_params env names (body_closed contDeriv)
    iapply type_cont E entryL L C (Context.interp env T) (ownedInputs slots) (.named label)
      (params.map Binder.named) (env.close cont) (env.close next) closedCont
      (close_for_binder env label names (body_closed nextDeriv)) $$ [] []
    · exact typed_continuation_tail E L C env ⟨label, entryL, n, slots⟩ T next names matching pathsBound labelFresh (nextIH E available)
    · iintro !> %k %args
      let bindings : Environment := (params.zip args).toList.reverse
      have argNames := extended_argument_names env params args names
      have selfFresh : label ∉ (env ++ bindings : Environment).names := by
        intro mem
        rcases List.mem_append.mp (argNames.mem_iff.mp mem) with param | outer
        · exact paramFresh label param List.mem_cons_self
        · exact labelFresh outer
      have provides := continuations_bind (continuations_extend matching bindings) ⟨label, entryL, n, slots⟩ k selfFresh
      have fresh : ∀ p ∈ params.toList, p ∉ env.names :=
        fun p hp mem => paramFresh p hp (List.mem_cons_of_mem _ (names.mem_iff.mp mem))
      have values (i : Nat) (hi : i < n) :
          (env ++ bindings ++ [(label, k)] : Environment).close (.var params[i]) = args[i].toExpr := by
        rw [close_extend, close_parameter env params args distinct fresh i hi, value_fixed]
      have typed := contIH E available (ownedEntry entryL slots k :: C) (env ++ bindings ++ [(label, k)])
        (extended_names (env ++ bindings) label k argNames) provides
        (argument_paths params slots (fun p hp => List.mem_cons_of_mem _ (List.mem_append_left _ hp)))
      rw [argument_context_interp _ params slots args values, ← instantiate_continuation env label params cont k args] at typed
      exact typed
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
    iapply typed_body_tctx_incl E entryL C extract
    exact typed_body_jump E C (ownedEntry entryL slots k) args present

  | @packUnique ret returnL returnTy required L localCont scope T rest dst src κ ty next
      dstBound _ take tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]), close_write]
    let contents := Contents.unique κ ty
    let own := contents.own (GF := GF)
    let before := boxOwnership 1 (uninitOwnership (GF := GF) 1)
    let after := boxOwnership 1 own
    let p := env.close (.var dst)
    let rhs := env.close (.var src)
    have extract : TypeCtxExtractCtx E L [.hasty p before, .hasty rhs own]
        (Context.interp (GF := GF) env T) (Context.interp env rest) :=
      tctx_extract_ctx_perm E L (take.map _)
    have access := write_box E L 1 (uninitOwnership 1) own (uninit_ownership_has_size 1) (sized contents)
    iapply type_seq E L C _ _ _ [.hasty p after] (.write .na1 p rhs) (env.close next)
      (scope_after env names (body_closed tail)) (type_assign_one_instr E L before own after access p rhs)
      extract
    exact ih E available C env names matching (scoped_with_head (.var dstBound)
      (scoped_remainder (input := [(.var dst, .whole (.uninit 1)), (.var src, .unique κ ty)]) take pathsBound))
  | @unpackUnique ret returnL returnTy required L localCont scope T rest p x κ ty next
      fresh bound take tail ih =>
    rw [close_let env _ _ _ (fresh_for_let env names fresh), close_read]
    let contents := Contents.unique κ ty
    let own := contents.own (GF := GF)
    let before := boxOwnership 1 own
    let after := boxOwnership 1 (uninitOwnership (GF := GF) 1)
    let place := env.close (.var p)
    let input : TypeCtx GF := [.hasty place before]
    let output : Value → TypeCtx GF := fun v => [.hasty place after, .hasty v.toExpr own]
    have exactInput := extract_interp (GF := GF) E L env take
    have extract : TypeCtxExtractCtx E L input (Context.interp (GF := GF) env T) (Context.interp env rest) :=
      exactInput
    have access := read_box_move E L 1 own (sized contents)
    iapply type_let E L C _ _ input output (.named x) (.read .na1 place) (env.close next)
      (close_for_binder env x names (body_closed tail))
      (type_deref_one_instr E L before own after (sized contents) access place) extract
    iintro %v
    let remains : OwnedDerivation.Context := (.var p, .whole (.uninit 1)) :: rest
    have frame := scoped_with_head (slot := .whole (.uninit 1)) (.var bound) (extract_rest_bound take pathsBound)
    have perm : (output v ++ Context.interp env rest).Perm
        (.hasty v.toExpr (Slot.unique κ ty).own :: Context.interp env remains) :=
      List.Perm.swap _ _ _
    iapply typed_body_tctx_incl E L C (tctx_incl_perm E L perm)
    have result := typed_under_binder E L ret localCont C env scope x remains (.unique κ ty)
      next names matching frame fresh rfl (ih E available C)
    iapply result $$ %v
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
  | @letCall ret returnL returnTy required L localCont n scope T rest fn out next scheme x args
      fresh labelFresh distinct fnBound bound known alive borrowsLive take tail ih =>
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
    rw [← call_paths_interp signature env args] at extract
    iapply typed_let_call E L C _ _ _ _ (by simp) scheme x out (env.close next)
      (close_for_binder env out names (body_closed tail)) closedP closedPs memFn available alive borrowsLive extract
    exact typed_under_binder E L ret localCont C env scope out rest (.whole signature.result.contents)
      next names matching (inputs_frame_bound take pathsBound) fresh rfl (ih E available C)
  | @forgetFunction ret returnL returnTy required L localCont n scope T rest p e scheme take tail ih =>
    have extract := extract_interp (GF := GF) E L env take
    iapply typed_body_tctx_incl E L C (tctx_incl_trans E L extract (tctx_drop_head E L _ _))
    exact ih E available C env names matching (extract_rest_bound take pathsBound)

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

end Interpretation

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
