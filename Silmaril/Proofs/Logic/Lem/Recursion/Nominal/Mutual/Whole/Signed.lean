module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Signed

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Signed.Proofs
open Core Elaboration Reconstruction.Expression

variable {a : Family} {i : a.Id} {s : Scope} {bs : List (Surface.Binding Surface.Expr)}
    (m : Member a i s bs) {I : TypeModel} {F : Fragment} {get : Lookup F} {X : Forms []}
open Ranked.Accumulator (grouped)

private theorem lift (e : Surface.ExprNode) :
    (∃ z : Input m (get := get) (X := X) (grouped e), Reads m z) →
    ∃ z : Input m (get := get) (X := X) e, Reads m z := by
  fun_induction grouped e
  · intro h
    obtain ⟨z, v⟩ := ‹_ → _› h
    exact ⟨.paren z, v⟩
  · intro h
    obtain ⟨z, v⟩ := ‹_ → _› h
    exact ⟨.block z, v⟩
  · exact id

theorem scrutinee (e : Surface.Expr) (var : Traversal.localName e = some m.form.input.name.val) :
    ∃ z : Input m (get := get) (X := X) e.val, Reads m z := by
  apply lift m
  unfold Traversal.localName at var
  split at var
  next x eq =>
    rw [eq]
    have name := Option.some.inj var
    refine ⟨.var (i := 0) rfl (by simp [name, locals, List.finIdxOf?_cons]), ?_⟩
    intro _ M δ H ρ
    exact Tree.denote.eq_2 ..
  next => contradiction

variable (δ : TyEnv 0) (f : a.Table (I := I) δ) (x : Val δ (a.self i)) (vs : a.Args (I := I) δ)

private theorem read_env (b : Param a) :
    atParam m δ (env m δ f x vs) b = value δ f vs b := by
  unfold atParam
  exact eq_of_heq ((cast_heq ..).trans (congr_arg_heq (value δ f vs) (List.getElem_idxOf _)))

private theorem functions_env : functions m δ (env m δ f x vs) = f := by
  funext k y zs
  rw [functions, read_env]
  exact congrFun (Curried.uncurry_curry δ a.pre.get ((a.self k).arr (a.out k)) (fun ps t => f k t ps) zs) y

private theorem arguments_env : arguments m δ (env m δ f x vs) = vs := by
  funext j
  exact read_env m δ f x vs (.inr j)

theorem evaluate (e : Surface.Expr) (var : Traversal.localName e = some m.form.input.name.val)
    (z : Input m (get := get) (X := X) e.val) (valid : Reads m z) (ts : Arms m (get := get) (X := X))
    (M : @Model I F) (H : Handler X (Site.Value δ)) (h : a.G.Realizes I)
    (c : a.G.Tag i) (xs : Inputs (I := I) δ a i c) :
    let y := h.make Fin.elim0 δ i c xs
    (assemble m e var z ts).denote (ps := []) M δ (Handler.sum (meaning m h δ) H) (env m δ f y vs) =
      (ts c).denote (ps := []) M δ H (Written.env (m.env c) δ f y xs vs) := by
  dsimp only [assemble, Tree.denote, Handler.sum, meaning, Fin.cons_zero]
  erw [Fin.cons_zero, valid]
  simp only [functions_env, arguments_env]
  erw [h.out_make]
  erw [Fin.cons_succ, Tree.denote_mapForms]
  rfl

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Signed.Proofs
