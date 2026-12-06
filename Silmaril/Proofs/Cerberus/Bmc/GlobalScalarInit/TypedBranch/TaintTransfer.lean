module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Inline.Transfer.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint

open Core CoreAdapter

private theorem putMap (t : Transfer) (e : Env) (s : Sym) (xs : Atoms) :
    put (t.env e) s (t.atoms xs) = t.env (put e s xs) := by
  funext k
  simp [put, Transfer.env]
  split <;> rfl

private theorem foldMap {α : Type} (t : Transfer) (e : Env) (ps : List α) (g g' : Env → α → Env)
    (h : ∀ p ∈ ps, ∀ e, g' (t.env e) p = t.env (g e p)) :
    ps.foldl g' (t.env e) = t.env (ps.foldl g e) := by
  induction ps generalizing e with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, h p (by simp)]
    exact ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem bindMapProof (t : Transfer) (e : Env) (xs : Atoms) (pat : Pattern Sym) :
    bind (t.env e) (t.atoms xs) pat = t.env (bind e xs pat) := by
  induction e, pat using bind.induct with
  | case1 => simp only [bind,putMap]
  | case2 => rw [bind,bind]
  | case3 e ann c ps ih =>
    simp only [bind]
    exact foldMap t e ps _ _ fun p hp env => ih env p hp

private theorem valuesMap {α : Type} (t : Transfer) (f f' : Env → α → Option Value)
    (h : ∀ e x, f' (t.env e) x = (f e x).map t.output) (e : Env) (xs : List α) :
    values f' (t.env e) xs = (values f e xs).map t.output := by
  let join := fun (g : Env → α → Option Value) (a : Value) x => do
    let b ← g a.env x
    return (⟨b.env,union a.atoms b.atoms⟩ : Value)
  have run : ∀ a : Value, xs.foldlM (join f') (t.output a) = (xs.foldlM (join f) a).map t.output := by
    induction xs with
    | nil => intro a; rfl
    | cons x xs ih =>
      intro a
      have eq : join f' (t.output a) x = (join f a x).map t.output := by
        simp only [join, Option.bind_eq_bind, Transfer.output, h]
        cases f a.env x with
        | none => rfl
        | some b => simp [Transfer.output, t.join]
      simp only [List.foldlM_cons, Option.bind_eq_bind, eq]
      cases join f a x with
      | none => rfl
      | some b => exact ih b
  simpa only [values, join, Transfer.output, t.empty] using (run ⟨e,[]⟩)

private theorem bindOpt (t : Transfer) (x : Option Value) (f f' : Value → Option Value)
    (h : ∀ a, f' (t.output a) = (f a).map t.output) :
    (x.map t.output).bind f' = (x.bind f).map t.output := by
  cases x with
  | none => rfl
  | some x => exact h x

theorem pureMapProof (t : Transfer) (expand : Path → TypedProfile.Pure → Option TypedProfile.Pure)
    (n : Nat) (p : Path) (e : Env) (pe : TypedProfile.Pure) :
    pureWith expand n p (t.env e) pe = (pureWith expand n p e pe).map t.output := by
  induction n generalizing p e pe with
  | zero => rfl
  | succ n ih =>
    rcases pe with ⟨ann,ty,node⟩
    cases node <;> simp only [pureWith]
    all_goals try rfl
    all_goals try
      first
      | exact ih _ _ _
      | exact valuesMap t _ _ (fun e (x,i) => ih _ e x) _ _
      | solve | simp [Transfer.output,t.empty]
    case sym x =>
      simp only [Transfer.env]
      cases e x.key <;> rfl
    case impl x => cases expand p (.mk ann ty (.impl x)) <;> simp [ih]
    case call name ps => cases expand p (.mk ann ty (.call name ps)) <;> simp [ih]
    case let_ pat rhs body =>
      simp only [Option.bind_eq_bind, ih]
      apply bindOpt
      intro a
      simp only [Transfer.output,bindMapProof,ih]
    case case_ x cs =>
      simp only [Option.bind_eq_bind, ih]
      apply bindOpt
      intro a
      dsimp only [Transfer.output]
      rw [foldMap t _ _ _ _ (fun _ _ e => bindMapProof t e _ _)]
      exact valuesMap t _ _ (fun e (x,i) => ih _ e x) _ _

theorem watchJoinProof (fromI toI : Nat) (xs ys : Atoms) :
    (if fromI ∈ union xs ys then [toI] else []) =
      union (if fromI ∈ xs then [toI] else []) (if fromI ∈ ys then [toI] else []) := by
  have mem : fromI ∈ union xs ys ↔ fromI ∈ xs ∨ fromI ∈ ys := by simp [union]
  simp only [mem]
  by_cases h₁ : fromI ∈ xs <;> by_cases h₂ : fromI ∈ ys <;>
    simp [h₁,h₂,union,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]

theorem literalPairProof (s : Scope) (exp : Path → Path → TypedProfile.Pure → Option TypedProfile.Pure)
    (n : Nat) (p : Path) (e : Env) (a b c pa : List Annot) (pat : Pattern Sym) (k : Int)
    (l r : Body) (x y : Output)
    (hl : walkWith s exp (n+2) (child (child p 0) 0) e l = some x)
    (hr : walkWith s exp (n+3) (child p 1) (bind x.env (union (union [] x.atoms) []) pat) r = some y) :
    let lit : Body := .mk c (.pure (.mk pa (.loaded .integer) (.val (.loaded (.specified (.integer k))))))
    walkWith s exp (n+4) p e (.mk a (.wseq pat (.mk b (.unseq [l,lit])) r)) =
      some ⟨y.env,y.atoms,append x.deps y.deps⟩ := by
  simp [walkWith,pureWith,gather,List.zipIdx_cons,List.foldlM_cons,hl,hr,append,noDeps]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint
