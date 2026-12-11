module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Defs

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Proofs
open Core Indreln.Binders
open Classes (Requirement Backend)

variable {n k d : Nat} {F : Fragment} {T : TypeModel}

public theorem exact_of_requirements {Γ : Ctx n d} {a : Ty n} (B : Backend F) (t : Term (Classes.source F) Γ a)
    {qs : Needs n} (h : B.requirements t = some qs) : Exact B.data B.instances t qs := by
  intro m Δ r b
  rw [← B.requirements_exact t h r b, Option.isSome_iff_exists]
  exact exists_congr fun _ => (B.translate_iff (B.requirements_decided t h)).symm

variable (S : Signature n k) (qs : Needs n) (ps : Fin k → Prefix n) (cover : ∀ i, qs ⊆ (ps i).needs)

private theorem function_eval (i : Fin k) (W : @Model T (worker S qs).fragment) (δ : TyEnv n)
    {Γ : Ctx n d} (ρ : Env δ Γ) (ds : Env δ (domains qs)) :
    Curried.uncurry δ (domains qs) (ctx S i) ((function S i qs).eval W δ ρ) ds =
      localValues S qs ((worker S qs).table W δ) ds i := by
  cases qs <;> unfold function <;> erw [Signature.eval_function] <;> rfl

public theorem forward (W : @Model T (worker S qs).fragment) (δ : TyEnv n) (i : Fin k)
    (ds : Env δ (ps i).domains) :
    Curried.uncurry δ (ps i).domains (ctx S i) (publish S qs ps cover W _ (.fn i) δ) ds =
      localValues S qs ((worker S qs).table W δ) ((projection (ps i) (cover i)).pull ds) i := by
  let v := projection (ps i) (cover i)
  let ρ := extend (emptyEnv δ) ds
  have send : (fun j => (rename (inner Fin.elim0 (ps i).domains) (v.var j)).eval W δ ρ) = v.pull ds := by
    funext j
    erw [eval_rename, pull_inner]
    exact eval_rename W δ (.var j) v ds
  unfold publish wrapper Term.value
  erw [Classes.eval_abstractArgs, Term.eval_apps, send, function_eval]

public theorem targets {G : Fragment} (a : Family.Instances G (exports S ps))
    (u : Bodies F (worker S qs)) (M : @Model T F) (W : Model (worker S qs).fragment)
    (V : Model G) :
    ClosedTargets (sides S qs ps cover a u) ((M.sum W).sum V) ↔
      solutions u ⟨T, M⟩ W ∧ Family.table a V = (exports S ps).table (publish S qs ps cover W) := by
  let N := (M.sum W).sum V
  have left (i δ) : (sides S qs ps cover a u (.inl i)).1.value N δ = (sides S qs ps cover a u (.inl i)).2.value N δ ↔
      (Mutual.sides u i).1.value (M.sum W) δ = (Mutual.sides u i).2.value (M.sum W) δ := by
    unfold sides Term.value
    erw [Term.eval_map Hom.left N, Term.eval_map Hom.left N]; rfl
  have right (i δ) : (sides S qs ps cover a u (.inr i)).1.value N δ = (sides S qs ps cover a u (.inr i)).2.value N δ ↔
      env (Family.table a V δ) i = env ((exports S ps).table (publish S qs ps cover W) δ) i := by
    unfold sides Term.value
    erw [Term.eval_map, Term.eval_map]; rfl
  have worker_targets := (closedTargets_iff (Mutual.sides u) (M.sum W)).symm.trans (Mutual.targets_iff u (M.sum W))
  rw [closedTargets_iff]
  constructor
  · intro h
    refine ⟨worker_targets.mp (fun i δ => (left i δ).mp (h (.inl i) δ)), ?_⟩
    funext δ ⟨i, x⟩
    exact congrFun ((right i δ).mp (h (.inr i) δ)) x
  · rintro ⟨hw, hv⟩ (i|i) δ
    · exact (left i δ).mpr (worker_targets.mpr hw i δ)
    · exact (right i δ).mpr (by rw [hv])

public theorem present (p : Requirement n) : (places qs p).isSome ↔ p ∈ qs := by
  cases qs with
  | nil => simp [places]
  | cons h t =>
    simp only [places, Prefix.bindings, Prefix.needs]
    rw [← List.idxOf_lt_length_iff]; split
    · exact ⟨fun _ => by assumption, fun _ => rfl⟩
    · simp_all

public theorem projection_values {δ : TyEnv n} (p : Prefix n) (h : qs ⊆ p.needs)
    (ds : @Env _ _ T δ p.domains) (r : Requirement n) (hr : r ∈ qs) :
    (places qs).values ((projection p h).pull ds) r = p.bindings.values ds r := by
  rw [← Classes.Bindings.values_rename]
  unfold Classes.Bindings.values
  congr 1
  cases qs with
  | nil => cases hr
  | cons x xs =>
    have a := List.idxOf_lt_length_iff.mpr hr
    have b := List.idxOf_lt_length_iff.mpr (h hr)
    simp only [Classes.Bindings.rename, places, Prefix.bindings, Prefix.needs, a, b,
      dite_true, Option.map_some, projection, List.get_eq_getElem, List.getElem_idxOf]

variable {δ : TyEnv n} {M : @Model T F} {xs ys : Classes.Values T δ}
    (ext : ∀ p v, xs p = some v → ys p = some v)
include ext

private theorem interpret {g : Classes.Goal n} (e : Classes.Evidence F g) {v}
    (h : e.interpret M δ xs = some v) : e.interpret M δ ys = some v := by
  induction e with
  | need p => exact ext p v h
  | use r σ eq cs ih =>
    obtain ⟨ds, hd, hv⟩ := Option.bind_eq_some_iff.mp h
    refine Option.bind_eq_some_iff.mpr ⟨ds, (Classes.collect_eq_some_iff _ _).mpr ?_, hv⟩
    exact fun i => ih i ((Classes.collect_eq_some_iff _ _).mp hd i)

public theorem weaken {rs : List (Classes.Entry F)} {Γ : Ctx n d} {a : Ty n} {u : Term (Classes.source F) Γ a}
    {ρ v} (h : Classes.Denotes M rs δ xs u ρ v) : Classes.Denotes M rs δ ys u ρ v := by
  induction u with
  | var | bool => exact h
  | global r =>
    cases r
    obtain ⟨ds, hs, eq⟩ := h
    refine ⟨ds, fun i => ?_, eq⟩
    obtain ⟨p, hp, he⟩ := hs i
    exact ⟨p, hp, interpret ext p he⟩
  | lam _ ih => exact fun x => ih (h x)
  | app _ _ hf hx =>
    obtain ⟨f, x, e, g, eq⟩ := h
    exact ⟨f, x, hf e, hx g, eq⟩

omit ext in
public theorem direct_iff (caller callee : Prefix n) (b : Ty n) (c : F.Const (callee.scheme b).lower)
    (rs : List (Classes.Entry F)) (ds : Env δ caller.domains) :
    (∃ v, Classes.Denotes M rs δ (caller.bindings.values ds)
      (.global (⟨_, .qualified (callee.scheme b) c, Ty.param⟩ : Ref (Classes.source F) n)) (emptyEnv δ) v) ↔
      callee.needs ⊆ caller.needs := by
  have key (p : Requirement n) : (caller.bindings.values ds p).isSome ↔ p ∈ caller.needs := by
    rw [Classes.Bindings.values, Option.isSome_map]
    exact present caller.needs p
  constructor
  · rintro ⟨_, _, h, _⟩ p hp
    obtain ⟨j, rfl⟩ := List.get_of_mem hp
    obtain ⟨e, he, hv⟩ := h j
    have eq := he.unique (.need (callee.needs.get j))
    rw [eq] at hv
    exact (key _).mp (Option.isSome_of_eq_some hv)
  · intro h
    let get := fun j => (caller.bindings.values ds (callee.needs.get j)).get
      ((key _).mpr (h (List.get_mem callee.needs j)))
    exact ⟨_, get, fun j => ⟨.need (callee.needs.get j), .need _, (Option.some_get _).symm⟩, rfl⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Proofs
