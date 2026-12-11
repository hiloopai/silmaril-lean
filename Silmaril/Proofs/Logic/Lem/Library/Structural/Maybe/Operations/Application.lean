module

public import Silmaril.Logic.Lem.Library.Structural.Maybe.Operations.Defs
public import Silmaril.Logic.Lem.Inference.Thms
import all Silmaril.Logic.Lem.Library.Structural.Source.Thms

/-! # Identifying the polymorphic instances and evaluating the two inferred bodies -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Maybe.Source.Operations.Proofs
open Core Shallow Structural.Source
set_option maxRecDepth 40000
variable {D : TypeModel} (h : (group old).Realizes D)

noncomputable section

def A : Ty 2 := .param 0
def B : Ty 2 := .param 1
def inp := nominal 1
def caseScheme : Scheme := ⟨2, .arr B (.arr (.arr A B) (.arr inp B))⟩
def optionTy : Ty 1 := (header old).self Datatype.Adapter.anchor 0
def nothingScheme : Scheme := ⟨1, optionTy⟩
def justScheme : Scheme := ⟨1, .arr (.param 0) optionTy⟩

structure Symbols (D : TypeModel) where
  F : Fragment
  M : @Model D F
  c : F.Const caseScheme
  n : F.Const nothingScheme
  j : F.Const justScheme

variable (k : Symbols D)
def mapBody : Inference.Expr k.F 1 :=
  .app (.app (.global k.c) (.global k.n))
    (.lam (.app (.global k.j) (.app (.var 1) (.var 0))))
def bindBody : Inference.Expr k.F 2 :=
  .app (.app (.app (.global k.c) (.global k.n)) (.var 0)) (.var 1)
def mapCtx := Ctx.push Fin.elim0 (.arr A B)
def bindCtx := (Ctx.push Fin.elim0 inp).push (.arr A resultTy)

def checkedMap := (Inference.check Fin.elim0 (.lam (mapBody k)) (.arr (.arr A B) (.arr inp resultTy))).get (by lem_rfl)
def checkedBind := (Inference.check Fin.elim0 (.lam (.lam (bindBody k))) (.arr inp (.arr (.arr A resultTy) resultTy))).get (by lem_rfl)
variable (δ : TyEnv 2)
def runMap := (checkedMap k).value k.M δ
def runBind := (checkedBind k).value k.M δ

def C : Ref k.F 2 := ⟨caseScheme, k.c, (Fin.cases A fun _ => resultTy)⟩
def N : Ref k.F 2 := ⟨nothingScheme, k.n, fun _ => B⟩
def J : Ref k.F 2 := ⟨justScheme, k.j, fun _ => B⟩

theorem c_ty : (C k).type = .arr resultTy (.arr (.arr A resultTy) (.arr inp resultTy)) :=
  show caseScheme.body.subst (Fin.cases A fun _ => resultTy) = _ from by decide +kernel
theorem n_ty : (N k).type = resultTy :=
  show nothingScheme.body.subst (fun _ => B) = _ from by decide +kernel
theorem j_ty : (J k).type = .arr B resultTy :=
  show justScheme.body.subst (fun _ => B) = _ from by decide +kernel

def mapTerm : Term k.F mapCtx (.arr inp resultTy) :=
  .app (.app ((C k).term (c_ty k)) ((N k).term (n_ty k)))
    (.lam (.app ((J k).term (j_ty k)) (.app (.var 1) (.var 0))))
def bindTerm : Term k.F bindCtx resultTy :=
  .app (.app (.app ((C k).term (c_ty k)) ((N k).term (n_ty k))) (.var 0)) (.var 1)

theorem unique {F : Fragment} {n d} {Γ : Ctx n d} {a : Ty n} {e : Inference.Expr F d}
    (t : Term F Γ a) (eq : Inference.forget t.erase = e) (ok : (Inference.check Γ e a).isSome) :
    (Inference.check Γ e a).get ok = t := by
  have un := ((Inference.check_isSome_iff _ _ _).mp ok).2
  exact Option.some.inj ((Option.some_get ok).trans ((Inference.check_eq_some_iff t).mpr ⟨eq, un⟩))

def nothingAt (ν : Fin 0 → Nat) (α : TyEnv 1) := reprAt h ν α none
def justAt (ν : Fin 0 → Nat) (α : TyEnv 1) (x : (α 0).carrier) := reprAt h ν α (some x)
def elimAt (α : TyEnv 1) (t : HOL.Pointed) :=
  fun (d : t.carrier) (f : (α 0).carrier → t.carrier) x => ((reprAt h sizes α).symm x).elim d f

abbrev anchor : Fin 0 → Nat := Datatype.Adapter.anchor

structure Laws : Prop where
  cases (δ : TyEnv 2) : k.M _ k.c δ = elimAt h (params D (k := 1) δ) (δ 1)
  nothing (α : TyEnv 1) : k.M _ k.n α = nothingAt h anchor α
  just (α : TyEnv 1) : k.M _ k.j α = justAt h anchor α

theorem aligned (δ : TyEnv 2) : (fun _ : Fin 1 => δ 1) = resultParams D δ := by
  funext i; have := Fin.eq_zero i; subst i; rfl

variable (law : Laws h k) (δ : TyEnv 2) {d} {Γ : Ctx 2 d} (ρ : @Env _ _ D δ Γ)
include law in
theorem n_eval : ((N k).term (n_ty k)).eval k.M δ ρ = resultRep h δ none := by
  apply eq_of_heq
  refine ((N k).eval_term (n_ty k) k.M δ ρ).trans ?_
  change HEq (k.M _ k.n (fun _ => δ 1)) (nothingAt h sizes (resultParams D δ))
  refine (heq_of_eq (law.nothing (fun _ => δ 1))).trans ?_
  have t (a b : Fin 0 → Nat) (x y : TyEnv 1) (eq : x = y) : HEq (nothingAt h a x) (nothingAt h b y) := by
    cases eq; rw [show a = b from Subsingleton.elim _ _]
  exact t _ _ _ _ (aligned (D := D) δ)
include law in
theorem j_eval : ((J k).term (j_ty k)).eval k.M δ ρ = fun x => resultRep h δ (some x) := by
  apply eq_of_heq
  refine ((J k).eval_term (j_ty k) k.M δ ρ).trans ?_
  change HEq (k.M _ k.j (fun _ => δ 1)) (justAt h sizes (resultParams D δ))
  refine (heq_of_eq (law.just (fun _ => δ 1))).trans ?_
  have t (a b : Fin 0 → Nat) (x y : TyEnv 1) (eq : x = y) : HEq (justAt h a x) (justAt h b y) := by
    cases eq; rw [show a = b from Subsingleton.elim _ _]
  exact t _ _ _ _ (aligned (D := D) δ)

def instEnv (D : TypeModel) (δ : TyEnv 2) : TyEnv 2 :=
  fun i => @Ty.denote _ D δ (Fin.cases (motive := fun _ => Ty 2) A (fun _ => resultTy) i)

include law in
theorem c_eval : ((C k).term (c_ty k)).eval k.M δ ρ = elimAt h (params D (k := 1) δ) (@Ty.denote _ D δ resultTy) := by
  apply eq_of_heq
  refine ((C k).eval_term (c_ty k) k.M δ ρ).trans ?_
  change HEq (k.M _ k.c (instEnv D δ)) _
  have e : params D (k := 1) (instEnv D δ) = params D (k := 1) δ := by
    funext i; have := Fin.eq_zero i; subst i; rfl
  refine (heq_of_eq (law.cases (instEnv D δ))).trans ?_
  have t (x y : TyEnv 1) (eq : x = y) (B : HOL.Pointed) : HEq (elimAt h x B) (elimAt h y B) := by cases eq; rfl
  exact t _ _ e _

theorem map_code : checkedMap k = .lam (mapTerm k) :=
  unique _ (by simp only [mapTerm, mapCtx, Term.erase, Ref.erase_term, Inference.forget]; rfl) _
theorem bind_code : checkedBind k = .lam (.lam (bindTerm k)) :=
  unique _ (by simp only [bindTerm, bindCtx, Term.erase, Ref.erase_term, Inference.forget]; rfl) _

variable (law : Laws h k) (δ : TyEnv 2)
include law
theorem map_eval (f : (δ 0).carrier → (δ 1).carrier) (x : Option (δ 0).carrier) :
    runMap k δ f (rep h (k := 1) δ x) = resultRep h δ (x.map f) := by
  simp only [runMap, map_code, mapTerm, mapCtx, Term.value, Term.eval, n_eval h k law, j_eval h k law, c_eval h k law]
  change ((rep h (k := 1) δ).symm (rep h (k := 1) δ x)).elim (resultRep h δ none)
    (fun y => resultRep h δ (some (f y))) = _
  rw [Equiv.symm_apply_apply]; cases x <;> rfl

theorem bind_eval (f : (δ 0).carrier → Option (δ 1).carrier) (x : Option (δ 0).carrier) :
    runBind k δ (rep h (k := 1) δ x) (fun y => resultRep h δ (f y)) = resultRep h δ (x.bind f) := by
  simp only [runBind, bind_code, bindTerm, bindCtx, Term.value, Term.eval, n_eval h k law, c_eval h k law]
  change ((rep h (k := 1) δ).symm (rep h (k := 1) δ x)).elim (resultRep h δ none)
    (fun y => resultRep h δ (f y)) = _
  rw [Equiv.symm_apply_apply]; cases x <;> rfl

end
end Silmaril.Logic.Lem.Library.Structural.Maybe.Source.Operations.Proofs
