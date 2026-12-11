module

public import Silmaril.Logic.Lem.Core.Datatype.Operators.Defs
public import Silmaril.Logic.Lem.Core.Datatype.Thms
public import Silmaril.Logic.Lem.Core.Curried.Thms
public import Silmaril.Logic.Lem.Core.Thms

/-! # Specialization and computation of the generated datatype operators -/

@[expose] public section

namespace Silmaril.Logic.Lem.Core.Datatype.Decl

variable (D : Decl) {n d : Nat} (args : Fin D.params → Ty n) (b : Ty n) {Γ : Ctx n d}

@[simp] theorem ctorRef_type (i : D.Index) : (D.ctorRef args i).type = D.ctorTy args i := by
  simp only [Ref.type, ctorRef, ctorScheme, ctorTy, branchTy, Ty.subst_arrows, fields, children,
    self, Ty.subst, mappedArgs_eq]
  rfl

@[simp] theorem caseRef_type : (D.caseRef args b).type = D.caseTy args b := by
  simp only [Ref.type, caseRef, caseScheme, caseTy, branchTy, Ty.subst_arrows, fields, children,
    paramsUp, self, Ty.subst, mappedArgs_eq]
  rfl

@[simp] theorem foldRef_type : (D.foldRef args b).type = D.foldTy args b := by
  simp only [Ref.type, foldRef, foldScheme, foldTy, branchTy, Ty.subst_arrows, fields, children,
    paramsUp, self, Ty.subst, mappedArgs_eq]
  rfl

def ctorTerm (i : D.Index) : Term D.fragment Γ (D.ctorTy args i) :=
  (D.ctorRef args i).term (D.ctorRef_type args i)

def caseTerm : Term D.fragment Γ (D.caseTy args b) :=
  (D.caseRef args b).term (D.caseRef_type args b)

def foldTerm : Term D.fragment Γ (D.foldTy args b) :=
  (D.foldRef args b).term (D.foldRef_type args b)

namespace Realizes

variable {D : Decl} {I : TypeModel} (h : D.Realizes I)

/-- Evaluation at arbitrary monotype instances instantiates the shallow
operators. Heterogeneous equality accounts for substitution of the scheme. -/
theorem eval_ctorTerm (args : Fin D.params → Ty n) (i : D.Index) (δ : TyEnv n) (ρ : Env δ Γ) :
    HEq ((D.ctorTerm args i).eval h.model δ ρ)
      (h.ctorValue i (fun j => (args j).denote δ)) :=
  (D.ctorRef args i).eval_term (D.ctorRef_type args i) h.model δ ρ

theorem eval_caseTerm (args : Fin D.params → Ty n) (b : Ty n) (δ : TyEnv n) (ρ : Env δ Γ) :
    HEq ((D.caseTerm args b).eval h.model δ ρ)
      (h.caseValue (fun j => ((D.caseRef args b).args j).denote δ)) :=
  (D.caseRef args b).eval_term (D.caseRef_type args b) h.model δ ρ

theorem eval_foldTerm (args : Fin D.params → Ty n) (b : Ty n) (δ : TyEnv n) (ρ : Env δ Γ) :
    HEq ((D.foldTerm args b).eval h.model δ ρ)
      (h.foldValue (fun j => ((D.foldRef args b).args j).denote δ)) :=
  (D.foldRef args b).eval_term (D.foldRef_type args b) h.model δ ρ

@[simp] theorem unpack_pack {δ : TyEnv D.params} (t : D.Tree δ) : h.unpack (h.pack t) = t := by
  simp [pack, unpack]

@[simp] theorem pack_unpack {δ : TyEnv D.params} (x : (I.interpret D.head Fin.elim0 δ).carrier) :
    h.pack (h.unpack x) = x := by simp [pack, unpack]

theorem construct_eq (δ : TyEnv D.params) (i : D.Index) (p : D.Payload δ i)
    (xs : D.Child i → Val δ (D.self Ty.param)) :
    h.construct δ i p xs = h.pack (D.node i p (fun j => h.unpack (xs j))) := by
  unfold construct model ctorValue
  erw [Curried.uncurry_curry, Curried.uncurry_curry]
  rfl

theorem pack_node {δ : TyEnv D.params} (i : D.Index) (p : D.Payload δ i)
    (xs : D.Child i → D.Tree δ) :
    h.pack (D.node i p xs) = h.construct δ i p (fun j => h.pack (xs j)) := by
  erw [construct_eq]
  exact congrArg (fun ys => h.pack (D.node i p ys)) (funext fun j => (h.unpack_pack (xs j)).symm)

@[simp] theorem unpack_construct (δ : TyEnv D.params) (i : D.Index)
    (p : D.Payload δ i) (xs : D.Child i → Val δ (D.self Ty.param)) :
    h.unpack (δ := δ) (h.construct δ i p xs) = D.node i p (fun j => h.unpack (xs j)) := by
  erw [construct_eq, unpack_pack]

theorem construct_disjoint (δ : TyEnv D.params) {i j : D.Index} (hne : i ≠ j)
    (p : D.Payload δ i) (q : D.Payload δ j)
    (xs : D.Child i → Val δ (D.self Ty.param)) (ys : D.Child j → Val δ (D.self Ty.param)) :
    h.construct δ i p xs ≠ h.construct δ j q ys := by
  intro e
  have eq := congrArg (h.unpack (δ := δ)) e
  exact D.node_disjoint hne p q _ _ (by simpa only [unpack_construct] using eq)

theorem construct_inj (δ : TyEnv D.params) {i : D.Index} {p q : D.Payload δ i}
    {xs ys : D.Child i → Val δ (D.self Ty.param)}
    (e : h.construct δ i p xs = h.construct δ i q ys) : p = q ∧ xs = ys := by
  have eq := congrArg (h.unpack (δ := δ)) e
  simp only [unpack_construct, node_inj] at eq
  exact ⟨eq.1, funext fun j => (h.pack_unpack _).symm.trans
    ((congrArg h.pack (congrFun eq.2 j)).trans (h.pack_unpack _))⟩

/-- Induction over the values of the generated core constructors. -/
theorem inductionOn (δ : TyEnv D.params) (P : Val δ (D.self Ty.param) → Prop)
    (step : ∀ i p xs, (∀ j, P (xs j)) → P (h.construct δ i p xs))
    (x : Val δ (D.self Ty.param)) : P x := by
  rw [← h.pack_unpack x]
  refine D.inductionOn (fun t => P (h.pack t)) ?_ (h.unpack x)
  exact fun i p xs ih => (h.pack_node i p xs).symm ▸ step i p _ ih

variable (δ : TyEnv (D.params + 1))

theorem applyCase_eq (bs : Curried.Args δ (D.branchTy D.paramsUp (D.self D.paramsUp) (.param 0)))
    (x : Val δ (D.self D.paramsUp)) :
    h.applyCase δ bs x =
      D.cases (fun i p xs => runBranch δ _ bs i p (fun j => h.pack (xs j))) (h.unpack x) := by
  unfold applyCase model caseValue
  erw [Curried.uncurry_curry]
  rfl

theorem applyFold_eq (bs : Curried.Args δ (D.branchTy D.paramsUp (.param 0) (.param 0)))
    (x : Val δ (D.self D.paramsUp)) :
    h.applyFold δ bs x = D.fold (runBranch δ (.param 0) bs) (h.unpack x) := by
  unfold applyFold model foldValue
  erw [Curried.uncurry_curry]

variable (i : D.Index) (p : D.Payload (fun j => δ j.succ) i)
  (xs : D.Child i → Val δ (D.self D.paramsUp))

theorem case_construct (bs : Curried.Args δ (D.branchTy D.paramsUp (D.self D.paramsUp) (.param 0))) :
    h.applyCase δ bs (h.construct (fun j => δ j.succ) i p xs) = runBranch δ _ bs i p xs := by
  erw [applyCase_eq, construct_eq, unpack_pack, cases_node]
  exact congrArg (runBranch δ _ bs i p) (funext fun j => h.pack_unpack (xs j))

theorem fold_construct (bs : Curried.Args δ (D.branchTy D.paramsUp (.param 0) (.param 0))) :
    h.applyFold δ bs (h.construct (fun j => δ j.succ) i p xs) =
      runBranch δ (.param 0) bs i p (fun j => h.applyFold δ bs (xs j)) := by
  erw [applyFold_eq, construct_eq, unpack_pack, fold_node]
  simp only [applyFold_eq]

end Realizes

end Silmaril.Logic.Lem.Core.Datatype.Decl
