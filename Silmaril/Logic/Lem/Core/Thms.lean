module

public import Silmaril.Logic.Lem.Core.Defs
import Silmaril.Proofs.Logic.Lem.Core.Recovery
import Silmaril.Proofs.Logic.Lem.Core.Translation

/-! # Exact recovery and interpretation under a change of fragment -/

public section

namespace Silmaril.Logic.Lem.Core

variable {F G H : Fragment} {n d : Nat} {Γ : Ctx n d} {a b : Ty n} {l : Linked F n d}

@[simp] theorem Ty.subst_id (a : Ty n) : a.subst Ty.param = a := by
  induction a <;> simp only [Ty.subst, mappedArgs_eq, *]

theorem Ty.subst_comp {m k : Nat} (a : Ty m) (σ : Fin m → Ty n) (τ : Fin n → Ty k) :
    (a.subst σ).subst τ = a.subst (fun i => (σ i).subst τ) := by
  induction a <;> simp only [Ty.subst, mappedArgs_eq, *]

/-- Substitution acts pointwise, even when the index is abstract. -/
theorem Ty.subst_named {m : Nat} (c : TypeCtor) (ν : Fin c.numArity → Nat)
    (args : Fin c.arity → Ty m) (σ : Fin m → Ty n) :
    (Ty.named c ν args).subst σ = Ty.named c ν (fun i => (args i).subst σ) := by
  rw [Ty.subst, mappedArgs_eq]

/-- Every slot counts, including parameters ignored by an implementation. -/
theorem Ty.named_eq_iff (c : TypeCtor) (xs ys : Fin c.numArity → Nat)
    (as bs : Fin c.arity → Ty n) :
    Ty.named c xs as = Ty.named c ys bs ↔ xs = ys ∧ as = bs := by
  simp only [Ty.named.injEq, heq_eq_eq, true_and]

theorem Ty.specialize_subst {k l : Nat} (c : TypeCtor) (sizes : Fin c.numArity → NumExpr k)
    (σ : Fin k → NumExpr l) (ν : Fin l → Nat) (args : Fin c.arity → Ty n) :
    Ty.specialize c (fun i => (sizes i).subst σ) ν args =
      Ty.specialize c sizes (fun i => (σ i).eval ν) args := by
  simp only [Ty.specialize, NumExpr.eval_subst]

theorem Term.erase_typed (t : Term F Γ a) : HasType F Γ t.erase a :=
  Proofs.erase_typed t

theorem HasType.exists_term (h : HasType F Γ l a) : ∃ t : Term F Γ a, t.erase = l :=
  Proofs.exists_term h

@[simp] theorem Term.infer_erase (t : Term F Γ a) : t.erase.infer Γ = some ⟨a, t⟩ :=
  Proofs.infer_erase t

theorem Linked.infer_eq_some_iff (t : Term F Γ a) :
    l.infer Γ = some ⟨a, t⟩ ↔ t.erase = l :=
  ⟨Proofs.erase_infer l, fun h => h ▸ t.infer_erase⟩

/-- Soundness and completeness against the independent typing rules. -/
theorem hasType_iff_infer : HasType F Γ l a ↔ ∃ t : Term F Γ a, l.infer Γ = some ⟨a, t⟩ := by
  simp only [Linked.infer_eq_some_iff]
  exact ⟨HasType.exists_term, fun ⟨t, h⟩ => h ▸ t.erase_typed⟩

theorem Linked.check_eq_some_iff (t : Term F Γ a) :
    l.check Γ a = some t ↔ t.erase = l :=
  Proofs.check_eq_some_iff l t

theorem check_isSome_iff : (l.check Γ a).isSome ↔ HasType F Γ l a := by
  simp only [Option.isSome_iff_exists, Linked.check_eq_some_iff,
    hasType_iff_infer, Linked.infer_eq_some_iff]

/-- Executable recovery from declarative typing, without choosing a witness. -/
@[expose] def HasType.recover (h : HasType F Γ l a) : Term F Γ a :=
  (l.check Γ a).get (check_isSome_iff.mpr h)

@[simp] theorem HasType.erase_recover (h : HasType F Γ l a) : h.recover.erase = l :=
  (Linked.check_eq_some_iff h.recover).mp (Option.some_get _).symm

theorem HasType.unique (ha : HasType F Γ l a) (hb : HasType F Γ l b) : a = b := by
  obtain ⟨_, h⟩ := hasType_iff_infer.mp ha
  obtain ⟨_, k⟩ := hasType_iff_infer.mp hb
  exact congrArg Sigma.fst (Option.some.inj (h.symm.trans k))

theorem Term.erase_injective {t u : Term F Γ a} (h : t.erase = u.erase) : t = u := by
  have e := congrArg (Linked.infer Γ) h
  simpa using e

@[simp] theorem Term.recover_erase (t : Term F Γ a) : t.erase_typed.recover = t :=
  Term.erase_injective t.erase_typed.erase_recover

@[simp] theorem Term.map_id (t : Term F Γ a) : t.map (Hom.id F) = t :=
  Proofs.map_id t

theorem Term.map_comp (f : Hom F G) (g : Hom G H) (t : Term F Γ a) :
    t.map (f.comp g) = (t.map f).map g :=
  Proofs.map_comp f g t

@[simp] theorem Term.erase_map (f : Hom F G) (t : Term F Γ a) :
    (t.map f).erase = t.erase.map f :=
  Proofs.erase_map f t

theorem HasType.map (f : Hom F G) (h : HasType F Γ l a) : HasType G Γ (l.map f) a := by
  obtain ⟨t, rfl⟩ := h.exists_term
  rw [← t.erase_map f]
  exact (t.map f).erase_typed

/-- Scheme-preserving maps also reflect typing, even when they identify constants. -/
theorem hasType_map_iff (f : Hom F G) : HasType G Γ (l.map f) a ↔ HasType F Γ l a :=
  ⟨Proofs.typed_of_map f l, HasType.map f⟩

@[simp] theorem HasType.recover_map (f : Hom F G) (h : HasType F Γ l a) :
    (h.map f).recover = h.recover.map f := by
  apply Term.erase_injective
  simp only [HasType.erase_recover, Term.erase_map]

theorem Linked.map_injective (f : Hom F G) (hf : ∀ s, Function.Injective (f s)) :
    Function.Injective (Linked.map (n := n) (d := d) f) :=
  Proofs.linked_map_injective f hf

theorem Term.map_injective (f : Hom F G) (hf : ∀ s, Function.Injective (f s)) :
    Function.Injective (Term.map (Γ := Γ) (a := a) f) := by
  intro t u h
  refine Term.erase_injective (Linked.map_injective f hf ?_)
  simpa only [Term.erase_map] using congrArg Term.erase h

@[simp] theorem Ref.erase_term (r : Ref F n) (h : r.type = a) :
    (r.term (Γ := Γ) h).erase = .global r := by cases h; rfl

variable [TypeModel]

/-- Instantiation transports a value between equal carriers. -/
theorem Ref.eval_term (r : Ref F n) (h : r.type = a) (M : Model F)
    (δ : TyEnv n) (ρ : Env δ Γ) :
    HEq ((r.term h).eval M δ ρ) (M _ r.sym (fun i => (r.args i).denote δ)) := by
  cases h
  exact cast_heq _ _

theorem Term.eval_map (f : Hom F G) (M : Model G) (δ : TyEnv n) (t : Term F Γ a) (ρ : Env δ Γ) :
    (t.map f).eval M δ ρ = t.eval (M.reduct f) δ ρ :=
  Proofs.eval_map f M δ t ρ

@[simp] theorem Term.eval_left (M : Model F) (N : Model G) (δ : TyEnv n)
    (t : Term F Γ a) (ρ : Env δ Γ) :
    (t.map Hom.left).eval (M.sum N) δ ρ = t.eval M δ ρ :=
  t.eval_map Hom.left (M.sum N) δ ρ

@[simp] theorem Term.eval_right (M : Model F) (N : Model G) (δ : TyEnv n)
    (t : Term G Γ a) (ρ : Env δ Γ) :
    (t.map Hom.right).eval (M.sum N) δ ρ = t.eval N δ ρ :=
  t.eval_map Hom.right (M.sum N) δ ρ

@[simp] theorem Term.eval_letIn (M : Model F) (δ : TyEnv n)
    (rhs : Term F Γ a) (body : Term F (Γ.push a) b) (ρ : Env δ Γ) :
    (rhs.letIn body).eval M δ ρ = body.eval M δ (ρ.push (rhs.eval M δ ρ)) := rfl

/-- A target implementation on the same carriers need only agree on each
primitive at every assignment. Higher-order terms then agree as well. -/
theorem Term.eval_map_of_agree (f : Hom F G) (M : Model F) (N : Model G)
    (agree : ∀ s c δ, N s (f s c) δ = M s c δ) (δ : TyEnv n)
    (t : Term F Γ a) (ρ : Env δ Γ) :
    (t.map f).eval N δ ρ = t.eval M δ ρ := by
  have e : N.reduct f = M := funext fun s => funext fun c => funext (agree s c)
  rw [Term.eval_map, e]

@[simp] theorem Definitions.reduct_left (defs : Definitions F G) (M : Model F) :
    (defs.extend M).reduct Hom.left = M := rfl

@[simp] theorem Definitions.reduct_right (defs : Definitions F G) (M : Model F) :
    (defs.extend M).reduct Hom.right = defs.model M := rfl

end Silmaril.Logic.Lem.Core
