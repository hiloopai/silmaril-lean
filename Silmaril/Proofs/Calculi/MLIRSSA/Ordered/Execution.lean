module

public import Silmaril.Calculi.MLIRSSA.Ordered.Defs
public import Silmaril.SSA.Krishnaswami.Iter.SemSubst.Thms

public section

namespace Silmaril.MLIRSSA.Ordered.Proofs

section Switch

open SSA.Indexed

variable {S : SSA.Sig} (I : SSA.Interp S SSA.TypeModel.rel.{0}) {Γ : SSA.Ctx S} {C : S.Ty}

private theorem casesP {a b : S.Ty} (t : SSA.Tm S .pure Γ (.sum a b))
    (l : SSA.Tm S .pure (a :: Γ) C) (r : SSA.Tm S .pure (b :: Γ) C) (d : I.ctx Γ) :
    I.interpP (.case t l r) d = Sum.elim (fun x => I.interpP l (d, x))
      (fun y => I.interpP r (d, y)) (I.interpP t d) := by
  rw [SSA.Interp.interpP]
  rfl

private theorem weakened {A B : S.Ty} (k : SSA.Tm S .pure (A :: Γ) C)
    (d : I.ctx Γ) (b : I.ty B) (a : I.ty A) :
    I.interpP (k.wk₁ (C := B)) ((d, b), a) = I.interpP k (d, a) := by
  rw [SSA.Tm.wk₁, I.interpP_ren, I.ren_lift, I.ren_wk]
  rfl

private abbrev tag {n : Nat} (A : Fin n → S.Ty) (i : Fin n) (x : I.ty (A i)) : I.ty (sum.fold A) :=
  sum.tag (P := I.ty) Sum.inl Sum.inr A i x

private theorem nested (d : I.ctx Γ) :
    ∀ {n : Nat} (A : Fin n → S.Ty) (k : ∀ i, SSA.Tm S .pure (A i :: Γ) C)
      (i : Fin n) (x : I.ty (A i)),
      I.interpP (sum.pack (P := fun a => SSA.Tm S .pure (a :: Γ) C)
        (.abort (.var .z)) Iter.arms A k) (d, tag I A i x) = I.interpP (k i) (d, x)
  | 0, _, _, i, _ => Fin.elim0 i
  | 1, _, _, i, _ => by have := Fin.eq_zero i; subst i; rfl
  | _ + 2, A, k, i, x => by
    erw [Connective.pack, Iter.arms, casesP, SSA.Interp.interpP, I.var_z]
    revert x
    refine Fin.cases ?_ (fun j => ?_) i
    · intro x
      exact weakened I (k 0) d (tag I A 0 x) x
    · intro x
      exact (weakened I _ d (tag I A j.succ x) (tag I (fun l => A l.succ) j x)).trans
        (nested d (fun l => A l.succ) (fun l => k l.succ) j x)

private theorem select_eq {n : Nat} (d : I.ctx Γ) (A : Fin (n + 2) → S.Ty)
    (k : ∀ i, SSA.Tm S .pure (A i :: Γ) C) (v : SSA.Tm S .pure Γ (sum.fold A))
    (i : Fin (n + 2)) (x : I.ty (A i)) (h : I.interpP v d = tag I A i x) :
    I.interpP (Iter.cases A v k) d = I.interpP (k i) (d, x) := by
  erw [Iter.cases, Connective.switch, casesP, h]
  clear h
  revert x
  refine Fin.cases ?_ (fun j => ?_) i
  · intro x; rfl
  · intro x; exact nested I d (fun l => A l.succ) (fun l => k l.succ) j x

end Switch

open CategoryTheory
open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code Operands)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D)
  {g : Scope V} {a b : Row V} {Γ : SSA.Ctx (sig D)}

private theorem continue_eq (v : Program D g a Γ)
    (k : Program D (g ++ [a]) b (packet a :: frame g :: Γ))
    (d : (interpretation M).ctx Γ) (env : Env M g) (s : M.State)
    (f : EStateM M.Fault M.State (Data M a)) (t : Data M a → EStateM M.Fault M.State (Data M b))
    (hv : (interpretation M).interpP v (d, (env, s)) = encode (f s))
    (hk : ∀ r s', (interpretation M).interpP k
      (((d, (env, s)), (r, s')), (env.snoc r, s')) = encode (t r s')) :
    (interpretation M).interpP (continueWith v k) (d, (env, s)) = encode ((f >>= t) s) := by
  erw [continueWith, casesP, hv]
  change _ = encode (EStateM.bind f t s)
  unfold EStateM.bind
  cases f s with
  | error e s' =>
    erw [encode, Sum.elim_inl]
    repeat' erw [SSA.Interp.interpP]
    erw [SSA.Interp.var_z]
    rfl
  | ok r s' =>
    erw [encode, Sum.elim_inr]
    repeat' erw [SSA.Interp.interpP]
    erw [SSA.Interp.var_s, SSA.Interp.var_z, SSA.Interp.var_z]
    exact hk r s'

theorem compile_correct (c : Code D g b) (hc : Acyclic c)
    (d : (interpretation M).ctx Γ) (env : Env M g) (s : M.State) :
    (interpretation M).interpP (compile c hc (Γ := Γ)) (d, (env, s)) =
      encode (execute M c hc env s) := by
  induction c generalizing Γ s with
  | feedback => exact hc.elim
  | «yield» w =>
    erw [compile, execute]
    repeat' erw [SSA.Interp.interpP]
    erw [SSA.Interp.var_z]
    rfl
  | prim f w k ih =>
    rw [compile, execute]
    refine continue_eq M _ _ d env s _ _ ?_ (fun r s' => ih hc _ _ s')
    repeat' erw [SSA.Interp.interpP]
    erw [SSA.Interp.var_z]
    rfl
  | choose w arms k ha hk =>
    rw [compile, execute]
    cases hw : w.read .nil env with
    | cons i x =>
      refine continue_eq M _ _ d env s _ _ ?_ (fun r s' => hk hc.2 _ _ s')
      refine (select_eq (interpretation M) _ _ _ _ i.down ((x, .unit), s) ?_).trans
        (ha i.down (hc.1 i.down) _ _ s)
      repeat' erw [SSA.Interp.interpP]
      erw [SSA.Interp.var_z]
      change action M (.select w) (env, s) = _
      erw [action, hw]
      rfl

theorem of_straight (c : Code D g b) (h : c.StraightLine) : Acyclic c := by
  induction c with
  | «yield» => trivial
  | prim _ _ _ ih => exact ih h
  | choose | feedback => exact h.elim

theorem straight_eq (c : Code D g b) (h : c.StraightLine) (env : Env M g) :
    execute M c (of_straight c h) env = c.runStraightLine M.step h env := by
  induction c with
  | «yield» => rw [execute, Code.runStraightLine]
  | prim _ _ k ih =>
    rw [execute, Code.runStraightLine]
    exact congrArg _ (funext fun r => ih h (env.snoc r))
  | choose | feedback => exact h.elim

theorem encode_injective {ε σ α : Type} : Function.Injective (@encode ε σ α) := by
  intro x y h
  cases x <;> cases y <;> simp_all [encode]

theorem satisfaction (c d : Block D g b) :
    (interpretation M).interpP (lower c) = (interpretation M).interpP (lower d) ↔
      run M c = run M d := by
  constructor
  · intro h
    funext env s
    apply encode_injective
    change encode (execute M _ _ _ _) = encode (execute M _ _ _ _)
    rw [← compile_correct M c.val c.property (Γ := []) PUnit.unit,
      ← compile_correct M d.val d.property (Γ := []) PUnit.unit]
    exact congrArg (fun f : (interpretation M).ctx [frame g] ⟶ (interpretation M).ty (outcome b) =>
      f (PUnit.unit, (env, s))) h
  · intro h
    apply CategoryTheory.ConcreteCategory.hom_ext
    rintro ⟨u, env, s⟩
    erw [lower, lower, compile_correct, compile_correct]
    exact congrArg encode (congrFun (congrFun h env) s)

end Silmaril.MLIRSSA.Ordered.Proofs
