module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Applications

/-! # Evaluation of the original and lowered assertions -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Proofs
open Core Elaboration Literals

variable (c : Test)

private theorem ordinary :
    c.q.pairs c.table (fun k v => c.pred k v = true) ↔ c.value .corrected = true := by
  cases c with | mk q _ _ _ _ =>
    cases q <;> simp [Quant.pairs, Test.value, Map.not_allPairs, Map.anyPair_holds]

private theorem entries :
    c.q.entries c.table (fun k v => c.pred k v = true) ↔ c.value .entrywise = true := by
  cases c with | mk q _ _ _ _ =>
    cases q <;> simp [Quant.entries, Test.table, Test.value, Map.all_two, Map.any_two]

variable {w : World} (i : Input w)
local notation "ε" => (Fin.elim0 : TyEnv 0)

private theorem source_sign {n d} {Γ : Ctx n d} (δ : TyEnv n) (ρ : @Env n d (types i.base) δ Γ)
    (b : Bool) (u : Term w.frag Γ .bool) :
    letI := types i.base
    (if b then i.L.neg u else u).eval i.model δ ρ = sign b (u.eval i.model δ ρ) := by
  let _ := types i.base
  cases b
  · rfl
  · apply Bool.eq_iff_iff.mpr
    exact (Sugar.eval_neg i.L δ ρ u).trans (by
      unfold sign; simp only [↓reduceIte]; erw [Bool.not_eq_true', Bool.not_eq_true])

theorem application_value (f : Definition i c.q) (x : Operands c i) :
    i.v (application c i f x) = c.result .corrected := by
  let _ := types i.base
  let δ := Native.assignment Native.instanceNB (types i.base)
  have op : i.v (operator c i f) = i.model sig f.symbol.sym δ :=
    eq_of_heq ((Ref.mk sig f.symbol.sym (args₂ .nat .bool)).eval_term operatorType _ _ _)
  have p : i.v (a := predTy .nat .bool) (.lam (.lam (polar i c.inverse (.var 0)))) = c.pred := by
    funext k v
    exact source_sign i ε (((Recursion.emptyEnv ε).push (a := .nat) k).push (a := .bool) v) _ (.var 0)
  unfold application Input.v Term.value
  erw [source_sign]
  apply congrArg (sign c.negative)
  change i.v (operator c i f) (i.v x.dk) (i.v x.dv) (i.v _) (i.v x.m) = c.value .corrected
  rw [op, p, x.law]
  exact Bool.eq_iff_iff.mpr ((f.law δ _ _ _ _).trans (ordinary c))

open Native
variable {D : TypeModel} (B : Tables instanceNB D) (isabelle : Bool)

private theorem numeral_value (n : Nat) : eval B (Native.numeral n) = n := by
  induction n with
  | zero => exact atom_eval B _ .zero
  | succ n h =>
    change eval B (atom instanceNB .suc) (eval B (Native.numeral n)) = _
    rw [h]; exact congrFun (atom_eval B _ .suc) n

private theorem write_value (k : Nat) (v : Bool) (m : Expr tab) :
    eval B (write isabelle k v m) = B.update k v (eval B m) := by
  cases isabelle <;> simp only [write, Bool.false_eq_true, ↓reduceIte, eval, Term.value, Term.eval, atom_eval, meaning]
  all_goals exact congrArg (fun z => B.update z v (eval B m)) (numeral_value B k)

private theorem signed_value {d} {Γ : Ctx 0 d} (ρ : @Env 0 d D ε Γ) (b : Bool) (u : Term (F instanceNB) Γ .bool) :
    letI := D
    (signed b u).eval (Native.model B) ε ρ = sign b (u.eval (Native.model B) ε ρ) := by
  cases b
  · rfl
  · exact congrFun (atom_eval B ρ .neg) _

theorem assertion_value (ok : Updates B) (r : Reading) :
    eval B (assertion c isabelle r) = c.result r := by
  let _ := D
  let m := write isabelle 36 c.first (write isabelle 16 c.second (atom instanceNB .empty))
  have hm : B.read (eval B m) = c.table := by
    unfold m
    have e : eval B (atom instanceNB .empty) = B.empty := atom_eval B _ .empty
    rw [write_value, write_value, e, ok.update, ok.update, ok.empty]; rfl
  have p : eval B (a := instanceNB.pred) (.lam (.lam (signed c.inverse (.var 0)))) = c.pred := by
    funext k v
    exact signed_value B (((Recursion.emptyEnv ε).push (a := .nat) k).push (a := .bool) v) _ (.var 0)
  unfold assertion eval Term.value
  erw [signed_value]
  apply congrArg (sign c.negative)
  change eval B (lower instanceNB isabelle r c.q) (eval B _) (eval B m) = c.value r
  rw [p]
  apply Bool.eq_iff_iff.mpr
  cases r
  · erw [entrywise, hm]; exact entries c
  · erw [corrected, hm]; exact ordinary c

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Proofs
