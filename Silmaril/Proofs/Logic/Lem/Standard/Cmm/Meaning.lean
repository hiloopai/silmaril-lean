module

public import Silmaril.Logic.Lem.Standard.Cmm.Laws
import Silmaril.Logic.Lem.Sugar.Sets.Thms
import Silmaril.Logic.Lem.Sugar.Operators.Thms

public section
namespace Silmaril.Logic.Lem.Standard.Cmm.Proofs
open Core Elaboration Directives.Cmm
open Library.Collections.Client

variable {w : World} {d : Nat} {Γ : Ctx 1 d}
    (i : Inputs w.frame) (u : Sets w) (δ : TyEnv 1) (ρ : @Env _ _ w.types δ Γ)
    (h : Library.Collections.Carriers w.types) (ops : Operations w h)

theorem symbol_value {o} (v : Schemas.Symbol w o) {f : o.Value w.types}
    (ok : Library.Collections.Realized o f w.frame) (σ : TyEnv o.profile.plain.arity) :
    w.runtime _ v.sym σ = Library.Collections.lift o f σ := by
  obtain ⟨_, c, found, law⟩ := ok
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (v.named.symm.trans found))).2
  exact law σ

theorem inst_eval {o} {k} {Δ : Ctx o.profile.plain.arity k} (v : Schemas.Symbol w o)
    (σ : TyEnv o.profile.plain.arity) (env : @Env _ _ w.types σ Δ) :
    letI := w.types
    (Schemas.inst v).eval w.runtime σ env = w.runtime _ v.sym σ :=
  letI := w.types
  eq_of_heq (Ref.eval_term ⟨_, v.sym, Ty.param⟩ (Ty.subst_id _) w.runtime σ env)

theorem bin_eval (op) (x y : Term w.frag Γ .bool) :
    letI := w.types
    (bin i op x y).eval w.runtime δ ρ = true ↔
      op.holds (x.eval w.runtime δ ρ = true) (y.eval w.runtime δ ρ = true) :=
  letI := w.types
  Sugar.eval_binary i.lib δ ρ op _ _

theorem every_eval (s : Term w.frag Γ set) (b : Term w.frag (Γ.push elt) .bool) :
    letI := w.types
    (every i s b).eval w.runtime δ ρ = true ↔ ∀ x,
      h.pred δ elt (s.eval w.runtime δ ρ) x = true → b.eval w.runtime δ (ρ.push (a := elt) x) = true := by
  let _ := w.types
  refine (Sugar.eval_every i.lib δ ρ (.set (.full i.full) (.app i.sets.read s)) _).trans ?_
  refine forall_congr' fun x => imp_congr ?_ ?_
  · simp only [Sugar.Domain.mem, Term.eval]; erw [i.sets.read_eq]; rfl
  · simp only [Term.eval]; erw [Sugar.eval_branch i.lib]; rfl

theorem edge_eval (m : Schemas.Symbol w .member)
    (ok : Library.Collections.Realized .member (Schemas.member h) w.frame) (r : Term w.frag Γ rel) (x y : Term w.frag Γ elt) :
    letI := w.types
    (edge i m r x y).eval w.runtime δ ρ =
      h.pred δ pair (r.eval w.runtime δ ρ) (x.eval w.runtime δ ρ, y.eval w.runtime δ ρ) := by
  let _ := w.types
  let ref : Ref w.frag 1 := ⟨_, m.sym, fun _ => pair⟩
  have e : ref.eval w.runtime δ = w.runtime _ m.sym (fun _ => pair.denote δ) :=
    eq_of_heq (cast_heq _ _)
  change ref.eval w.runtime δ true (((Data.pair elt elt).map i.lib.data.hom).eval w.runtime δ ρ _ _) _ = _
  erw [i.lib.data.eval, Data.eval_pair, e, symbol_value _ ok]
  rfl

private theorem project_eval (second : Bool) (v : Term w.frag Γ pair) :
    letI := w.types
    (project i second v).eval w.runtime δ ρ =
      if second then (v.eval w.runtime δ ρ).2 else (v.eval w.runtime δ ρ).1 := by
  let _ := w.types
  unfold project
  erw [Sugar.eval_branch i.lib, ite_self]
  cases second <;> simp only [Bool.false_eq_true, ↓reduceIte, Term.eval] <;> erw [i.lib.data.eval] <;> rfl

theorem one {A : Type} (x : A) (q : A → Prop) :
    (∃ t ∈ [x], q t) ↔ q x := by simp

private theorem image_eval (second : Bool) (v : Term w.frag Γ rel) (x : (δ 0).carrier) :
    letI := w.types
    x ∈ h.elts δ elt ((image i second v).eval w.runtime δ ρ) ↔
      ∃ p, h.pred δ pair (v.eval w.runtime δ ρ) p = true ∧ (if second then p.2 else p.1) = x := by
  let _ := w.types
  unfold image
  simp only [Term.eval]; erw [i.sets.write_eq]
  change h.pred δ elt ((h.pred δ elt).symm _) x = true ↔ _
  erw [Equiv.apply_symm_apply, Sugar.eval_union]
  refine exists_congr fun p => and_congr ?_ ?_
  · simp only [Sugar.Domain.mem, Term.eval]; erw [i.sets.read_eq]; rfl
  · simp only [Term.eval]
    erw [Sugar.eval_branch i.lib, ite_eq_left rfl, Sugar.eval_branch i.lib, ite_eq_left rfl, Sugar.eval_setLiteral]
    erw [one]
    erw [project_eval]
    rfl

private theorem eq_eval (x y : Term w.frag Γ elt) :
    letI := w.types
    (Term.app (i.lib.singleton (.full i.full) x) y).eval w.runtime δ ρ = true ↔
      x.eval w.runtime δ ρ = y.eval w.runtime δ ρ :=
  letI := w.types
  Sugar.eval_singleton i.lib δ ρ (.full i.full) x _

variable (b : Bool) (q : @Val _ w.types δ eqDict)
    (s : @Val _ w.types δ set) (r : @Val _ w.types δ rel)

include ops in
theorem total_eval :
    letI := w.types
    (totalBody i u).value w.runtime δ b q r s = true ↔ TotalOn (h.pred δ elt s) (h.pred δ pair r) := by
  let _ := w.types
  simp only [totalBody, Term.value, Term.eval, bin_eval, Sugar.Connective.holds,
    reflexive, transitive, antisymmetric, total, TotalOn]
  refine and_congr (and_congr ?_ (and_congr ?_ ?_)) ?_
  all_goals
    repeat' (erw [every_eval i _ _ h]; apply forall_congr'; intro; apply imp_congr Iff.rfl)
    repeat' erw [bin_eval]
    repeat' erw [edge_eval i _ _ h u.member ops.membership]
    try erw [eq_eval]
    rfl

include ops in
theorem over_eval :
    letI := w.types
    (overBody i u).value w.runtime δ b r s = true ↔ Over (h.pred δ elt s) (h.pred δ pair r) := by
  let _ := w.types
  let g := ((Env.push (δ := δ) (Γ := Fin.elim0) (a := .bool) (fun i => i.elim0) b).push (a := rel) r).push (a := set) s
  let v : Term w.frag (((Ctx.push Fin.elim0 .bool).push rel).push set) rel := .var 1
  let out (k : Bool) := (image i k v).eval w.runtime δ g
  change (Schemas.inst u.subset).eval w.runtime δ g b
    ((Schemas.inst u.union).eval w.runtime δ g b (out false) (out true)) s = true ↔ _
  erw [inst_eval u.subset, inst_eval u.union, symbol_value _ ops.subset, symbol_value _ ops.union]
  change h.subset δ ((h.executable .hol none .union).get rfl δ (out false) (out true)) s = true ↔ _
  erw [h.subset_iff, h.union_eq .hol none]
  have side (k : Bool) (x : (δ 0).carrier) : x ∈ h.elts δ elt (out k) ↔
      ∃ p, h.pred δ pair r p = true ∧ (if k then p.2 else p.1) = x := image_eval i δ g h k v x
  constructor
  · intro all x y xy
    exact ⟨all (.inl ((side false x).2 ⟨(x,y), xy, rfl⟩)), all (.inr ((side true y).2 ⟨(x,y), xy, rfl⟩))⟩
  · intro all x hx
    rcases hx with a | a
    · obtain ⟨⟨y,z⟩, yz, rfl⟩ := (side false x).1 a
      exact (all y z yz).1
    · obtain ⟨⟨y,z⟩, yz, rfl⟩ := (side true x).1 a
      exact (all y z yz).2

private theorem use_name {k a} (x : Library.Lists.Inline.Check.Symbol w k a) :
    letI := w.types
    (Indreln.Binders.global x.sym).eval w.runtime δ ρ = x.value δ :=
  letI := w.types
  eq_of_heq (Ref.eval_term ⟨_, x.sym, Ty.param⟩ (Ty.subst_id _) w.runtime δ ρ)

theorem combined (c : Certified w) :
    c.names.order.value δ b q s r = true ↔
      c.names.relOver.value δ b r s = true ∧ c.names.total.value δ b q r s = true := by
  let _ := w.types
  rw [← c.order_eq]
  simp only [Names.combine, Term.value, Term.eval]
  erw [Sugar.eval_binary, use_name, use_name, ← c.flip_eq]
  simp only [Sugar.Connective.holds, Names.flip, Term.value, Term.eval]
  erw [use_name]
  rfl

theorem laws {D : TypeModel} (c : Certified w) {v : Library.Collections.Carriers D} (ok : Operations w v)
    (A : Pred δ) (R : Edges δ) : Laws c δ b q A R := by
  have hd : w.types = D := ok.membership.choose
  subst D
  let _ := w.types
  let s := c.encode δ elt A
  let r := c.encode δ pair R
  have hs : v.pred δ elt s = A := (v.pred δ elt).apply_symm_apply A
  have hr : v.pred δ pair r = R := (v.pred δ pair).apply_symm_apply R
  have first : c.names.relOver.value δ b r s = true ↔ Over A R := by
    erw [← c.over_eq, over_eval _ _ _ _ ok, hs, hr]; rfl
  have second : c.names.total.value δ b q r s = true ↔ TotalOn A R := by
    erw [← c.total_eq, total_eval _ _ _ _ ok, hs, hr]; rfl
  exact ⟨first, second, (combined δ b q s r c).trans (and_congr first second)⟩

end Silmaril.Logic.Lem.Standard.Cmm.Proofs
