module

public import Silmaril.Logic.Lem.CrossTarget.Compound.Defs

namespace Silmaril.Logic.Lem.CrossTarget.Compound.Proofs
open Core Elaboration
variable {l r w : World} {D : TypeModel} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

private theorem at_heq (e : w.types = D) (s) (c : w.frag.Const s) :
    HEq (w.runtimeAt e s c) (w.runtime s c) := by cases e; rfl

public theorem rename_eq (pairs : List (Pair l r)) (types : l.types = r.types) :
    letI := l.types
    (l.runtime.sum (r.runtimeAt types.symm)).reduct (rename pairs) = l.runtime := by
  let _ := l.types
  funext s c
  unfold Model.reduct rename
  cases pairs.findSome? (fun p => p.image? s c) with
  | none => rfl
  | some b => exact eq_of_heq ((at_heq types.symm s b.val).trans b.property.symm)

private theorem expand_eq (e : w.types = D) (k : Nat) (t : Term w.frag Γ a)
    (δ : TyEnv n) (ρ : @Env _ _ D δ Γ) :
    letI := D
    (expand w t k).eval (w.runtimeAt e) δ ρ = t.eval (w.runtimeAt e) δ ρ := by
  subst D
  let _ := w.types
  induction k generalizing t with
  | zero => exact Directives.Linker.eval_beta _ _ _ _
  | succ k ih =>
    rw [expand, ih]
    exact Directives.Inline.eval_rules _ _ _ (Recursion.Ranked.saved_agrees w) _ _

public theorem agree (pairs : List (Pair l r)) (types : l.types = r.types)
    (x : Term l.frag Γ a) (y : Term r.frag Γ a) (k : Nat)
    (h : (expand l x k).map (rename pairs) = (expand r y k).map Hom.right) :
    Agree types x y := by
  let _ := l.types
  intro δ ρ
  let M := l.runtime.sum (r.runtimeAt types.symm)
  have e := congrArg (fun t : Term _ Γ a => t.eval M δ ρ) h
  rw [Term.eval_map, Term.eval_map, rename_eq pairs types] at e
  exact (expand_eq rfl k x δ ρ).symm.trans (e.trans (expand_eq types.symm k y δ ρ))

public theorem aligned (pairs : List (Pair l r)) (types : l.types = r.types)
    (p : Sentence l.frag) (q : Sentence r.frag) (k : Nat)
    (h : ((expand l p.body k).map (rename pairs)).close = ((expand r q.body k).map Hom.right).close) :
    Aligned types p q := by
  rcases p with ⟨n, d, Γ, x⟩
  rcases q with ⟨m, c, Δ, y⟩
  obtain ⟨rfl, rfl, ctx, terms⟩ := Sentence.mk.inj h
  cases eq_of_heq ctx
  exact .intro (agree pairs types x y k (eq_of_heq terms))

private theorem runtime_eq (e : w.types = D) :
    Development.runtime w = ⟨D, w.runtimeAt e⟩ := by cases e; rfl

public theorem holds_iff {types : l.types = r.types} {p q} (ok : Aligned types p q) :
    p.holds (Development.runtime l) ↔ q.holds (Development.runtime r) := by
  cases ok with
  | intro h =>
    rw [runtime_eq types.symm]
    exact forall_congr' fun δ => forall_congr' fun ρ => iff_of_eq (congrArg (· = true) (h δ ρ))

public theorem binding {u : World} (ok : AgreesOn u l r) {key s} {x : l.frag.Const s} {y : r.frag.Const s}
    {c : u.frag.Const s} (found : u.lookup key = some ⟨s, c⟩)
    (left : l.lookup key = some ⟨s, x⟩) (right : r.lookup key = some ⟨s, y⟩) :
    HEq (l.runtime s x) (r.runtime s y) := by
  obtain ⟨f, g, eq⟩ := ok
  have hl : f.hom s c = x := eq_of_heq (Sigma.mk.inj (Option.some.inj ((f.names _ _ found).symm.trans left))).2
  have hr : g.hom s c = y := eq_of_heq (Sigma.mk.inj (Option.some.inj ((g.names _ _ found).symm.trans right))).2
  rw [← hl, ← hr]
  change HEq (((Development.runtime l).reduct f.hom).terms s c) (((Development.runtime r).reduct g.hom).terms s c)
  rw [eq]

public theorem compared {types : l.types = r.types} {key s} {x : Body l.frag s} {y : Body r.frag s}
    (left : Compared l key x) (right : Compared r key y) (ok : Agree types x y) :
    HEq (l.runtime s left.symbol) (r.runtime s right.symbol) := by
  have atD {D : TypeModel} (e : r.types = D) : r.runtimeAt e s right.symbol = @Term.value _ D _ _ (r.runtimeAt e) y := by
    cases e; exact right.value.2
  have eq : l.runtime s left.symbol = r.runtimeAt types.symm s right.symbol :=
    left.value.2.trans ((funext fun δ => ok δ _).trans (atD types.symm).symm)
  exact (heq_of_eq eq).trans (at_heq types.symm s right.symbol)

end Silmaril.Logic.Lem.CrossTarget.Compound.Proofs
