module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Inputs.Defs

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage.Inputs.Proofs
open Core Reconstruction.Expression
open Elaboration (World Scope)

variable {w : World} {m : Nat} {σ : Signature 0 m} {c : Context w [] σ}
  {ls : List String} {Γ : Ctx 0 ls.length} {e : Surface.ExprNode}
  (M : @Model w.types w.frag) (L : Library w c.visible)

private theorem map_all {α β : Type} (xs : List α) (f : α → β) (X : β → Bool) :
    (xs.map (fun y => X (f y))).all id = (xs.map f).all X := by rw [List.all_map, List.all_map]; rfl

theorem traversal_eq (map : M _ L.map.val.sym = w.runtime _ L.map.val.sym)
    (all : M _ L.all.val.sym = w.runtime _ L.all.val.sym)
    (X : Fact w.types σ Fin.elim0 → Bool) (u : Each c ls Γ e)
    (vs : ∀ j, @Reconstruction.Expression.Site.Value [] w.types Fin.elim0 (u.sites j))
    (ρ : @Env 0 _ w.types Fin.elim0 Γ) :
    traversal (c := c) M X (.rows L u) vs ρ = (u.children vs ρ).all X := by
  let _ := w.types
  have hm := L.map.property
  have ha := L.all.property
  simp only [Lem.Library.Lists.Inline.Check.Symbol.value] at hm ha
  simp only [traversal, map, all, hm]
  exact (ha _ _ _).trans (map_all (vs 0 ρ) (fun y => ⟨u.rel, fun j => vs j.succ ρ y⟩) X)

private theorem runtimeRows (p : Body c ls Γ e) (ρ : @Env 0 _ w.types Fin.elim0 Γ) :
    rows w.runtime ρ p = p.demands ρ := by
  induction p with
  | ordinary | each => rfl
  | both _ _ _ _ a b => exact congrArg₂ List.append a b
  | paren _ h | block _ h => exact h

theorem split (map : M _ L.map.val.sym = w.runtime _ L.map.val.sym)
    (all : M _ L.all.val.sym = w.runtime _ L.all.val.sym)
    {h : Mapped.Meaning c} (law : Syntax.Laws (c := c) M Fin.elim0 h)
    (p : Body c ls Γ e) (X : Relations w.types σ Fin.elim0) (ρ : @Env 0 _ w.types Fin.elim0 Γ) :
    letI := w.types
    (p.tree L).denote M Fin.elim0 (interpret (c := c) M h (truth X)) ρ = true ↔
      p.direct.holds M Fin.elim0 X ρ ∧ ∀ x ∈ rows M ρ p, x.holds X := by
  let _ := w.types
  let handler := @interpret w m σ c M h (truth X)
  induction p with
  | ordinary _ ok =>
    let a := (Syntax.premise_iff.mp ok).choose
    have eq := a.tree.denote_mapForms M Fin.elim0 Forms.left handler
    change (a.tree.mapForms Forms.left).denote M Fin.elim0 handler ρ = true ↔ _
    rw [eq]
    change a.tree.denote M Fin.elim0 (Syntax.interpret (c := c) Fin.elim0 h (truth X)) ρ = true ↔ _
    rw [a.holds_iff _ _ _ _ _ law, (Syntax.premise_iff.mp ok).choose_spec]
    have same : (fun i => {xs | truth X ⟨i, xs⟩ = true}) = X :=
      funext fun _ => Set.ext fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)
    rw [same]
    simp [Body.direct, rows]
  | each u =>
    let emb : Forms.Map (Installed w c.visible []) (forms c) := fun op => .inl (.inl op)
    have hv := fun j => (u.read.operand j).tree.denote_mapForms M Fin.elim0 emb handler
    have he := fun j => ((u.read.operand j).tree.eval_emit law.data law.lists law.forms (u.read.operand j).valid).symm
    have eq : ((Body.each u).tree L).denote M Fin.elim0 handler ρ =
        traversal M (truth X) (.rows L u) (fun j => (u.operandsAt j).eval M Fin.elim0) ρ :=
      congrArg (fun vs => traversal M (truth X) (.rows L u) vs ρ)
        (funext fun j => (hv j).trans ((he j).trans (by rw [u.read.emits])))
    change ((Body.each u).tree L).denote M Fin.elim0 handler ρ = true ↔ _
    rw [eq, traversal_eq M L map all]
    change @Eq Bool ((rows M ρ (.each u)).all (truth X)) true ↔ _
    rw [List.all_eq_true]
    simp [truth, Body.direct, Premise.holds, Term.eval, rows]
    exact fun _ => rfl
  | both _ _ p q a b =>
    change @Eq Bool ((p.tree L).denote M Fin.elim0 handler ρ &&
      (q.tree L).denote M Fin.elim0 handler ρ) true ↔ _
    simp only [Body.direct, Premise.holds, rows, List.forall_mem_append]
    exact (eq_iff_iff.mp (Bool.and_eq_true _ _)).trans ((and_congr a b).trans and_and_and_comm)
  | paren _ h | block _ h => exact h

private theorem clause {types r} (a : Clause c types r) (X : Relations w.types σ Fin.elim0)
    {u : Rule w.frag σ} (eq : u = a.direct)
    (map : M _ L.map.val.sym = w.runtime _ L.map.val.sym)
    (all : M _ L.all.val.sym = w.runtime _ L.all.val.sym)
    {h : Mapped.Meaning c} (law : Syntax.Laws (c := c) M Fin.elim0 h) :
    letI := w.types
    (∀ ρ, (a.body.tree L).denote M Fin.elim0 (interpret (c := c) M h (truth X)) ρ = true →
      (a.conclusion.fact M Fin.elim0 h ρ).holds X) ↔
    (∀ ρ, u.premise.holds M Fin.elim0 X ρ →
      (∀ x ∈ (show Env Fin.elim0 u.locals.types → List (Fact w.types σ Fin.elim0)
        from eq.symm ▸ (fun η => rows M η a.body)) ρ, x.holds X) →
      (u.head.fact M Fin.elim0 ρ).holds X) := by
  subst u
  apply forall_congr'
  intro ρ
  rw [split M L map all law, ← a.conclusion.fact_emit law ρ, a.conclusion_emit]
  exact and_imp

variable {s : Scope} {rs : List Surface.Relation} {cs : List Surface.Rule}
  (g : Scoped w s rs cs)

theorem runtime_demands : demands w.runtime g = g.demands := by
  funext k
  unfold demands Group.demands
  congr 1
  exact funext (runtimeRows _)

theorem closed_iff (ops : Operations (s := s) M g.lib) {h : Mapped.Meaning g.ctx}
    (law : Syntax.Laws (c := g.ctx) M Fin.elim0 h) (X : Relations w.types g.sig Fin.elim0) :
    Closed M g h X ↔ Generation.Mapped.Closed M (demands M g) X := by
  have atSlot := fun k => clause M g.lib (g.clauses (g.index k)) X (g.clause_eq k) ops.map ops.all law
  constructor
  · exact fun ha k => (atSlot k).mp (ha _)
  · intro ha k
    let i : Generation.Slot g.block := k.cast List.length_ofFn.symm
    have eq : g.index i = k := rfl
    rw [← eq]
    exact (atSlot i).mpr (ha i)

theorem facts_eq (ops : Operations (s := s) M g.lib) :
    facts M g = Generation.Mapped.denotes M (demands M g) := by
  let _ := w.types
  have law : Syntax.Laws (c := g.ctx) M Fin.elim0 (Installed.interpret (ps := []) (ns := s.visible) M Fin.elim0) :=
    ⟨ops.data, ops.lists, Installed.realizes _ _⟩
  funext i
  apply Set.ext
  exact fun _ => forall_congr' fun X => imp_congr_left (closed_iff M g ops law X)

end Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage.Inputs.Proofs
