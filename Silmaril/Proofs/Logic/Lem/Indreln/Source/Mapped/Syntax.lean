module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Syntax.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Link.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Proofs
open Core Reconstruction.Expression Silmaril.Semantics
variable {w : Elaboration.World}

section
variable {m : Nat} {σ : Signature 0 m} {c : Context w [] σ}
  {ls : List String} {Γ : Ctx 0 ls.length} {e : Surface.ExprNode}
  {h : Meaning c} (law : Laws (c := c) h) (ρ : @Env 0 _ w.types Fin.elim0 Γ)

include law in
theorem facts_eq {u : Each c ls Γ e} (a : u.Reading) :
    a.facts h ρ = (Body.each u).demands ρ := by
  let _ := w.types
  have hv := fun j => ((a.operand j).tree.eval_emit law.data law.lists law.forms (a.operand j).valid).symm
  simp only [Each.Reading.facts, hv, a.emits]; rfl

theorem tree_iff (p : Body c ls Γ e) (L : Library w c.visible) (X : Fact w.types σ Fin.elim0 → Bool) :
    letI := w.types
    (p.tree L).denote w.runtime Fin.elim0 (interpret (c := c) h X) ρ = true ↔
      p.enabled h ρ = true ∧ ∀ f ∈ p.children h ρ, X f = true := by
  let _ := w.types
  induction p with
  | ordinary _ ok =>
    let a := (Syntax.premise_iff.mp ok).choose
    have eq := a.tree.denote_mapForms w.runtime Fin.elim0 Forms.left (interpret (c := c) h X)
    change (a.tree.mapForms Forms.left).denote w.runtime Fin.elim0 (interpret (c := c) h X) ρ = true ↔ _
    rw [eq]
    exact a.tree_iff w.runtime Fin.elim0 h X ρ
  | each u =>
    let emb : Forms.Map (Installed w c.visible []) (forms c) := fun op => .inl (.inl op)
    have hv := fun j => (u.read.operand j).tree.denote_mapForms w.runtime Fin.elim0 emb (interpret (c := c) h X)
    have eq : ((Body.each u).tree L).denote w.runtime Fin.elim0 (interpret (c := c) h X) ρ =
        (u.read.facts h ρ).all X := congrArg (fun vs => (u.children vs ρ).all X) (funext hv)
    rw [eq]
    simp only [Body.enabled, Body.children, true_and]
    exact List.all_eq_true
  | both _ _ p q a b =>
    change @Eq Bool ((p.tree L).denote w.runtime Fin.elim0 (interpret (c := c) h X) ρ &&
      (q.tree L).denote w.runtime Fin.elim0 (interpret (c := c) h X) ρ) true ↔ _
    simp only [Body.enabled, Body.children, Bool.and_eq_true, List.forall_mem_append]
    exact (eq_iff_iff.mp (Bool.and_eq_true _ _)).trans ((and_congr a b).trans and_and_and_comm)
  | paren _ a | block _ a => exact a

include law in
theorem holds_children (p : Body c ls Γ e) (L : Library w c.visible) (X : Relations w.types σ Fin.elim0) :
    p.holds ρ L X ↔ p.enabled h ρ = true ∧ ∀ f ∈ p.children h ρ, f.holds X := by
  induction p with
  | ordinary p ok =>
    have exactRead := (Syntax.premise_iff.mp ok).choose_spec
    change p.holds w.runtime Fin.elim0 X ρ ↔ _
    rw [Indreln.Premise.supports_iff]
    have hs := fun js => (Syntax.premise_iff.mp ok).choose.supports_emit law ρ js
    rw [exactRead] at hs
    simp only [hs, Body.enabled, Body.children, and_assoc, exists_and_left, exists_eq_left']
  | each u =>
    rw [Body.holds_iff, ← facts_eq law ρ u.read]
    rfl
  | both _ _ _ _ a b =>
    simp only [Body.holds, a, b, Body.enabled, Bool.and_eq_true, Body.children, List.forall_mem_append]
    exact and_and_and_comm
  | paren _ a | block _ a => exact a

include law in
theorem conclusion {types r} (a : Clause c types r) (v : @Env 0 _ w.types Fin.elim0 a.locals) :
    a.conclusion.fact w.runtime Fin.elim0 h v = a.head.fact w.runtime Fin.elim0 v := by
  rw [← a.conclusion.fact_emit law v]
  rw [show a.conclusion.emit = a.head from (Syntax.atom_iff.mp a.linked).choose_spec]

end

variable {E : Environment} {s : Elaboration.Scope} {rs : List Surface.Relation} {rules : List Surface.Rule}

section
variable (g : Group E w s rs rules) {h : Meaning g.ctx} (law : Laws (c := g.ctx) h)

include law in
theorem source_closed (X : Relations w.types g.sig Fin.elim0) :
    SOS.Closed (g.ground h) (fun f => f.holds X) ↔ g.Closed X := by
  constructor
  · intro closed k ρ ok
    obtain ⟨guard, kids⟩ := (holds_children law ρ _ g.lib X).mp ok
    rw [← conclusion law]
    exact closed ⟨_, _⟩ ⟨k, ρ, guard, rfl, rfl⟩ kids
  · rintro closed q ⟨k, ρ, guard, kids, hd⟩ all
    rw [← hd, conclusion law]
    exact closed k ρ ((holds_children law ρ _ g.lib X).mpr ⟨guard, kids.symm ▸ all⟩)

include law in
theorem derives (i : Fin rs.length) (xs : Args w.types g.sig Fin.elim0 i) :
    SOS.Derives (g.ground h) ⟨i, xs⟩ ↔ xs ∈ g.denotes i := by
  let X : Relations w.types g.sig Fin.elim0 := fun i => {xs | SOS.Derives (g.ground h) ⟨i, xs⟩}
  have cl : g.Closed X := (source_closed g law X).mp (SOS.derives_closed _)
  exact ⟨fun d => d.least ((source_closed g law _).mpr g.least.1), fun hx => g.least.2 cl i hx⟩

end

variable {g : Scoped w s rs rules} {Q : Adapter.Full w.types} {C : g.Codecs} {v : Elaboration.Frame}
  {h : Meaning g.ctx} (law : Laws (c := g.ctx) h)

include law in
theorem predicate_derives (rep : Represents g Q C v) (i : Fin rs.length) :
    letI := w.types
    ∃ (ht : v.types = w.types) (x : v.frag.Const ⟨0, predicateTypes g.sig i⟩),
      v.lookup (s.key (memberNames rs i)) = some ⟨_, x⟩ ∧
      ∀ xs : Args w.types g.sig Fin.elim0 i,
        Binders.applyPred (g.sig i).types (v.runtimeAt ht _ x Fin.elim0) xs = true ↔
          SOS.Derives (g.ground h) ⟨i, xs⟩ := by
  let _ := w.types
  obtain ⟨ht, f, eq, keys⟩ := rep
  let sym : (w.frag.sum g.fragment).Const ⟨0, predicateTypes g.sig i⟩ := .inr (.rel i)
  refine ⟨ht, f _ sym, keys ⟨_, .rel i⟩, fun xs => ?_⟩
  have value : v.runtimeAt ht _ (f _ sym) Fin.elim0 = g.predicates Q _ (.rel i) Fin.elim0 :=
    congrFun (congrFun (congrFun eq _) sym) Fin.elim0
  rw [value, g.predicates_eq, derives g law]
  change xs ∈ relations (characteristic g.denotes) i ↔ _
  rw [relations_characteristic]

end Silmaril.Logic.Lem.Indreln.Source.Mapped.Proofs
