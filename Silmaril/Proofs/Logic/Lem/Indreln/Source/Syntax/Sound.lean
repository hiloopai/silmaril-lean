module

public import Silmaril.Logic.Lem.Indreln.Source.Syntax.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Linear.Defs
public import Silmaril.Logic.Lem.Indreln.Ground.Thms
import Silmaril.Logic.Lem.Indreln.Source.Thms
import Silmaril.Logic.Lem.Reconstruction.Expression.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Syntax.Proofs
open Core Reconstruction.Expression Silmaril.Semantics
variable {w : Elaboration.World} {ps ls : List String} {m : Nat} {σ : Signature ps.length m}
  {c : Context w ps σ} {Γ : Ctx ps.length ls.length} {T : TypeModel} {M : Model w.frag}

section
variable {δ : TyEnv ps.length} {h : Meaning c δ} (law : Laws M δ h) (ρ : Env δ Γ)
include law

private theorem value {blocked e a} (u : Operand c ls Γ blocked e a) :
    (u.tree.emit Installed.code).eval M δ ρ = u.tree.denote M δ h ρ :=
  congrFun (u.tree.eval_emit law.data law.lists law.forms u.valid) ρ

theorem fact {name xs} (v : Atom c ls Γ name xs) :
    v.emit.fact M δ ρ = v.fact M δ h ρ :=
  congrArg (Sigma.mk v.rel) (funext fun j => value law ρ (v.args j))

theorem premise {e} (v : Premise c ls Γ e) :
    Generation.guards M δ ρ v.emit = v.enabled M δ h ρ ∧
      (Generation.calls v.emit).map (fun a => a.fact M δ ρ) = v.children M δ h ρ := by
  induction v with
  | test t => exact ⟨value law ρ t, rfl⟩
  | call _ a => exact ⟨rfl, congrArg (fun x => [x]) (fact law ρ a)⟩
  | both _ _ _ _ l r =>
    simp only [Premise.emit, Generation.guards, Generation.calls, List.map_append, Premise.enabled,
      Premise.children, l.1, l.2, r.1, r.2, and_self]
  | paren _ ih | block _ ih => exact ih

private theorem supports {e} (v : Premise c ls Γ e) (js : List (Fact T σ δ)) :
    v.emit.supports M δ ρ js ↔ v.enabled M δ h ρ = true ∧ v.children M δ h ρ = js := by
  induction v generalizing js with
  | test t =>
    simp only [Premise.emit, Indreln.Premise.supports, Premise.enabled, Premise.children, value law ρ, eq_comm]
    rfl
  | call _ a =>
    simp only [Premise.emit, Indreln.Premise.supports, Premise.enabled, Premise.children, fact law ρ, true_and, eq_comm]
  | both _ _ _ _ l r =>
    simp only [Premise.emit, Indreln.Premise.supports, l, r, Premise.enabled, Premise.children, Bool.and_eq_true]
    constructor
    · rintro ⟨_, _, ⟨hl, rfl⟩, ⟨hr, rfl⟩, he⟩
      exact ⟨⟨hl, hr⟩, he.symm⟩
    · rintro ⟨⟨hl, hr⟩, he⟩
      exact ⟨_, _, ⟨hl, rfl⟩, ⟨hr, rfl⟩, he.symm⟩
  | paren _ ih | block _ ih => exact ih js
end

variable {E : Environment} {s : Elaboration.Scope} {rs : List Surface.Relation} {rules : List Surface.Rule}
  {b : Linked E w s rs rules} (v : Reading b) {δ : TyEnv b.ps.length}
  {h : Meaning (context E w s rs b.ps b.sig) δ} (law : Laws M δ h)
include law

theorem ground_iff (q : SOS.Rule (Fact T b.sig δ)) :
    q ∈ ground M δ h v.clauses ↔ b.Produces M δ q.premises q.conclusion := by
  unfold ground Linked.Produces
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro k
  rw [← v.emits k]
  apply exists_congr
  intro ρ
  obtain ⟨g, l⟩ := premise law ρ (v.clauses k).premise
  simp only [Clause.emit, g, l, fact law ρ]

theorem ground_eq : ground M δ h v.clauses = b.block.ground M δ := by
  ext q
  have inClause (k : Fin rules.length) :
      (∃ ρ, (v.clauses k).premise.enabled M δ h ρ = true ∧
        (v.clauses k).premise.children M δ h ρ = q.premises ∧ (v.clauses k).head.fact M δ h ρ = q.conclusion) ↔
      ∃ ρ, (b.clauses k).premise.supports M δ ρ q.premises ∧ (b.clauses k).head.fact M δ ρ = q.conclusion := by
    rw [← v.emits k]
    apply exists_congr
    intro ρ
    simp only [Clause.emit, supports law ρ, fact law ρ, and_assoc]
  constructor
  · rintro ⟨k, h⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, (inClause k).mp h⟩
  · rintro ⟨_, hr, h⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨k, (inClause k).mpr h⟩

end Silmaril.Logic.Lem.Indreln.Source.Syntax.Proofs
