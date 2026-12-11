module

public import Silmaril.Logic.Lem.Indreln.Source.Positive.Meaning
public import Silmaril.Logic.Lem.Indreln.Positive.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms

import Silmaril.Proofs.Logic.Lem.Indreln.Source.Positive.Alignment

/-! # Agreement of open operands and simultaneous closure -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Positive
open Core Reconstruction.Expression
open Elaboration (World Namespace)

section Inputs
variable {w : World} {ns : Namespace} {ps : List String} {ms : List Surface.Relation}
  {rs : List Surface.Rule} {σ : Signature ps.length ms.length}
  {ann : Surface.TypeNode → Ty ps.length → Prop} {X : Forms ps} {code : Handler X (Site.Code w.frag)}
  {b : Inputs ps.length} {g : Group w ns ps ms rs σ ann X code b} {T : TypeModel} {M : Model w.frag} {δ : TyEnv ps.length}
  {μ : Handler X (Site.Value δ)} {ok : Condition X w.frag} (h : g.Agrees M δ μ ok)

variable (ds : Env δ b.tel.types)

include h

theorem Group.Agrees.enabledAt (k : Fin rs.length) (Y : Relations T σ δ) (ρ : Env δ (g.rule k).locals) :
    ((g.rule k).emit code).enabledAt M δ ds Y ρ ↔ (g.rule k).enabledAt M δ μ ds Y ρ :=
  Proofs.enabledAt h ds k Y ρ

theorem Group.Agrees.resultAt (k : Fin rs.length) (Y : Relations T σ δ) (ρ : Env δ (g.rule k).locals) :
    ((g.rule k).emit code).resultAt M δ ds Y ρ = (g.rule k).resultAt M δ μ ds Y ρ :=
  Proofs.resultAt h ds k Y ρ

/-- This describes the whole operator even for a moving head. A
client may prove monotonicity by finding a different firing rule. -/
theorem Group.Agrees.contributesAt (Y : Relations T σ δ) (i : Fin ms.length) (xs : Args T σ δ i) :
    xs ∈ Indreln.Positive.consequencesAt M δ ds g.clauses Y i ↔
      ∃ k ρ, (g.rule k).enabledAt M δ μ ds Y ρ ∧ (g.rule k).resultAt M δ μ ds Y ρ = ⟨i, xs⟩ :=
  Proofs.contributesAt h ds Y i xs

theorem Group.Agrees.closedAt_iff (Y : Relations T σ δ) :
    Indreln.Positive.ClosedAt M δ ds g.clauses Y ↔ g.ClosedAt M δ μ ds Y :=
  Proofs.closedAt_iff h ds Y

theorem Group.Agrees.monotoneAt_of
    (on : ∀ k ρ, Monotone (fun Y => (g.rule k).enabledAt M δ μ ds Y ρ))
    (same : ∀ k ρ Y Z, Y ≤ Z → (g.rule k).enabledAt M δ μ ds Y ρ →
      (g.rule k).resultAt M δ μ ds Y ρ = (g.rule k).resultAt M δ μ ds Z ρ) :
    Monotone (Indreln.Positive.consequencesAt M δ ds g.clauses) :=
  Proofs.monotoneAt_of h ds on same

theorem Group.Agrees.isLeastAt (mono : Monotone (Indreln.Positive.consequencesAt M δ ds g.clauses)) :
    IsLeast {Y | g.ClosedAt M δ μ ds Y} (Indreln.Positive.denotesAt M δ ds g.clauses mono) := by
  simp only [← h.closedAt_iff]
  exact Indreln.Positive.isLeastAt _ _ _ _ mono

end Inputs

variable {w : World} {ns : Namespace} {ps : List String} {ms : List Surface.Relation}
  {rs : List Surface.Rule} {σ : Signature ps.length ms.length}
  {ann : Surface.TypeNode → Ty ps.length → Prop} {X : Forms ps} {code : Handler X (Site.Code w.frag)}
  {g : Group w ns ps ms rs σ ann X code} {T : TypeModel} {M : Model w.frag} {δ : TyEnv ps.length}
  {μ : Handler X (Site.Value δ)} {ok : Condition X w.frag} (h : g.Agrees M δ μ ok)

include h

theorem Group.Agrees.enabled (k : Fin rs.length) (Y : Relations T σ δ) (ρ : Env δ (g.rule k).locals) :
    ((g.rule k).emit code).enabled M δ Y ρ ↔ (g.rule k).enabled M δ μ Y ρ :=
  h.enabledAt (fun i => i.elim0) k Y ρ

theorem Group.Agrees.result (k : Fin rs.length) (Y : Relations T σ δ) (ρ : Env δ (g.rule k).locals) :
    ((g.rule k).emit code).result M δ Y ρ = (g.rule k).result M δ μ Y ρ :=
  h.resultAt (fun i => i.elim0) k Y ρ

/-- This describes the whole operator even for a moving head. A
client may prove monotonicity by finding a different firing rule. -/
theorem Group.Agrees.contributes (Y : Relations T σ δ) (i : Fin ms.length) (xs : Args T σ δ i) :
    xs ∈ Indreln.Positive.consequences M δ g.clauses Y i ↔
      ∃ k ρ, (g.rule k).enabled M δ μ Y ρ ∧ (g.rule k).result M δ μ Y ρ = ⟨i, xs⟩ :=
  h.contributesAt (fun i => i.elim0) Y i xs

theorem Group.Agrees.closed_iff (Y : Relations T σ δ) :
    Indreln.Positive.Closed M δ g.clauses Y ↔ g.Closed M δ μ Y :=
  h.closedAt_iff (fun i => i.elim0) Y

theorem Group.Agrees.monotone_of
    (on : ∀ k ρ, Monotone (fun Y => (g.rule k).enabled M δ μ Y ρ))
    (same : ∀ k ρ Y Z, Y ≤ Z → (g.rule k).enabled M δ μ Y ρ →
      (g.rule k).result M δ μ Y ρ = (g.rule k).result M δ μ Z ρ) :
    Monotone (Indreln.Positive.consequences M δ g.clauses) :=
  h.monotoneAt_of (fun i => i.elim0) on same

theorem Group.Agrees.isLeast (mono : Monotone (Indreln.Positive.consequences M δ g.clauses)) :
    IsLeast {Y | g.Closed M δ μ Y} (Indreln.Positive.denotes M δ g.clauses mono) := by
  simp only [← h.closed_iff]
  exact Indreln.Positive.isLeast _ _ _ mono

/-- Application of the canonical Core symbol is membership in every
family satisfying the original typed rules. -/
theorem Group.Agrees.member (mono : ∀ η, Monotone (Indreln.Positive.consequences M η g.clauses))
    (i : Fin ms.length) (xs : Args T σ δ i) :
    Binders.applyPred (σ i).types (Indreln.Positive.model M g.clauses mono _ (.rel i) δ) xs = true ↔
      ∀ Y, g.Closed M δ μ Y → xs ∈ Y i := by
  rw [Indreln.Positive.model_rel, Indreln.Positive.mem_iff]
  simp only [h.closed_iff]

end Silmaril.Logic.Lem.Indreln.Source.Positive
