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

variable {w : World} {ns : Namespace} {ps : List String} {ms : List Surface.Relation}
  {rs : List Surface.Rule} {σ : Signature ps.length ms.length}
  {ann : Surface.TypeNode → Ty ps.length → Prop} {X : Forms ps} {code : Handler X (Site.Code w.frag)}
  {g : Group w ns ps ms rs σ ann X code} {T : TypeModel} {M : Model w.frag} {δ : TyEnv ps.length}
  {μ : Handler X (Site.Value δ)} {ok : Condition X w.frag} (h : g.Agrees M δ μ ok)

include h

theorem Group.Agrees.enabled (k : Fin rs.length) (Y : Relations T σ δ) (ρ : Env δ (g.rule k).locals) :
    ((g.rule k).emit code).enabled M δ Y ρ ↔ (g.rule k).enabled M δ μ Y ρ :=
  Proofs.enabled h k Y ρ

theorem Group.Agrees.result (k : Fin rs.length) (Y : Relations T σ δ) (ρ : Env δ (g.rule k).locals) :
    ((g.rule k).emit code).result M δ Y ρ = (g.rule k).result M δ μ Y ρ :=
  Proofs.result h k Y ρ

/-- This describes the whole operator even for a moving head. A
client may prove monotonicity by finding a different firing rule. -/
theorem Group.Agrees.contributes (Y : Relations T σ δ) (i : Fin ms.length) (xs : Args T σ δ i) :
    xs ∈ Indreln.Positive.consequences M δ g.clauses Y i ↔
      ∃ k ρ, (g.rule k).enabled M δ μ Y ρ ∧ (g.rule k).result M δ μ Y ρ = ⟨i, xs⟩ :=
  Proofs.contributes h Y i xs

theorem Group.Agrees.closed_iff (Y : Relations T σ δ) :
    Indreln.Positive.Closed M δ g.clauses Y ↔ g.Closed M δ μ Y :=
  Proofs.closed_iff h Y

theorem Group.Agrees.monotone_of
    (on : ∀ k ρ, Monotone (fun Y => (g.rule k).enabled M δ μ Y ρ))
    (same : ∀ k ρ Y Z, Y ≤ Z → (g.rule k).enabled M δ μ Y ρ →
      (g.rule k).result M δ μ Y ρ = (g.rule k).result M δ μ Z ρ) :
    Monotone (Indreln.Positive.consequences M δ g.clauses) :=
  Proofs.monotone_of h on same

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
