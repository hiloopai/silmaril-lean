module

public import Silmaril.Logic.Lem.Indreln.Source.Positive.Meaning
public import Silmaril.Logic.Lem.Indreln.Positive.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms

/-! # Agreement of open operands and simultaneous closure -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Positive.Proofs
open Core Reconstruction.Expression
open Elaboration (World Namespace)

variable {w : World} {ns : Namespace} {ps : List String} {ms : List Surface.Relation}
  {rs : List Surface.Rule} {σ : Signature ps.length ms.length}
  {ann : Surface.TypeNode → Ty ps.length → Prop} {X : Forms ps} {code : Handler X (Site.Code w.frag)}
  {g : Group w ns ps ms rs σ ann X code} {T : TypeModel} {M : Model w.frag} {δ : TyEnv ps.length}
  {μ : Handler X (Site.Value δ)} {ok : Condition X w.frag} (h : g.Agrees M δ μ ok)

private theorem restore {d l} {Δ : Ctx ps.length d} {a : Ty ps.length}
    (eq : d = l) (t : Term w.frag (eq ▸ Δ) a) (ρ : Env δ Δ) :
    (toCore eq t).eval M δ ρ = t.eval M δ (toSource eq ρ) := by cases eq; rfl

include h

theorem enabled (k : Fin rs.length) (Y : Relations T σ δ) (ρ : Env δ (g.rule k).locals) :
    ((g.rule k).emit code).enabled M δ Y ρ ↔ (g.rule k).enabled M δ μ Y ρ := by
  apply Iff.of_eq
  apply congrArg (fun b : Bool => b = true)
  exact (restore _ _ _).trans (congrFun
    ((g.rule k).premise.eval_emit h.1 h.2.1 h.2.2.1 (h.2.2.2 k).1) _)

theorem result (k : Fin rs.length) (Y : Relations T σ δ) (ρ : Env δ (g.rule k).locals) :
    ((g.rule k).emit code).result M δ Y ρ = (g.rule k).result M δ μ Y ρ := by
  apply congrArg (Sigma.mk (g.rule k).member)
  funext j
  exact (restore _ _ _).trans (congrFun
    (((g.rule k).args j).eval_emit h.1 h.2.1 h.2.2.1 ((h.2.2.2 k).2 j)) _)

theorem contributes (Y : Relations T σ δ) (i : Fin ms.length) (xs : Args T σ δ i) :
    xs ∈ Indreln.Positive.consequences M δ g.clauses Y i ↔
      ∃ k ρ, (g.rule k).enabled M δ μ Y ρ ∧ (g.rule k).result M δ μ Y ρ = ⟨i, xs⟩ := by
  constructor
  · rintro ⟨r, mem, ρ, on, hit⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp mem
    exact ⟨k, ρ, (enabled h k Y ρ).mp on, (result h k Y ρ).symm.trans hit⟩
  · rintro ⟨k, ρ, on, hit⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, ρ, (enabled h k Y ρ).mpr on, (result h k Y ρ).trans hit⟩

theorem closed_iff (Y : Relations T σ δ) :
    Indreln.Positive.Closed M δ g.clauses Y ↔ g.Closed M δ μ Y := by
  constructor
  · intro c k ρ p
    rw [← result h k Y ρ]
    exact c _ (List.mem_ofFn.mpr ⟨k, rfl⟩) ρ ((enabled h k Y ρ).mpr p)
  · intro c r mem
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp mem
    intro ρ p
    rw [result h k Y ρ]
    exact c k ρ ((enabled h k Y ρ).mp p)

theorem monotone_of
    (on : ∀ k ρ, Monotone (fun Y => (g.rule k).enabled M δ μ Y ρ))
    (same : ∀ k ρ Y Z, Y ≤ Z → (g.rule k).enabled M δ μ Y ρ →
      (g.rule k).result M δ μ Y ρ = (g.rule k).result M δ μ Z ρ) :
    Monotone (Indreln.Positive.consequences M δ g.clauses) := by
  apply Indreln.Positive.monotone_of
  · intro r mem
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp mem
    exact fun ρ Y Z le p => (enabled h k Z ρ).mpr (on k ρ le ((enabled h k Y ρ).mp p))
  · intro r mem
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp mem
    intro ρ Y Z le p
    rw [result h k Y ρ, result h k Z ρ]
    exact same k ρ Y Z le ((enabled h k Y ρ).mp p)

end Silmaril.Logic.Lem.Indreln.Source.Positive.Proofs
