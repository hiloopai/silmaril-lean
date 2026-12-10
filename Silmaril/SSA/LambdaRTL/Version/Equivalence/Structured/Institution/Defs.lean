module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Observation.Thms
public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured.Execution.Thms

/-! The common version-zero interface for comparisons of structured loop programs. -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured

open Silmaril.Elgot

variable {V L F G : Type} [DecidableEq V] [DecidableEq L]

/-- All dominance-scoped programs with external inputs at version zero. -/
structure Lexical (V L F : Type) [DecidableEq V] where
  body : Loop.Region (V × ℕ) L F
  scope : ∃ Γ, (∀ p ∈ Γ, p.2 = 0) ∧ body.IsSSA Γ

def Lexical.rename (h : F → G) (r : Lexical V L F) : Lexical V L G :=
  ⟨r.body.mapOp h, r.scope.imp fun Γ a => ⟨a.1, (Loop.Region.isSSA_mapOp h _ Γ).mpr a.2⟩⟩

def normalize (r : Loop.Region V L F) : Lexical V L F :=
  ⟨versionTop r, initCtx (skeleton r), by simp [initCtx], versionTop_isSSA r⟩

/-- Choose fresh original registers on the finite support, preserving version zero. -/
noncomputable def lower [Infinite V] (r : Lexical V L F) : Loop.Region V L F :=
  rename (RoundTrip.deversion ((skeleton r.body).vars ∪ r.scope.choose)) r.body

variable {M : Type → Type} [Monad M] [Iterate M] {α : Type}

variable (V L M α)

/-- Compositional store denotation, hiding only the final register file. -/
def rtl : Presentation M α (V → α) (M (L × α)) where
  Code := Loop.Region V L
  rename := Loop.Region.mapOp
  observe m r σ := r.evalObs m.1 σ
  reduct h m r σ := Loop.Region.evalObs_mapOp h m.1 r σ

/-- Compositional lexical denotation. Off-zero initial values are irrelevant. -/
def ssa : Presentation M α (V → α) (M (L × α)) where
  Code F := Lexical V L F
  rename := Lexical.rename
  observe m r σ := r.body.evalSSA m.1 (σ ∘ Prod.fst)
  reduct h m r σ := Loop.Region.evalSSA_mapOp h m.1 r.body (σ ∘ Prod.fst)

end Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured
