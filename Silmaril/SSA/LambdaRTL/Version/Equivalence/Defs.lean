module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Observation.Thms
public import Silmaril.SSA.LambdaRTL.RoundTrip.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Thms

/-! Acyclic named programs with the same external registers. The operational reading
executes the flattened forward graph, including for dominance-scoped SSA. -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.Version.Equivalence

variable {V L F G : Type} [DecidableEq V] [DecidableEq L]

/-- All dominance-scoped programs with external inputs at version zero. -/
structure Lexical (V L F : Type) [DecidableEq V] where
  body : Region (V × ℕ) L F
  scope : ∃ Γ, (∀ p ∈ Γ, p.2 = 0) ∧ body.IsSSA Γ

def Lexical.rename (h : F → G) (r : Lexical V L F) : Lexical V L G :=
  ⟨r.body.mapOp h, r.scope.imp fun Γ a => ⟨a.1, (Region.isSSA_mapOp h _ Γ).mpr a.2⟩⟩

def normalize (r : Region V L F) : Lexical V L F :=
  ⟨versionTop r, initCtx r, by simp [initCtx], versionTop_isSSA r⟩

/-- Choose fresh original registers on the finite support, preserving version zero. -/
noncomputable def lower [Infinite V] (r : Lexical V L F) : Region V L F :=
  r.body.rename (RoundTrip.deversion r.body.vars)

/-- A witness for the label type, used only to make the exit projection total. -/
def label : Region V L F → L
  | .br ℓ _ => ℓ
  | .let1 _ _ r | .let2 _ _ _ r | .case _ _ r _ _ | .join _ _ _ r => label r

variable {M : Type → Type} [Monad M] {α : Type}

/-- Run the actual forward block table. The flattening theorem rules out internal-path
exits, so the choice in the second arm has no effect. -/
def execute (m : Model F M α) (r : Region V L F) (σ : V → α) : M (L × α) :=
  (fun e => (Sum.elim id (fun _ => label r) e.1, e.2.1)) <$> (CFG.flatten r).run m σ

variable (V L M α)

/-- Compositional store denotation, hiding only the final register file. -/
def rtl : Presentation M α (V → α) (M (L × α)) where
  Code := Region V L
  rename := Region.mapOp
  observe m r σ := r.evalObs m.1 σ
  reduct h m r σ := Region.evalObs_mapOp h m.1 r σ

/-- Compositional lexical denotation. Off-zero initial values are irrelevant. -/
def ssa : Presentation M α (V → α) (M (L × α)) where
  Code F := Lexical V L F
  rename := Lexical.rename
  observe m r σ := r.body.evalSSA m.1 (σ ∘ Prod.fst)
  reduct h m r σ := Region.evalSSA_mapOp h m.1 r.body (σ ∘ Prod.fst)

end Silmaril.SSA.LambdaRTL.Version.Equivalence
