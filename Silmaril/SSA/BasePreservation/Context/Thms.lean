module

public import Silmaril.SSA.BasePreservation.Context.Defs
import Silmaril.Proofs.SSA.BasePreservation.Context.Transport

/-! Contextual S7 contractions in Neel Krishnaswami's base calculus.
These are new proofs. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.BasePreservation

open Nom Ref BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N]

section

variable {S : Sig} {W : Type} [NomSepAlg N W] {I : Model N S W}
  {Γ Δ : Ctx S} {l : S.LTy} {X : S.CTy}

/-- The pass commutes with arbitrary pure substitutions under both kinds of binder. -/
theorem Contract.subst {r s : RTm I Γ l X} (c : Contract r s) (σ : Subst Γ Δ) :
    Contract (r.subst σ) (s.subst σ) :=
  Proofs.contract_subst c σ

/-- Apply a contraction under a hidden ghost or a total loop's variant. -/
theorem Contract.wk {r s : RTm I Γ l X} (c : Contract r s) (A : S.Ty) :
    Contract (r.wk (A := A)) s.wk :=
  Proofs.contract_wk c A

variable {E : EffAlg I} {T : Specs I} {m : Mode} {L : LTyR I Γ l}
  {P : Assn I Γ} {ε : E.E Γ} {k : S.LTy} {M : LTyR I Γ k}

/-- Preserve exact effects in either mode. Arrow contraction uses reflection
of the order on meanings back to the order on effects. -/
theorem contract_reg (h : Structural E) (a : ArrowBounds E)
    (he : ∀ {Δ} (Q : Assn I Δ) (d e : E.E Δ), (E.fx d).le (E.fx e) → E.le Q d e)
    {r s : RTm I Γ l .reg} (c : Contract r s)
    (d : On T E Regular (.reg m L r P ε)) : Der T E (.reg m L s P ε) :=
  Proofs.contract_reg h a he c d

/-- Preserve all entries of the label type, including variant-indexed entries. -/
theorem contract_lab (h : Structural E) (a : ArrowBounds E)
    (he : ∀ {Δ} (Q : Assn I Δ) (d e : E.E Δ), (E.fx d).le (E.fx e) → E.le Q d e)
    {t u : RTm I Γ l (.lab k)} (c : Contract t u)
    (d : On T E Regular (.lab m L t M)) : Der T E (.lab m L u M) :=
  Proofs.contract_lab h a he c d

end

variable {T : Specs (Std.model N)} {Γ : Ctx Std.sig} {l k : Std.sig.LTy}
  {m : Mode} {L : LTyR (Std.model N) Γ l} {M : LTyR (Std.model N) Γ k}
  {P : Assn (Std.model N) Γ} {ε : Fx} {r s : RTm (Std.model N) Γ l .reg}
  {t u : RTm (Std.model N) Γ l (.lab k)}

/-- The standard effect table reflects its meanings, for arbitrary contracts. -/
theorem Contract.heap_reg (c : Contract r s)
    (d : On T (HeapTypicality.effects N) Regular (.reg m L r P ε)) :
    Der T (HeapTypicality.effects N) (.reg m L s P ε) :=
  (heap_structural N).elim fun h => contract_reg h (heap_arrowBounds N) (fun _ _ _ h => h) c d

theorem Contract.heap_lab (c : Contract t u)
    (d : On T (HeapTypicality.effects N) Regular (.lab m L t M)) :
    Der T (HeapTypicality.effects N) (.lab m L u M) :=
  (heap_structural N).elim fun h => contract_lab h (heap_arrowBounds N) (fun _ _ _ h => h) c d

/-- Allow effect transfer throughout the source proof by forgetting the final grade. -/
theorem Contract.loose_reg (c : Contract r s)
    (d : On T (HeapTypicality.effects N) Standard.NoInv (.reg m L r P ε)) :
    Der T (HeapTypicality.effects N) (.reg m L s P Fx.none) :=
  .narrowReg (c.heap_reg (Standard.erase_reg d)) (SubD.seq L .none)

/-- All entry assertions and the original stoup survive effect erasure. -/
theorem Contract.loose_lab (c : Contract t u)
    (d : On T (HeapTypicality.effects N) Standard.NoInv (.lab m L t M)) :
    Der T (HeapTypicality.effects N) (.lab m L u (M.set .none)) := by
  rw [← Standard.seq_none]
  exact .narrowLab (c.heap_lab (Standard.erase_lab d)) (SubD.seq L .none)

end SSA.BasePreservation
