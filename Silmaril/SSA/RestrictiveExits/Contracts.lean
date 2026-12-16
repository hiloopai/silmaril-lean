module

public import Silmaril.SSA.RestrictiveExits.Defs
public import Silmaril.SSA.Conservativity.Defs

/-! # Testing the domain of a restrictive exit contract -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

open _root_.SSA.Conservativity (Refinement)

def entries : {p : S.CTy} → Refinement T Γ p → I.env Γ → Family T (I.lab (shape p))
  | .reg, P, γ => fun _ => P.sat γ
  | .lab _, M, γ => M.at γ

/-- Test only the first program against the requested refinement. Neither a
typing derivation nor annotations on an equational path are part of the test. -/
def Admits (Sg : Specs I) (B : S.Ty) (L : LTyR T.parts Γ l) (u : CTm T Γ l p)
    (P : Refinement T Γ p) : Prop :=
  ∀ γ, entries (p := p) P γ ≤ wp Sg B u γ (L.at γ)

/-- The specification preserves the owned state, even for abstract post-states
which the machine might never produce. The condition is local to one symbol. -/
def Unchanged (Sg : Specs I) (f : S.EOp) : Prop :=
  ∀ a g x w w', w ∈ (Sg.sp f).pre a g → w' ∈ (Sg.sp f).post a g x → w' = w

/-- Check preservation only if the effect algebra grades some invocation as read-only. -/
def RespectsRO (Sg : Specs I) (𝓔 : CEffAlg T) (f : S.EOp) : Prop :=
  ∀ {Γ : Ctx S} (v : Tm S .pure Γ (S.esrc f)), 𝓔.pred .ro (𝓔.act f v) → Unchanged Sg f

/-- An actual typing of one endpoint using the specified rules. Region effects
are existential and the mode may be either partial or total. -/
def TypedOn (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (R : CRule → Prop) (μ : Mode)
    (L : LTyR T.parts Γ l) : {p : S.CTy} → LTm S Γ l p → Refinement T Γ p → Prop
  | .reg, r, P => ∃ ε, CDerOn Sg 𝓔 Ax R (.reg μ L (r.emb T) P ε)
  | .lab _, t, M => CDerOn Sg 𝓔 Ax R (.lab μ L (t.emb T) M)

end Silmaril.SSA.RestrictiveExits
