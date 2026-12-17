module

public import Silmaril.SSA.BasePreservation.ObservedBlock.Thms
public import Silmaril.SSA.BasePreservation.StagedObservation.Thms
public import Silmaril.SSA.RestrictiveExits.Sequential.Backward.Thms
public import Silmaril.SSA.BasePreservation.ObservationRelay.Thms

/-! # Finite heap blocks with observations

Independent extension of **Neel Krishnaswami**'s standard SSA heap calculus.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.HeapTypicality.Observed
open Ref SSA.Std BasePreservation.Escape

variable {N : Type} [DecidableEq N] [Infinite N]

/-- Direct single-exit trees. The indices bound depth and generated names on
each path. Observations need functionality, with no bound on the offered
footprints. All five heap actions are allowed, including scheduler choice. -/
inductive Path (A : sig.Ty) : {Γ : Ctx sig} → ℕ → ℕ → RTm (model N) Γ (.arr A) .reg → Prop
  | jump {Γ d n} (v : Tm sig .pure Γ A) : Path A d n (.app .stoup v)
  | abort {Γ d n} (v : Tm sig .pure Γ .zero) : Path A d n (.abort v)
  | let_ {Γ d n B r} (v : Tm sig .pure Γ B) : Path A d n r → Path A (d + 1) n (.let_ v r)
  | letpair {Γ d n B C r} (v : Tm sig .pure Γ (.prod B C)) :
      Path A d n r → Path A (d + 1) n (.letpair v r)
  | case {Γ d n B C r s} (v : Tm sig .pure Γ (.sum B C)) :
      Path A d n r → Path A d n s → Path A (d + 1) n (.case v r s)
  | op {Γ d n} (f : SEOp) {r} (v : Tm sig .pure Γ (sig.esrc f)) :
      Path A d n r → Path A (d + 1) (cost f + n) (.op f v r)
  | new {Γ d n} {r : RTm (model N) (Addr :: Γ) (.arr A) .reg} :
      Path A d n r → Path A (d + 1) (1 + n) (.new r)
  | observe {Γ d n B r} (H : Assn (model N) (B :: Γ)) :
      (∀ γ, (H.fam γ).Functional) → Path A d n r → Path A (d + 1) n (.observe B H r)

open SepAlg Nom
open Silmaril.SSA.RestrictiveExits.Sequential (action)

/-- Backward safety test for the *inline* tree, ignoring the requested exit.
A real action checks every ordinary separated reply (unit excludes no names).
An observation keeps one witness and residual frame, but must check every
compatible footprint for that witness. This calculation is used only on `Path`. -/
noncomputable def safe : {Γ : Ctx sig} → {l : sig.LTy} → {i : sig.CTy} →
    RTm (model N) Γ l i → (model N).env Γ → Set (Heap N)
  | _, _, _, .app .stoup _, _ | _, _, _, .abort _, _ => Set.univ
  | _, _, _, .let_ v r, γ => safe r (γ, (model N).val v γ)
  | _, _, _, .letpair v r, γ => safe r ((γ, ((model N).val v γ).1), ((model N).val v γ).2)
  | _, _, _, .case v r s, γ =>
    Sum.elim (fun a => safe r (γ, a)) (fun b => safe s (γ, b)) ((model N).val v γ)
  | _, _, _, .op f v r, γ => action (specs N) .unit f ((model N).val v γ) (fun a => safe r (γ, a))
  | _, _, _, .new r, γ => {w | ∀ b : N, b ∉ supp γ → w ∈ safe r (γ, b)}
  | _, _, _, .observe _ H r, γ =>
    {w | ∃ b p g, p ∈ H.sat (γ, b) ∧ Join p g w ∧
      ∀ q ∈ H.sat (γ, b), ∀ u, Join q g u → u ∈ safe r (γ, b)}
  | _, _, _, _, _ => ∅

open BasePreservation

/-- At a replacement site, check only its producer. The enclosing
derivation supplies the original typing. -/
def passes (s : Site N) : Prop :=
  (∃ d n, Path s.A d n s.c) ∧ ∀ γ, s.P.sat γ ⊆ safe s.c γ

/-- Apply the heap test at replacements, keeping all other inference rules. -/
abbrev Checked (j : Site.J N) := ProtectedNames.WithSites passes j

end SSA.HeapTypicality.Observed
