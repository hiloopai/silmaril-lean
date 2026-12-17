module

public import Silmaril.SSA.BasePreservation.ObservedBlock.Thms
public import Silmaril.SSA.BasePreservation.StagedObservation.Thms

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

end SSA.HeapTypicality.Observed
