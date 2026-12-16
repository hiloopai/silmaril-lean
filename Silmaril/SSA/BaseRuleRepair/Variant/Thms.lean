module

public import Silmaril.SSA.BaseRuleRepair.Simulation.Thms
public import Silmaril.SSA.BaseRuleRepair.Projection.Thms
import Silmaril.Proofs.SSA.BaseRuleRepair.Variant

/-!
# Variant simulation at the endpoints of the source square

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.6, 4.11 and proof §1.9.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair

open Ref Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k j j' : S.LTy}
  {L : LTyR I Γ l} {K : LTyR I Γ k} {J : LTyR I Γ j} {J' : LTyR I Γ j'}
  {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k j) (.lab j)}
  {t' : RTm I Γ (.prod k j') (.lab j')} {h : RTm I Γ j' (.lab j)}

/-- The contracted variant rule. The last three typings are §4.1 endpoints:
both sides of the square and the right side of the conclusion. -/
theorem variant {O : S.Ty} {N : LTyR I (O :: Γ) j}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (wf : WellFounded ρ) (smaller : Der Sg E (.lab .part (.prod K.wk (N.lower ρ hρ)) t.wk N))
    (hs : Der Sg E (.lab .part L s K))
    (ht' : Der Sg E (.lab .part (.prod K J') t' J')) (hh : Der Sg E (.lab .part J' h N.ex))
    (hx : Der Sg E (.lab .part (.prod K J')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) N.ex))
    (hz : Der Sg E (.lab .part (.prod K J') (h.ssubst t') N.ex))
    (hu : Der Sg E (.lab .part L (h.ssubst (.fix s t')) N.ex))
    (square : Der Sg E (.eqLab (.prod K J')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') N.ex)) :
    Der Sg E (.eqLab L (.fix s t) (h.ssubst (.fix s t')) N.ex) :=
  Proofs.variant ρ hρ wf smaller hs ht' hh hx hz hu square

/-- Normalize a label typing, including its stoup, to the effect-implicit
convention of §4.1. The mode and all assertions stay unchanged. -/
theorem erase {m : Mode} (d : Der Sg E (.lab m L s K)) :
    Der Sg E (.lab m (L.set .none) s (K.set .none)) :=
  Proofs.erase d

/-- No alignment of effect guarantees is needed. Apply `erase` separately to
each typing and rewrite the erased records to their common assertions. -/
theorem variant_ungraded {O : S.Ty} {N : LTyR I (O :: Γ) j}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (wf : WellFounded ρ)
    (smaller : Der Sg E (.lab .part ((K.wk.prod (N.lower ρ hρ)).set .none) t.wk (N.set .none)))
    (hs : Der Sg E (.lab .part (L.set .none) s (K.set .none)))
    (ht' : Der Sg E (.lab .part ((K.prod J').set .none) t' (J'.set .none)))
    (hh : Der Sg E (.lab .part (J'.set .none) h (N.ex.set .none)))
    (hx : Der Sg E (.lab .part ((K.prod J').set .none)
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (N.ex.set .none)))
    (hz : Der Sg E (.lab .part ((K.prod J').set .none) (h.ssubst t') (N.ex.set .none)))
    (hu : Der Sg E (.lab .part (L.set .none) (h.ssubst (.fix s t')) (N.ex.set .none)))
    (square : Der Sg E (.eqLab (.prod K J')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') N.ex)) :
    Der Sg E (.eqLab L (.fix s t) (h.ssubst (.fix s t')) N.ex) :=
  Proofs.variant_ungraded ρ hρ wf smaller hs ht' hh hx hz hu square

end SSA.BaseRuleRepair
