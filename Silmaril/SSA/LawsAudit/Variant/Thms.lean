module

public import Silmaril.SSA.Krishnaswami.Conc.Rules.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaStar.Thms
import Silmaril.Proofs.SSA.LawsAudit.Variant.Thms

/-!
# Simulation by a variant in the concurrent derivation system

New proof for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/equations.md`
§§4.6 and 4.11. See `NOTICES/KrishnaswamiSSA`. Adapted from Silmaril's
`RuleCorrespondence.derive_variant` for the base calculus.
-/

public section

namespace SSA.LawsAudit.Variant

open Ref Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k j j' : S.LTy} {O : S.Ty} {b : Bool}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {J' : LTyR T.parts Γ j'}
  {N : LTyR T.parts (O :: Γ) j} {s : CTm T Γ l (.lab k)}
  {t : CTm T Γ (.prod k j) (.lab j)} {t' : CTm T Γ (.prod k j') (.lab j')}
  {h : CTm T Γ j' (.lab j)}

/-- With explicit stoup lets, only the two round typings, the base and
the mediator are required. No closure of the signature or substitution
of a typing derivation is needed. -/
theorem simulate_let
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (wf : WellFounded ρ)
    (smaller : CDer Sg E Ax (.lab .part (.prod K.wk (N.lower ρ hρ)) t.wk N))
    (hs : CDer Sg E Ax (.lab .part L s K))
    (ht' : CDer Sg E Ax (.lab .part (.prod K J') t' J'))
    (hh : CDer Sg E Ax (.lab .part J' h N.ex))
    (square : CDer Sg E Ax (.eqLab b (.prod K J')
      (.slet (.pair (.fst .stoup) (.slet (.snd .stoup) h)) t) (.slet t' h) N.ex)) :
    CDer Sg E Ax (.eqLab b L (.fix s t) (.slet (.fix s t') h) N.ex) :=
  Proofs.simulate_let ρ hρ wf smaller hs ht' hh square

/-- For the contracted display in §4.6 keep the partial typings of
the two sides of the square, the back-edge map and the right endpoint.
No totality, determinism, nonblocking or typing of either unrolling is needed. -/
theorem simulate
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (wf : WellFounded ρ)
    (smaller : CDer Sg E Ax (.lab .part (.prod K.wk (N.lower ρ hρ)) t.wk N))
    (hs : CDer Sg E Ax (.lab .part L s K))
    (ht' : CDer Sg E Ax (.lab .part (.prod K J') t' J'))
    (hh : CDer Sg E Ax (.lab .part J' h N.ex))
    (hy : CDer Sg E Ax (.lab .part (.prod K J') (h.ssubst (.snd .stoup)) N.ex))
    (hx : CDer Sg E Ax (.lab .part (.prod K J')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) N.ex))
    (hz : CDer Sg E Ax (.lab .part (.prod K J') (h.ssubst t') N.ex))
    (hu : CDer Sg E Ax (.lab .part L (h.ssubst (.fix s t')) N.ex))
    (square : CDer Sg E Ax (.eqLab b (.prod K J')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') N.ex)) :
    CDer Sg E Ax (.eqLab b L (.fix s t) (h.ssubst (.fix s t')) N.ex) :=
  Proofs.simulate ρ hρ wf smaller hs ht' hh hy hx hz hu square

end SSA.LawsAudit.Variant
