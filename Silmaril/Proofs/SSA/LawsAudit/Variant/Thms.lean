module

public import Silmaril.SSA.Krishnaswami.Conc.Rules.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaStar.Thms

/-!
# Simulation by a variant in the concurrent derivation system

New proof for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/equations.md`
§§4.6 and 4.11. See `NOTICES/KrishnaswamiSSA`. Adapted from Silmaril's
`RuleCorrespondence.derive_variant` for the base calculus.
-/

public section

namespace SSA.LawsAudit.Variant.Proofs

open Ref Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k j j' : S.LTy} {O : S.Ty} {b : Bool}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {J' : LTyR T.parts Γ j'}
  {N : LTyR T.parts (O :: Γ) j} {s : CTm T Γ l (.lab k)}
  {t : CTm T Γ (.prod k j) (.lab j)} {t' : CTm T Γ (.prod k j') (.lab j')}
  {h : CTm T Γ j' (.lab j)}

private theorem identity_subst {Z : S.CTy} (v : CTm T Γ l Z) : v.ssubst .stoup = v := by
  induction v <;> simp only [CTm.ssubst, CTm.wk, CTm.ren, *]

private theorem wrap {v : CTm T Γ l (.lab k)} (hv : CDer Sg E Ax (.lab .part L v K)) :
    CDer Sg E Ax (.eqLab b L (.slet .stoup v) v K) := by
  have hr : CDer Sg E Ax (.lab .part L (v.ssubst .stoup) K) := by
    rwa [identity_subst]
  simpa only [identity_subst] using CDer.stoupBetaLab (b := b) (.sletLab .part (.stoup .part) hv) hr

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
    CDer Sg E Ax (.eqLab b L (.fix s t) (.slet (.fix s t') h) N.ex) := by
  have ht : CDer Sg E Ax (.lab .part (.prod K N.ex) t N.ex) :=
    .exLab .part (.narrowLab .part smaller (.prod (.refl _) (.ex_wk_lower ρ hρ N)))
  -- Keep the changing blocks behind a stoup let when unfolding.
  let v := CTm.slet .stoup t
  let v' := CTm.slet .stoup t'
  have small : CDer Sg E Ax (.lab .part (.prod K.wk (N.lower ρ hρ)) v.wk N) :=
    .sletLab .part (.stoup .part) smaller
  have hv' : CDer Sg E Ax (.lab .part (.prod K J') v' J') :=
    .sletLab .part (.stoup .part) ht'
  have e₁ := CDer.congFix (b := b) (.reflLab hs) (wrap ht)
  have e₂ := CDer.congFix (b := b) (.reflLab hs) (wrap ht')
  have loop := CDer.fix hs hv'
  have q := CDer.pair .part hs loop
  have lifted := CDer.congSletLab (.reflLab q)
    (square.transLab (.congSletLab (wrap ht').symmLab (.reflLab hh)))
  have body : CDer Sg E Ax (.lab .part (.prod K J')
      (.slet (.pair (.fst .stoup) (.slet (.snd .stoup) h)) t) N.ex) :=
    .sletLab .part (.pair .part (.fst .part (.stoup .part)) (.sletLab .part (.snd .part (.stoup .part)) hh)) ht
  have a := CDer.stoupBetaLab (b := b) (.sletLab .part q body)
    (.sletLab .part (.pair .part (.fst .part q) (.sletLab .part (.snd .part q) hh)) ht)
  have unroll := CDer.sletLab .part q ht'
  have c := CDer.stoupBetaLab (b := b) (.sletLab .part q (.sletLab .part hv' hh))
    (.sletLab .part unroll hh)
  have e := a.symmLab.transLab (lifted.transLab c)
  have back := CDer.congSletLab (b := b) (.andBeta2 (.snd .part q) loop) (.reflLab hh)
  have lhs := CDer.congSletLab (.congPair (.andBeta1 (.fst .part q) hs) back) (.reflLab ht)
  have rhs := CDer.congSletLab (b := b) (CDer.fixBeta loop unroll).symmLab (.reflLab hh)
  have fixed := rhs.symmLab.transLab (e.symmLab.transLab lhs)
  have unique := CDer.fixUnique (t := v) ρ hρ wf hs small fixed
  exact e₁.symmLab.transLab (unique.symmLab.transLab (.congSletLab e₂ (.reflLab hh)))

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
    CDer Sg E Ax (.eqLab b L (.fix s t) (h.ssubst (.fix s t')) N.ex) := by
  have ht : CDer Sg E Ax (.lab .part (.prod K N.ex) t N.ex) :=
    .exLab .part (.narrowLab .part smaller (.prod (.refl _) (.ex_wk_lower ρ hρ N)))
  have right := CDer.stoupBetaLab (b := b) (.sletLab .part ht' hh) hz
  have second := CDer.stoupBetaLab (b := b) (.sletLab .part (.snd .part (.stoup .part)) hh) hy
  have whole := CDer.congSletLab (.congPair (.reflLab (.fst .part (.stoup .part))) second) (.reflLab ht)
  have left := whole.transLab (.stoupBetaLab (.sletLab .part (.pair .part (.fst .part (.stoup .part)) hy) ht) hx)
  have expanded := left.transLab (square.transLab right.symmLab)
  have e := simulate_let ρ hρ wf smaller hs ht' hh expanded
  exact e.transLab (.stoupBetaLab (.sletLab .part (.fix hs ht') hh) hu)

end SSA.LawsAudit.Variant.Proofs
