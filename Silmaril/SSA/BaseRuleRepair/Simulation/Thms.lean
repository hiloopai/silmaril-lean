module

public import Silmaril.SSA.RuleCorrespondence.Simulation
import Silmaril.Proofs.SSA.BaseRuleRepair.Simulation

/-!
# Variant simulation without inlining the loop bodies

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

/-- Partial fix unfolding with a stoup let. Both sides are typed by the displayed premises. -/
theorem unfold_let (hs : Der Sg E (.lab .part L s K))
    (ht : Der Sg E (.lab .part (.prod K J) t J)) :
    Der Sg E (.eqLab L (.fix s t) (.slet (.pair s (.fix s t)) t) J) :=
  Proofs.unfold_let hs ht

/-- Uniqueness for a decreasing body when the fixed point equation uses a stoup let. -/
theorem unique_let {O : S.Ty} {N : LTyR I (O :: Γ) j} {u : RTm I Γ l (.lab j)}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (wf : WellFounded ρ) (smaller : Der Sg E (.lab .part (.prod K.wk (N.lower ρ hρ)) t.wk N))
    (hs : Der Sg E (.lab .part L s K))
    (fixed : Der Sg E (.eqLab L u (.slet (.pair s u) t) N.ex)) :
    Der Sg E (.eqLab L u (.fix s t) N.ex) :=
  Proofs.unique_let ρ hρ wf smaller hs fixed

/-- Simulation with stoup lets throughout. No substituted typing is assumed. -/
theorem variant_let {O : S.Ty} {N : LTyR I (O :: Γ) j}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (wf : WellFounded ρ) (smaller : Der Sg E (.lab .part (.prod K.wk (N.lower ρ hρ)) t.wk N))
    (hs : Der Sg E (.lab .part L s K))
    (ht' : Der Sg E (.lab .part (.prod K J') t' J')) (hh : Der Sg E (.lab .part J' h N.ex))
    (square : Der Sg E (.eqLab (.prod K J')
      (.slet (.pair (.fst .stoup) (.slet (.snd .stoup) h)) t) (.slet t' h) N.ex)) :
    Der Sg E (.eqLab L (.fix s t) (.slet (.fix s t') h) N.ex) :=
  Proofs.variant_let ρ hρ wf smaller hs ht' hh square

end SSA.BaseRuleRepair
