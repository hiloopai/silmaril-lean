module

public import Silmaril.SSA.RuleCorrespondence.Simulation

/-!
# Variant simulation without inlining the loop bodies

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.6, 4.11 and proof §1.9.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair.Proofs

open Ref Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k j j' : S.LTy}
  {L : LTyR I Γ l} {K : LTyR I Γ k} {J : LTyR I Γ j} {J' : LTyR I Γ j'}
  {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k j) (.lab j)}
  {t' : RTm I Γ (.prod k j') (.lab j')} {h : RTm I Γ j' (.lab j)}

private theorem id_cut {P : S.CTy} (v : RTm I Γ l P) : v.ssubst .stoup = v := by
  induction v <;> simp only [RTm.ssubst, RTm.wk, RTm.ren, *]

private theorem wrap (d : Der Sg E (.lab .part L s K)) :
    Der Sg E (.eqLab L (.slet .stoup s) s K) := by
  have c : Der Sg E (.lab .part L (s.ssubst .stoup) K) := by rw [id_cut]; exact d
  simpa only [id_cut] using Der.stoupBetaLab (.sletLab .stoup d) c

/-- Partial fix unfolding with a stoup let. Both sides are typed by the displayed premises. -/
theorem unfold_let (hs : Der Sg E (.lab .part L s K))
    (ht : Der Sg E (.lab .part (.prod K J) t J)) :
    Der Sg E (.eqLab L (.fix s t) (.slet (.pair s (.fix s t)) t) J) := by
  have e := Der.congFix hs.reflLab (wrap ht)
  have d := Der.fix hs (.sletLab .stoup ht)
  have β := Der.fixBeta d (.sletLab (.pair hs d) ht)
  exact e.symmLab.transLab (β.transLab (Der.congSletLab (.congPair hs.reflLab e) ht.reflLab))

/-- Uniqueness for a decreasing body when the fixed point equation uses a stoup let. -/
theorem unique_let {O : S.Ty} {N : LTyR I (O :: Γ) j} {u : RTm I Γ l (.lab j)}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (wf : WellFounded ρ) (smaller : Der Sg E (.lab .part (.prod K.wk (N.lower ρ hρ)) t.wk N))
    (hs : Der Sg E (.lab .part L s K))
    (fixed : Der Sg E (.eqLab L u (.slet (.pair s u) t) N.ex)) :
    Der Sg E (.eqLab L u (.fix s t) N.ex) := by
  have ht : Der Sg E (.lab .part (.prod K N.ex) t N.ex) :=
    .exLab (.narrowLab smaller (.prod (.refl _) (.ex_wk_lower ρ hρ N)))
  have d := Der.fix hs (.sletLab .stoup ht)
  have e := Der.fixUnique (t := .slet .stoup t) ρ hρ wf (.sletLab .stoup smaller) d fixed
  exact e.transLab (Der.congFix hs.reflLab (wrap ht))

/-- Simulation with stoup lets throughout. No substituted typing is assumed. -/
theorem variant_let {O : S.Ty} {N : LTyR I (O :: Γ) j}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (wf : WellFounded ρ) (smaller : Der Sg E (.lab .part (.prod K.wk (N.lower ρ hρ)) t.wk N))
    (hs : Der Sg E (.lab .part L s K))
    (ht' : Der Sg E (.lab .part (.prod K J') t' J')) (hh : Der Sg E (.lab .part J' h N.ex))
    (square : Der Sg E (.eqLab (.prod K J')
      (.slet (.pair (.fst .stoup) (.slet (.snd .stoup) h)) t) (.slet t' h) N.ex)) :
    Der Sg E (.eqLab L (.fix s t) (.slet (.fix s t') h) N.ex) := by
  have ht : Der Sg E (.lab .part (.prod K N.ex) t N.ex) :=
    .exLab (.narrowLab smaller (.prod (.refl _) (.ex_wk_lower ρ hρ N)))
  have loop := Der.fix hs ht'
  have q := Der.pair hs loop
  have left : Der Sg E (.lab .part (.prod K J')
      (.slet (.pair (.fst .stoup) (.slet (.snd .stoup) h)) t) N.ex) :=
    .sletLab (.pair (.fst .stoup) (.sletLab (.snd .stoup) hh)) ht
  have b := Der.stoupBetaLab (.sletLab q left) (.sletLab (.pair q.fst (.sletLab q.snd hh)) ht)
  have back := Der.congSletLab (Der.andBeta2 q.snd loop) hh.reflLab
  have l := b.transLab (Der.congSletLab (.congPair (.andBeta1 q.fst hs) back) ht.reflLab)
  -- Put an identity let around the second body before associating the three lets.
  have c := Der.congSletLab q.reflLab (Der.congSletLab (wrap ht').symmLab hh.reflLab)
  have β := Der.stoupBetaLab (.sletLab q (.sletLab (.sletLab .stoup ht') hh))
    (.sletLab (.sletLab q ht') hh)
  have r := (c.transLab β).transLab (Der.congSletLab (unfold_let hs ht').symmLab hh.reflLab)
  have fixed := r.symmLab.transLab ((Der.congSletLab q.reflLab square).symmLab.transLab l)
  exact (unique_let ρ hρ wf smaller hs fixed).symmLab

end SSA.BaseRuleRepair.Proofs
