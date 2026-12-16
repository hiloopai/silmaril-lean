module

public import Silmaril.SSA.BaseRuleRepair.Simulation.Thms
public import Silmaril.SSA.BaseRuleRepair.Projection.Thms

/-!
# Variant simulation at the endpoints of the source square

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
    Der Sg E (.eqLab L (.fix s t) (h.ssubst (.fix s t')) N.ex) := by
  have ht : Der Sg E (.lab .part (.prod K N.ex) t N.ex) :=
    .exLab (.narrowLab smaller (.prod (.refl _) (.ex_wk_lower ρ hρ N)))
  have e := (RuleCorrespondence.square_iff ht ht' hh (project_lab K hh) hx hz).mp square
  exact (variant_let ρ hρ wf smaller hs ht' hh e).transLab
    (.stoupBetaLab (.sletLab (.fix hs ht') hh) hu)

private theorem none_seq (M : LTyR I Γ k) : M.seq .none = M.set .none := by
  induction M <;> simp_all only [LTyR.seq, LTyR.set, Fx.both, Fx.none, and_false]

/-- Normalize a label typing, including its stoup, to the effect-implicit
convention of §4.1. The mode and all assertions stay unchanged. -/
theorem erase {m : Mode} (d : Der Sg E (.lab m L s K)) :
    Der Sg E (.lab m (L.set .none) s (K.set .none)) := by
  simpa only [none_seq] using d.thenLab .none

private theorem wk_set {A : S.Ty} (K : LTyR I Γ k) :
    (K.wk (A := A)).set .none = (K.set .none).wk := by
  induction K <;> simp_all [LTyR.wk, LTyR.map, LTyR.set]

private theorem ex_set {O : S.Ty} (N : LTyR I (O :: Γ) j) :
    N.ex.set .none = (N.set .none).ex := by
  induction N <;> simp_all [LTyR.ex, LTyR.set]

private theorem lower_set {O : S.Ty} (N : LTyR I (O :: Γ) j)
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) :
    (N.lower ρ hρ).set .none = (N.set .none).lower ρ hρ := by
  induction N <;> simp_all [LTyR.lower, LTyR.set]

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
    Der Sg E (.eqLab L (.fix s t) (h.ssubst (.fix s t')) N.ex) := by
  simp only [LTyR.set, wk_set, lower_set] at smaller
  rw [ex_set] at hh hx hz hu
  have e := square.effEqLab ((K.prod J').set_set .none .none).symm (N.ex.set_set .none .none).symm
  rw [ex_set] at e
  have d := variant ρ hρ wf smaller hs ht' hh hx hz hu e
  rw [← ex_set] at d
  exact d.effEqLab (L.set_set .none .none) (N.ex.set_set .none .none)

end SSA.BaseRuleRepair.Proofs
