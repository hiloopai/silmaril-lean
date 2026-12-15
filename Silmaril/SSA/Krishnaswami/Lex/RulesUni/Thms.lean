module

public import Silmaril.SSA.Krishnaswami.Lex.RulesUni.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Lex.RulesUni

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/RulesUni.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ Δ : Ctx S} {L : Ctx S} {A B : S.Ty}

/-- (∗∗) of ssa.md §2.7: for a region `q` in label context `L, ℓ`,
`⟦q where ℓ(x) : {br κ e}⟧_{L,κ} = ⟦q⟧_{L,ℓ}[k|_L ⋆ ⟨⟨⟩, λx. π_κ(k)(e)⟩ / k']`. -/
theorem tr_wh_jump (q : Rgn S Δ (A :: L)) (e : Tm S .pure (A :: Δ) B) :
    LEqv (wh [A] (q.lren (Ren.wk (A := B)).lift) (Blocks.one (br (.s .z) e))).tr
      (q.tr.ssubst (pair (fst stoup) (lam (app (snd stoup) e)))) :=
  proof_tr_wh_jump q e

/-- uni, ssa.md §2.7: for pure `e`, if `let y = e; s ≈ t where ℓ(x) : {br κ e}` then
`(r where ℓ(x) : {br κ e}) where κ(y) : {s} ≈ r where ℓ(x) : {t}`. -/
theorem uni (e : Tm S .pure (A :: Γ) B) (s : Rgn S (B :: Γ) (B :: L))
    (t : Rgn S (A :: Γ) (A :: L)) (r : Rgn S Γ (A :: L))
    (h : Eqv (let_ e (s.ren Ren.wk.lift))
      (wh [A] (t.lren Ren.wk.lift) (Blocks.one (br (.s .z) (e.ren Ren.wk.lift))))) :
    Eqv (wh [B] (wh [A] (r.lren Ren.wk.lift) (Blocks.one (br (.s .z) e))) (Blocks.one s))
      (wh [A] r (Blocks.one t)) :=
  proof_uni e s t r h

end Rgn

end SSA
