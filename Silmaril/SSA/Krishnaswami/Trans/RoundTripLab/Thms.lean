module

public import Silmaril.SSA.Krishnaswami.Trans.RoundTripLab.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Trans.RoundTripLab

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/RoundTripLab.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace RoundTrip

open LTm Tm

variable {Γ : Ctx S} {K K₀ L M : S.LTy}

/-- `d_{M₁ & M₂}(ιl y, t) = d_{M₁}(y, fst t)`. -/
theorem dispatch_inl {M₁ M₂ : S.LTy} (t : Lbl S Γ K (.prod M₁ M₂)) :
    LEqv ((dispatch (.prod M₁ M₂) (.var .z) t.wk).substTop (.inl (.var .z)))
      (dispatch M₁ (.var .z) (LTm.fst t).wk) :=
  proof_dispatch_inl t

/-- `d_{M₁ & M₂}(ιr y, t) = d_{M₂}(y, snd t)`. -/
theorem dispatch_inr {M₁ M₂ : S.LTy} (t : Lbl S Γ K (.prod M₁ M₂)) :
    LEqv ((dispatch (.prod M₁ M₂) (.var .z) t.wk).substTop (.inr (.var .z)))
      (dispatch M₂ (.var .z) (LTm.snd t).wk) :=
  proof_dispatch_inr t

/-! ## The `fix` case: fix-nat, then fix-unif -/

/-- The two steps of the `fix` case of proofs.md 6.8:
`fix (pack(s)) (k₁. pack(u[⟨unpack(fst k₁), unpack(snd k₁)⟩/k'])) = pack(fix s (k'. u))`. -/
theorem fix_pack {L' : S.LTy} (s : Lbl S Γ K L') (u : Lbl S Γ (.prod L' M) M) :
    LEqv (.fix (pack L' s)
        (pack M (u.ssubst (.pair (unpack L' (.fst .stoup)) (unpack M (.snd .stoup))))))
      (pack M (.fix s u)) :=
  proof_fix_pack s u

/-- proofs.md 6.8, both parts: `C⟦D⟦u⟧⟧(w. ρ)` is `r[θ/k]` for a region `u ≡ r`, and
`d_M(y, t[θ/k])` for a label term `u ≡ t`, where `θ ≡ ⌊w. ρ⌋_L`. -/
theorem C_D : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → (u : LTm S Γ L P) → {K₀ : S.LTy} →
    (ρ : Reg S (L.erase :: Γ) K₀) →
    LEqv ((D u).C (kont P ρ)) (target P (u.ssubst (tab L ρ))) :=
  @proof_C_D S

/-- proofs.md 6.8 (i): `C⟦D⟦r⟧⟧(w. ρ) = r[⌊w. ρ⌋_L/k]` for a region `Γ | k : L ⊢ r : R`. -/
theorem C_D_reg (r : Reg S Γ L) (ρ : Reg S (L.erase :: Γ) K₀) :
    LEqv ((D r).C ρ) (r.ssubst (tab L ρ)) :=
  C_D r ρ

/-- proofs.md 6.8 (ii): `C⟦D_y⟦t⟧⟧(w. ρ) = d_M(y, t[⌊w. ρ⌋_L/k])` in context `Γ, y : |M|`, for a
label term `Γ | k : L ⊢ t : M`. -/
theorem C_D_lab (t : Lbl S Γ L M) (ρ : Reg S (L.erase :: Γ) K₀) :
    LEqv ((D t).C ρ.wk₁) (dispatch M (.var .z) (t.ssubst (tab L ρ)).wk) :=
  C_D t ρ

/-- proofs.md 6.8, corollary: `C⟦D⟦r⟧⟧(w. d_L(w, k)) = r`. -/
theorem C_D_dispatch (r : Reg S Γ L) :
    LEqv ((D r).C (dispatch L (.var .z) .stoup)) r :=
  (C_D_reg r _).trans ((LEqv.ssubst_right r (LEqv.tab_dispatch_stoup L)).trans
    (.of_eq (LTm.ssubst_stoup r)))

/-- The corollary of proofs.md 6.8 for label terms:
`C⟦D_y⟦t⟧⟧(w. d_L(w, k)) = d_M(y, t)`. -/
theorem C_D_dispatch_lab (t : Lbl S Γ L M) :
    LEqv ((D t).C (dispatch L (.var .z) .stoup).wk₁) (dispatch M (.var .z) t.wk) :=
  (C_D_lab t _).trans (LEqv.dispatch_congr M _ (LEqv.wk
    ((LEqv.ssubst_right t (LEqv.tab_dispatch_stoup L)).trans (.of_eq (LTm.ssubst_stoup t)))))

end RoundTrip

end SSA
