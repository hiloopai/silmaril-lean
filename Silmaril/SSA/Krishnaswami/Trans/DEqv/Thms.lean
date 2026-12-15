module

public import Silmaril.SSA.Krishnaswami.Trans.DSubst.Thms
public import Silmaril.SSA.Krishnaswami.Trans.CSubst.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Dispatch.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Derived.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Trans.DEqv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/DEqv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `D` and the equational theories (proofs.md §6.4, §6.5, §6.7)

The syntactic results about the translation `D` from λ_lab to λ_iter (`LTm.D`,
`SSA/Trans/Defs.lean`).  All of them are derivations in the equational theory `Eqv` of λ_iter.
The translation of a label term has one more variable than the label term (`CTy.ext`); it is
the newest variable of the context, written `y` below.

* 6.4 (Lemma 4.3 of the notes), `D` and substitution for the stoup: `Eqv.D_ssubst` is the
  statement for label terms and regions at once, in the form "the translation of `u[t/k']` is
  provably equal to the translation of `let k' = t; u`".  Its two instances are
  `Eqv.D_ssubst_reg` (6.4(i): `D⟦r[t/k']⟧ ≈ let y = D⟦r⟧; D_y⟦t⟧`) and `Eqv.D_ssubst_lbl`
  (6.4(ii): `D_y⟦s[t/k']⟧ ≈ let y' = D_y⟦s⟧; D_y'⟦t⟧`).
* 6.5, `D` preserves the equations: `Eqv.of_LEqv` (label terms and regions at once), with the
  instances `Eqv.of_LEqv_lbl` (6.5(ii)) and `Eqv.of_LEqv_reg` (6.5(iii)).  6.5(i) is
  `Eqv.of_VEqv` (`SSA/Iter/Derived.lean`).  The induction covers every rule of `LEqv`,
  including fix-β, fix-nat, fix-diag and fix-unif.
* 6.7, the round trip from λ_iter: `Eqv.D_Cren` is the statement for `Tm.Cren` with its
  accumulated renaming, `D⟦C⟦a[ρ]⟧(x. r)⟧ ≈ let x = a[ρ]; D⟦r⟧`, and `Eqv.D_C` is the theorem,
  `D⟦C⟦a⟧(x. r)⟧ ≈ let x = a; D⟦r⟧`.  `Eqv.D_C_pure` is the same for a pure term (`Tm.C_up`:
  `C` does not depend on the effect at which a pure term is typed).
* The consequences of 6.7: `Eqv.D_dispatch` (`D⟦d_L(v, t)⟧ ≈ D_y⟦t⟧[v/y]`),
  `Eqv.D_C_dispatch_wk` (`D⟦C⟦a⟧(w. d_L(w, t))⟧ ≈ let w = a; D_w⟦t⟧`, for `t` not mentioning
  `w`), `Eqv.D_C_dispatch` (`D⟦C⟦a⟧(w. d_L(w, k))⟧ ≈ a`) and `Eqv.D_C_app`
  (`D⟦C⟦a⟧(x. k(x))⟧ ≈ a`).

The commutation of `D` with renaming and substitution of values, and the purity of the
translation of a pure term (proofs.md 4.3), are in `SSA/Trans/DSubst.lean`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open Tm

namespace Eqv

/-! ## 6.4: `D` and substitution for the stoup -/

/-- proofs.md 6.4 (Lemma 4.3 of the notes), both parts at once: the translation of a stoup
substitution `u[t/k']` is provably equal to the translation of the stoup let `let k' = t; u`. -/
theorem D_ssubst {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} (u : LTm S Γ M P) (t : Lbl S Γ L M) :
    Eqv (LTm.D (u.ssubst t)) (LTm.sletD P (LTm.D u) (LTm.D t)) :=
  proof_D_ssubst u t

/-- proofs.md 6.4(i): `D⟦r[t/k']⟧ ≈ let y = D⟦r⟧; D_y⟦t⟧`. -/
theorem D_ssubst_reg {Γ : Ctx S} {L M : S.LTy} (r : Reg S Γ M) (t : Lbl S Γ L M) :
    Eqv (LTm.D (r.ssubst t)) (let_ (LTm.D r) (LTm.D t)) :=
  D_ssubst r t

/-- proofs.md 6.4(ii): `D_y⟦s[t/k']⟧ ≈ let y' = D_y⟦s⟧; D_y'⟦t⟧`. -/
theorem D_ssubst_lbl {Γ : Ctx S} {L M M' : S.LTy} (s : Lbl S Γ M M') (t : Lbl S Γ L M) :
    Eqv (LTm.D (s.ssubst t)) (let_ (LTm.D s) (LTm.D t).wk₁) :=
  proof_D_ssubst_lbl s t

/-! ## Auxiliary equations of λ_iter for the `fix` rules -/

/-- `let w = a; case w {ιl x : b, ιr y : c} ≈ case a {ιl x : b, ιr y : c}`, where the inner
`case` is given over a context without the variables of `a`. -/
theorem let_case_var_wk₁ {Γ : Ctx S} {A B C E : S.Ty} (a : Tm S .imp (E :: Γ) (.sum A B))
    (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C) :
    Eqv (let_ a (case (var .z) b.wk₁ c.wk₁).wk₁) (case a b.wk₁ c.wk₁) :=
  proof_let_case_var_wk₁ a b c

/-- Weakening a loop started at the newest variable, followed by a continuation. -/
theorem wk₁_let_iter_var {Γ : Ctx S} {A B C E : S.Ty} (b : Tm S .imp (A :: Γ) (.sum B A))
    (c : Tm S .imp (B :: Γ) C) :
    (let_ (iter (var .z) b.wk₁) c.wk₁).wk₁ (C := E)
      = let_ (iter (var .z) b.wk₁₂) c.wk₁₂ :=
  proof_wk₁_let_iter_var b c

/-- iter-β for a loop started at the newest variable and followed by a continuation: the form
of fix-β under `D` (proofs.md 6.5). -/
theorem let_iter_var_beta {Γ : Ctx S} {A B C : S.Ty} (b : Tm S .imp (A :: Γ) (.sum B A))
    (c : Tm S .imp (B :: Γ) C) :
    Eqv (let_ (iter (var .z) b.wk₁) c.wk₁)
      (case b c.wk₁ (let_ (iter (var .z) b.wk₁) c.wk₁).wk₁) :=
  proof_let_iter_var_beta b c

/-- Substituting for the initial state of a loop started at the newest variable and followed by
a continuation. -/
theorem subst₁_let_iter_var {Γ : Ctx S} {A B C : S.Ty} (b : Tm S .imp (A :: Γ) (.sum B A))
    (c : Tm S .imp (B :: Γ) C) (v : Tm S .pure Γ A) :
    (let_ (iter (var .z) b.wk₁) c.wk₁).subst₁ v = let_ (iter v.up b) c :=
  proof_subst₁_let_iter_var b c v

/-! ## `D` of the label terms that occur in the `fix` rules -/

/-- `D_y⟦k⟧ ≡ y`. -/
theorem D_stoup {Γ : Ctx S} {L : S.LTy} : LTm.D (.stoup : Lbl S Γ L L) = var .z :=
  proof_D_stoup

/-- `D_y⟦fst k⟧ ≡ ιl y`. -/
theorem D_fst_stoup {Γ : Ctx S} {M₁ M₂ : S.LTy} :
    LTm.D (.fst .stoup : Lbl S Γ (.prod M₁ M₂) M₁) = inl (var .z) :=
  proof_D_fst_stoup

/-- `D_y⟦snd k⟧ ≡ ιr y`. -/
theorem D_snd_stoup {Γ : Ctx S} {M₁ M₂ : S.LTy} :
    LTm.D (.snd .stoup : Lbl S Γ (.prod M₁ M₂) M₂) = inr (var .z) :=
  proof_D_snd_stoup

/-- `D_y⟦t[⟨p, q⟩/k]⟧ ≈ case D_y⟦t⟧ {ιl y₁ : D_y₁⟦p⟧, ιr y₂ : D_y₂⟦q⟧}`: 6.4 followed by the
binding rule for `case`. -/
theorem D_ssubst_pair {Γ : Ctx S} {L M M₁ M₂ : S.LTy} (t : Lbl S Γ (.prod M₁ M₂) M)
    (p : Lbl S Γ L M₁) (q : Lbl S Γ L M₂) :
    Eqv (LTm.D (t.ssubst (.pair p q))) (case (LTm.D t) (LTm.D p).wk₁ (LTm.D q).wk₁) :=
  proof_D_ssubst_pair t p q

/-- `D_y⟦u[fst k/k₀]⟧ ≈ ιl D_y⟦u⟧`. -/
theorem D_ssubst_fst_stoup {Γ : Ctx S} {L M M₂ : S.LTy} (u : Lbl S Γ L M) :
    Eqv (LTm.D (u.ssubst (.fst .stoup : Lbl S Γ (.prod L M₂) L))) (inl (LTm.D u)) :=
  proof_D_ssubst_fst_stoup u

/-- `D_y⟦u[snd k/k₀]⟧ ≈ ιr D_y⟦u⟧`. -/
theorem D_ssubst_snd_stoup {Γ : Ctx S} {L M M₁ : S.LTy} (u : Lbl S Γ L M) :
    Eqv (LTm.D (u.ssubst (.snd .stoup : Lbl S Γ (.prod M₁ L) L))) (inr (LTm.D u)) :=
  proof_D_ssubst_snd_stoup u

/-! ## 6.5: `D` preserves the equations -/

/-- proofs.md 6.5(ii) and (iii): `D` sends provably equal label terms, and provably equal
regions, of λ_lab to provably equal terms of λ_iter.  (6.5(i) is `Eqv.of_VEqv`.) -/
theorem of_LEqv {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P} (h : LEqv u u') :
    Eqv (LTm.D u) (LTm.D u') :=
  proof_of_LEqv h

/-- proofs.md 6.5(ii): if `t = t'` as label terms then `D_y⟦t⟧ ≈ D_y⟦t'⟧`. -/
theorem of_LEqv_lbl {Γ : Ctx S} {L M : S.LTy} {t t' : Lbl S Γ L M} (h : LEqv t t') :
    Eqv (LTm.D t) (LTm.D t') :=
  of_LEqv h

/-- proofs.md 6.5(iii): if `r = r'` as regions then `D⟦r⟧ ≈ D⟦r'⟧`. -/
theorem of_LEqv_reg {Γ : Ctx S} {L : S.LTy} {r r' : Reg S Γ L} (h : LEqv r r') :
    Eqv (LTm.D r) (LTm.D r') :=
  of_LEqv h

end Eqv

/-! ## 6.7: the round trip from λ_iter -/

/-- `C⟦v⟧(x. r)` for a pure `v` does not depend on the effect at which `v` is typed. -/
theorem Tm.C_up {ε : Eff} {Γ : Ctx S} {A : S.Ty} {L : S.LTy} (v : Tm S .pure Γ A)
    (r : Reg S (A :: Γ) L) : (v.up (ε := ε)).C r = v.C r :=
  Tm.Cren_up v _ r

namespace Eqv

/-- proofs.md 6.7, generalized to `Tm.Cren` with its accumulated renaming:
`D⟦C⟦a[ρ]⟧(x. r)⟧ ≈ let x = a[ρ]; D⟦r⟧`. -/
theorem D_Cren : {Γ Δ : Ctx S} → {A : S.Ty} → {L : S.LTy} → (a : Tm S .imp Γ A) →
    (ρ : Ren Γ Δ) → (r : Reg S (A :: Δ) L) →
    Eqv (LTm.D (a.Cren ρ r)) (let_ (a.ren ρ) (LTm.D r)) :=
  @proof_D_Cren S

/-- proofs.md 6.7: `D⟦C⟦a⟧(x. r)⟧ ≈ let x = a; D⟦r⟧`. -/
theorem D_C {Γ : Ctx S} {A : S.Ty} {L : S.LTy} (a : Tm S .imp Γ A) (r : Reg S (A :: Γ) L) :
    Eqv (LTm.D (a.C r)) (let_ a (LTm.D r)) :=
  proof_D_C a r

/-- proofs.md 6.7 for a pure term, which enters the equation through subsumption:
`D⟦C⟦v⟧(x. r)⟧ ≈ let x = v; D⟦r⟧`. -/
theorem D_C_pure {Γ : Ctx S} {A : S.Ty} {L : S.LTy} (v : Tm S .pure Γ A)
    (r : Reg S (A :: Γ) L) : Eqv (LTm.D (v.C r)) (let_ v.up (LTm.D r)) := by
  have h := D_C v.up r
  rwa [Tm.C_up] at h

/-- `(D_y⟦fst t⟧)[w/y] ≡ D_y⟦t⟧[ιl w/y]`, with `t` weakened by `w`. -/
theorem D_fst_wk_subst₁_var {Γ : Ctx S} {K L M : S.LTy} (t : Lbl S Γ K (.prod L M)) :
    (LTm.D (.fst (t.wk (B := L.erase)))).subst₁ (.var .z)
      = (LTm.D t).substTop (inl (var .z)) :=
  proof_D_fst_wk_subst₁_var t

/-- `(D_y⟦snd t⟧)[w/y] ≡ D_y⟦t⟧[ιr w/y]`, with `t` weakened by `w`. -/
theorem D_snd_wk_subst₁_var {Γ : Ctx S} {K L M : S.LTy} (t : Lbl S Γ K (.prod L M)) :
    (LTm.D (.snd (t.wk (B := M.erase)))).subst₁ (.var .z)
      = (LTm.D t).substTop (inr (var .z)) :=
  proof_D_snd_wk_subst₁_var t

/-- proofs.md 6.7, the auxiliary fact: `D⟦d_L(v, t)⟧ ≈ D_y⟦t⟧[v/y]`. -/
theorem D_dispatch : {Γ : Ctx S} → {K : S.LTy} → (L : S.LTy) → (v : Tm S .pure Γ L.erase) →
    (t : Lbl S Γ K L) → Eqv (LTm.D (LTm.dispatch L v t)) ((LTm.D t).subst₁ v) :=
  @proof_D_dispatch S

/-- A form of the consequence of 6.7 for an arbitrary label term `t` that does not mention
`w`: `D⟦C⟦a⟧(w. d_L(w, t))⟧ ≈ let w = a; D_w⟦t⟧`. -/
theorem D_C_dispatch_wk {Γ : Ctx S} {K : S.LTy} (L : S.LTy) (a : Tm S .imp Γ L.erase)
    (t : Lbl S Γ K L) :
    Eqv (LTm.D (a.C (LTm.dispatch L (.var .z) t.wk))) (let_ a (LTm.D t)) := by
  have h := (D_C a (LTm.dispatch L (.var .z) t.wk)).trans
    (.let_congr (.refl a) (D_dispatch L (.var .z) t.wk))
  rwa [LTm.D_wk_lbl, wk₁_subst₁_var] at h

/-- proofs.md 6.7, first consequence: `D⟦C⟦a⟧(w. d_L(w, k))⟧ ≈ a` for `Γ ⊢ a : |L|`. -/
theorem D_C_dispatch {Γ : Ctx S} (L : S.LTy) (a : Tm S .imp Γ L.erase) :
    Eqv (LTm.D (a.C (LTm.dispatch L (.var .z) (.stoup : Lbl S (L.erase :: Γ) L L)))) a :=
  proof_D_C_dispatch L a

/-- proofs.md 6.7, second consequence: `D⟦C⟦a⟧(x. k(x))⟧ ≈ a`. -/
theorem D_C_app {Γ : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A) :
    Eqv (LTm.D (a.C (.app (.stoup : Lbl S (A :: Γ) (.arr A) (.arr A)) (.var .z)))) a :=
  D_C_dispatch (.arr A) a

end Eqv

end SSA
