module

public import Silmaril.SSA.Krishnaswami.Trans.CSubst.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Eqv.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Trans.CEqv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/CEqv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `C` preserves the equations (proofs.md §6.6)

If `Γ ⊢ a ≈ a' : A` then `C⟦a⟧(x. r) = C⟦a'⟧(x. r)` for every region `r`.

* `Tm.Cren_eqv`: the theorem for `Tm.Cren` at an arbitrary renaming, which is the statement that
  goes through the induction on the derivation; `Tm.C_eqv` is the theorem for `C`.
* One lemma for each axiom of `Eqv`: `Tm.Cren_let_eta`, `Tm.Cren_let_beta`, …, `Tm.Cren_iter_beta`,
  `Tm.Cren_let_iter`, `Tm.Cren_codiag`, `Tm.Cren_unif`.  The four rules for `iter` are reduced to
  equations between loop labels: `Tm.Loop_beta` (fix-β), `Tm.Loop_let` (fix-nat),
  `Tm.Loop_codiag` (fix-nat, then fix-diag) and `Tm.Loop_unif` (fix-unif).
* Derived equations of λ_lab used on the way (`LEqv.let_inl_case`, `LEqv.let_inl_jump`, …).
-/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace LTm

variable {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} {A B C : S.Ty}

theorem case_wk₁_substTop {A' : S.Ty} (r₁ : Reg S (A :: Γ) L) (r₂ : Reg S (B :: Γ) L)
    (v : Tm S .pure (A' :: Γ) (.sum A B)) :
    (LTm.case (.var .z) r₁.wk₁ r₂.wk₁).substTop v = .case v r₁.wk₁ r₂.wk₁ :=
  proof_case_wk₁_substTop r₁ r₂ v

end LTm

namespace LEqv

variable {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} {A B C : S.Ty}

open LTm

theorem let_inl_case (r₁ : Reg S (A :: Γ) L) (r₂ : Reg S (B :: Γ) L) :
    LEqv (.let_ (.inl (.var .z)) (LTm.case (.var .z) r₁.wk₁ r₂.wk₁).wk₁) r₁ :=
  proof_let_inl_case r₁ r₂

theorem let_inr_case (r₁ : Reg S (A :: Γ) L) (r₂ : Reg S (B :: Γ) L) :
    LEqv (.let_ (.inr (.var .z)) (LTm.case (.var .z) r₁.wk₁ r₂.wk₁).wk₁) r₂ :=
  proof_let_inr_case r₁ r₂

theorem let_inl_jump :
    LEqv (.let_ (.inl (.var .z)) (jump : Reg S (.sum B A :: B :: Γ) _))
      (.app (.fst .stoup) (.var .z)) :=
  proof_let_inl_jump

theorem let_inr_jump :
    LEqv (.let_ (.inr (.var .z)) (jump : Reg S (.sum B A :: A :: Γ) _))
      (.app (.snd .stoup) (.var .z)) :=
  proof_let_inr_jump

theorem case_var_eta (r : Reg S (.sum A B :: Γ) L) :
    LEqv (.case (.var .z) (r.wk₁.subst₁ (.inl (.var .z))).wk₁ (r.wk₁.subst₁ (.inr (.var .z))).wk₁)
      r :=
  proof_case_var_eta r

theorem let_pair_letpair (r : Reg S (B :: A :: Γ) L) :
    LEqv (.let_ (.pair (.var (.s .z)) (.var .z))
      ((LTm.letpair (.var .z) (r.ren Ren.wk.lift.lift)).ren (Ren.wk.comp Ren.wk).lift)) r :=
  proof_let_pair_letpair r

theorem letpair_let_pair (r : Reg S (.prod A B :: Γ) L) :
    LEqv (.letpair (.var .z) (.let_ (.pair (.var (.s .z)) (.var .z))
      (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift))) r :=
  proof_letpair_let_pair r

end LEqv

namespace Tm

variable {Γ Γ' Δ Θ : Ctx S} {A A' B C D : S.Ty} {L : S.LTy} {ε : Eff}

open LTm

/-! ## Loops -/

/-- Substituting for the stoup of a loop body: the substitution reaches the two jumps. -/
theorem LoopBody_ssubst {L : S.LTy} (b : Tm S ε (A :: Γ) (.sum B A)) (ρ : Ren Γ Δ)
    (θ : Lbl S Δ L (.prod (.arr B) (.arr A))) :
    (LoopBody b ρ).ssubst θ
      = .lam (b.Cren ρ.lift (.case (.var .z) (.app (.fst θ.wk.wk.wk) (.var .z))
          (.app (.snd θ.wk.wk.wk) (.var .z)))) :=
  proof_LoopBody_ssubst b ρ θ

/-- The same, when the two components of the substituted record are known. -/
theorem LoopBody_ssubst_eqv {L : S.LTy} (b : Tm S ε (A :: Γ) (.sum B A)) (ρ : Ren Γ Δ)
    {θ : Lbl S Δ L (.prod (.arr B) (.arr A))} {s : Lbl S Δ L (.arr B)} {t : Lbl S Δ L (.arr A)}
    (hs : LEqv (.fst θ) s) (ht : LEqv (.snd θ) t) :
    LEqv ((LoopBody b ρ).ssubst θ)
      (.lam (b.Cren ρ.lift (.case (.var .z) (.app s.wk.wk.wk (.var .z))
          (.app t.wk.wk.wk (.var .z))))) :=
  proof_LoopBody_ssubst_eqv b ρ hs ht

/-- Unrolling a loop once (fix-β):
`Loop(b; y. r) = λx. C⟦b⟧(w. case w {ιl y. r; ιr x'. Loop(b; y. r)(x')})`. -/
theorem Loop_beta (b : Tm S ε (A :: Γ) (.sum B A)) (ρ : Ren Γ Δ) (r : Reg S (B :: Δ) L) :
    LEqv (Loop b ρ r)
      (.lam (b.Cren ρ.lift (.case (.var .z) r.wk₁.wk₁ (.app (Loop b ρ r).wk.wk.wk (.var .z))))) :=
  proof_Loop_beta b ρ r

/-! ## The axioms for `let` and the binding rules -/

theorem Cren_let_eta (a : Tm S .imp Γ A) (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L) :
    (Tm.let_ a (.var .z)).Cren ρ r = a.Cren ρ r :=
  proof_Cren_let_eta a ρ r

theorem Cren_let_beta (v : Tm S .pure Γ A) (b : Tm S .imp (A :: Γ) B) (ρ : Ren Γ Δ)
    (r : Reg S (B :: Δ) L) :
    LEqv ((Tm.let_ v.up b).Cren ρ r) ((b.subst₁ v).Cren ρ r) :=
  proof_Cren_let_beta v b ρ r

theorem Cren_let_assoc (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) B) (c : Tm S .imp (B :: Γ) C)
    (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    (Tm.let_ (.let_ a b) c).Cren ρ r = (Tm.let_ a (.let_ b c.wk₁)).Cren ρ r :=
  proof_Cren_let_assoc a b c ρ r

theorem Cren_pop_bind (p : S.POp) (a : Tm S .imp Γ (S.psrc p)) (ρ : Ren Γ Δ)
    (r : Reg S (S.ptrg p :: Δ) L) :
    (Tm.pop p a).Cren ρ r = (Tm.let_ a (.pop p (.var .z))).Cren ρ r :=
  proof_Cren_pop_bind p a ρ r

theorem Cren_eop_bind (f : S.EOp) (a : Tm S .imp Γ (S.esrc f)) (ρ : Ren Γ Δ)
    (r : Reg S (S.etrg f :: Δ) L) :
    (Tm.eop f a).Cren ρ r = (Tm.let_ a (.eop f (.var .z))).Cren ρ r :=
  proof_Cren_eop_bind f a ρ r

theorem Cren_pair_bind (a : Tm S .imp Γ A) (b : Tm S .imp Γ B) (ρ : Ren Γ Δ)
    (r : Reg S (.prod A B :: Δ) L) :
    (Tm.pair a b).Cren ρ r
      = (Tm.let_ a (.let_ b.wk (.pair (.var (.s .z)) (.var .z)))).Cren ρ r :=
  proof_Cren_pair_bind a b ρ r

theorem Cren_inl_bind (a : Tm S .imp Γ A) (ρ : Ren Γ Δ) (r : Reg S (.sum A B :: Δ) L) :
    (Tm.inl a).Cren ρ r = (Tm.let_ a (.inl (.var .z))).Cren ρ r :=
  proof_Cren_inl_bind a ρ r

theorem Cren_inr_bind (a : Tm S .imp Γ B) (ρ : Ren Γ Δ) (r : Reg S (.sum A B :: Δ) L) :
    (Tm.inr a).Cren ρ r = (Tm.let_ a (.inr (.var .z))).Cren ρ r :=
  proof_Cren_inr_bind a ρ r

theorem Cren_letpair_bind (a : Tm S .imp Γ (.prod A B)) (c : Tm S .imp (B :: A :: Γ) C)
    (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    (Tm.letpair a c).Cren ρ r
      = (Tm.let_ a (.letpair (.var .z) (c.ren Ren.wk.lift.lift))).Cren ρ r :=
  proof_Cren_letpair_bind a c ρ r

theorem Cren_case_bind (a : Tm S .imp Γ (.sum A B)) (b : Tm S .imp (A :: Γ) C)
    (c : Tm S .imp (B :: Γ) C) (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    (Tm.case a b c).Cren ρ r = (Tm.let_ a (.case (.var .z) b.wk₁ c.wk₁)).Cren ρ r :=
  proof_Cren_case_bind a b c ρ r

theorem Cren_abort_bind (a : Tm S .imp Γ .zero) (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L) :
    (Tm.abort a).Cren ρ r = (Tm.let_ a (.abort (.var .z))).Cren ρ r :=
  proof_Cren_abort_bind a ρ r

theorem Cren_iter_bind (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) (ρ : Ren Γ Δ)
    (r : Reg S (B :: Δ) L) :
    (Tm.iter a b).Cren ρ r = (Tm.let_ a (.iter (.var .z) b.wk₁)).Cren ρ r :=
  proof_Cren_iter_bind a b ρ r

theorem Cren_let_pair_assoc (a : Tm S .imp Γ (.prod A B)) (c : Tm S .imp (B :: A :: Γ) C)
    (d : Tm S .imp (C :: Γ) D) (ρ : Ren Γ Δ) (r : Reg S (D :: Δ) L) :
    (Tm.let_ (.letpair a c) d).Cren ρ r = (Tm.letpair a (.let_ c d.wk₁₂)).Cren ρ r :=
  proof_Cren_let_pair_assoc a c d ρ r

theorem Cren_init (a : Tm S .imp Γ .zero) (b b' : Tm S .imp (A :: Γ) B) (ρ : Ren Γ Δ)
    (r : Reg S (B :: Δ) L) :
    (Tm.let_ (.abort a) b).Cren ρ r = (Tm.let_ (.abort a) b').Cren ρ r :=
  proof_Cren_init a b b' ρ r

/-! ## The axioms for `1`, `×` and `+` -/

theorem Cren_unit_eta (v : Tm S .pure Γ .unit) (ρ : Ren Γ Δ) (r : Reg S (.unit :: Δ) L) :
    LEqv ((v.up (ε := .imp)).Cren ρ r) ((Tm.unit (ε := .imp)).Cren ρ r) :=
  proof_Cren_unit_eta v ρ r

theorem Cren_pair_beta (a : Tm S .imp Γ A) (b : Tm S .imp Γ B) (c : Tm S .imp (B :: A :: Γ) C)
    (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    LEqv ((Tm.letpair (.pair a b) c).Cren ρ r) ((Tm.let_ a (.let_ b.wk c)).Cren ρ r) :=
  proof_Cren_pair_beta a b c ρ r

theorem Cren_pair_eta (a : Tm S .imp Γ (.prod A B)) (ρ : Ren Γ Δ) (r : Reg S (.prod A B :: Δ) L) :
    LEqv ((Tm.letpair a (.pair (.var (.s .z)) (.var .z))).Cren ρ r) (a.Cren ρ r) :=
  proof_Cren_pair_eta a ρ r

theorem Cren_case_beta_l (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C)
    (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    LEqv ((Tm.case (.inl a) b c).Cren ρ r) ((Tm.let_ a b).Cren ρ r) :=
  proof_Cren_case_beta_l a b c ρ r

theorem Cren_case_beta_r (a : Tm S .imp Γ B) (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C)
    (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    LEqv ((Tm.case (.inr a) b c).Cren ρ r) ((Tm.let_ a c).Cren ρ r) :=
  proof_Cren_case_beta_r a b c ρ r

/-- `C⟦ιl x⟧(z. r) = r[ιl x/z]` at a variable. -/
theorem Cren_inl_var (ρ : Ren Γ Δ) (r : Reg S (.sum A B :: A :: Δ) L) :
    LEqv ((Tm.inl (.var .z) : Tm S .imp (A :: Γ) (.sum A B)).Cren ρ.lift r)
      (r.subst₁ (.inl (.var .z))) :=
  proof_Cren_inl_var ρ r

/-- `C⟦ιr x⟧(z. r) = r[ιr x/z]` at a variable. -/
theorem Cren_inr_var (ρ : Ren Γ Δ) (r : Reg S (.sum A B :: B :: Δ) L) :
    LEqv ((Tm.inr (.var .z) : Tm S .imp (B :: Γ) (.sum A B)).Cren ρ.lift r)
      (r.subst₁ (.inr (.var .z))) :=
  proof_Cren_inr_var ρ r

theorem Cren_case_eta (a : Tm S .imp Γ (.sum A B)) (ρ : Ren Γ Δ) (r : Reg S (.sum A B :: Δ) L) :
    LEqv ((Tm.case a (.inl (.var .z)) (.inr (.var .z))).Cren ρ r) (a.Cren ρ r) :=
  proof_Cren_case_eta a ρ r

theorem Cren_let_case (a : Tm S .imp Γ (.sum A B)) (b : Tm S .imp (A :: Γ) C)
    (c : Tm S .imp (B :: Γ) C) (d : Tm S .imp (C :: Γ) D) (ρ : Ren Γ Δ) (r : Reg S (D :: Δ) L) :
    LEqv ((Tm.let_ (.case a b c) d).Cren ρ r)
      ((Tm.case a (.let_ b d.wk₁) (.let_ c d.wk₁)).Cren ρ r) :=
  proof_Cren_let_case a b c d ρ r

/-! ## The axioms for `iter` -/

/-- `C⟦ιl c⟧(w. d(w, k')) = C⟦c⟧(y. (fst k')(y))`. -/
theorem Cren_inl_jump (c : Tm S .imp Γ B) (ρ : Ren Γ Δ) :
    LEqv ((Tm.inl (B := A) c).Cren ρ jump) (c.Cren ρ (.app (.fst .stoup) (.var .z))) :=
  proof_Cren_inl_jump c ρ

/-- `C⟦ιr c⟧(w. d(w, k')) = C⟦c⟧(x. (snd k')(x))`. -/
theorem Cren_inr_jump (c : Tm S .imp Γ A) (ρ : Ren Γ Δ) :
    LEqv ((Tm.inr (A := B) c).Cren ρ jump) (c.Cren ρ (.app (.snd .stoup) (.var .z))) :=
  proof_Cren_inr_jump c ρ

theorem Cren_inl_var_jump (ρ : Ren Γ Δ) :
    LEqv ((Tm.inl (B := A) (.var .z) : Tm S .imp (B :: Γ) _).Cren ρ.lift jump)
      (.app (.fst .stoup) (.var .z)) :=
  proof_Cren_inl_var_jump ρ

theorem Cren_inr_var_jump (ρ : Ren Γ Δ) :
    LEqv ((Tm.inr (A := B) (.var .z) : Tm S .imp (A :: Γ) _).Cren ρ.lift jump)
      (.app (.snd .stoup) (.var .z)) :=
  proof_Cren_inr_var_jump ρ

theorem Cren_iter_beta (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) (ρ : Ren Γ Δ)
    (r : Reg S (B :: Δ) L) :
    LEqv ((Tm.iter a b).Cren ρ r)
      ((Tm.let_ a (.case b (.var .z) (.iter (.var .z) b.wk₁₂))).Cren ρ r) :=
  proof_Cren_iter_beta a b ρ r

/-- The continuation of a loop can be moved into its exit (fix-nat):
`Loop(b; y. C⟦c⟧(z. r)) = Loop(case b {ιl y : ιl c, ιr z : ιr z}; z. r)`. -/
theorem Loop_let (b : Tm S .imp (A :: Γ) (.sum B A)) (c : Tm S .imp (B :: Γ) C) (ρ : Ren Γ Δ)
    (r : Reg S (C :: Δ) L) :
    LEqv (Loop b ρ (c.Cren ρ.lift r.wk₁)) (Loop (.case b (.inl c.wk₁) (.inr (.var .z))) ρ r) :=
  proof_Loop_let b c ρ r

theorem Cren_let_iter (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A))
    (c : Tm S .imp (B :: Γ) C) (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    LEqv ((Tm.let_ (.iter a b) c).Cren ρ r)
      ((Tm.iter a (.case b (.inl c.wk₁) (.inr (.var .z)))).Cren ρ r) :=
  proof_Cren_let_iter a b c ρ r

/-- Two nested loops are one loop (fix-nat, then fix-diag):
`Loop(iter x {ιr y : b}; y₀. r) = Loop(case b {ιl x : x, ιr y : ιr y}; y₀. r)`. -/
theorem Loop_codiag (b : Tm S .imp (A :: Γ) (.sum (.sum B A) A)) (ρ : Ren Γ Δ)
    (r : Reg S (B :: Δ) L) :
    LEqv (Loop (.iter (.var .z) b.wk₁) ρ r) (Loop (.case b (.var .z) (.inr (.var .z))) ρ r) :=
  proof_Loop_codiag b ρ r

theorem Cren_codiag (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum (.sum B A) A))
    (ρ : Ren Γ Δ) (r : Reg S (B :: Δ) L) :
    LEqv ((Tm.iter a (.iter (.var .z) b.wk₁)).Cren ρ r)
      ((Tm.iter a (.case b (.var .z) (.inr (.var .z)))).Cren ρ r) :=
  proof_Cren_codiag a b ρ r

/-- Uniformity for loops (fix-unif): if `case b {ιl y : ιl y, ιr x : ιr h}` and `[h/x']b'` have the
same translation, then `Loop(b; y. r) = λx. Loop(b'; y. r)(h)`. -/
theorem Loop_unif (h : Tm S .pure (A :: Γ) A') (b : Tm S .imp (A :: Γ) (.sum B A))
    (b' : Tm S .imp (A' :: Γ) (.sum B A')) (ρ : Ren Γ Δ)
    (prem : LEqv ((Tm.case b (.inl (.var .z)) (.inr h.up.wk₁)).Cren ρ.lift jump)
      ((b'.substTop h).Cren ρ.lift jump))
    (r : Reg S (B :: Δ) L) :
    LEqv (Loop b ρ r) (.lam (.app (Loop b' ρ r).wk (h.ren ρ.lift))) :=
  proof_Loop_unif h b b' ρ prem r

theorem Cren_unif (a : Tm S .imp Γ A) (h : Tm S .pure (A :: Γ) A')
    (b : Tm S .imp (A :: Γ) (.sum B A)) (b' : Tm S .imp (A' :: Γ) (.sum B A')) (ρ : Ren Γ Δ)
    (prem : LEqv ((Tm.case b (.inl (.var .z)) (.inr h.up.wk₁)).Cren ρ.lift jump)
      ((b'.substTop h).Cren ρ.lift jump))
    (r : Reg S (B :: Δ) L) :
    LEqv ((Tm.iter a b).Cren ρ r) ((Tm.iter (.let_ a h.up) b').Cren ρ r) :=
  proof_Cren_unif a h b b' ρ prem r

/-! ## The theorem -/

/-- proofs.md 6.6, for `Cren` at an arbitrary renaming: if `a ≈ a'` then
`C⟦a[ρ]⟧(x. r) = C⟦a'[ρ]⟧(x. r)` for every renaming `ρ` and every region `r`. -/
theorem Cren_eqv {a a' : Tm S .imp Γ A} (h : Eqv a a') :
    ∀ {Δ : Ctx S} {L : S.LTy} (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L),
      LEqv (a.Cren ρ r) (a'.Cren ρ r) :=
  @proof_Cren_eqv S Γ A a a' h

/-- proofs.md 6.6: if `Γ ⊢ a ≈ a' : A` then `C⟦a⟧(x. r) = C⟦a'⟧(x. r)` for every region `r`. -/
theorem C_eqv {a a' : Tm S .imp Γ A} (h : Eqv a a') (r : Reg S (A :: Γ) L) :
    LEqv (a.C r) (a'.C r) :=
  Cren_eqv h (Ren.id Γ) r

end Tm

end SSA
