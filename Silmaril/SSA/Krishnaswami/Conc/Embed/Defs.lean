module

public import Silmaril.SSA.Krishnaswami.Lab.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Strengthen.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Embed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_lab in the calculus with threads: the embedding, the erasure, and the axioms of equality
(notes/concurrent/theorems.md (S1), (S8))

A label term or a region of λ_lab is one of the calculus with threads: the formers of λ_lab are
formers of `CTm`, with the same variables and the same stoup.

* `LTm.emb`: **the embedding** of a term of λ_lab.  It commutes with the renaming and the
  substitution of values and with the substitution for the stoup (`LTm.emb_ren`, `LTm.emb_subst`,
  `LTm.emb_ssubst`).
* `CTm.erase`: **the erasure `⌊r⌋` of (S1)**, a partial function to the terms of λ_lab with the
  same context and the same stoup.  The ghost formers `inhale`, `exhale`, `observe` and `new` are
  removed, and the variable that one binds is removed from the erasure of its body, which is
  defined if the variable does not occur there (`LTm.pren`, `Lab/Strengthen.lean`).  At a thread
  former the erasure is not defined.  The syntax of λ_lab is intrinsic, so that `⌊r⌋` is a term of
  λ_lab at the stoup `⌊L⌋` is its type.
* `CTm.erase_emb`: the erasure of an embedded term is the term.  `CTm.erase_inhale_wk` and the like:
  ghost code whose variable does not occur is erased.  `CTm.erase_inhale_eq_some_iff` and the like:
  the erasure of ghost code is defined exactly if the erasure of the body is a weakening.
* `LAx`: the axioms of the equality `LEqv` of λ_lab, all but uniformity: the β and η rules, and
  `fix-β`, `fix-nat`, `fix-diag` (`LAx.leqv`).
* `LAx.cder_reg`, `LAx.cder_lab`: **(S8), one step**: an instance of an axiom of λ_lab whose two
  sides, embedded, are typed at one refined type in the partial mode is an equation of `CDer`, by
  the rule of the same name.

**What does not carry over as it is.**  Uniformity (`LEqv.fix_unif`) has no rule: the rule of the
calculus is `fix-unique`, for a loop with a well-founded measure, and without the measure a fixed
point of a loop is not unique.  The congruence rules of `LEqv` take an equation of values
`VEqv v v'`, and those of `CDer` keep the value: an equation of values enters by `rewrite`, whose
premise is that the two values are equal in the model at the environments of the precondition.
For one step this is no loss:

* `VEqv.val_eq`: equal values of λ_lab have one value in the model.
* `VEqv.cder_subst₁`: `r[v/z] = r[w/z]` for `v = w`, with its sides typed at `P`, is an instance of
  `rewrite`.  `VEqv.cder_app`: the instance `t(v) = t(v')`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W}

open Ref

/-- **The embedding** of a term of λ_lab in the calculus with threads. -/
def LTm.emb (T : ThrModel I) : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P →
    CTm T Γ L P
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (t.emb T)
  | _, _, _, .snd t => .snd (t.emb T)
  | _, _, _, .pair t s => .pair (t.emb T) (s.emb T)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (r.emb T)
  | _, _, _, .fix s t => .fix (s.emb T) (t.emb T)
  | _, _, _, .app t v => .app (t.emb T) v
  | _, _, _, .let_ v r => .let_ v (r.emb T)
  | _, _, _, .op f v r => .op f v (r.emb T)
  | _, _, _, .letpair v r => .letpair v (r.emb T)
  | _, _, _, .case v r₁ r₂ => .case v (r₁.emb T) (r₂.emb T)
  | _, _, _, .abort v => .abort v
  | _, _, _, .slet t u => .slet (t.emb T) (u.emb T)

namespace LTm

variable {T : ThrModel I} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

theorem emb_ren (u : LTm S Γ L P) (ρ : Ren Γ Δ) : (u.ren ρ).emb T = (u.emb T).ren ρ := by
  induction u generalizing Δ <;> simp_all [LTm.emb, LTm.ren, CTm.ren]

theorem emb_subst (u : LTm S Γ L P) (σ : Subst Γ Δ) : (u.subst σ).emb T = (u.emb T).subst σ := by
  induction u generalizing Δ <;> simp_all [LTm.emb, LTm.subst, CTm.subst]

theorem emb_ssubst (u : LTm S Γ L P) (θ : Lbl S Γ L₀ L) :
    (u.ssubst θ).emb T = (u.emb T).ssubst (θ.emb T) := by
  induction u generalizing L₀ <;> simp_all [LTm.emb, LTm.ssubst, CTm.ssubst, emb_ren]

end LTm

namespace Ref

variable {T : ThrModel I}

/-- **The erasure `⌊r⌋` of (S1)**: the term of λ_lab without the ghost code of `r`.  It is defined
if `r` has no thread former and no variable bound by ghost code occurs in the erasure of the body
of that code. -/
def CTm.erase : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTm T Γ l P → Option (LTm S Γ l P)
  | _, _, _, .stoup => some .stoup
  | _, _, _, .fst t => t.erase.map .fst
  | _, _, _, .snd t => t.erase.map .snd
  | _, _, _, .pair t s => t.erase.bind fun t' => s.erase.map (.pair t')
  | _, _, _, .top => some .top
  | _, _, _, .lam r => r.erase.map .lam
  | _, _, _, .fix s t => s.erase.bind fun s' => t.erase.map (.fix s')
  | _, _, _, .app t v => t.erase.map fun t' => .app t' v
  | _, _, _, .let_ v r => r.erase.map (.let_ v)
  | _, _, _, .op f v r => r.erase.map (.op f v)
  | _, _, _, .letpair v r => r.erase.map (.letpair v)
  | _, _, _, .case v r₁ r₂ => r₁.erase.bind fun a => r₂.erase.map (.case v a)
  | _, _, _, .abort v => some (.abort v)
  | _, _, _, .slet t u => t.erase.bind fun t' => u.erase.map (.slet t')
  | _, _, _, .inhale _ _ r => r.erase.bind fun u => u.pren PRen.str
  | _, _, _, .exhale _ _ r => r.erase.bind fun u => u.pren PRen.str
  | _, _, _, .observe _ _ r => r.erase.bind fun u => u.pren PRen.str
  | _, _, _, .new r => r.erase.bind fun u => u.pren PRen.str
  | _, _, _, .fork _ _ _ _ => none
  | _, _, _, .join _ _ => none
  | _, _, _, .detach _ _ => none
  | _, _, _, .newlock _ _ => none
  | _, _, _, .acquire _ _ => none
  | _, _, _, .release _ _ => none
  | _, _, _, .destroy _ _ => none

variable {Γ : Ctx S} {l : S.LTy} {P : S.CTy}

/-- The erasure of an embedded term is the term. -/
theorem CTm.erase_emb (u : LTm S Γ l P) : (u.emb T).erase = some u := by
  induction u <;> simp_all [LTm.emb, CTm.erase]

/-- The erasure of ghost code is defined exactly if the erasure of its body is a weakening: the
variable that the ghost code binds does not occur in it. -/
theorem CTm.erase_inhale_eq_some_iff {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T (A :: Γ) l .reg} {u : LTm S Γ l .reg} :
    (CTm.inhale A Q r).erase = some u ↔ r.erase = some u.wk := by
  simp only [CTm.erase, Option.bind_eq_some_iff, LTm.pren_str_eq_some_iff]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩

theorem CTm.erase_exhale_eq_some_iff {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T (A :: Γ) l .reg} {u : LTm S Γ l .reg} :
    (CTm.exhale A Q r).erase = some u ↔ r.erase = some u.wk := by
  simp only [CTm.erase, Option.bind_eq_some_iff, LTm.pren_str_eq_some_iff]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩

theorem CTm.erase_observe_eq_some_iff {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T (A :: Γ) l .reg} {u : LTm S Γ l .reg} :
    (CTm.observe A Q r).erase = some u ↔ r.erase = some u.wk := by
  simp only [CTm.erase, Option.bind_eq_some_iff, LTm.pren_str_eq_some_iff]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩

theorem CTm.erase_new_eq_some_iff {r : CTm T (.base I.loc :: Γ) l .reg} {u : LTm S Γ l .reg} :
    (CTm.new r).erase = some u ↔ r.erase = some u.wk := by
  simp only [CTm.erase, Option.bind_eq_some_iff, LTm.pren_str_eq_some_iff]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩

/-- Ghost code before a term of λ_lab is erased. -/
theorem CTm.erase_inhale_wk {A : S.Ty} (Q : Assn I (A :: Γ)) (u : LTm S Γ l .reg) :
    (CTm.inhale A Q (u.emb T).wk).erase = some u := by
  rw [CTm.erase_inhale_eq_some_iff]
  exact (congrArg CTm.erase (LTm.emb_ren u Ren.wk)).symm.trans (CTm.erase_emb _)

theorem CTm.erase_exhale_wk {A : S.Ty} (Q : Assn I (A :: Γ)) (u : LTm S Γ l .reg) :
    (CTm.exhale A Q (u.emb T).wk).erase = some u := by
  rw [CTm.erase_exhale_eq_some_iff]
  exact (congrArg CTm.erase (LTm.emb_ren u Ren.wk)).symm.trans (CTm.erase_emb _)

theorem CTm.erase_observe_wk {A : S.Ty} (Q : Assn I (A :: Γ)) (u : LTm S Γ l .reg) :
    (CTm.observe A Q (u.emb T).wk).erase = some u := by
  rw [CTm.erase_observe_eq_some_iff]
  exact (congrArg CTm.erase (LTm.emb_ren u Ren.wk)).symm.trans (CTm.erase_emb _)

theorem CTm.erase_new_wk (u : LTm S Γ l .reg) : (CTm.new (u.emb T).wk).erase = some u := by
  rw [CTm.erase_new_eq_some_iff]
  exact (congrArg CTm.erase (LTm.emb_ren u Ren.wk)).symm.trans (CTm.erase_emb _)

end Ref

/-! ### The axioms of the equality of λ_lab -/

open LTm in
/-- The axioms of `LEqv`, but uniformity: an instance of a β or η rule, or of `fix-β`, `fix-nat`,
`fix-diag`. -/
inductive LAx : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P → LTm S Γ L P → Prop
  | arr_beta {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (r : Reg S (A :: Γ) L) (v : Tm S .pure Γ A) :
      LAx (app (lam r) v) (r.subst₁ v)
  | arr_eta {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (t : Lbl S Γ L (.arr A)) :
      LAx (lam (app t.wk (.var .z))) t
  | fst_pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} (t : Lbl S Γ L M₁) (s : Lbl S Γ L M₂) :
      LAx (fst (pair t s)) t
  | snd_pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} (t : Lbl S Γ L M₁) (s : Lbl S Γ L M₂) :
      LAx (snd (pair t s)) s
  | pair_eta {Γ : Ctx S} {L M₁ M₂ : S.LTy} (t : Lbl S Γ L (.prod M₁ M₂)) :
      LAx (pair (fst t) (snd t)) t
  | top_eta {Γ : Ctx S} {L : S.LTy} (t : Lbl S Γ L .top) : LAx t top
  | letpair_beta {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
      (r : Reg S (B :: A :: Γ) L) : LAx (letpair (.pair v w) r) (r.subst₂ v w)
  | letpair_eta {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.prod A B))
      (r : Reg S (.prod A B :: Γ) L) : LAx (letpair v (r.subst Subst.pair)) (r.subst₁ v)
  | case_beta_l {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ A)
      (r₁ : Reg S (A :: Γ) L) (r₂ : Reg S (B :: Γ) L) : LAx (case (.inl v) r₁ r₂) (r₁.subst₁ v)
  | case_beta_r {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ B)
      (r₁ : Reg S (A :: Γ) L) (r₂ : Reg S (B :: Γ) L) : LAx (case (.inr v) r₁ r₂) (r₂.subst₁ v)
  | case_eta {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
      (r : Reg S (.sum A B :: Γ) L) :
      LAx (case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) (r.subst₁ v)
  | zero_eta {Γ : Ctx S} {L : S.LTy} (v : Tm S .pure Γ .zero) (r : Reg S (.zero :: Γ) L) :
      LAx (abort v) (r.subst₁ v)
  | let_beta {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (v : Tm S .pure Γ A) (r : Reg S (A :: Γ) L) :
      LAx (let_ v r) (r.subst₁ v)
  | slet_beta {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} (t : Lbl S Γ L M) (u : LTm S Γ M P) :
      LAx (slet t u) (u.ssubst t)
  | fix_beta {Γ : Ctx S} {L L' M : S.LTy} (s : Lbl S Γ L L') (t : Lbl S Γ (.prod L' M) M) :
      LAx (fix s t) (t.ssubst (pair s (fix s t)))
  | fix_nat {Γ : Ctx S} {L₀ L L' M : S.LTy} (s : Lbl S Γ L₀ L') (u : Lbl S Γ L' L)
      (t : Lbl S Γ (.prod L M) M) :
      LAx (fix (u.ssubst s) t) (fix s (t.ssubst (pair (u.ssubst (fst stoup)) (snd stoup))))
  | fix_diag {Γ : Ctx S} {L₀ L M : S.LTy} (s : Lbl S Γ L₀ L)
      (t : Lbl S Γ (.prod (.prod L M) M) M) :
      LAx (fix s (fix stoup t)) (fix s (t.ssubst (pair stoup (snd stoup))))

end SSA
