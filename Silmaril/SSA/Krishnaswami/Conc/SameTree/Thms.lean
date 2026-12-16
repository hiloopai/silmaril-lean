module

public import Silmaril.SSA.Krishnaswami.Conc.Subst.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.SameTree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/SameTree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The equations whose two sides are the same tree (notes/concurrent/equations.md 4.5, 4.6)

The proof of (T2) (proofs-laws.md) sorts the rules of equations.md by the argument that makes
them sound.  The rules of the group "the same tree" hold because the two sides have one
denotation: by (M1), trees are an Elgot monad, and substitution is composition of denotations
(`CTm.den_subst`, `CTm.den_ssubst`).  Each of them is here as an equality of trees at every
environment, for the terms with threads.  No model of pools is used.

```
rule of equations.md                    in Lean                                   what is proved
4.2  the rules of values                VEqv.sound  (Ref/Beta.lean)               equal elements;  the values are
       (1-η is `VEqv.unit_eta`)                                                     those of the calculus without
                                                                                    threads;  `ax` is a condition
                                                                                    on the model
4.3  refl                               rfl                                       equal trees
4.3  sym, trans, conseq, narrow, sub,   —                                         not the same tree:  needs (L4)
       ∨, ∃, ⊥, frame
4.4  the congruence rules               —                                         not the same tree:  needs (L4), (P4)
4.5  &-β₁                               CTm.den_fst_pair                          equal trees
4.5  &-β₂                               CTm.den_snd_pair                          equal trees
4.5  &-η                                CTm.den_pair_eta                          equal trees
4.5  ⊤-η                                CTm.den_top_eta                           equal trees
4.5  ⇒-η                                CTm.den_lam_eta                           equal trees
4.5  stoup-β, of label terms            CTm.den_slet_beta  (at `P = .lab _`)      equal trees
4.5  ⇒-β                                CTm.den_app_lam                           equal trees
4.5  let-β                              CTm.den_let_beta                          equal trees
4.5  ×-β                                CTm.den_pair_beta                         equal trees
4.5  ×-η                                CTm.den_letpair_eta                       equal trees
4.5  +-βl                               CTm.den_case_inl                          equal trees
4.5  +-βr                               CTm.den_case_inr                          equal trees
4.5  +-η                                CTm.den_case_eta                          equal trees
4.5  0-η                                CTm.den_zero_eta                          equal trees:  there is no
                                                                                    environment
4.5  stoup-β, of regions                CTm.den_slet_beta  (at `P = .reg`)        equal trees
4.5  rewrite                            CTm.den_rewrite                           equal trees at each environment
                                                                                    at which `v` and `w` are equal;
                                                                                    the premise `Γ ; P ⊢ v = w`
                                                                                    gives that where `P` has a part
4.6  fix-β                              CTm.den_fix_beta                          equal trees
4.6  fix-nat                            CTm.den_fix_nat                           equal trees
4.6  fix-diag                           CTm.den_fix_diag                          equal trees
4.6  fix-unique                         —                                         not the same tree:  needs (L4)
4.6  fix-sim                            —                                         not a rule (held off, 4.14)
4.7  to 4.10                            —                                         not the same tree:  needs (L1), (L3),
                                                                                    (L4), or a condition on the model
4.11 the derived rules                  —                                         derived
4.12 cong-fork, …, cong-destroy         —                                         not the same tree:  needs (L4)
4.12 the ten laws                       —                                         not the same tree:  needs (L2)
```

No thread former has a rule in the group: a `fork`, a `join` or a lock enters these rules only
inside the term that is substituted, and there the clauses of `CTm.subst` and `CTm.ssubst` for
the thread formers do the work.

Not rules of the notes, and here because they are the laws of the monad read as equations of
terms (each is derivable from stoup-β): `CTm.den_stoup_slet`, `CTm.den_slet_stoup`,
`CTm.den_slet_assoc`.  That a stoup let moves under a former, a thread former among them, is
stoup-β with the clause of `CTm.ssubst` for the former, which holds by `rfl`.
-/

@[expose] public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k k' : S.LTy}

namespace CTm

/-! ### β and η of label terms (4.5) -/

/-- &-β₁: `fst ⟨t, s⟩ = t`. -/
theorem den_fst_pair (t : CTm T Γ l (.lab k)) (s : CTm T Γ l (.lab k')) (γ : I.env Γ) :
    (CTm.fst (.pair t s)).den γ = t.den γ := rfl

/-- &-β₂: `snd ⟨t, s⟩ = s`. -/
theorem den_snd_pair (t : CTm T Γ l (.lab k)) (s : CTm T Γ l (.lab k')) (γ : I.env Γ) :
    (CTm.snd (.pair t s)).den γ = s.den γ := rfl

/-- &-η: `⟨fst t, snd t⟩ = t`. -/
theorem den_pair_eta (t : CTm T Γ l (.lab (.prod k k'))) (γ : I.env Γ) :
    (CTm.pair (.fst t) (.snd t)).den γ = t.den γ := by
  funext e
  cases e <;> rfl

/-- ⊤-η: `t = ⟨⟩` at `⊤`; any two label terms at `⊤` have the same trees. -/
theorem den_top_eta (t t' : CTm T Γ l (.lab .top)) (γ : I.env Γ) : t.den γ = t'.den γ := by
  funext e
  exact e.elim

/-- ⇒-η: `λx. t(x) = t`, for `x` not free in `t`. -/
theorem den_lam_eta {A : S.Ty} (t : CTm T Γ l (.lab (.arr A))) (γ : I.env Γ) :
    (CTm.lam (.app t.wk (.var .z))).den γ = t.den γ :=
  proof_den_lam_eta t γ

/-- stoup-β: `let k' = t; u = u[t/k']`, for `u` a label term or a region. -/
theorem den_slet_beta {P : S.CTy} (t : CTm T Γ l (.lab k)) (u : CTm T Γ k P) (γ : I.env Γ) :
    (CTm.slet t u).den γ = (u.ssubst t).den γ := (den_ssubst u t γ).symm

/-! ### β and η of regions (4.5) -/

/-- ⇒-β: `(λx. r)(v) = r[v/x]`. -/
theorem den_app_lam {A : S.Ty} (r : CTm T (A :: Γ) l .reg) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (CTm.app (.lam r) v).den γ = (r.subst₁ v).den γ := (den_subst₁ r v γ).symm

/-- let-β: `let x = v; r = r[v/x]`. -/
theorem den_let_beta {A : S.Ty} (r : CTm T (A :: Γ) l .reg) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (CTm.let_ v r).den γ = (r.subst₁ v).den γ := (den_subst₁ r v γ).symm

/-- ×-β: `let (x, y) = (v₁, v₂); r = r[v₁/x, v₂/y]`. -/
theorem den_pair_beta {A B : S.Ty} (r : CTm T (B :: A :: Γ) l .reg) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) (γ : I.env Γ) :
    (CTm.letpair (.pair v w) r).den γ = (r.subst₂ v w).den γ := by
  rw [den_subst₂]
  simp only [den, Model.val]

/-- ×-η: `let (x, y) = v; r[(x, y)/z] = r[v/z]`. -/
theorem den_letpair_eta {A B : S.Ty} (r : CTm T (.prod A B :: Γ) l .reg)
    (v : Tm S .pure Γ (.prod A B)) (γ : I.env Γ) :
    (CTm.letpair v (r.subst Subst.pair)).den γ = (r.subst₁ v).den γ :=
  proof_den_letpair_eta r v γ

/-- +-βl: `case (ιl v) {ιl x. r₁; ιr y. r₂} = r₁[v/x]`. -/
theorem den_case_inl {A B : S.Ty} (v : Tm S .pure Γ A) (r₁ : CTm T (A :: Γ) l .reg)
    (r₂ : CTm T (B :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.case (.inl v) r₁ r₂).den γ = (r₁.subst₁ v).den γ := by
  rw [den_subst₁]
  simp only [den, Model.val]

/-- +-βr: `case (ιr v) {ιl x. r₁; ιr y. r₂} = r₂[v/y]`. -/
theorem den_case_inr {A B : S.Ty} (v : Tm S .pure Γ B) (r₁ : CTm T (A :: Γ) l .reg)
    (r₂ : CTm T (B :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.case (.inr v) r₁ r₂).den γ = (r₂.subst₁ v).den γ := by
  rw [den_subst₁]
  simp only [den, Model.val]

/-- +-η: `case v {ιl x. r[ιl x/z]; ιr y. r[ιr y/z]} = r[v/z]`. -/
theorem den_case_eta {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
    (r : CTm T (.sum A B :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))).den γ =
      (r.subst₁ v).den γ :=
  proof_den_case_eta v r γ

/-- 0-η: in a context with a value of type `0`, any two terms of one shape have the same trees:
there is no environment. -/
theorem den_zero_eta {P : S.CTy} (u : Tm S .pure Γ .zero) (r r' : CTm T Γ l P) (γ : I.env Γ) :
    r.den γ = r'.den γ := (I.val u γ).elim

/-- rewrite: `r[v/z] = r[w/z]` at each environment at which `v` and `w` have one value.  The
premise `Γ ; P ⊢ v = w` of the rule gives that at each environment at which `P` has a part. -/
theorem den_rewrite {P : S.CTy} {A : S.Ty} (r : CTm T (A :: Γ) l P) {v w : Tm S .pure Γ A}
    {γ : I.env Γ} (h : I.val v γ = I.val w γ) : (r.subst₁ v).den γ = (r.subst₁ w).den γ := by
  rw [den_subst₁, den_subst₁, h]

/-! ### Fix (4.6) -/

/-- fix-β: `fix s (k'. t) = t[⟨s, fix s (k'. t)⟩/k']`. -/
theorem den_fix_beta (s : CTm T Γ l (.lab k)) (t : CTm T Γ (.prod k k') (.lab k'))
    (γ : I.env Γ) : (CTm.fix s t).den γ = (t.ssubst (.pair s (.fix s t))).den γ :=
  proof_den_fix_beta s t γ

/-- fix-nat: `fix (u[s/k₀]) (k'. t) = fix s (k'. t[⟨u[fst k'/k₀], snd k'⟩/k'])`. -/
theorem den_fix_nat {m : S.LTy} (s : CTm T Γ l (.lab k')) (u : CTm T Γ k' (.lab k))
    (t : CTm T Γ (.prod k m) (.lab m)) (γ : I.env Γ) :
    (CTm.fix (u.ssubst s) t).den γ =
      (CTm.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))).den γ :=
  proof_den_fix_nat s u t γ

/-- fix-diag: `fix s (k₁. fix k₁ (k₂. t)) = fix s (k'. t[⟨k', snd k'⟩/k₂])`. -/
theorem den_fix_diag {m : S.LTy} (s : CTm T Γ l (.lab k))
    (t : CTm T Γ (.prod (.prod k m) m) (.lab m)) (γ : I.env Γ) :
    (CTm.fix s (.fix .stoup t)).den γ =
      (CTm.fix s (t.ssubst (.pair .stoup (.snd .stoup)))).den γ :=
  proof_den_fix_diag s t γ

/-! ### The laws of the monad, as equations of terms

Not rules of the notes: each is derivable from stoup-β.  Sequencing `c ; x. r` is
`let k₀ = λx. r; c` (equations.md 4.0), so these are the unit laws and the associativity of `;`. -/

/-- `let k' = t; k' = t`. -/
theorem den_stoup_slet (t : CTm T Γ l (.lab k)) (γ : I.env Γ) :
    (CTm.slet t .stoup).den γ = t.den γ := den_slet_beta t .stoup γ

/-- `let k' = k; u = u`. -/
theorem den_slet_stoup : {P : S.CTy} → (u : CTm T Γ l P) → (γ : I.env Γ) →
    (CTm.slet .stoup u).den γ = u.den γ :=
  @proof_den_slet_stoup 𝔸 _ _ S W _ I T Γ l

/-- `let k' = t; (let k'' = s; u) = let k'' = (let k' = t; s); u`. -/
theorem den_slet_assoc : {P : S.CTy} → (t : CTm T Γ l (.lab k)) → (s : CTm T Γ k (.lab k')) →
    (u : CTm T Γ k' P) → (γ : I.env Γ) →
    (CTm.slet t (.slet s u)).den γ = (CTm.slet (.slet t s) u).den γ :=
  @proof_den_slet_assoc 𝔸 _ _ S W _ I T Γ l k k'

end CTm

end Ref

end SSA
