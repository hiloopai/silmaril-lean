module

public import Silmaril.SSA.Krishnaswami.Lab.Fix.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Record.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_lab: records indexed by a label context (ssa.md §2.2, "Records")

A label context is a list of argument types, with the most recently declared label at the head;
a label is a de Bruijn index into it, so label contexts and labels reuse `Ctx` and `Var`.

* `lty K` is the record type `⟦K⟧`:  `⟦·⟧ = ⊤` and `⟦K, ℓ(A)⟧ = ⟦K⟧ & (A ⇒ R)`.
* `LTm.proj x t` is the component `π_ℓ(t)`, and `LTm.rcd K o` the record `⟨o_ℓ⟩_{ℓ ∈ K}`.
* `LTm.rstr ρ t` is the restriction `t|_K` along an inclusion (or any renaming) of labels `ρ`.
* `LTm.cat N s t` is `s ⋆ t`, the `(L, N)`-record with the components of `s` and of `t`.

(Rec) is `LEqv.proj_rcd`, `LEqv.rcd_ext`, `LEqv.rcd_proj`, `LEqv.proj_cat_appL`,
`LEqv.proj_cat_appR` and `LEqv.proj_rstr`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

/-- The record type `⟦K⟧` of a label context. -/
@[reducible]
def lty : Ctx S → S.LTy
  | [] => .top
  | A :: K => .prod (lty K) (.arr A)

/-! ## Labels of an appended label context -/

/-- A label of `N` as a label of `N ++ L`. -/
def Var.appL {L : Ctx S} : {N : Ctx S} → {A : S.Ty} → Var N A → Var (N ++ L) A
  | _, _, .z => .z
  | _, _, .s x => .s x.appL

/-- A label of `L` as a label of `N ++ L`. -/
def Var.appR {L : Ctx S} {A : S.Ty} : (N : Ctx S) → Var L A → Var (N ++ L) A
  | [], x => x
  | _ :: N, x => .s (Var.appR N x)

/-- Every label of `N ++ L` is a label of `N` or a label of `L`. -/
def Var.appCases {L : Ctx S} {A : S.Ty} : (N : Ctx S) → {motive : Var (N ++ L) A → Sort _} →
    (∀ x : Var N A, motive x.appL) → (∀ x : Var L A, motive (Var.appR N x)) →
    ∀ x : Var (N ++ L) A, motive x
  | [], _, _, r, x => r x
  | _ :: _, _, l, _, .z => l .z
  | _ :: N, motive, l, r, .s x =>
      Var.appCases N (motive := fun y => motive (.s y)) (fun x => l (.s x)) (fun x => r x) x

namespace LTm

variable {Γ Δ : Ctx S} {L L₀ : S.LTy}

/-- `π_ℓ(t)`: the component of a `K`-record at the label `x`. -/
def proj : {K : Ctx S} → {A : S.Ty} → Var K A → Lbl S Γ L (lty K) → Lbl S Γ L (.arr A)
  | _, _, .z, t => snd t
  | _, _, .s x, t => proj x (fst t)

/-- `⟨o_ℓ⟩_{ℓ ∈ K}`: the record with the given components. -/
def rcd : (K : Ctx S) → (∀ ⦃A : S.Ty⦄, Var K A → Lbl S Γ L (.arr A)) → Lbl S Γ L (lty K)
  | [], _ => top
  | _ :: K, o => pair (rcd K fun _ x => o (.s x)) (o .z)

/-- `t|_K`: the restriction of a `K'`-record along a map of labels `K → K'`. -/
def rstr {K K' : Ctx S} (ρ : Ren K K') (t : Lbl S Γ L (lty K')) : Lbl S Γ L (lty K) :=
  rcd K fun _ x => proj (ρ x) t

/-- `s ⋆ t`: the `(K, N)`-record with the components of the `K`-record `s` and of the
`N`-record `t`. -/
def cat {K : Ctx S} : (N : Ctx S) → Lbl S Γ L (lty K) → Lbl S Γ L (lty N) →
    Lbl S Γ L (lty (N ++ K))
  | [], s, _ => s
  | _ :: N, s, t => pair (cat N s (fst t)) (snd t)

/-! ### Syntactic identities -/

theorem proj_ssubst : {K : Ctx S} → {A : S.Ty} → (x : Var K A) → (t : Lbl S Γ L (lty K)) →
    (θ : Lbl S Γ L₀ L) → (proj x t).ssubst θ = proj x (t.ssubst θ)
  | _, _, .z, _, _ => rfl
  | _, _, .s x, t, θ => proj_ssubst x (fst t) θ

theorem proj_ren : {K : Ctx S} → {A : S.Ty} → (x : Var K A) → (t : Lbl S Γ L (lty K)) →
    (ρ : Ren Γ Δ) → (proj x t).ren ρ = proj x (t.ren ρ)
  | _, _, .z, _, _ => rfl
  | _, _, .s x, t, ρ => proj_ren x (fst t) ρ

theorem proj_subst : {K : Ctx S} → {A : S.Ty} → (x : Var K A) → (t : Lbl S Γ L (lty K)) →
    (σ : Subst Γ Δ) → (proj x t).subst σ = proj x (t.subst σ)
  | _, _, .z, _, _ => rfl
  | _, _, .s x, t, σ => proj_subst x (fst t) σ

theorem rcd_ssubst : (K : Ctx S) → (o : ∀ ⦃A : S.Ty⦄, Var K A → Lbl S Γ L (.arr A)) →
    (θ : Lbl S Γ L₀ L) → (rcd K o).ssubst θ = rcd K fun _ x => (o x).ssubst θ
  | [], _, _ => rfl
  | _ :: K, o, θ => by simp only [rcd, ssubst, rcd_ssubst K]

theorem rcd_ren : (K : Ctx S) → (o : ∀ ⦃A : S.Ty⦄, Var K A → Lbl S Γ L (.arr A)) →
    (ρ : Ren Γ Δ) → (rcd K o).ren ρ = rcd K fun _ x => (o x).ren ρ
  | [], _, _ => rfl
  | _ :: K, o, ρ => by simp only [rcd, LTm.ren, rcd_ren K]

theorem rcd_subst : (K : Ctx S) → (o : ∀ ⦃A : S.Ty⦄, Var K A → Lbl S Γ L (.arr A)) →
    (σ : Subst Γ Δ) → (rcd K o).subst σ = rcd K fun _ x => (o x).subst σ
  | [], _, _ => rfl
  | _ :: K, o, σ => by simp only [rcd, LTm.subst, rcd_subst K]

theorem rstr_ssubst {K K' : Ctx S} (ρ : Ren K K') (t : Lbl S Γ L (lty K')) (θ : Lbl S Γ L₀ L) :
    (rstr ρ t).ssubst θ = rstr ρ (t.ssubst θ) := by
  simp only [rstr, rcd_ssubst, proj_ssubst]

theorem rstr_ren {K K' : Ctx S} (ρ : Ren K K') (t : Lbl S Γ L (lty K')) (ρ' : Ren Γ Δ) :
    (rstr ρ t).ren ρ' = rstr ρ (t.ren ρ') := by
  simp only [rstr, rcd_ren, proj_ren]

theorem rstr_subst {K K' : Ctx S} (ρ : Ren K K') (t : Lbl S Γ L (lty K')) (σ : Subst Γ Δ) :
    (rstr ρ t).subst σ = rstr ρ (t.subst σ) := by
  simp only [rstr, rcd_subst, proj_subst]

theorem cat_ssubst {K : Ctx S} : (N : Ctx S) → (s : Lbl S Γ L (lty K)) →
    (t : Lbl S Γ L (lty N)) → (θ : Lbl S Γ L₀ L) →
    (cat N s t).ssubst θ = cat N (s.ssubst θ) (t.ssubst θ)
  | [], _, _, _ => rfl
  | _ :: N, s, t, θ => by simp only [cat, ssubst, cat_ssubst N]

theorem cat_ren {K : Ctx S} : (N : Ctx S) → (s : Lbl S Γ L (lty K)) →
    (t : Lbl S Γ L (lty N)) → (ρ : Ren Γ Δ) → (cat N s t).ren ρ = cat N (s.ren ρ) (t.ren ρ)
  | [], _, _, _ => rfl
  | _ :: N, s, t, ρ => by simp only [cat, LTm.ren, cat_ren N]

theorem cat_subst {K : Ctx S} : (N : Ctx S) → (s : Lbl S Γ L (lty K)) →
    (t : Lbl S Γ L (lty N)) → (σ : Subst Γ Δ) →
    (cat N s t).subst σ = cat N (s.subst σ) (t.subst σ)
  | [], _, _, _ => rfl
  | _ :: N, s, t, σ => by simp only [cat, LTm.subst, cat_subst N]

/-! ### Purity -/

theorem Pure.proj : {K : Ctx S} → {A : S.Ty} → (x : Var K A) → {t : Lbl S Γ L (lty K)} →
    t.Pure → (proj x t).Pure
  | _, _, .z, _, h => .snd h
  | _, _, .s x, _, h => Pure.proj x (.fst h)

theorem Pure.rcd : (K : Ctx S) → {o : ∀ ⦃A : S.Ty⦄, Var K A → Lbl S Γ L (.arr A)} →
    (∀ ⦃A : S.Ty⦄ (x : Var K A), (o x).Pure) → (rcd K o).Pure
  | [], _, _ => .top
  | _ :: K, _, h => .pair (Pure.rcd K fun _ x => h (.s x)) (h .z)

theorem Pure.rstr {K K' : Ctx S} (ρ : Ren K K') {t : Lbl S Γ L (lty K')} (h : t.Pure) :
    (rstr ρ t).Pure :=
  Pure.rcd K fun _ x => Pure.proj (ρ x) h

theorem Pure.cat {K : Ctx S} : (N : Ctx S) → {s : Lbl S Γ L (lty K)} →
    {t : Lbl S Γ L (lty N)} → s.Pure → t.Pure → (cat N s t).Pure
  | [], _, _, hs, _ => hs
  | _ :: N, _, _, hs, ht => .pair (Pure.cat N hs (.fst ht)) (.snd ht)

end LTm

/-! ## (Rec): records are compared by components -/

namespace LEqv

open LTm

variable {Γ : Ctx S} {L : S.LTy}

theorem proj_congr : {K : Ctx S} → {A : S.Ty} → (x : Var K A) → {t t' : Lbl S Γ L (lty K)} →
    LEqv t t' → LEqv (proj x t) (proj x t')
  | _, _, .z, _, _, h => .snd_congr h
  | _, _, .s x, _, _, h => proj_congr x (.fst_congr h)

theorem rcd_congr : (K : Ctx S) → {o o' : ∀ ⦃A : S.Ty⦄, Var K A → Lbl S Γ L (.arr A)} →
    (∀ ⦃A : S.Ty⦄ (x : Var K A), LEqv (o x) (o' x)) → LEqv (rcd K o) (rcd K o')
  | [], _, _, _ => .refl _
  | _ :: K, _, _, h => .pair_congr (rcd_congr K fun _ x => h (.s x)) (h .z)

/-- (Rec)(1): `π_ℓ(⟨o_κ⟩_{κ ∈ K}) = o_ℓ`. -/
theorem proj_rcd : {K : Ctx S} → {A : S.Ty} → (x : Var K A) →
    (o : ∀ ⦃A : S.Ty⦄, Var K A → Lbl S Γ L (.arr A)) → LEqv (proj x (rcd K o)) (o x)
  | _, _, .z, _ => .snd_pair _ _
  | _, _, .s x, _ => (proj_congr x (.fst_pair _ _)).trans (proj_rcd x _)

end LEqv

end SSA
