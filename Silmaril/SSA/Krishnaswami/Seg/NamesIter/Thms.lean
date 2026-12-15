module

public import Silmaril.SSA.Krishnaswami.Seg.NamesIter.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.NamesIter

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesIter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]

section RMap

variable {A : Type*} [Nominal 𝔸 A] {A' : Type*} [Nominal 𝔸 A']

variable (g : A → A') (hg : ∀ (π : FinPerm 𝔸) (x : A), g (π • x) = π • g x)

theorem supp_rmap_subset (o : Res 𝔸 A) : supp (𝔸 := 𝔸) (rmap g hg o) ⊆ supp o :=
  proof_supp_rmap_subset g hg o

theorem smul_rmap (π : FinPerm 𝔸) (o : Res 𝔸 A) : π • rmap g hg o = rmap g hg (π • o) :=
  proof_smul_rmap g hg π o

end RMap

variable {P : Type*} [Nominal 𝔸 P] {L : Type*} [Nominal 𝔸 L]
  {X : Type*} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y]

theorem split_mk_inl (B : Finset 𝔸) (y : Y) (p : P) :
    split (Res.mk B ((Sum.inl y : Y ⊕ X), p)) = Sum.inl (Res.mk B (y, p)) :=
  proof_split_mk_inl B y p

theorem split_mk_inr (B : Finset 𝔸) (x : X) (p : P) :
    split (Res.mk B ((Sum.inr x : Y ⊕ X), p)) = Sum.inr (Res.mk B (x, p)) :=
  proof_split_mk_inr B x p

theorem split_nu (C : Finset 𝔸) (o : Res 𝔸 ((Y ⊕ X) × P)) :
    split (Res.nu C o) = Sum.map (Res.nu C) (Res.nu C) (split o) :=
  proof_split_nu C o

theorem split_smul (π : FinPerm 𝔸) (o : Res 𝔸 ((Y ⊕ X) × P)) :
    split (π • o) = Sum.map (fun k => π • k) (fun k => π • k) (split o) :=
  proof_split_smul π o

theorem supp_of_split_inl {o : Res 𝔸 ((Y ⊕ X) × P)} {k : Res 𝔸 (Y × P)}
    (h : split o = Sum.inl k) : supp (𝔸 := 𝔸) k = supp o :=
  proof_supp_of_split_inl h

theorem supp_of_split_inr {o : Res 𝔸 ((Y ⊕ X) × P)} {k : Res 𝔸 (X × P)}
    (h : split o = Sum.inr k) : supp (𝔸 := 𝔸) k = supp o :=
  proof_supp_of_split_inr h

variable (δ : DeadAt 𝔸 P L)

theorem labOf_split_inr {o : Res 𝔸 ((Y ⊕ X) × P)} {k : Res 𝔸 (X × P)} (h : split o = Sum.inr k) :
    labOf δ k = labOf δ o :=
  proof_labOf_split_inr δ h

variable {δ}

/-- The body at the image of a class is the image of the body, if the extension is. -/
theorem body_img {f : X → P → NObs 𝔸 P L (Y ⊕ X)} {t : Res 𝔸 (X × P) → Res 𝔸 (X × P)}
    {v : Res 𝔸 (Y × P) → Res 𝔸 (Y × P)} {w : Res 𝔸 ((Y ⊕ X) × P) → Res 𝔸 ((Y ⊕ X) × P)}
    {u : Res 𝔸 L → Res 𝔸 L} {k : Res 𝔸 (X × P)} (h : ext f (t k) = Obs.img w u (ext f k))
    (hs : ∀ o, split (w o) = Sum.map v t (split o)) :
    body f (t k) = Obs.img (Sum.map v t) u (body f k) :=
  proof_body_img h hs

/-- A round of the loop with no move keeps the dead end of the class. -/
theorem body_kept {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) (k : Res 𝔸 (X × P)) (m : Mark) (k' : Res 𝔸 (X × P))
    (h : (m, Sum.inr k') ∈ (body f k).ex) (hm : m.moved = false) (d : Res 𝔸 L)
    (hd : labK δ d k) : labK δ d k' :=
  proof_body_kept hf hk k m k' h hm d hd

/-- The loop of a class is the loop of a representative under its names. -/
theorem ndagger_nu {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) {B : Finset 𝔸} (hB : Disjoint B s) (k : Res 𝔸 (X × P)) :
    Obs.dagger (labK δ) (body f) (Res.nu B k) = nuO B (Obs.dagger (labK δ) (body f) k) :=
  proof_ndagger_nu hf hk hB k

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The inverse of a permutation fixes what the permutation fixes. -/
theorem inv_fixes {π : FinPerm 𝔸} {s : Finset 𝔸} (hπ : ∀ a ∈ s, π a = a) :
    ∀ a ∈ s, π⁻¹ a = a :=
  proof_inv_fixes hπ

/-- The extension at the image of a class under a permutation that fixes the support. -/
theorem ext_smul {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} (hf : NSupp s f) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ s, π a = a) (k : Res 𝔸 (X × P)) :
    ext f (π • k) = Obs.img (fun o => π • o) (fun d => π • d) (ext f k) :=
  proof_ext_smul hf hπ k

/-- The loop at the image of a class under a permutation that fixes the support. -/
theorem ndagger_smul {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) {π : FinPerm 𝔸} (hπ : ∀ a ∈ s, π a = a) (k : Res 𝔸 (X × P)) :
    Obs.dagger (labK δ) (body f) (π • k) =
      Obs.img (fun o => π • o) (fun d => π • d) (Obs.dagger (labK δ) (body f) k) :=
  proof_ndagger_smul hf hk hπ k

/-- The classes that rounds reach have their names in the support and the first class. -/
theorem reach_supp {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f) {m : Mark}
    {k k' : Res 𝔸 (X × P)} (h : Obs.Reach (body f) m k k') : supp k' ⊆ s ∪ supp k :=
  proof_reach_supp hf h

/-- Iteration keeps the supports. -/
theorem NSupp.ndagger {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) : NSupp s fun x p => ndagger δ f x p :=
  NSupp.proof_ndagger hf hk

/-- The extension of the loop is the loop at the classes. -/
theorem ext_ndagger {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) (k : Res 𝔸 (X × P)) :
    ext (fun x p => ndagger δ f x p) k = Obs.dagger (labK δ) (body f) k :=
  proof_ext_ndagger hf hk k

/-! ## Copairing, and the fixpoint law -/

variable {Z : Type*} [Nominal 𝔸 Z]

theorem NSupp.elim {s t : Finset 𝔸} {g₁ : Y → P → NObs 𝔸 P L Z} {g₂ : X → P → NObs 𝔸 P L Z}
    (h₁ : NSupp s g₁) (h₂ : NSupp t g₂) : NSupp (s ∪ t) (Sum.elim g₁ g₂) :=
  NSupp.proof_elim h₁ h₂

/-- The extension of a copairing is the copairing of the extensions. -/
theorem ext_elim {s t : Finset 𝔸} {g₁ : Y → P → NObs 𝔸 P L Z} {g₂ : X → P → NObs 𝔸 P L Z}
    (h₁ : NSupp s g₁) (h₂ : NSupp t g₂) (o : Res 𝔸 ((Y ⊕ X) × P)) :
    ext (Sum.elim g₁ g₂) o = Sum.elim (ext g₁) (ext g₂) (split o) :=
  proof_ext_elim h₁ h₂ o

/-- Fixpoint: `f† = f ; [ret, f†]`. -/
theorem ndagger_fix {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) (x : X) (p : P) :
    ndagger δ f x p = nbind (f x) (Sum.elim nret fun x p => ndagger δ f x p) p :=
  proof_ndagger_fix hf hk x p

end SSA.Seg
