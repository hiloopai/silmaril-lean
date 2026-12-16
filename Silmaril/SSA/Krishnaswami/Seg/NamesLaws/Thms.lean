module

public import Silmaril.SSA.Krishnaswami.Seg.NamesLaws.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.NamesLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type*} [Nominal 𝔸 P] {L : Type*} [Nominal 𝔸 L]
  {X : Type*} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y] {Z : Type*} [Nominal 𝔸 Z]

/-- A Kleisli map after a function with a finite support. -/
theorem NSupp.comp {s s' : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} {t : Z → X} (hf : NSupp s f)
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s', π a = a) → ∀ z, π • t z = t (π • z)) :
    NSupp (s ∪ s') fun z p => f (t z) p :=
  NSupp.proof_comp hf ht

/-- The unit after a function with the support `s`. -/
theorem nsupp_nret_comp {s : Finset 𝔸} {t : Z → X}
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ z, π • t z = t (π • z)) :
    NSupp s fun z p => (nret (t z) p : NObs 𝔸 P L X) :=
  proof_nsupp_nret_comp ht

theorem ext_nret_comp {s : Finset 𝔸} {t : Z → X}
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ z, π • t z = t (π • z)) {B : Finset 𝔸}
    (hB : Disjoint B s) (z : Z) (p : P) :
    ext (fun z p => (nret (t z) p : NObs 𝔸 P L X)) (Res.mk B (z, p)) =
      Obs.ret (Res.mk B (t z, p)) :=
  proof_ext_nret_comp ht hB z p

theorem Obs.ret_inj {E : Type*} {A : Type*} {x y : A} (h : (Obs.ret x : Obs E A) = Obs.ret y) :
    x = y :=
  Obs.proof_ret_inj h

theorem kmap_mk {s : Finset 𝔸} {t : Z → X}
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ z, π • t z = t (π • z)) {B : Finset 𝔸}
    (hB : Disjoint B s) (z : Z) (p : P) : kmap s t (Res.mk B (z, p)) = Res.mk B (t z, p) :=
  proof_kmap_mk ht hB z p

theorem ext_kmap {s : Finset 𝔸} {t : Z → X}
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ z, π • t z = t (π • z))
    (k : Res 𝔸 (Z × P)) :
    ext (fun z p => (nret (t z) p : NObs 𝔸 P L X)) k = Obs.ret (kmap s t k) :=
  proof_ext_kmap ht k

/-- The extension of `f ∘ t` is the extension of `f` after `kmap s t`. -/
theorem ext_comp {s s' : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} {t : Z → X} (hf : NSupp s f)
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s', π a = a) → ∀ z, π • t z = t (π • z))
    (k : Res 𝔸 (Z × P)) : ext (fun z p => f (t z) p) k = ext f (kmap s' t k) :=
  proof_ext_comp hf ht k

variable (δ : DeadAt 𝔸 P L)

theorem labOf_kmap {s : Finset 𝔸} {t : Z → X}
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ z, π • t z = t (π • z))
    (k : Res 𝔸 (Z × P)) : labOf δ (kmap s t k) = labOf δ k :=
  proof_labOf_kmap δ ht k

theorem split_kmap_inl (k : Res 𝔸 (Y × P)) :
    split (kmap ∅ (Sum.inl : Y → Y ⊕ X) k) = Sum.inl k :=
  proof_split_kmap_inl k

theorem split_kmap_inr {s : Finset 𝔸} {t : Z → X}
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ z, π • t z = t (π • z))
    (k : Res 𝔸 (Z × P)) :
    split (kmap s (fun z => (Sum.inr (t z) : Y ⊕ X)) k) = Sum.inr (kmap s t k) :=
  proof_split_kmap_inr ht k

theorem labOf_split_inl {o : Res 𝔸 ((Y ⊕ X) × P)} {k : Res 𝔸 (Y × P)} (h : split o = Sum.inl k) :
    labOf δ k = labOf δ o :=
  proof_labOf_split_inl δ h

variable {δ}

/-- An end of the extension with no move has the dead end of the class. -/
theorem ext_kept {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} (hf : NSupp s f) (hk : Kept δ f)
    (k : Res 𝔸 (X × P)) (m : Mark) (o : Res 𝔸 (Y × P)) (h : (m, o) ∈ (ext f k).ex)
    (hm : m.moved = false) : labOf δ o = labOf δ k :=
  proof_ext_kept hf hk k m o h hm

/-- Sequencing keeps the dead end along the ends with no move. -/
theorem kept_bind {s : Finset 𝔸} {A : NObs 𝔸 P L X} {d : Res 𝔸 L} {g : X → P → NObs 𝔸 P L Y}
    (hA : ∀ m o, (m, o) ∈ A.ex → m.moved = false → labOf δ o = d) (hg : NSupp s g)
    (hk : Kept δ g) (m : Mark) (o : Res 𝔸 (Y × P)) (h : (m, o) ∈ (Obs.bind A (ext g)).ex)
    (hm : m.moved = false) : labOf δ o = d :=
  proof_kept_bind hA hg hk m o h hm

theorem reach_kept {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) {m : Mark} {k k' : Res 𝔸 (X × P)} (h : Obs.Reach (body f) m k k')
    (hm : m.moved = false) : labOf δ k' = labOf δ k :=
  proof_reach_kept hf hk h hm

/-- Iteration keeps the dead end along the ends with no move. -/
theorem Kept.ndagger {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) : Kept δ fun x p => ndagger δ f x p :=
  Kept.proof_ndagger hf hk

theorem nsupp_inl : NSupp (∅ : Finset 𝔸) fun (y : Y) (p : P) =>
    (nret (Sum.inl y) p : NObs 𝔸 P L (Y ⊕ X)) :=
  proof_nsupp_inl

theorem nsupp_inr : NSupp (∅ : Finset 𝔸) fun (x : X) (p : P) =>
    (nret (Sum.inr x) p : NObs 𝔸 P L (Y ⊕ X)) :=
  proof_nsupp_inr

theorem map_split_inl (k : Res 𝔸 (Y × P)) :
    Obs.map split (ext (fun (y : Y) (p : P) => (nret (Sum.inl y) p : NObs 𝔸 P L (Y ⊕ X))) k) =
      Obs.ret (Sum.inl k) :=
  proof_map_split_inl k

theorem map_split_inr {s : Finset 𝔸} {t : Z → X}
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ z, π • t z = t (π • z))
    (k : Res 𝔸 (Z × P)) :
    Obs.map split (ext (fun (z : Z) (p : P) => (nret (Sum.inr (t z)) p : NObs 𝔸 P L (Y ⊕ X))) k) =
      Obs.ret (Sum.inr (kmap s t k)) :=
  proof_map_split_inr ht k

theorem kmap_id (k : Res 𝔸 (X × P)) : kmap ∅ (fun x : X => x) k = k :=
  proof_kmap_id k

theorem nsupp_nnat {s t : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)}
    {g : Y → P → NObs 𝔸 P L Z} (hf : NSupp s f) (hg : NSupp t g) :
    NSupp (s ∪ (t ∪ ∅ ∪ ∅)) (nnat f g) :=
  hf.nbind ((hg.nbind nsupp_inl).elim nsupp_inr)

theorem body_nnat {s t : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)}
    {g : Y → P → NObs 𝔸 P L Z} (hf : NSupp s f) (hg : NSupp t g) :
    body (nnat f g) = Obs.natBody (body f) (ext g) :=
  proof_body_nnat hf hg

/-- Naturality: `f† ; g = (f ; [g ; inl, inr])†`. -/
theorem ndagger_nat {s t : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)}
    {g : Y → P → NObs 𝔸 P L Z} (hf : NSupp s f) (hg : NSupp t g) (x : X) (p : P) :
    nbind (ndagger δ f x) g p = ndagger δ (nnat f g) x p := by
  show Obs.bind (Obs.dagger (labK δ) (body f) (Res.mk ∅ (x, p))) (ext g) =
    Obs.dagger (labK δ) (body (nnat f g)) (Res.mk ∅ (x, p))
  rw [Obs.dagger_nat, body_nnat hf hg]

theorem nsupp_nmerge {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L ((Y ⊕ X) ⊕ X)} (hf : NSupp s f) :
    NSupp (s ∪ (∅ ∪ ∅)) (nmerge f) :=
  hf.nbind (nsupp_nret.elim nsupp_inr)

theorem body_nmerge {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L ((Y ⊕ X) ⊕ X)} (hf : NSupp s f) :
    body (nmerge f) =
      Obs.mergeBody fun k => Obs.map (Sum.map split fun k' => k') (body f k) :=
  proof_body_nmerge hf

/-- Codiagonal: `(f†)† = (f ; [id, inr])†`. -/
theorem ndagger_codiag {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L ((Y ⊕ X) ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) (x : X) (p : P) :
    ndagger δ (fun x p => ndagger δ f x p) x p = ndagger δ (nmerge f) x p :=
  proof_ndagger_codiag hf hk x p

/-- Uniformity: if `f ∘ t = g ; (id + t)` then `f† ∘ t = g†`. -/
theorem ndagger_unif {s s' s'' : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)}
    {g : Z → P → NObs 𝔸 P L (Y ⊕ Z)} {t : Z → X} (hf : NSupp s f) (hg : NSupp s' g)
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s'', π a = a) → ∀ z, π • t z = t (π • z))
    (h : ∀ z p, f (t z) p = nbind (g z)
      (Sum.elim (fun y p => nret (Sum.inl y) p) fun z' p => nret (Sum.inr (t z')) p) p)
    (z : Z) (p : P) : ndagger δ f (t z) p = ndagger δ g z p :=
  proof_ndagger_unif hf hg ht h z p

end SSA.Seg
