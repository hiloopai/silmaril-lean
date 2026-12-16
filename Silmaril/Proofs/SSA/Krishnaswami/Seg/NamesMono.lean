module

public import Silmaril.SSA.Krishnaswami.Seg.NamesMono.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesMono.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a u p l

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type p} [Nominal 𝔸 P] {L : Type l} [Nominal 𝔸 L]

section Fam

variable {X : Type*} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y]

theorem proof_ext_mono {s t : Finset 𝔸} {f g : X → P → NObs 𝔸 P L Y} (hf : NSupp s f)
    (hg : NSupp t g) (h : ∀ x p, Obs.Le (f x p) (g x p)) (k : Res 𝔸 (X × P)) :
    Obs.Le (ext f k) (ext g k) := by
  obtain ⟨B, ⟨x, p⟩, rfl, hB⟩ := Res.exists_rep_disjoint k (s ∪ t)
  rw [ext_mk hf (Finset.disjoint_of_subset_right Finset.subset_union_left hB),
    ext_mk hg (Finset.disjoint_of_subset_right Finset.subset_union_right hB)]
  exact nuO_mono B (h x p)

theorem proof_nbind_mono {s t : Finset 𝔸} {m m' : P → NObs 𝔸 P L X} {f g : X → P → NObs 𝔸 P L Y}
    (hf : NSupp s f) (hg : NSupp t g) (hm : ∀ p, Obs.Le (m p) (m' p))
    (h : ∀ x p, Obs.Le (f x p) (g x p)) (p : P) : Obs.Le (nbind m f p) (nbind m' g p) :=
  Obs.bind_mono (hm p) (proof_ext_mono hf hg h)

theorem proof_ndagger_mono (δ : DeadAt 𝔸 P L) {s t : Finset 𝔸} {f g : X → P → NObs 𝔸 P L (Y ⊕ X)}
    (hf : NSupp s f) (hg : NSupp t g) (h : ∀ x p, Obs.Le (f x p) (g x p)) (x : X) (p : P) :
    Obs.Le (ndagger δ f x p) (ndagger δ g x p) :=
  Obs.dagger_mono (labK δ) (fun k => Obs.map_mono split (proof_ext_mono hf hg h k)) _

end Fam

namespace NSeg

variable {δ : DeadAt 𝔸 P L} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem proof_bind_mono {m m' : NSeg δ X} {f g : X → NSeg δ Y} (hf : Adm f) (hg : Adm g)
    (h : Le m m') (h' : ∀ x, Le (f x) (g x)) : Le (bind m f) (bind m' g) := by
  intro p
  rw [bind_val _ hf, bind_val _ hg]
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  exact proof_nbind_mono hs ht h (fun x p => h' x p) p

theorem proof_dagger_mono {f g : X → NSeg δ (Y ⊕ X)} (hf : Adm f) (hg : Adm g)
    (h : ∀ x, Le (f x) (g x)) (x : X) : Le (dagger f x) (dagger g x) := by
  intro p
  rw [dagger_val hf, dagger_val hg]
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  exact proof_ndagger_mono δ hs ht (fun x p => h x p) x p

end NSeg

end SSA.Seg
