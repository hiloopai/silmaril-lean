module

public import Silmaril.SSA.Krishnaswami.Seg.NamesMono.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.NamesMono

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesMono.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a u p l

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type p} [Nominal 𝔸 P] {L : Type l} [Nominal 𝔸 L]

section Fam

variable {X : Type*} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y]

theorem ext_mono {s t : Finset 𝔸} {f g : X → P → NObs 𝔸 P L Y} (hf : NSupp s f)
    (hg : NSupp t g) (h : ∀ x p, Obs.Le (f x p) (g x p)) (k : Res 𝔸 (X × P)) :
    Obs.Le (ext f k) (ext g k) :=
  proof_ext_mono hf hg h k

/-- Sequencing is monotone. -/
theorem nbind_mono {s t : Finset 𝔸} {m m' : P → NObs 𝔸 P L X} {f g : X → P → NObs 𝔸 P L Y}
    (hf : NSupp s f) (hg : NSupp t g) (hm : ∀ p, Obs.Le (m p) (m' p))
    (h : ∀ x p, Obs.Le (f x p) (g x p)) (p : P) : Obs.Le (nbind m f p) (nbind m' g p) :=
  proof_nbind_mono hf hg hm h p

/-- Iteration is monotone. -/
theorem ndagger_mono (δ : DeadAt 𝔸 P L) {s t : Finset 𝔸} {f g : X → P → NObs 𝔸 P L (Y ⊕ X)}
    (hf : NSupp s f) (hg : NSupp t g) (h : ∀ x p, Obs.Le (f x p) (g x p)) (x : X) (p : P) :
    Obs.Le (ndagger δ f x p) (ndagger δ g x p) :=
  proof_ndagger_mono δ hf hg h x p

end Fam

namespace NSeg

variable {δ : DeadAt 𝔸 P L} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem bind_mono {m m' : NSeg δ X} {f g : X → NSeg δ Y} (hf : Adm f) (hg : Adm g)
    (h : Le m m') (h' : ∀ x, Le (f x) (g x)) : Le (bind m f) (bind m' g) :=
  proof_bind_mono hf hg h h'

theorem dagger_mono {f g : X → NSeg δ (Y ⊕ X)} (hf : Adm f) (hg : Adm g)
    (h : ∀ x, Le (f x) (g x)) (x : X) : Le (dagger f x) (dagger g x) :=
  proof_dagger_mono hf hg h x

end NSeg

/-- Sequencing of segments is monotone for inclusion. -/
theorem segN_bind_mono (E : NEnv 𝔸 P L) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {m m' : (segN.{a, u} 𝔸 E).T X} {f g : X → (segN.{a, u} 𝔸 E).T Y}
    (hf : (segN 𝔸 E).Adm f) (hg : (segN 𝔸 E).Adm g) (h : NSeg.Le m.1 m'.1)
    (h' : ∀ x, NSeg.Le (f x).1 (g x).1) :
    NSeg.Le ((segN 𝔸 E).bind m f).1 ((segN 𝔸 E).bind m' g).1 :=
  (nseg 𝔸 E.div).f_bind_mono (waitS E) (waitS_waitS E) (fun a b => NSeg.Le a b)
    (fun hf hg h h' => NSeg.bind_mono hf hg h h') hf hg h h'

/-- Iteration of segments is monotone for inclusion. -/
theorem segN_dagger_mono (E : NEnv 𝔸 P L) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {f g : X → (segN.{a, u} 𝔸 E).T (Y ⊕ X)} (hf : (segN 𝔸 E).Adm f) (hg : (segN 𝔸 E).Adm g)
    (h : ∀ x, NSeg.Le (f x).1 (g x).1) (x : X) :
    NSeg.Le ((segN 𝔸 E).dagger f x).1 ((segN 𝔸 E).dagger g x).1 :=
  (nseg 𝔸 E.div).f_dagger_mono (waitS E) (waitS_waitS E) (fun a b => NSeg.Le a b)
    (fun hf hg h x => NSeg.dagger_mono hf hg h x) hf hg h x

end SSA.Seg
