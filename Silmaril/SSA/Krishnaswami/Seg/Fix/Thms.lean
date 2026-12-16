module

public import Silmaril.SSA.Krishnaswami.Seg.Fix.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Seg.Fix.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Fix.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a u v v'

namespace SSA

open Nom

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸] (M : ElgotMonad.{a, u, v} 𝔸) {U : Type u} [Nominal 𝔸 U]
  (w : M.T U) {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

section Monad

variable (hw : M.bind w (fun _ => w) = w)

theorem f_bind_assoc (m : {m : M.T X // M.Fixed w m}) (f : X → {m : M.T Y // M.Fixed w m})
    (g : Y → {m : M.T Z // M.Fixed w m}) (hf : M.Adm fun x => (f x).1)
    (hg : M.Adm fun y => (g y).1) :
    M.fbind w hw (M.fbind w hw m f) g = M.fbind w hw m fun x => M.fbind w hw (f x) g :=
  proof_f_bind_assoc M w hw m f g hf hg

theorem f_dagger_fix (f : X → {m : M.T (Y ⊕ X) // M.Fixed w m}) (x : X)
    (hf : M.Adm fun x => (f x).1) :
    M.fdagger w hw f x = M.fbind w hw (f x) (Sum.elim (M.fret w hw) (M.fdagger w hw f)) :=
  proof_f_dagger_fix M w hw f x hf

theorem f_dagger_nat (f : X → {m : M.T (Y ⊕ X) // M.Fixed w m})
    (g : Y → {m : M.T Z // M.Fixed w m}) (x : X) (hf : M.Adm fun x => (f x).1)
    (hg : M.Adm fun y => (g y).1) :
    M.fbind w hw (M.fdagger w hw f x) g =
      M.fdagger w hw (fun x => M.fbind w hw (f x)
        (Sum.elim (fun y => M.fbind w hw (g y) fun z => M.fret w hw (Sum.inl z))
          fun x' => M.fret w hw (Sum.inr x'))) x :=
  proof_f_dagger_nat M w hw f g x hf hg

theorem f_dagger_codiag (f : X → {m : M.T ((Y ⊕ X) ⊕ X) // M.Fixed w m}) (x : X)
    (hf : M.Adm fun x => (f x).1) :
    M.fdagger w hw (M.fdagger w hw f) x =
      M.fdagger w hw (fun x => M.fbind w hw (f x)
        (Sum.elim (M.fret w hw) fun x' => M.fret w hw (Sum.inr x'))) x :=
  proof_f_dagger_codiag M w hw f x hf

theorem f_dagger_unif (f : X → {m : M.T (Y ⊕ X) // M.Fixed w m})
    (g : Z → {m : M.T (Y ⊕ Z) // M.Fixed w m}) (t : Z → X) (hf : M.Adm fun x => (f x).1)
    (hg : M.Adm fun z => (g z).1) (ht : FsFun 𝔸 t)
    (h : ∀ z, f (t z) = M.fbind w hw (g z)
      (Sum.elim (fun y => M.fret w hw (Sum.inl y)) fun z' => M.fret w hw (Sum.inr (t z'))))
    (z : Z) : M.fdagger w hw f (t z) = M.fdagger w hw g z :=
  proof_f_dagger_unif M w hw f g t hf hg ht h z

/-- The computations fixed by an idempotent `w` are a complete Elgot monad. -/
def fix : ElgotMonad.{a, u, v} 𝔸 where
  T X _ := {m : M.T X // M.Fixed w m}
  ret x := M.fret w hw x
  bind m f := M.fbind w hw m f
  dagger f x := M.fdagger w hw f x
  Adm f := M.Adm fun x => (f x).1
  adm_ret := M.adm_waitRet w
  adm_const m := M.adm_const m.1
  adm_comp hf ht := M.adm_comp hf ht
  adm_elim hf hg := M.adm_felim w hf hg
  adm_bind hf hg := M.adm_fbind w hw hf hg
  adm_dagger hf := M.adm_fdagger w hw hf
  ret_bind x hf := M.f_ret_bind w hw x _ hf
  bind_ret m := M.f_bind_ret w hw m
  bind_assoc m _ _ hf hg := M.f_bind_assoc w hw m _ _ hf hg
  dagger_fix x hf := M.f_dagger_fix w hw _ x hf
  dagger_nat x hf hg := M.f_dagger_nat w hw _ _ x hf hg
  dagger_codiag x hf := M.f_dagger_codiag w hw _ x hf
  dagger_unif hf hg ht h z := M.f_dagger_unif w hw _ _ _ hf hg ht h z

/-- A family of maps from a monad `K` that keeps sequencing and iteration, and takes the unit to
`w ; ret x`, is a morphism to the computations fixed by `w`.  `u` is any element of the type of
the results of `w`. -/
def Hom.toFix {K : ElgotMonad.{a, u, v'} 𝔸}
    (app : {X : Type u} → [Nominal 𝔸 X] → K.T X → M.T X)
    (adm : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {f : X → K.T Y},
      K.Adm f → M.Adm fun x => app (f x))
    (app_ret : ∀ {X : Type u} [Nominal 𝔸 X] (x : X), app (K.ret x) = M.waitRet w x)
    (app_bind : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] (m : K.T X) {f : X → K.T Y},
      K.Adm f → app (K.bind m f) = M.bind (app m) fun x => app (f x))
    (app_dagger : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {f : X → K.T (Y ⊕ X)} (x : X),
      K.Adm f → app (K.dagger f x) = M.dagger (fun x => app (f x)) x)
    (u : U) : Hom K (M.fix w hw) :=
  have hfix : ∀ {X : Type u} [Nominal 𝔸 X] (m : K.T X), M.Fixed w (app m) :=
    by exact Hom.proof_toFix_fixed M w app app_ret app_bind u
  { app := fun m => ⟨app m, hfix m⟩
    adm := fun h => adm h
    app_ret := fun x => Subtype.ext (app_ret x)
    app_bind := fun m f hf =>
      Subtype.ext ((app_bind m hf).trans
        (M.fbind_val w hw ⟨app m, hfix m⟩ (fun x => ⟨app (f x), hfix (f x)⟩) (adm hf)).symm)
    app_dagger := fun {_ _ _ _ f} x hf =>
      Subtype.ext ((app_dagger x hf).trans
        (M.fdagger_val w hw (fun x => ⟨app (f x), hfix (f x)⟩) x (adm hf)).symm) }

end Monad

end ElgotMonad

end SSA
