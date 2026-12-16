module

public import Silmaril.SSA.Krishnaswami.Seg.NamesMonad.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.NamesMonad

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesMonad.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a u p l

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type p} [Nominal 𝔸 P] {L : Type l} [Nominal 𝔸 L]

section Param

variable {X : Type*} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y] {Z : Type*} [Nominal 𝔸 Z]

/-- The extension of a Kleisli map with a parameter commutes with the permutations that fix the
support, which act on the parameter too. -/
theorem ext_param {t : Finset 𝔸} {g : X → Y → P → NObs 𝔸 P L Z}
    (hg : NSupp t fun (q : X × Y) p => g q.1 q.2 p) {π : FinPerm 𝔸} (hπ : ∀ a ∈ t, π a = a)
    (x : X) (k : Res 𝔸 (Y × P)) :
    (∀ m o, (m, o) ∈ (ext (g x) k).ex → (m, π • o) ∈ (ext (g (π • x)) (π • k)).ex) ∧
    (∀ d, d ∈ (ext (g x) k).dead → π • d ∈ (ext (g (π • x)) (π • k)).dead) ∧
    ((ext (g x) k).inf → (ext (g (π • x)) (π • k)).inf) :=
  proof_ext_param hg hπ x k

/-- Sequencing keeps the supports, the second map with a parameter. -/
theorem NSupp.nbind_param {s t : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y}
    {g : X → Y → P → NObs 𝔸 P L Z} (hf : NSupp s f)
    (hg : NSupp t fun (q : X × Y) p => g q.1 q.2 p) :
    NSupp (s ∪ t) fun x p => SSA.Seg.nbind (f x) (g x) p :=
  NSupp.proof_nbind_param hf hg

/-- An element, as a constant Kleisli map. -/
theorem NSupp.const {s : Finset 𝔸} {m : P → NObs 𝔸 P L Y}
    (hm : NSupp s fun (_ : Pt.{0}) p => m p) : NSupp s fun (_ : X) p => m p :=
  (hm.comp (t := fun _ : X => Pt.pt) (s' := ∅) fun _ _ _ => rfl).mono
    (by rw [Finset.union_empty])

end Param

variable (δ : DeadAt 𝔸 P L)

namespace NSeg

variable {δ} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

omit [Nominal 𝔸 X] in
theorem kept_of (f : X → NSeg δ Y) : Kept δ fun x p => (f x).1 p :=
  proof_kept_of f

theorem fs_val {m : P → NObs 𝔸 P L X} (h : InSeg δ m) : (fs (δ := δ) m).1 = m :=
  proof_fs_val h

theorem bind_val (m : NSeg δ X) {f : X → NSeg δ Y} (hf : Adm f) :
    (bind m f).1 = nbind m.1 fun x p => (f x).1 p :=
  proof_bind_val m hf

theorem dagger_val {f : X → NSeg δ (Y ⊕ X)} (hf : Adm f) (x : X) :
    (dagger f x).1 = ndagger δ (fun x p => (f x).1 p) x :=
  proof_dagger_val hf x

theorem adm_ret : Adm (ret : X → NSeg δ X) :=
  proof_adm_ret

theorem adm_const (m : NSeg δ Y) : Adm fun _ : X => m := by
  obtain ⟨s, hs⟩ := m.2.supp
  exact ⟨s, hs.const⟩

theorem adm_comp {f : Y → NSeg δ Z} {t : X → Y} (hf : Adm f) (ht : FsFun 𝔸 t) :
    Adm fun x => f (t x) :=
  proof_adm_comp hf ht

theorem adm_elim {f : X → NSeg δ Z} {g : Y → NSeg δ Z} (hf : Adm f) (hg : Adm g) :
    Adm (Sum.elim f g) :=
  proof_adm_elim hf hg

theorem adm_param {g : X → Y → NSeg δ Z} (hg : Adm fun q : X × Y => g q.1 q.2) (x : X) :
    Adm (g x) :=
  proof_adm_param hg x

theorem adm_bind {f : X → NSeg δ Y} {g : X → Y → NSeg δ Z} (hf : Adm f)
    (hg : Adm fun q : X × Y => g q.1 q.2) : Adm fun x => bind (f x) (g x) :=
  proof_adm_bind hf hg

theorem adm_bind' {f : X → NSeg δ Y} {g : Y → NSeg δ Z} (hf : Adm f) (hg : Adm g) :
    Adm fun x => bind (f x) g :=
  proof_adm_bind' hf hg

theorem adm_dagger {f : X → NSeg δ (Y ⊕ X)} (hf : Adm f) : Adm (dagger f) :=
  proof_adm_dagger hf

theorem ret_bind (x : X) {f : X → NSeg δ Y} (hf : Adm f) : bind (ret x) f = f x :=
  proof_ret_bind x hf

theorem bind_ret (m : NSeg δ X) : bind m ret = m := by
  refine Subtype.ext ?_
  rw [bind_val _ adm_ret]
  exact funext fun p => nbind_nret m.1 p

theorem bind_assoc (m : NSeg δ X) {f : X → NSeg δ Y} {g : Y → NSeg δ Z} (hf : Adm f)
    (hg : Adm g) : bind (bind m f) g = bind m fun x => bind (f x) g :=
  proof_bind_assoc m hf hg

theorem dagger_fix {f : X → NSeg δ (Y ⊕ X)} (x : X) (hf : Adm f) :
    dagger f x = bind (f x) (Sum.elim ret (dagger f)) :=
  proof_dagger_fix x hf

theorem dagger_nat {f : X → NSeg δ (Y ⊕ X)} {g : Y → NSeg δ Z} (x : X) (hf : Adm f)
    (hg : Adm g) :
    bind (dagger f x) g =
      dagger (fun x => bind (f x)
        (Sum.elim (fun y => bind (g y) fun z => ret (Sum.inl z)) fun x' => ret (Sum.inr x'))) x :=
  proof_dagger_nat x hf hg

theorem dagger_codiag {f : X → NSeg δ ((Y ⊕ X) ⊕ X)} (x : X) (hf : Adm f) :
    dagger (dagger f) x =
      dagger (fun x => bind (f x) (Sum.elim ret fun x' => ret (Sum.inr x'))) x :=
  proof_dagger_codiag x hf

theorem dagger_unif {f : X → NSeg δ (Y ⊕ X)} {g : Z → NSeg δ (Y ⊕ Z)} {t : Z → X} (hf : Adm f)
    (hg : Adm g) (ht : FsFun 𝔸 t)
    (h : ∀ z, f (t z) = bind (g z)
      (Sum.elim (fun y => ret (Sum.inl y)) fun z' => ret (Sum.inr (t z'))))
    (z : Z) : dagger f (t z) = dagger g z :=
  proof_dagger_unif hf hg ht h z

end NSeg

/-- The families over the positions, with names, are a complete Elgot monad.  The admissible
Kleisli maps are those with a finite support. -/
noncomputable def nseg (𝔸 : Type a) [DecidableEq 𝔸] [Infinite 𝔸] {P : Type p} [Nominal 𝔸 P]
    {L : Type l} [Nominal 𝔸 L] (δ : DeadAt 𝔸 P L) : ElgotMonad.{a, u, max a u p l} 𝔸 where
  T X _ := NSeg δ X
  ret := NSeg.ret
  bind := NSeg.bind
  dagger := NSeg.dagger
  Adm := NSeg.Adm
  adm_ret := NSeg.adm_ret
  adm_const := NSeg.adm_const
  adm_comp := NSeg.adm_comp
  adm_elim := NSeg.adm_elim
  adm_bind := NSeg.adm_bind
  adm_dagger := NSeg.adm_dagger
  ret_bind x hf := NSeg.ret_bind x hf
  bind_ret := NSeg.bind_ret
  bind_assoc m _ _ hf hg := NSeg.bind_assoc m hf hg
  dagger_fix x hf := NSeg.dagger_fix x hf
  dagger_nat x hf hg := NSeg.dagger_nat x hf hg
  dagger_codiag x hf := NSeg.dagger_codiag x hf
  dagger_unif hf hg ht h z := NSeg.dagger_unif hf hg ht h z

end SSA.Seg
