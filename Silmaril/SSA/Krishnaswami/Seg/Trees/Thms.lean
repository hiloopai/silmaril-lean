module

public import Silmaril.SSA.Krishnaswami.Seg.Trees.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.Trees

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Trees.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a u

namespace SSA

open Nom OmegaCompletePartialOrder Dom

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y Z : Type u}

/-- Uniformity: if `f ∘ t = g ; (id + t)` then `f† ∘ t = g†`. -/
theorem dagger_unif (f : X → Tree R (Y ⊕ X)) (g : Z → Tree R (Y ⊕ Z)) (t : Z → X)
    (h : ∀ z, f (t z) =
      bind (g z) (Sum.elim (fun y => ret (Sum.inl y)) fun z' => ret (Sum.inr (t z'))))
    (z : Z) : dagger f (t z) = dagger g z :=
  proof_dagger_unif f g t h z

end Tree

namespace FsTree

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)] [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)]
  {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

omit [Infinite 𝔸] in
theorem bind_val (t : FsTree 𝔸 S X) {f : X → FsTree 𝔸 S Y} (hf : Adm f) :
    (bind t f).1 = Tree.bind t.1 fun x => (f x).1 :=
  proof_bind_val t hf

theorem dagger_val {f : X → FsTree 𝔸 S (Y ⊕ X)} (hf : Adm f) (x : X) :
    (dagger f x).1 = Tree.dagger (fun x => (f x).1) x :=
  proof_dagger_val hf x

theorem adm_ret : Adm (ret : X → FsTree 𝔸 S X) :=
  proof_adm_ret

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem adm_const (m : FsTree 𝔸 S Y) : Adm fun _ : X => m := by
  obtain ⟨s, hs⟩ := m.2
  exact ⟨s, fun π hπ _ => hs π hπ⟩

omit [Infinite 𝔸] in
theorem adm_comp {f : Y → FsTree 𝔸 S Z} {t : X → Y} (hf : Adm f) (ht : FsFun 𝔸 t) :
    Adm fun x => f (t x) :=
  proof_adm_comp hf ht

omit [Infinite 𝔸] in
theorem adm_elim {f : X → FsTree 𝔸 S Z} {g : Y → FsTree 𝔸 S Z} (hf : Adm f) (hg : Adm g) :
    Adm (Sum.elim f g) :=
  proof_adm_elim hf hg

theorem adm_bind {f : X → FsTree 𝔸 S Y} {g : X → Y → FsTree 𝔸 S Z} (hf : Adm f)
    (hg : Adm fun p : X × Y => g p.1 p.2) : Adm fun x => bind (f x) (g x) :=
  proof_adm_bind hf hg

theorem adm_bind' {f : X → FsTree 𝔸 S Y} {g : Y → FsTree 𝔸 S Z} (hf : Adm f) (hg : Adm g) :
    Adm fun x => bind (f x) g :=
  proof_adm_bind' hf hg

theorem adm_dagger {f : X → FsTree 𝔸 S (Y ⊕ X)} (hf : Adm f) : Adm (dagger f) :=
  proof_adm_dagger hf

theorem ret_bind (x : X) {f : X → FsTree 𝔸 S Y} (hf : Adm f) : bind (ret x) f = f x := by
  refine Subtype.ext ?_
  rw [bind_val _ hf]
  exact Tree.ret_bind x _

theorem bind_ret (m : FsTree 𝔸 S X) : bind m ret = m := by
  refine Subtype.ext ?_
  rw [bind_val _ adm_ret]
  exact Tree.bind_ret m.1

theorem bind_assoc (m : FsTree 𝔸 S X) {f : X → FsTree 𝔸 S Y} {g : Y → FsTree 𝔸 S Z}
    (hf : Adm f) (hg : Adm g) : bind (bind m f) g = bind m fun x => bind (f x) g :=
  proof_bind_assoc m hf hg

theorem dagger_fix {f : X → FsTree 𝔸 S (Y ⊕ X)} (x : X) (hf : Adm f) :
    dagger f x = bind (f x) (Sum.elim ret (dagger f)) :=
  proof_dagger_fix x hf

theorem dagger_nat {f : X → FsTree 𝔸 S (Y ⊕ X)} {g : Y → FsTree 𝔸 S Z} (x : X) (hf : Adm f)
    (hg : Adm g) :
    bind (dagger f x) g =
      dagger (fun x => bind (f x)
        (Sum.elim (fun y => bind (g y) fun z => ret (Sum.inl z)) fun x' => ret (Sum.inr x'))) x :=
  proof_dagger_nat x hf hg

theorem dagger_codiag {f : X → FsTree 𝔸 S ((Y ⊕ X) ⊕ X)} (x : X) (hf : Adm f) :
    dagger (dagger f) x =
      dagger (fun x => bind (f x) (Sum.elim ret fun x' => ret (Sum.inr x'))) x :=
  proof_dagger_codiag x hf

theorem dagger_unif {f : X → FsTree 𝔸 S (Y ⊕ X)} {g : Z → FsTree 𝔸 S (Y ⊕ Z)} {t : Z → X}
    (hf : Adm f) (hg : Adm g) (ht : FsFun 𝔸 t)
    (h : ∀ z, f (t z) =
      bind (g z) (Sum.elim (fun y => ret (Sum.inl y)) fun z' => ret (Sum.inr (t z'))))
    (z : Z) : dagger f (t z) = dagger g z :=
  proof_dagger_unif hf hg ht h z

end FsTree

/-- The trees with a finite support are a complete Elgot monad.  The admissible Kleisli maps are
the functions with a finite support. -/
noncomputable def fsTree (𝔸 : Type a) [DecidableEq 𝔸] [Infinite 𝔸] (S : ActSig.{u})
    [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)] [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] :
    ElgotMonad.{a, u, u} 𝔸 where
  T X _ := FsTree 𝔸 S X
  ret := FsTree.ret
  bind := FsTree.bind
  dagger := FsTree.dagger
  Adm := FsTree.Adm
  adm_ret := FsTree.adm_ret
  adm_const m := FsTree.adm_const m
  adm_comp hf ht := FsTree.adm_comp hf ht
  adm_elim hf hg := FsTree.adm_elim hf hg
  adm_bind hf hg := FsTree.adm_bind hf hg
  adm_dagger hf := FsTree.adm_dagger hf
  ret_bind x hf := FsTree.ret_bind x hf
  bind_ret m := FsTree.bind_ret m
  bind_assoc m _ _ hf hg := FsTree.bind_assoc m hf hg
  dagger_fix x hf := FsTree.dagger_fix x hf
  dagger_nat x hf hg := FsTree.dagger_nat x hf hg
  dagger_codiag x hf := FsTree.dagger_codiag x hf
  dagger_unif hf hg ht h z := FsTree.dagger_unif hf hg ht h z

end SSA
