module

public import Silmaril.SSA.Krishnaswami.Seg.Elgot.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.Elgot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Elgot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a u v w

namespace SSA

open Nom

section FsFun

variable {𝔸 : Type a} {X Y Z : Type*}

theorem FsFun.comp [DecidableEq 𝔸] [MulAction (FinPerm 𝔸) X] [MulAction (FinPerm 𝔸) Y] [MulAction (FinPerm 𝔸) Z]
    {u : Y → Z} {t : X → Y} (hu : FsFun 𝔸 u) (ht : FsFun 𝔸 t) : FsFun 𝔸 (fun x => u (t x)) :=
  FsFun.proof_comp hu ht

/-- The pair of two functions with finite support. -/
theorem FsFun.prodMk [DecidableEq 𝔸] [MulAction (FinPerm 𝔸) X] [MulAction (FinPerm 𝔸) Y] [MulAction (FinPerm 𝔸) Z]
    {u : X → Y} {t : X → Z} (hu : FsFun 𝔸 u) (ht : FsFun 𝔸 t) :
    FsFun 𝔸 (fun x => (u x, t x)) :=
  FsFun.proof_prodMk hu ht

theorem FsFun.fst [MulAction (FinPerm 𝔸) X] [MulAction (FinPerm 𝔸) Y] :
    FsFun 𝔸 (fun p : X × Y => p.1) :=
  .of_equivariant fun _ _ => rfl

theorem FsFun.snd [MulAction (FinPerm 𝔸) X] [MulAction (FinPerm 𝔸) Y] :
    FsFun 𝔸 (fun p : X × Y => p.2) :=
  .of_equivariant fun _ _ => rfl

theorem FsFun.inl [MulAction (FinPerm 𝔸) X] [MulAction (FinPerm 𝔸) Y] :
    FsFun 𝔸 (Sum.inl : X → X ⊕ Y) :=
  .of_equivariant fun _ _ => rfl

theorem FsFun.inr [MulAction (FinPerm 𝔸) X] [MulAction (FinPerm 𝔸) Y] :
    FsFun 𝔸 (Sum.inr : Y → X ⊕ Y) :=
  .of_equivariant fun _ _ => rfl

end FsFun

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸]

section Laws

variable (M : ElgotMonad.{a, u, v} 𝔸) {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- A function with finite support, as a computation, is admissible. -/
theorem adm_pure {t : X → Y} (ht : FsFun 𝔸 t) : M.Adm fun x => M.ret (t x) :=
  M.adm_comp M.adm_ret ht

/-- Sequencing of admissible maps. -/
theorem adm_bind' {f : X → M.T Y} {g : Y → M.T Z} (hf : M.Adm f) (hg : M.Adm g) :
    M.Adm fun x => M.bind (f x) g :=
  M.adm_bind hf (M.adm_comp hg FsFun.snd)

/-- The body of the loop on the right of naturality is admissible. -/
theorem adm_nat {f : X → M.T (Y ⊕ X)} {g : Y → M.T Z} (hf : M.Adm f) (hg : M.Adm g) :
    M.Adm fun x => M.bind (f x)
      (Sum.elim (fun y => M.bind (g y) fun z => M.ret (Sum.inl z))
        fun x' => M.ret (Sum.inr x')) :=
  M.adm_bind' hf (M.adm_elim (M.adm_bind' hg (M.adm_pure FsFun.inl)) (M.adm_pure FsFun.inr))

/-- `[ret, f†]` is admissible. -/
theorem adm_resume {f : X → M.T (Y ⊕ X)} (hf : M.Adm f) :
    M.Adm (Sum.elim M.ret (M.dagger f)) :=
  M.adm_elim M.adm_ret (M.adm_dagger hf)

end Laws

end ElgotMonad

end SSA
