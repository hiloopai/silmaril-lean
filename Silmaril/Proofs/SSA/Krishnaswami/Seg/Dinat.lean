module

public import Silmaril.SSA.Krishnaswami.Seg.Dinat.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Dinat.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a u v

namespace SSA

open Nom

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸] (M : ElgotMonad.{a, u, v} 𝔸)
  {X Y Z W : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 W]

theorem proof_bind_elim_eq (m : M.T (X ⊕ Y)) {a : X → M.T Z} {b : Y → M.T Z} {k : Z → M.T W}
    {a' : X → M.T W} {b' : Y → M.T W} (ha : M.Adm a) (hb : M.Adm b) (hk : M.Adm k)
    (h1 : ∀ x, M.bind (a x) k = a' x) (h2 : ∀ y, M.bind (b y) k = b' y) :
    M.bind (M.bind m (Sum.elim a b)) k = M.bind m (Sum.elim a' b') := by
  rw [M.bind_assoc m (M.adm_elim ha hb) hk, ← elim_congr h1 h2]
  congr 1
  funext e
  cases e <;> rfl

theorem proof_adm_eqv {t : X → Y} (ht : ∀ (π : FinPerm 𝔸) (x : X), π • t x = t (π • x)) :
    M.Adm fun x => M.ret (t x) :=
  M.adm_pure (FsFun.of_equivariant ht)

variable {M} {g : X → M.T (Y ⊕ Z)} {h : Z → M.T (Y ⊕ X)}

theorem proof_adm_dinBody (hg : M.Adm g) (hh : M.Adm h) : M.Adm (M.dinBody g h) :=
  M.adm_bind' hg (M.adm_elim (M.proof_adm_eqv fun _ _ => rfl) hh)

theorem proof_adm_dinK (hg : M.Adm g) (hh : M.Adm h) : M.Adm (M.dinK g h) :=
  M.adm_elim
    (M.adm_bind' hg (M.adm_elim (M.proof_adm_eqv fun _ _ => rfl) (M.proof_adm_eqv fun _ _ => rfl)))
    (M.adm_bind' hh (M.adm_elim (M.proof_adm_eqv fun _ _ => rfl) (M.proof_adm_eqv fun _ _ => rfl)))

theorem proof_adm_dinF (hg : M.Adm g) (hh : M.Adm h) : M.Adm (M.dinF g h) :=
  M.adm_elim
    (M.adm_bind' hg (M.adm_elim (M.proof_adm_eqv fun _ _ => rfl) (M.proof_adm_eqv fun _ _ => rfl)))
    (M.adm_bind' hh (M.adm_elim (M.proof_adm_eqv fun _ _ => rfl) (M.proof_adm_eqv fun _ _ => rfl)))

theorem proof_dagger_dinK_inl (hg : M.Adm g) (hh : M.Adm h) (x : X) :
    M.dagger (M.dinK g h) (Sum.inl x) = M.dagger (M.dinBody g h) x := by
  have hF := proof_adm_dinF hg hh
  have hres := M.adm_resume hF
  have hmerge : M.Adm (Sum.elim M.ret fun w' : X ⊕ Z => M.ret (Sum.inr w') :
      (Y ⊕ (X ⊕ Z)) ⊕ (X ⊕ Z) → M.T (Y ⊕ (X ⊕ Z))) :=
    M.adm_elim M.adm_ret (M.proof_adm_eqv fun _ _ => rfl)
  have hA : (fun w => M.bind (M.dinF g h w) (Sum.elim M.ret fun w' => M.ret (Sum.inr w'))) =
      M.dinK g h := by
    funext w
    cases w with
    | inl x =>
      exact M.proof_bind_elim_eq (g x) (M.proof_adm_eqv fun _ _ => rfl) (M.proof_adm_eqv fun _ _ => rfl) hmerge
        (fun y => M.ret_bind _ hmerge) (fun z => M.ret_bind _ hmerge)
    | inr z =>
      exact M.proof_bind_elim_eq (h z) (M.proof_adm_eqv fun _ _ => rfl) (M.proof_adm_eqv fun _ _ => rfl) hmerge
        (fun y => M.ret_bind _ hmerge) (fun x => M.ret_bind _ hmerge)
  have hB : ∀ z, M.dagger (M.dinF g h) (Sum.inr z) = M.bind (h z)
      (Sum.elim (fun y => M.ret (Sum.inl y)) fun x => M.ret (Sum.inr (Sum.inl x))) := fun z =>
    (M.dagger_fix _ hF).trans
      (M.proof_bind_elim_eq (h z) (M.proof_adm_eqv fun _ _ => rfl) (M.proof_adm_eqv fun _ _ => rfl) hres
        (fun y => M.ret_bind _ hres) (fun x => M.ret_bind _ hres))
  have hK2 : M.Adm (Sum.elim (fun y => M.ret (Sum.inl y)) fun x' => M.ret (Sum.inr (Sum.inl x')) :
      Y ⊕ X → M.T (Y ⊕ (X ⊕ Z))) :=
    M.adm_elim (M.proof_adm_eqv fun _ _ => rfl) (M.proof_adm_eqv fun _ _ => rfl)
  have hC : ∀ x, M.dagger (M.dinF g h) (Sum.inl x) = M.bind (M.dinBody g h x)
      (Sum.elim (fun y => M.ret (Sum.inl y)) fun x' => M.ret (Sum.inr (Sum.inl x'))) := by
    intro x
    have l : M.dagger (M.dinF g h) (Sum.inl x) = M.bind (g x)
        (Sum.elim (fun y => M.ret (Sum.inl y)) fun z => M.bind (h z)
          (Sum.elim (fun y => M.ret (Sum.inl y)) fun x => M.ret (Sum.inr (Sum.inl x)))) :=
      (M.dagger_fix _ hF).trans
        (M.proof_bind_elim_eq (g x) (M.proof_adm_eqv fun _ _ => rfl) (M.proof_adm_eqv fun _ _ => rfl) hres
          (fun y => M.ret_bind _ hres) (fun z => (M.ret_bind _ hres).trans (hB z)))
    have r : M.bind (M.dinBody g h x)
        (Sum.elim (fun y => M.ret (Sum.inl y)) fun x' => M.ret (Sum.inr (Sum.inl x'))) =
        M.bind (g x) (Sum.elim (fun y => M.ret (Sum.inl y)) fun z => M.bind (h z)
          (Sum.elim (fun y => M.ret (Sum.inl y)) fun x => M.ret (Sum.inr (Sum.inl x)))) :=
      M.proof_bind_elim_eq (g x) (M.proof_adm_eqv fun _ _ => rfl) hh hK2 (fun y => M.ret_bind _ hK2)
        (fun z => rfl)
    exact l.trans r.symm
  have hD := M.dagger_unif (f := M.dagger (M.dinF g h)) (g := M.dinBody g h) (t := Sum.inl)
    (M.adm_dagger hF) (proof_adm_dinBody hg hh) FsFun.inl hC x
  have hE := M.dagger_codiag (Sum.inl x) hF
  rw [hA] at hE
  exact hE.symm.trans hD

theorem proof_dagger_dinK_inr (hg : M.Adm g) (hh : M.Adm h) (z : Z) :
    M.dagger (M.dinK g h) (Sum.inr z) = M.dagger (M.dinBody h g) z := by
  have hsw : M.Adm (Sum.elim (fun y => M.ret (Sum.inl y)) fun w' => M.ret (Sum.inr (Sum.swap w')) :
      Y ⊕ (Z ⊕ X) → M.T (Y ⊕ (X ⊕ Z))) :=
    M.adm_elim (M.proof_adm_eqv fun _ _ => rfl) (M.proof_adm_eqv fun π w => by cases w <;> rfl)
  have h2 := M.dagger_unif (f := M.dinK g h) (g := M.dinK h g) (t := Sum.swap) (proof_adm_dinK hg hh)
    (proof_adm_dinK hh hg) (FsFun.of_equivariant fun π w => by cases w <;> rfl) (fun w => by
      cases w with
      | inl z =>
        exact (M.proof_bind_elim_eq (h z) (M.proof_adm_eqv (t := Sum.inl) fun _ _ => rfl)
          (M.proof_adm_eqv (t := fun x => Sum.inr (Sum.inr x)) fun _ _ => rfl) hsw
          (fun y => M.ret_bind _ hsw) (fun x => M.ret_bind _ hsw)).symm
      | inr x =>
        exact (M.proof_bind_elim_eq (g x) (M.proof_adm_eqv (t := Sum.inl) fun _ _ => rfl)
          (M.proof_adm_eqv (t := fun z => Sum.inr (Sum.inl z)) fun _ _ => rfl) hsw
          (fun y => M.ret_bind _ hsw) (fun z => M.ret_bind _ hsw)).symm) (Sum.inl z)
  exact h2.trans (proof_dagger_dinK_inl hh hg z)

theorem proof_dagger_dinat (hg : M.Adm g) (hh : M.Adm h) (x : X) :
    M.dagger (fun x => M.bind (g x) (Sum.elim (fun y => M.ret (Sum.inl y)) h)) x =
      M.bind (g x) (Sum.elim M.ret
        (M.dagger fun z => M.bind (h z) (Sum.elim (fun y => M.ret (Sum.inl y)) g))) := by
  have hK := proof_adm_dinK hg hh
  have hres := M.adm_resume hK
  have h2 : M.dagger (M.dinK g h) (Sum.inl x) =
      M.bind (g x) (Sum.elim M.ret (M.dagger (M.dinBody h g))) :=
    (M.dagger_fix _ hK).trans
      (M.proof_bind_elim_eq (g x) (M.proof_adm_eqv fun _ _ => rfl) (M.proof_adm_eqv fun _ _ => rfl) hres
        (fun y => M.ret_bind _ hres)
        (fun z => (M.ret_bind _ hres).trans (proof_dagger_dinK_inr hg hh z)))
  exact (proof_dagger_dinK_inl hg hh x).symm.trans h2

end ElgotMonad

end SSA
