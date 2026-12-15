module

public import Silmaril.SSA.Krishnaswami.Seg.Fix.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Fix.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a u v v'

namespace SSA

open Nom

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸] (M : ElgotMonad.{a, u, v} 𝔸) {U : Type u} [Nominal 𝔸 U]
  (w : M.T U) {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem proof_fixed_wrap (hw : M.bind w (fun _ => w) = w) (z : M.T X) : M.Fixed w (M.wrap w z) := by
  constructor
  · exact (M.wait_bind w _ (M.adm_waitRet w)).symm.trans
      (congrArg (fun t => M.bind t (M.waitRet w)) (M.wait_wait w hw z))
  · refine (M.bind_assoc _ (M.adm_waitRet w) (M.adm_waitRet w)).trans ?_
    unfold wrap
    congr 1
    funext x
    exact (M.fixed_waitRet w hw x).2

theorem proof_bind_wait {m : M.T X} (hm : M.Fixed w m) {k : X → M.T Y} (hk : M.Adm k) :
    M.bind m k = M.bind m fun x => M.bind w fun _ => k x := by
  have h1 : M.bind (M.bind m (M.waitRet w)) k = M.bind m fun x => M.bind w fun _ => k x := by
    rw [M.bind_assoc m (M.adm_waitRet w) hk]
    congr 1
    funext x
    exact M.waitRet_bind w x hk
  rw [hm.2] at h1
  exact h1

theorem proof_wait_bind_fixed {m : M.T X} (hm : M.Fixed w m) {k : X → M.T Y} (hk : M.Adm k) :
    M.bind w (fun _ => M.bind m k) = M.bind m k :=
  (M.wait_bind w m hk).symm.trans (congrArg (fun t => M.bind t k) hm.1)

theorem proof_fixed_bind {m : M.T X} (hm : M.Fixed w m) {f : X → M.T Y} (hf : M.Adm f)
    (hfix : ∀ x, M.Fixed w (f x)) : M.Fixed w (M.bind m f) := by
  refine ⟨M.proof_wait_bind_fixed w hm hf, ?_⟩
  rw [M.bind_assoc m hf (M.adm_waitRet w)]
  congr 1
  funext x
  exact (hfix x).2

theorem proof_fixed_dagger {f : X → M.T (Y ⊕ X)} (hf : M.Adm f) (hfix : ∀ x, M.Fixed w (f x))
    (x : X) : M.Fixed w (M.dagger f x) := by
  constructor
  · rw [M.dagger_fix x hf]
    exact M.proof_wait_bind_fixed w (hfix x) (M.adm_resume hf)
  · have hnat : M.bind (M.dagger f x) (M.waitRet w) = M.dagger (M.waitBody w f) x :=
      M.dagger_nat x hf (M.adm_waitRet w)
    have hg₀ : M.Adm (M.waitBody w f) := M.adm_nat hf (M.adm_waitRet w)
    have hh₀ : M.Adm (M.waitInr w : X → M.T (Y ⊕ X)) :=
      M.adm_comp (f := M.waitRet w) (t := Sum.inr) (M.adm_waitRet w) FsFun.inr
    have hK : M.Adm (Sum.elim (fun y => M.ret (Sum.inl y)) (M.waitInr w) :
        Y ⊕ X → M.T (Y ⊕ X)) := M.adm_elim (M.adm_eqv fun _ _ => rfl) hh₀
    have hi : ∀ x, M.bind (M.waitBody w f x)
        (Sum.elim (fun y => M.ret (Sum.inl y)) (M.waitInr w)) = f x := by
      intro x
      have h1 : ∀ y : Y, M.bind (M.bind (M.waitRet w y) fun y' => M.ret (Sum.inl y'))
          (Sum.elim (fun y => M.ret (Sum.inl y)) (M.waitInr w)) =
          M.waitRet w (Sum.inl y : Y ⊕ X) := by
        intro y
        rw [M.bind_assoc _ (M.adm_eqv (t := Sum.inl) fun _ _ => rfl) hK]
        have e : (fun y' : Y => M.bind (M.ret (Sum.inl y'))
            (Sum.elim (fun y => M.ret (Sum.inl y)) (M.waitInr w))) =
            fun y' => M.ret (Sum.inl y' : Y ⊕ X) := funext fun y' => M.ret_bind _ hK
        rw [e]
        exact M.waitRet_bind w y (M.adm_eqv (t := Sum.inl) fun _ _ => rfl)
      have h2 := M.bind_elim_eq (f x) (M.adm_bind' (M.adm_waitRet w)
        (M.adm_eqv (t := (Sum.inl : Y → Y ⊕ X)) fun _ _ => rfl))
        (M.adm_eqv (t := (Sum.inr : X → Y ⊕ X)) fun _ _ => rfl) hK h1
        (b' := fun x' => M.waitRet w (Sum.inr x')) (fun x' => M.ret_bind _ hK)
      have e : (Sum.elim (fun y => M.waitRet w (Sum.inl y : Y ⊕ X))
          fun x' => M.waitRet w (Sum.inr x')) = M.waitRet w := by
        funext e
        cases e <;> rfl
      rw [e] at h2
      exact h2.trans (hfix x).2
    have hK' : M.Adm (Sum.elim (fun y => M.ret (Sum.inl y)) (M.waitBody w f) :
        Y ⊕ X → M.T (Y ⊕ X)) := M.adm_elim (M.adm_eqv fun _ _ => rfl) hg₀
    have hiii : ∀ z, M.bind (M.waitInr w z)
        (Sum.elim (fun y => M.ret (Sum.inl y)) (M.waitBody w f)) = M.waitBody w f z := by
      intro z
      refine (M.waitRet_bind w (Sum.inr z) hK').trans ?_
      exact M.proof_wait_bind_fixed w (hfix z)
        (M.adm_elim (M.adm_bind' (M.adm_waitRet w) (M.adm_eqv (t := Sum.inl) fun _ _ => rfl))
          (M.adm_eqv (t := Sum.inr) fun _ _ => rfl))
    have hdin := M.dagger_dinat hg₀ hh₀ x
    rw [funext hi, funext hiii] at hdin
    rw [hnat, M.dagger_fix x hg₀]
    exact hdin.symm

section Monad

variable (hw : M.bind w (fun _ => w) = w)

theorem proof_adm_felim {f : X → {m : M.T Z // M.Fixed w m}} {g : Y → {m : M.T Z // M.Fixed w m}}
    (hf : M.Adm fun x => (f x).1) (hg : M.Adm fun y => (g y).1) :
    M.Adm fun e => (Sum.elim f g e).1 := by
  have e : (fun e => (Sum.elim f g e).1) = Sum.elim (fun x => (f x).1) fun y => (g y).1 := by
    funext e
    cases e <;> rfl
  rw [e]
  exact M.adm_elim hf hg

end Monad

end ElgotMonad

end SSA
