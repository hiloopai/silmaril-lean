module

public import Silmaril.SSA.Krishnaswami.Seg.Fix.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Fix.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a u v v'

namespace SSA

open Nom

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸] (M : ElgotMonad.{a, u, v} 𝔸) {U : Type u} [Nominal 𝔸 U]
  (w : M.T U) {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

section Monad

variable (hw : M.bind w (fun _ => w) = w)

theorem proof_f_bind_assoc (m : {m : M.T X // M.Fixed w m}) (f : X → {m : M.T Y // M.Fixed w m})
    (g : Y → {m : M.T Z // M.Fixed w m}) (hf : M.Adm fun x => (f x).1)
    (hg : M.Adm fun y => (g y).1) :
    M.fbind w hw (M.fbind w hw m f) g = M.fbind w hw m fun x => M.fbind w hw (f x) g := by
  refine Subtype.ext ?_
  have hfg : M.Adm fun x => (M.fbind w hw (f x) g).1 :=
    M.adm_fbind w hw hf (M.adm_comp hg FsFun.snd)
  rw [M.fbind_val w hw (M.fbind w hw m f) g hg, M.fbind_val w hw m f hf,
    M.fbind_val w hw m (fun x => M.fbind w hw (f x) g) hfg, M.bind_assoc m.1 hf hg]
  congr 1
  funext x
  exact (M.fbind_val w hw (f x) g hg).symm

theorem proof_f_dagger_fix (f : X → {m : M.T (Y ⊕ X) // M.Fixed w m}) (x : X)
    (hf : M.Adm fun x => (f x).1) :
    M.fdagger w hw f x = M.fbind w hw (f x) (Sum.elim (M.fret w hw) (M.fdagger w hw f)) := by
  refine Subtype.ext ?_
  have hres : M.Adm fun e => (Sum.elim (M.fret w hw) (M.fdagger w hw f) e).1 :=
    M.adm_felim w (M.adm_waitRet w) (M.adm_fdagger w hw hf)
  rw [M.fdagger_val w hw f x hf, M.fbind_val w hw (f x) _ hres, M.dagger_fix x hf,
    M.bind_wait w (f x).2 (M.adm_resume hf)]
  congr 1
  funext e
  cases e with
  | inl y => rfl
  | inr x' =>
    show M.bind w (fun _ => M.dagger (fun x => (f x).1) x') = (M.fdagger w hw f x').1
    rw [M.fdagger_val w hw f x' hf]
    exact (M.fixed_dagger w hf (fun x => (f x).2) x').1

theorem proof_f_dagger_nat (f : X → {m : M.T (Y ⊕ X) // M.Fixed w m})
    (g : Y → {m : M.T Z // M.Fixed w m}) (x : X) (hf : M.Adm fun x => (f x).1)
    (hg : M.Adm fun y => (g y).1) :
    M.fbind w hw (M.fdagger w hw f x) g =
      M.fdagger w hw (fun x => M.fbind w hw (f x)
        (Sum.elim (fun y => M.fbind w hw (g y) fun z => M.fret w hw (Sum.inl z))
          fun x' => M.fret w hw (Sum.inr x'))) x := by
  refine Subtype.ext ?_
  have hinl : M.Adm fun z : Z => (M.fret w hw (Sum.inl z : Z ⊕ X)).1 :=
    M.adm_comp (M.adm_waitRet w) FsFun.inl
  have hinr : M.Adm fun x' : X => (M.fret w hw (Sum.inr x' : Z ⊕ X)).1 :=
    M.adm_comp (M.adm_waitRet w) FsFun.inr
  have hgl : M.Adm fun y => (M.fbind w hw (g y) fun z => M.fret w hw (Sum.inl z : Z ⊕ X)).1 :=
    M.adm_fbind w hw hg (M.adm_comp hinl FsFun.snd)
  have hK := M.adm_felim w hgl hinr
  have hbody : M.Adm fun x => (M.fbind w hw (f x)
      (Sum.elim (fun y => M.fbind w hw (g y) fun z => M.fret w hw (Sum.inl z))
        fun x' => M.fret w hw (Sum.inr x'))).1 :=
    M.adm_fbind w hw hf (M.adm_comp hK FsFun.snd)
  rw [M.fbind_val w hw _ g hg, M.fdagger_val w hw f x hf, M.fdagger_val w hw _ x hbody,
    M.dagger_nat x hf hg]
  congr 1
  funext x
  rw [M.fbind_val w hw (f x) _ hK]
  refine (M.bind_wait w (f x).2 (M.adm_elim (M.adm_bind' hg (M.adm_eqv (t := Sum.inl)
    fun _ _ => rfl)) (M.adm_eqv (t := Sum.inr) fun _ _ => rfl))).trans ?_
  congr 1
  funext e
  cases e with
  | inl y =>
    show M.bind w (fun _ => M.bind (g y).1 fun z => M.ret (Sum.inl z)) =
      (M.fbind w hw (g y) fun z => M.fret w hw (Sum.inl z)).1
    rw [M.fbind_val w hw (g y) _ hinl,
      M.wait_bind_fixed w (g y).2 (M.adm_eqv (t := Sum.inl) fun _ _ => rfl)]
    exact M.bind_wait w (g y).2 (M.adm_eqv (t := Sum.inl) fun _ _ => rfl)
  | inr x' => rfl

theorem proof_f_dagger_codiag (f : X → {m : M.T ((Y ⊕ X) ⊕ X) // M.Fixed w m}) (x : X)
    (hf : M.Adm fun x => (f x).1) :
    M.fdagger w hw (M.fdagger w hw f) x =
      M.fdagger w hw (fun x => M.fbind w hw (f x)
        (Sum.elim (M.fret w hw) fun x' => M.fret w hw (Sum.inr x'))) x := by
  refine Subtype.ext ?_
  have hK : M.Adm fun e => (Sum.elim (M.fret w hw)
      (fun x' => M.fret w hw (Sum.inr x' : Y ⊕ X)) e).1 :=
    M.adm_felim w (M.adm_waitRet w) (M.adm_comp (M.adm_waitRet w) FsFun.inr)
  have hbody : M.Adm fun x => (M.fbind w hw (f x)
      (Sum.elim (M.fret w hw) fun x' => M.fret w hw (Sum.inr x'))).1 :=
    M.adm_fbind w hw hf (M.adm_comp hK FsFun.snd)
  have e : (fun x => (M.fdagger w hw f x).1) = M.dagger fun x => (f x).1 :=
    funext fun x => M.fdagger_val w hw f x hf
  rw [M.fdagger_val w hw _ x (M.adm_fdagger w hw hf), e, M.fdagger_val w hw _ x hbody,
    M.dagger_codiag x hf]
  congr 1
  funext x
  rw [M.fbind_val w hw (f x) _ hK]
  refine (M.bind_wait w (f x).2 (M.adm_elim M.adm_ret (M.adm_eqv (t := Sum.inr)
    fun _ _ => rfl))).trans ?_
  congr 1
  funext e
  rcases e with _ | _ <;> rfl

theorem proof_f_dagger_unif (f : X → {m : M.T (Y ⊕ X) // M.Fixed w m})
    (g : Z → {m : M.T (Y ⊕ Z) // M.Fixed w m}) (t : Z → X) (hf : M.Adm fun x => (f x).1)
    (hg : M.Adm fun z => (g z).1) (ht : FsFun 𝔸 t)
    (h : ∀ z, f (t z) = M.fbind w hw (g z)
      (Sum.elim (fun y => M.fret w hw (Sum.inl y)) fun z' => M.fret w hw (Sum.inr (t z'))))
    (z : Z) : M.fdagger w hw f (t z) = M.fdagger w hw g z := by
  refine Subtype.ext ?_
  have hK : M.Adm fun e => (Sum.elim (fun y => M.fret w hw (Sum.inl y : Y ⊕ X))
      (fun z' => M.fret w hw (Sum.inr (t z'))) e).1 :=
    M.adm_felim w (M.adm_comp (M.adm_waitRet w) FsFun.inl)
      (M.adm_comp (M.adm_waitRet w) (FsFun.inr.comp ht))
  rw [M.fdagger_val w hw f (t z) hf, M.fdagger_val w hw g z hg]
  refine M.dagger_unif hf hg ht (fun z => ?_) z
  have h' := congrArg Subtype.val (h z)
  rw [M.fbind_val w hw (g z) _ hK] at h'
  refine h'.trans (Eq.trans ?_ (M.bind_wait w (g z).2 (M.adm_elim (M.adm_eqv (t := Sum.inl)
    fun _ _ => rfl) (M.adm_pure (FsFun.inr.comp ht)))).symm)
  congr 1
  funext e
  rcases e with _ | _ <;> rfl

theorem Hom.proof_toFix_fixed {K : ElgotMonad.{a, u, v'} 𝔸}
    (app : {X : Type u} → [Nominal 𝔸 X] → K.T X → M.T X)
    (app_ret : ∀ {X : Type u} [Nominal 𝔸 X] (x : X), app (K.ret x) = M.waitRet w x)
    (app_bind : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] (m : K.T X) {f : X → K.T Y},
      K.Adm f → app (K.bind m f) = M.bind (app m) fun x => app (f x))
    (u : U) : ∀ {X : Type u} [Nominal 𝔸 X] (m : K.T X), M.Fixed w (app m) := by
  intro X _ m
  constructor
  · have h1 := app_bind (K.ret u) (K.adm_const (X := U) m)
    rw [K.ret_bind u (K.adm_const m), app_ret u,
      M.waitRet_bind w u (M.adm_const (app m))] at h1
    exact h1.symm
  · have h1 := app_bind m K.adm_ret
    rw [K.bind_ret, funext fun x => app_ret x] at h1
    exact h1.symm

end Monad

end ElgotMonad

end SSA
