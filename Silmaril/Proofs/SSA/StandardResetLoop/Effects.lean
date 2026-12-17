module

public import Silmaril.Proofs.SSA.StandardResetLoop.Congruence
public import Silmaril.Proofs.SSA.StandardResetLoop.ReadOnly

/-! Transfer the read-only and deterministic equations.
Adapted from Neel Krishnaswami’s Ref/Effect and Silmaril’s StandardReset. -/

@[expose] public noncomputable section
namespace SSA.StandardResetLoop.Proofs
open StandardReset
open Ref Nom SepAlg Machine
open scoped Pointwise
variable {Γ : Ctx sig} {k k' l : sig.LTy}

def VT (m : Mode) (K : LTyR I Γ l) (r : RTm I Γ l .reg) (P : Assn I Γ) (ε : Fx) :=
  ValidReg m K r P ε ∧ ∀ γ π, ε.has π → Good (r.den γ) (P.sat γ)

theorem AR.discard {A : sig.Ty} {P : Assn I Γ} {K : LTyR I Γ (.arr A)}
    {c : RTm I Γ (.arr A) .reg} {ε : Fx} (hc : VT .tot K c P ε) (hro : ε.ro)
    (r : RTm I Γ l .reg) : AR (.slet (.lam r.wk) c) r P := fun γ h hh g w hj => by
  have htot : ¬ I.M.Diverges (c.den γ) w := ((hc.1 γ).1.2 h hh g w hj).1
  have hd : FunSupports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) (fun _ : I.ty A => r.den γ) :=
    fun π hπ _ => r.supports_den γ π hπ
  have e : (RTm.slet (.lam (r.wk (A := A))) c).den γ = Tree.bind (c.den γ) fun _ => r.den γ := by
    show Tree.bind (c.den γ) (fun a => (r.wk (A := A)).den ((γ, a) : I.env (A :: Γ))) = _
    congr 1
    funext a
    rw [RTm.den_wk]
  rw [e]
  obtain ⟨x,p⟩ := (read_only (c.supports_den γ) (hc.2 γ .ro hro h hh g w hj)
    (((hc.1 γ).2 .ro hro).1 h hh g w hj)).resolve_left fun t => htot t.1
  exact eval_bind p hd

theorem AR.duplicate {A : sig.Ty} {P : Assn I Γ} {K : LTyR I Γ (.arr A)}
    {c : RTm I Γ (.arr A) .reg} {ε : Fx} (hc : VT .part K c P ε) (hro : ε.ro)
    (r : RTm I (A :: A :: Γ) l .reg) :
    AR (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  fun γ h hh g w hj => by
  let k : I.ty A → I.ty A → I.T (I.lab l) := fun a b => r.den (((γ, a), b) : I.env (A :: A :: Γ))
  have e₁ : (RTm.slet (.lam (.slet (.lam r) (c.wk (A := A)))) c).den γ =
      Tree.bind (c.den γ) fun a => Tree.bind (c.den γ) (k a) := by
    show Tree.bind (c.den γ) (fun a => Tree.bind ((c.wk (A := A)).den ((γ, a) : I.env (A :: Γ)))
      fun b => r.den (((γ, a), b) : I.env (A :: A :: Γ))) = _
    congr 1
    funext a
    rw [RTm.den_wk]
  have e₂ : (RTm.slet (.lam (r.subst₁ (.var .z))) c).den γ =
      Tree.bind (c.den γ) fun a => k a a := by
    show Tree.bind (c.den γ) (fun a => (r.subst₁ (.var .z)).den ((γ, a) : I.env (A :: Γ))) = _
    congr 1
    funext a
    rw [RTm.den_subst₁, I.val_var]
    rfl
  have hd : FunSupports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) fun a => Tree.bind (c.den γ) (k a) := by
    have := funSupports_cont (RTm.slet (.lam r) (c.wk (A := A))) γ id fun _ _ => rfl
    refine Eq.mp ?_ this
    congr 1
    funext a
    show Tree.bind ((c.wk (A := A)).den ((γ, a) : I.env (A :: Γ))) _ = _
    rw [RTm.den_wk]
    rfl
  have hd' : FunSupports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) fun a => k a a := by
    have := funSupports_cont (r.subst₁ (.var .z)) γ id fun _ _ => rfl
    refine Eq.mp ?_ this
    congr 1
    funext a
    show (r.subst₁ (.var .z)).den ((γ, a) : I.env (A :: Γ)) = _
    rw [RTm.den_subst₁, I.val_var]
    rfl
  rw [e₁, e₂]
  exact ro_dup (read_only (c.supports_den γ) (hc.2 γ .ro hro h hh g w hj)
    (((hc.1 γ).2 .ro hro).1 h hh g w hj))
    (fun a => ⟨_,funSupports_cont r ((γ,a) : I.env (A :: Γ)) id fun _ _ => rfl⟩) hd hd'

theorem AR.commuteRo {A B : sig.Ty} {P : Assn I Γ} {K₁ : LTyR I Γ (.arr A)}
    {K₂ : LTyR I Γ (.arr B)} {c₁ : RTm I Γ (.arr A) .reg} {c₂ : RTm I Γ (.arr B) .reg}
    {ε₁ ε₂ : Fx} (h₁ : VT .part K₁ c₁ P ε₁) (hro₁ : ε₁.ro)
    (h₂ : VT .part K₂ c₂ P ε₂) (hro₂ : ε₂.ro) (r : RTm I (B :: A :: Γ) l .reg) :
    AR (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P := fun γ h hh g w hj => by
  let k : I.ty A → I.ty B → I.T (I.lab l) := fun a b => r.den (((γ, a), b) : I.env (B :: A :: Γ))
  have i₁ : ∀ a, (RTm.slet (.lam r) (c₂.wk (A := A))).den ((γ, a) : I.env (A :: Γ)) =
      Tree.bind (c₂.den γ) (k a) := fun a => by
    show Tree.bind ((c₂.wk (A := A)).den ((γ, a) : I.env (A :: Γ))) _ = _
    rw [RTm.den_wk]
    rfl
  have i₂ : ∀ b, (RTm.slet (.lam (r.ren Ren.swap)) (c₁.wk (A := B))).den
      ((γ, b) : I.env (B :: Γ)) = Tree.bind (c₁.den γ) fun a => k a b := fun b => by
    show Tree.bind ((c₁.wk (A := B)).den ((γ, b) : I.env (B :: Γ)))
      (fun a => (r.ren Ren.swap).den (((γ, b), a) : I.env (A :: B :: Γ))) = _
    rw [RTm.den_wk]
    congr 1
    funext a
    exact RTm.den_swap r γ a b
  have e₁ : (RTm.slet (.lam (.slet (.lam r) (c₂.wk (A := A)))) c₁).den γ =
      Tree.bind (c₁.den γ) fun a => Tree.bind (c₂.den γ) (k a) := by
    show Tree.bind (c₁.den γ) (fun a =>
      (RTm.slet (.lam r) (c₂.wk (A := A))).den ((γ, a) : I.env (A :: Γ))) = _
    congr 1
    funext a
    exact i₁ a
  have e₂ : (RTm.slet (.lam (.slet (.lam (r.ren Ren.swap)) (c₁.wk (A := B)))) c₂).den γ =
      Tree.bind (c₂.den γ) fun b => Tree.bind (c₁.den γ) fun a => k a b := by
    show Tree.bind (c₂.den γ) (fun b =>
      (RTm.slet (.lam (r.ren Ren.swap)) (c₁.wk (A := B))).den ((γ, b) : I.env (B :: Γ))) = _
    congr 1
    funext b
    exact i₂ b
  have hd : FunSupports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) fun a => Tree.bind (c₂.den γ) (k a) := by
    have := funSupports_cont (RTm.slet (.lam r) (c₂.wk (A := A))) γ id fun _ _ => rfl
    refine Eq.mp ?_ this
    congr 1
    funext a
    exact i₁ a
  have hd' : FunSupports (↑(supp (𝔸 := ℕ) γ) : Set ℕ)
      fun b => Tree.bind (c₁.den γ) fun a => k a b := by
    have := funSupports_cont (RTm.slet (.lam (r.ren Ren.swap)) (c₁.wk (A := B))) γ id
      fun _ _ => rfl
    refine Eq.mp ?_ this
    congr 1
    funext b
    exact i₂ b
  have hk' : ∀ b, FunSupports (↑(supp (𝔸 := ℕ) ((γ, b) : I.env (B :: Γ))) : Set ℕ)
      fun a => k a b := fun b => by
    have := funSupports_cont (r.ren Ren.swap) ((γ, b) : I.env (B :: Γ)) id fun _ _ => rfl
    refine Eq.mp ?_ this
    congr 1
    funext a
    exact RTm.den_swap r γ a b
  rw [e₁, e₂]
  exact ro_comm (read_only (c₁.supports_den γ) (h₁.2 γ .ro hro₁ h hh g w hj)
    (((h₁.1 γ).2 .ro hro₁).1 h hh g w hj))
    (read_only (c₂.supports_den γ) (h₂.2 γ .ro hro₂ h hh g w hj)
    (((h₂.1 γ).2 .ro hro₂).1 h hh g w hj))
    (fun a => ⟨_,funSupports_cont r ((γ,a) : I.env (A :: Γ)) id fun _ _ => rfl⟩)
    (fun b => ⟨_,hk' b⟩) hd hd'

theorem AR.det {L : LTyR I Γ l} {P : Assn I Γ} {r r' : RTm I Γ l .reg} {ε ε' : Fx}
    (hr : VT .part L r P ε) (hnb : ε.nb) (hr' : VT .part L r' P ε') (hdet : ε'.det)
    (href : AgreeReg (RTm.choice r r') r' P) : AR r r' P := fun γ h hh g w hj =>
  quiet_eq (r.supports_den γ) (r'.supports_den γ) (hr.2 γ .nb hnb h hh g w hj)
    (hr'.2 γ .det hdet h hh g w hj) ((hr.1 γ).triple h hh g w hj).1
    (AgreeReg.det equivariant noInvent w1 hr.1 hnb hr'.1 hdet href γ h hh g w hj)

end SSA.StandardResetLoop.Proofs
