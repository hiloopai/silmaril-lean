module

public import Silmaril.SSA.Krishnaswami.Conc.LawAgree.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.LawAgree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/LawAgree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

/-- A safe thread tree that starts with an action of the model: the action does not fault from
the state of the part alone, and after each of its steps the rest is safe with the state then. -/
theorem SafeD.first_step {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree S.R X}
    {D : Finset 𝔸} {p : Part 𝔸 W Fml}
    (hs : M.SafeD sem Q Sp D (Tree.thrF (Tree.bind (Tree.op (R := S.R) ⟨k, v⟩) κ)) p) :
    M.step ⟨k, v⟩ p.1 ≠ none ∧ ∀ B b w', M.ActStep ⟨k, v⟩ p.1 B b w' → Disjoint B D →
      M.SafeD sem Q Sp (D ∪ supp p.1 ∪ supp (b, w')) (Tree.thrF (κ b)) (w', p.2) :=
  SafeD.proof_first_step hs

end Machine

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

/-- From the bridge for pools, two regions that are valid and are two trees of the model that
agree, before one continuation, show the same as pools: `poolEqAt_of_agree`. -/
theorem AgreeAt.poolEqAt (hB : PoolBridge T) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {L : LTyR T.parts Γ l}
    {s s' : CTm T Γ l .reg} {P : CAssn T Γ} (h : AgreeAt s s' P) (hv : CValidReg L s P)
    (hv' : CValidReg L s' P) : PoolEqAt s s' P :=
  poolEqAt_of_agree hB hE hI hW1 hL hv hv' h

/-! ## The trees of the regions that start with a step -/

theorem den_observe {A : S.Ty} (P : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.observe A P r).den γ =
      Tree.bind (Tree.thrF (I.observe A (P.fam γ))) ((CTm.lam r).den γ) :=
  proof_den_observe P r γ

theorem den_exhale {A : S.Ty} (P : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.exhale A P r).den γ =
      Tree.bind (Tree.thrF (I.exhale A (P.fam γ))) ((CTm.lam r).den γ) :=
  proof_den_exhale P r γ

theorem den_inhale {A : S.Ty} (P : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.inhale A P r).den γ =
      Tree.bind (Tree.thrF (I.inhale A (P.fam γ))) ((CTm.lam r).den γ) :=
  proof_den_inhale P r γ

theorem den_new (r : CTm T (.base I.loc :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.new r).den γ = Tree.bind (Tree.thrF I.new) fun x => r.den (γ, I.ofName x) :=
  proof_den_new r γ

theorem den_op {f : S.EOp} (v : Tm S .pure Γ (S.esrc f)) (r : CTm T (S.etrg f :: Γ) l .reg)
    (γ : I.env Γ) :
    (CTm.op f v r).den γ =
      Tree.bind (Tree.thrF (I.act f (I.val v γ))) ((CTm.lam r).den γ) :=
  proof_den_op v r γ

/-- The names of a part are names of its state. -/
theorem supp_state_sub {q : Part 𝔸 W T.Fml} {D : Finset 𝔸} (h : supp q ⊆ D) : supp q.1 ⊆ D :=
  proof_supp_state_sub h

/-- The state of a part of `P ∗ F`, for `P` an assertion about the state, has a part in `P`. -/
theorem state_mem_star {P : Assn I Γ} {F : CAssn T Γ} {γ : I.env Γ} {q : LPart 𝔸 W T.Fml}
    (hq : q ∈ ((liftA T P).star F).sat γ) : q.1.1 ∈ SepAlg.star (P.sat γ) Set.univ :=
  proof_state_mem_star hq

/-- The names of the environment support the continuation of a step. -/
theorem funSupports_lam {A : S.Ty} (r : CTm T (A :: Γ) l .reg) (γ : I.env Γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) : FunSupports (↑D : Set 𝔸) ((CTm.lam r).den γ) :=
  proof_funSupports_lam r γ hD

/-! ## `observe`, `exhale-weaken`, `new-discard` -/

/-- `observe`.  The precondition of the rule has `P[e/y]`, which is what the law along frames
asks. -/
theorem agreeAt_observe (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)} {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg) (hf : ∀ γ, (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top)) :
    AgreeAt (.observe A P r) (r.subst₁ e) R :=
  proof_agreeAt_observe hW1 e r hf hR

/-- `exhale-weaken`.  The precondition of the rule has `P[e/y]`, which is what the law along frames
asks. -/
theorem agreeAt_exhaleWeaken (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P P' : Assn I (A :: Γ)}
    {F : CAssn T Γ} (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg) (hPP' : P.Entails P')
    (hd' : ∀ γ, (P'.fam γ).Determinate) :
    AgreeAt (.exhale A P' r) (.exhale A P r) ((liftA T (P.subst e)).star F) :=
  proof_agreeAt_exhaleWeaken hW1 e r hPP' hd'

/-- `new-discard`.  The law along frames asks nothing of the part. -/
theorem agreeAt_newDiscard (hW1 : NomSepAlg.W1 𝔸 W)
    {P : CAssn T Γ} (r : CTm T Γ l .reg) : AgreeAt (.new r.wk) r P :=
  proof_agreeAt_newDiscard hW1 r

/-! ## What the safety of a first step gives -/

/-- A safe thread tree that starts with an `exhale` of a determinate family: the state has a part
in the family, and the rest is safe with the rest of the state. -/
theorem safeRet_exhale_inv (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W}
    (hd : 𝓟.Determinate) {X : Type} [Nominal 𝔸 X] {κ : I.ty A → I.T X} {D : Finset 𝔸}
    {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRet I.Mt T.sem D (Tree.thrF (Tree.bind (I.exhale A 𝓟) κ)) p) :
    ∃ (e : I.ty A) (p₀ w₀ : W), p₀ ∈ 𝓟.sat e ∧ Join w₀ p₀ p.1 ∧
      Pool.SafeRet I.Mt T.sem (D ∪ supp p.1 ∪ supp (e, w₀)) (Tree.thrF (κ e)) (w₀, p.2) :=
  proof_safeRet_exhale_inv hW1 hd hs

/-- A safe thread tree that starts with an `observe` of a functional family: the state has a part
in the family. -/
theorem safeRet_observe_inv {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} (hf : 𝓟.Functional) {X : Type}
    [Nominal 𝔸 X] {κ : I.ty A → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRet I.Mt T.sem D (Tree.thrF (Tree.bind (I.observe A 𝓟) κ)) p) :
    ∃ e : I.ty A, p.1 ∈ SepAlg.star (𝓟.sat e) Set.univ :=
  proof_safeRet_observe_inv hf hs

/-- A safe thread tree that starts with an action: the action does not fault from the state of
the part alone. -/
theorem safeRet_act_inv {f : S.EOp} {a : I.ty (S.esrc f)} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty (S.etrg f) → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRet I.Mt T.sem D (Tree.thrF (Tree.bind (I.act f a) κ)) p) :
    I.mach.step ⟨f, a⟩ p.1 ≠ none :=
  proof_safeRet_act_inv hs

/-! ## Two steps and one continuation -/

theorem bind_two {X₁ X₂ Y : Type} (t₁ : I.T X₁) (t₂ : I.T X₂) (K : X₁ × X₂ → T.Tr Y) :
    Tree.bind (Tree.thrF t₁) (fun x => Tree.bind (Tree.thrF t₂) fun y => K (x, y)) =
      Tree.bind (Tree.thrF (Tree.bind t₁ fun x => Tree.bind t₂ fun y => Tree.ret (x, y))) K :=
  proof_bind_two t₁ t₂ K

theorem bind_two' {X₁ X₂ Y : Type} (t₁ : I.T X₁) (t₂ : I.T X₂) (K : X₁ × X₂ → T.Tr Y) :
    Tree.bind (Tree.thrF t₂) (fun y => Tree.bind (Tree.thrF t₁) fun x => K (x, y)) =
      Tree.bind (Tree.thrF (Tree.bind t₂ fun y => Tree.bind t₁ fun x => Tree.ret (x, y))) K :=
  proof_bind_two' t₁ t₂ K

theorem supports_two {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂] {t₁ : I.T X₁} {t₂ : I.T X₂}
    {D : Finset 𝔸} (h₁ : Supports (↑D : Set 𝔸) t₁) (h₂ : Supports (↑D : Set 𝔸) t₂) :
    Supports (↑D : Set 𝔸)
      (Tree.bind t₁ fun x => Tree.bind t₂ fun y => (Tree.ret (x, y) : I.T (X₁ × X₂))) :=
  proof_supports_two h₁ h₂

theorem supports_two' {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂] {t₁ : I.T X₁} {t₂ : I.T X₂}
    {D : Finset 𝔸} (h₁ : Supports (↑D : Set 𝔸) t₁) (h₂ : Supports (↑D : Set 𝔸) t₂) :
    Supports (↑D : Set 𝔸)
      (Tree.bind t₂ fun y => Tree.bind t₁ fun x => (Tree.ret (x, y) : I.T (X₁ × X₂))) :=
  proof_supports_two' h₁ h₂

/-- The continuation after two steps is supported by the names known. -/
theorem funSupports_ccont₂ {A B : S.Ty} {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂]
    (r : CTm T (B :: A :: Γ) l .reg) (γ : I.env Γ) (j₁ : X₁ → I.ty A) (j₂ : X₂ → I.ty B)
    (hj₁ : ∀ (π : FinPerm 𝔸) x, j₁ (π • x) = π • j₁ x)
    (hj₂ : ∀ (π : FinPerm 𝔸) x, j₂ (π • x) = π • j₂ x) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    FunSupports (↑D : Set 𝔸)
      fun p : X₁ × X₂ => r.den (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ)) :=
  proof_funSupports_ccont₂ r γ j₁ j₂ hj₁ hj₂ hD

theorem den_lam_apply {A : S.Ty} (r : CTm T (A :: Γ) l .reg) (γ : I.env Γ) (a : I.ty A) :
    (CTm.lam r).den γ a = r.den (γ, a) :=
  proof_den_lam_apply r γ a

/-- The tree of a region with its two newest variables in the other order. -/
theorem den_swap {A B : S.Ty} (r : CTm T (B :: A :: Γ) l .reg) (γ : I.env Γ) (a : I.ty A)
    (b : I.ty B) : (r.ren Ren.swap).den (((γ, b), a) : I.env (A :: B :: Γ)) = r.den ((γ, a), b) :=
  proof_den_swap r γ a b

theorem supports_new (D : Finset 𝔸) : Supports (↑D : Set 𝔸) (I.new : I.T 𝔸) :=
  proof_supports_new D

/-! ## Two steps in either order -/

/-- `inhale-inhale`.  The law along frames asks nothing of the part. -/
theorem agreeAt_inhaleInhale (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {A B : S.Ty} {P : Assn I (A :: Γ)}
    {Q : Assn I (B :: Γ)} {R : CAssn T Γ} (r : CTm T (B :: A :: Γ) l .reg) :
    AgreeAt (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r))
      (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R :=
  proof_agreeAt_inhaleInhale hI hW1 r

/-- `exhale-exhale`.  Along frames the law needs that the part has both of what is exhaled.  The
safety of the left tree gives it. -/
theorem agreeAt_exhaleExhale (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {A B : S.Ty} {P : Assn I (A :: Γ)}
    {Q : Assn I (B :: Γ)} {R : CAssn T Γ} (r : CTm T (B :: A :: Γ) l .reg)
    (hdP : ∀ γ, (P.fam γ).Determinate) (hdQ : ∀ γ, (Q.fam γ).Determinate) :
    AgreeAt (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r))
      (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R :=
  proof_agreeAt_exhaleExhale hE hI hW1 r hdP hdQ

/-- `new-commute`, with an action.  Along frames the law needs that the action does not fault from
the part.  The safety of the right tree gives it. -/
theorem agreeAt_newCommOp (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {R : CAssn T Γ} (r : CTm T (S.etrg f :: .base I.loc :: Γ) l .reg) :
    AgreeAt (.new (.op f v.wk r)) (.op f v (.new (r.ren Ren.swap))) R :=
  proof_agreeAt_newCommOp hE hI hW1 hL r

/-- `new-commute`, with `inhale`.  The law along frames asks nothing of the part. -/
theorem agreeAt_newCommInhale (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg) :
    AgreeAt (.new (.inhale A (P.ren Ren.wk.lift) r)) (.inhale A P (.new (r.ren Ren.swap))) R :=
  proof_agreeAt_newCommInhale hE hI hW1 r

/-- `new-commute`, with `exhale`.  Along frames the law needs that the part has what is exhaled.
The safety of the right tree gives it. -/
theorem agreeAt_newCommExhale (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg)
    (hd : ∀ γ, (P.fam γ).Determinate) :
    AgreeAt (.new (.exhale A (P.ren Ren.wk.lift) r)) (.exhale A P (.new (r.ren Ren.swap))) R :=
  proof_agreeAt_newCommExhale hE hI hW1 r hd

/-- `new-commute`, with `observe`.  Along frames the law needs that the part has what is observed.
The safety of the right tree gives it. -/
theorem agreeAt_newCommObserve (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg)
    (hf : ∀ γ, (P.fam γ).Functional) :
    AgreeAt (.new (.observe A (P.ren Ren.wk.lift) r))
      (.observe A P (.new (r.ren Ren.swap))) R :=
  proof_agreeAt_newCommObserve hE hI hW1 r hf

/-- `new-commute`, with `new`.  The law along frames asks nothing of the part. -/
theorem agreeAt_newCommNew (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {R : CAssn T Γ}
    (r : CTm T (.base I.loc :: .base I.loc :: Γ) l .reg) :
    AgreeAt (.new (.new r)) (.new (.new (r.ren Ren.swap))) R :=
  proof_agreeAt_newCommNew hE hI hW1 r

/-! ## What a first `exhale` and `havoc` give -/

/-- A safe thread tree that starts with an `exhale`: the family is determinate.  An `exhale` of a
family that is not determinate faults in the machine of threads. -/
theorem safeRet_exhale_det {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty A → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRet I.Mt T.sem D (Tree.thrF (Tree.bind (I.exhale A 𝓟) κ)) p) :
    𝓟.Determinate :=
  proof_safeRet_exhale_det hs

/-- The tree of `havoc Q; r`. -/
theorem den_havoc (Q : Assn I Γ) (r : CTm T Γ l .reg) (γ : I.env Γ) :
    (CTm.havoc Q r).den γ =
      Tree.bind (Tree.thrF (I.havocT ((Q.wk (A := .unit)).fam γ))) fun _ => r.den γ :=
  proof_den_havoc Q r γ

/-- Two havocs, as one tree that starts with an `exhale`. -/
theorem havoc_two_eq (𝓠' 𝓠 : Fam 𝔸 (I.ty .unit) W) :
    (Tree.bind (I.exhale .unit 𝓠') fun _ => Tree.bind (I.inhale .unit 𝓠') fun _ => I.havocT 𝓠) =
      Tree.bind (I.havocT 𝓠') fun _ => I.havocT 𝓠 :=
  proof_havoc_two_eq 𝓠' 𝓠

/-! ## What is inhaled and exhaled at once, `havoc`, `new-inhale` -/

/-- `havoc-absorb`.  Along frames the law needs that the part has something of `Q'` and that `Q'` is
determinate.  The safety of the left tree gives both. -/
theorem agreeAt_havocAbsorb (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) {Q Q' : Assn I Γ}
    {R : CAssn T Γ} (r : CTm T Γ l .reg) (hQQ : Q'.Entails Q)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    AgreeAt (CTm.havoc Q' (CTm.havoc Q r)) (CTm.havoc Q r) R :=
  proof_agreeAt_havocAbsorb hE hI hW1 hW2 r hQQ hd

/-- `havoc-idem`.  Along frames the law needs that the part has something of `Q`.  The safety of
the left tree gives it. -/
theorem agreeAt_havocIdem (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) {Q : Assn I Γ}
    {R : CAssn T Γ} (r : CTm T Γ l .reg) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    AgreeAt (CTm.havoc Q (CTm.havoc Q r)) (CTm.havoc Q r) R :=
  agreeAt_havocAbsorb hE hI hW1 hW2 r (fun _ => subset_rfl) hd

/-- `inhale-exhale`.  The premises of the rule are what the law along frames asks. -/
theorem agreeAt_inhaleExhale (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty}
    {P : Assn I (A :: Γ)} {F : CAssn T Γ} (r : CTm T Γ l .reg) (hav : P.Avail)
    (hd : ∀ δ : I.env (A :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) :
    AgreeAt (.inhale A P (.exhale .unit P.wk r.wk.wk)) r F :=
  proof_agreeAt_inhaleExhale hW1 hW2 r hav hd

/-- `new-inhale-exhale`.  The premises of the rule are what the law along frames asks. -/
theorem agreeAt_newInhaleExhale (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty}
    {P : Assn I (A :: .base I.loc :: Γ)} {F : CAssn T Γ} (r : CTm T Γ l .reg) (hav : P.AvailNu)
    (hd : ∀ δ : I.env (A :: .base I.loc :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) :
    AgreeAt (.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) r F :=
  proof_agreeAt_newInhaleExhale hW1 hW2 r hav hd

/-- `new-inhale`. -/
theorem agreeAt_newInhale (hW1 : NomSepAlg.W1 𝔸 W)
    {P : CAssn T Γ} (r : CTm T (.base I.loc :: Γ) l .reg)
    (hsurj : Function.Surjective I.ofName) :
    AgreeAt (.new r) (.inhale (.base I.loc) Assn.emp r) P :=
  proof_agreeAt_newInhale hW1 r hsurj

end Ref

end SSA
