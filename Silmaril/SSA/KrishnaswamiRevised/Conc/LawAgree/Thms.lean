module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.LawAgree.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.LawAgree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/LawAgree.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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
theorem SafeDRev.first_step {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree S.R X}
    {D : Finset 𝔸} {p : Part 𝔸 W Fml}
    (hs : M.SafeDRev sem Q Sp D (Tree.thrF (Tree.bind (Tree.op (R := S.R) ⟨k, v⟩) κ)) p) :
    M.step ⟨k, v⟩ p.1 ≠ none ∧ ∀ B b w', M.ActStep ⟨k, v⟩ p.1 B b w' → Disjoint B D →
      M.SafeDRev sem Q Sp (D ∪ supp p.1 ∪ supp (b, w')) (Tree.thrF (κ b)) (w', p.2) :=
  SafeDRev.proof_first_step hs

end Machine

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

/-- From the bridge for pools, two regions that are valid and are two trees of the model that
agree, before one continuation, show the same as pools: `poolEqAt_of_agree`. -/
theorem AgreeAtRev.poolEqAt (hB : PoolBridgeRev T) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {L : LTyR T.parts Γ l}
    {s s' : CTm T Γ l .reg} {P : CAssn T Γ} (h : AgreeAtRev s s' P) (hv : CValidRegRev L s P)
    (hv' : CValidRegRev L s' P) : PoolEqAt s s' P :=
  poolEqAt_of_agreeRev hB hE hI hW1 hL hv hv' h

/-! ## `observe`, `exhale-weaken`, `new-discard` -/

/-- `observe`.  The precondition of the rule has `P[e/y]`, which is what the law along frames
asks. -/
theorem agreeAt_observeRev (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)} {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg) (hf : ∀ γ, (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top)) :
    AgreeAtRev (.observe A P r) (r.subst₁ e) R :=
  proof_agreeAt_observeRev hW1 e r hf hR

/-- `exhale-weaken`.  The precondition of the rule has `P[e/y]`, which is what the law along frames
asks. -/
theorem agreeAt_exhaleWeakenRev (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P P' : Assn I (A :: Γ)}
    {F : CAssn T Γ} (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg) (hPP' : P.Entails P')
    (hd' : ∀ γ, (P'.fam γ).Determinate) :
    AgreeAtRev (.exhale A P' r) (.exhale A P r) ((liftA T (P.subst e)).star F) :=
  proof_agreeAt_exhaleWeakenRev hW1 e r hPP' hd'

/-- `new-discard`.  The law along frames asks nothing of the part. -/
theorem agreeAt_newDiscardRev (hW1 : NomSepAlg.W1 𝔸 W)
    {P : CAssn T Γ} (r : CTm T Γ l .reg) : AgreeAtRev (.new r.wk) r P :=
  proof_agreeAt_newDiscardRev hW1 r

/-! ## What the safety of a first step gives -/

/-- A safe thread tree that starts with an `exhale` of a determinate family: the state has a part
in the family, and the rest is safe with the rest of the state. -/
theorem safeRet_exhale_invRev (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W}
    (hd : 𝓟.Determinate) {X : Type} [Nominal 𝔸 X] {κ : I.ty A → I.T X} {D : Finset 𝔸}
    {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.exhale A 𝓟) κ)) p) :
    ∃ (e : I.ty A) (p₀ w₀ : W), p₀ ∈ 𝓟.sat e ∧ Join w₀ p₀ p.1 ∧
      Pool.SafeRetRev I.Mt T.sem (D ∪ supp p.1 ∪ supp (e, w₀)) (Tree.thrF (κ e)) (w₀, p.2) :=
  proof_safeRet_exhale_invRev hW1 hd hs

/-- A safe thread tree that starts with an `observe` of a functional family: the state has a part
in the family. -/
theorem safeRet_observe_invRev {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} (hf : 𝓟.Functional) {X : Type}
    [Nominal 𝔸 X] {κ : I.ty A → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.observe A 𝓟) κ)) p) :
    ∃ e : I.ty A, p.1 ∈ SepAlg.star (𝓟.sat e) Set.univ :=
  proof_safeRet_observe_invRev hf hs

/-- A safe thread tree that starts with an action: the action does not fault from the state of
the part alone. -/
theorem safeRet_act_invRev {f : S.EOp} {a : I.ty (S.esrc f)} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty (S.etrg f) → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.act f a) κ)) p) :
    I.mach.step ⟨f, a⟩ p.1 ≠ none :=
  proof_safeRet_act_invRev hs

/-! ## Two steps in either order -/

/-- `inhale-inhale`.  The law along frames asks nothing of the part. -/
theorem agreeAt_inhaleInhaleRev (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {A B : S.Ty} {P : Assn I (A :: Γ)}
    {Q : Assn I (B :: Γ)} {R : CAssn T Γ} (r : CTm T (B :: A :: Γ) l .reg) :
    AgreeAtRev (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r))
      (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R :=
  proof_agreeAt_inhaleInhaleRev hI hW1 r

/-- `exhale-exhale`.  Along frames the law needs that the part has both of what is exhaled.  The
safety of the left tree gives it. -/
theorem agreeAt_exhaleExhaleRev (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {A B : S.Ty} {P : Assn I (A :: Γ)}
    {Q : Assn I (B :: Γ)} {R : CAssn T Γ} (r : CTm T (B :: A :: Γ) l .reg)
    (hdP : ∀ γ, (P.fam γ).Determinate) (hdQ : ∀ γ, (Q.fam γ).Determinate) :
    AgreeAtRev (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r))
      (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R :=
  proof_agreeAt_exhaleExhaleRev hE hI hW1 r hdP hdQ

/-- `new-commute`, with an action.  Along frames the law needs that the action does not fault from
the part.  The safety of the right tree gives it. -/
theorem agreeAt_newCommOpRev (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {R : CAssn T Γ} (r : CTm T (S.etrg f :: .base I.loc :: Γ) l .reg) :
    AgreeAtRev (.new (.op f v.wk r)) (.op f v (.new (r.ren Ren.swap))) R :=
  proof_agreeAt_newCommOpRev hE hI hW1 hL r

/-- `new-commute`, with `inhale`.  The law along frames asks nothing of the part. -/
theorem agreeAt_newCommInhaleRev (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg) :
    AgreeAtRev (.new (.inhale A (P.ren Ren.wk.lift) r)) (.inhale A P (.new (r.ren Ren.swap))) R :=
  proof_agreeAt_newCommInhaleRev hE hI hW1 r

/-- `new-commute`, with `exhale`.  Along frames the law needs that the part has what is exhaled.
The safety of the right tree gives it. -/
theorem agreeAt_newCommExhaleRev (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg)
    (hd : ∀ γ, (P.fam γ).Determinate) :
    AgreeAtRev (.new (.exhale A (P.ren Ren.wk.lift) r)) (.exhale A P (.new (r.ren Ren.swap))) R :=
  proof_agreeAt_newCommExhaleRev hE hI hW1 r hd

/-- `new-commute`, with `observe`.  Along frames the law needs that the part has what is observed.
The safety of the right tree gives it. -/
theorem agreeAt_newCommObserveRev (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg)
    (hf : ∀ γ, (P.fam γ).Functional) :
    AgreeAtRev (.new (.observe A (P.ren Ren.wk.lift) r))
      (.observe A P (.new (r.ren Ren.swap))) R :=
  proof_agreeAt_newCommObserveRev hE hI hW1 r hf

/-- `new-commute`, with `new`.  The law along frames asks nothing of the part. -/
theorem agreeAt_newCommNewRev (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {R : CAssn T Γ}
    (r : CTm T (.base I.loc :: .base I.loc :: Γ) l .reg) :
    AgreeAtRev (.new (.new r)) (.new (.new (r.ren Ren.swap))) R :=
  proof_agreeAt_newCommNewRev hE hI hW1 r

/-! ## What a first `exhale` and `havoc` give -/

/-- A safe thread tree that starts with an `exhale`: the family is determinate.  An `exhale` of a
family that is not determinate faults in the machine of threads. -/
theorem safeRet_exhale_detRev {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty A → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.exhale A 𝓟) κ)) p) :
    𝓟.Determinate :=
  proof_safeRet_exhale_detRev hs

/-! ## What is inhaled and exhaled at once, `havoc`, `new-inhale` -/

/-- `havoc-absorb`.  Along frames the law needs that the part has something of `Q'` and that `Q'` is
determinate.  The safety of the left tree gives both. -/
theorem agreeAt_havocAbsorbRev (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) {Q Q' : Assn I Γ}
    {R : CAssn T Γ} (r : CTm T Γ l .reg) (hQQ : Q'.Entails Q)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    AgreeAtRev (CTm.havoc Q' (CTm.havoc Q r)) (CTm.havoc Q r) R :=
  proof_agreeAt_havocAbsorbRev hE hI hW1 hW2 r hQQ hd

/-- `havoc-idem`.  Along frames the law needs that the part has something of `Q`.  The safety of
the left tree gives it. -/
theorem agreeAt_havocIdemRev (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) {Q : Assn I Γ}
    {R : CAssn T Γ} (r : CTm T Γ l .reg) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    AgreeAtRev (CTm.havoc Q (CTm.havoc Q r)) (CTm.havoc Q r) R :=
  agreeAt_havocAbsorbRev hE hI hW1 hW2 r (fun _ => subset_rfl) hd

/-- `inhale-exhale`.  The premises of the rule are what the law along frames asks. -/
theorem agreeAt_inhaleExhaleRev (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty}
    {P : Assn I (A :: Γ)} {F : CAssn T Γ} (r : CTm T Γ l .reg) (hav : P.Avail)
    (hd : ∀ δ : I.env (A :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) :
    AgreeAtRev (.inhale A P (.exhale .unit P.wk r.wk.wk)) r F :=
  proof_agreeAt_inhaleExhaleRev hW1 hW2 r hav hd

/-- `new-inhale-exhale`.  The premises of the rule are what the law along frames asks. -/
theorem agreeAt_newInhaleExhaleRev (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty}
    {P : Assn I (A :: .base I.loc :: Γ)} {F : CAssn T Γ} (r : CTm T Γ l .reg) (hav : P.AvailNu)
    (hd : ∀ δ : I.env (A :: .base I.loc :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) :
    AgreeAtRev (.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) r F :=
  proof_agreeAt_newInhaleExhaleRev hW1 hW2 r hav hd

/-- `new-inhale`. -/
theorem agreeAt_newInhaleRev (hW1 : NomSepAlg.W1 𝔸 W)
    {P : CAssn T Γ} (r : CTm T (.base I.loc :: Γ) l .reg)
    (hsurj : Function.Surjective I.ofName) :
    AgreeAtRev (.new r) (.inhale (.base I.loc) Assn.emp r) P :=
  proof_agreeAt_newInhaleRev hW1 r hsurj

end Ref

end SSA
