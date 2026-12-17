module

public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.LawAgree.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Conc.LawAgree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LawAgree.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

theorem FaultsNow.faults {c : Tree S.R X} {w : W} (h : M.FaultsNow c w) : M.Faults c w := by
  obtain ⟨a, κ, e, hn⟩ := h
  exact ⟨c, w, a, κ, .refl c w, e, hn⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A tree that starts with an action faults at once exactly if the action faults. -/
theorem faultsNow_op_bind {a : S.Act} {κ : S.R a → Tree S.R X} {w : W} :
    M.FaultsNow (Tree.bind (Tree.op a) κ) w ↔ M.step a w = none :=
  proof_faultsNow_op_bind

/-- **A tree of the model that is safe as a thread tree with a part does not fault at once from
the state of the part alone.** -/
theorem SafeDRev.not_faultsNow {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {c : Tree S.R X} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
    (hs : M.SafeDRev sem Q Sp D (Tree.thrF c) p) : ¬ M.FaultsNow c p.1 := by
  rintro ⟨⟨k, v⟩, κ, rfl, hn⟩
  rw [Tree.thrF_node_mk] at hs
  exact (hs.unfold.base k v _ rfl emp p.1 (join_emp p.1)).1 hn

end SSA.Machine

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Ref (TyDen actSigOf)
open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- A tree that is safe with the part does not fault at once from the state of the part: the
agreement that asks the second is the agreement that asks the first. -/
theorem _root_.SSA.SC.AgreeAtRuns.agreeAt {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : SSA.SC.AgreeAtRuns s s' P) : AgreeAt s s' P := fun γ q hq D hD hqD => by
  obtain ⟨X, i, a, a', k, e, e', ha, ha', hk, hag⟩ := h γ q hq D hD hqD
  exact ⟨X, i, a, a', k, e, e', ha, ha', hk,
    fun hs hs' => hag (Machine.SafeDRev.not_faultsNow hs) (Machine.SafeDRev.not_faultsNow hs')⟩

/-- `observe`.  The precondition of the rule has `P[e/y]`, which is what the law along frames
asks. -/
theorem agreeAtRuns_observe (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)} {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) ξ.g l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top)) :
    SSA.SC.AgreeAtRuns (.observe A P r) (r.gsubst₁ e) R :=
  proof_agreeAtRuns_observe hW1 e r hf hR

/-- `observe`.  The precondition of the rule has `P[e/y]`, which is what the law along frames
asks. -/
theorem _root_.SSA.Ve04d168e.Ref.agreeAt_observe (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)} {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) ξ.g l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top)) :
    AgreeAt (.observe A P r) (r.gsubst₁ e) R :=
  (agreeAtRuns_observe hW1 e r hf hR).agreeAt

/-- A tree of the model that starts with an `observe` of a functional family and does not fault
at once from a state: the state has a part in the family. -/
theorem not_faultsNow_observe_inv {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} (hf : 𝓟.Functional)
    {X : Type} {κ : I.ty A → I.T X} {h : W}
    (hn : ¬ I.Mt.FaultsNow (Tree.bind (I.observe A 𝓟) κ) h) :
    ∃ e : I.ty A, h ∈ SepAlg.star (𝓟.sat e) Set.univ :=
  proof_not_faultsNow_observe_inv hf hn

/-- A tree of the model that starts with an action and does not fault at once from a state: the
action does not fault from the state. -/
theorem not_faultsNow_act_inv {f : S.EOp} {a : I.ty (S.esrc f)} {X : Type}
    {κ : I.ty (S.etrg f) → I.T X} {h : W}
    (hn : ¬ I.Mt.FaultsNow (Tree.bind (I.act f a) κ) h) : I.mach.step ⟨f, a⟩ h ≠ none :=
  proof_not_faultsNow_act_inv hn

/-- A safe thread tree that starts with an `observe` of a functional family: the state has a part
in the family. -/
theorem _root_.SSA.Ve04d168e.Ref.safeRet_observe_inv {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W}
    (hf : 𝓟.Functional) {X : Type} [Nominal 𝔸 X] {κ : I.ty A → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.observe A 𝓟) κ)) p) :
    ∃ e : I.ty A, p.1 ∈ SepAlg.star (𝓟.sat e) Set.univ :=
  not_faultsNow_observe_inv hf (Machine.SafeDRev.not_faultsNow hs)

/-- A safe thread tree that starts with an action: the action does not fault from the state of
the part alone. -/
theorem _root_.SSA.Ve04d168e.Ref.safeRet_act_inv {f : S.EOp} {a : I.ty (S.esrc f)} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty (S.etrg f) → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.act f a) κ)) p) :
    I.mach.step ⟨f, a⟩ p.1 ≠ none :=
  not_faultsNow_act_inv (Machine.SafeDRev.not_faultsNow hs)

/-- A tree of the model that starts with an `observe` and does not fault at once: the family is
functional.  An `observe` of a family that is not functional faults in the machine of threads. -/
theorem not_faultsNow_observe_fun {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} {X : Type}
    {κ : I.ty A → I.T X} {h : W}
    (hn : ¬ I.Mt.FaultsNow (Tree.bind (I.observe A 𝓟) κ) h) : 𝓟.Functional :=
  proof_not_faultsNow_observe_fun hn

/-- A safe thread tree that starts with an `observe`: the family is functional.  An `observe` of a
family that is not functional faults in the machine of threads. -/
theorem _root_.SSA.Ve04d168e.Ref.safeRet_observe_fun {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty A → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.observe A 𝓟) κ)) p) :
    𝓟.Functional :=
  not_faultsNow_observe_fun (Machine.SafeDRev.not_faultsNow hs)

/-- `observe-discard`: an `observe` whose witness is not used.  Nothing is asked: that the left
tree does not fault at once from the state of the part gives that the family is functional and that
the part has a member of it. -/
theorem agreeAtRuns_observeDiscard (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty}
    (P : Assn I.toInterpretation (A :: Γ))
    {R : CAssn T Γ} (r : CTm T Γ ξ l .reg) : SSA.SC.AgreeAtRuns (.observe A P r.wkG) r R :=
  proof_agreeAtRuns_observeDiscard hW1 P r

/-- `observe-discard`: an `observe` whose witness is not used.  Nothing is asked: the safety of
the left tree gives that the family is functional and that the part has a member of it. -/
theorem _root_.SSA.Ve04d168e.Ref.agreeAt_observeDiscard (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty}
    (P : Assn I.toInterpretation (A :: Γ))
    {R : CAssn T Γ} (r : CTm T Γ ξ l .reg) : AgreeAt (.observe A P r.wkG) r R :=
  (agreeAtRuns_observeDiscard hW1 P r).agreeAt

end SSA.V4b3f8f5b.Ref

namespace SSA.Ref
export _root_.SSA.V4b3f8f5b.Ref (agreeAtRuns_observe not_faultsNow_observe_inv
  not_faultsNow_act_inv not_faultsNow_observe_fun agreeAtRuns_observeDiscard)
end SSA.Ref
