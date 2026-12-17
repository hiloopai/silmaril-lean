module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClLaws.Defs
public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolTotClLaws.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.StepTot.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ThreadTot.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Spawn.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStartedTotal.Conc.TotClLaws

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Conc/TotClLaws.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

public section

namespace SSA.V5f8fd950.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {l : S.LTy}

/-- Frame a calculus part at a ceiling and lockset allowed by the combined observation. -/
theorem _root_.SSA.V5f8fd950.SC.SafePTCl.frame (hW1 : NomSepAlg.W1 𝔸 W) {Post : PostL T l}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ} (h : V5f8fd950.SC.SafePTCl Post D c q m O)
    {F : Set (LPart 𝔸 W T.Fml)} (hf : f ∈ F) (hj : Join q f qf) (ha : qf.2.Allows m O) :
    V5f8fd950.SC.SafePTCl (fun e => SepAlg.star (Post e) F) D c qf m O :=
  _root_.SSA.V5f8fd950.SC.SafePTCl.proof_frame hW1 h hf hj ha

/-- Enlarge the reservation covering a holding. -/
theorem scTotCl_knMono : (scTotCl T).KnMono :=
  proof_scTotCl_knMono

/-- A supported return satisfying the post is hereditarily safe. -/
theorem scTotCl_ret : (scTotCl T).Ret :=
  proof_scTotCl_ret

/-- Weaken the return post. -/
theorem scTotCl_cons : (scTotCl T).Cons :=
  proof_scTotCl_cons

/-- Frame a compatible assertion under the support law W1. -/
theorem scTotCl_frame (hW1 : NomSepAlg.W1 𝔸 W) : (scTotCl T).Frame :=
  proof_scTotCl_frame hW1

/-- Forget names outside the support of the code, part and post. -/
theorem scTotCl_forget_names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) :
    (scTotCl T).Forget :=
  proof_scTotCl_forget_names hE hW1

section Model

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- Fold the total node clause at the return post of a calculus part. -/
theorem totCl_foldP {Post : PostL T l} {o : Obs} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {p : Part 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (h : I.Mt.SafeDTFRev True T.sem T.lvl (V5f8fd950.SC.Pool.TotCl I.Mt T.sem T.lvl)
      (fun O' _ => postPT Post o O O') (fun _ _ => ∅) D c p m O) :
    V5f8fd950.SC.Pool.TotCl I.Mt T.sem T.lvl (fun O' _ => postPT Post o O O') (fun _ _ => ∅) D c p m O :=
  proof_totCl_foldP hE hI hW1 hL h

/-- Sequence at the names and lockset of each exit. -/
theorem scTotCl_seq : (scTotCl T).Seq :=
  proof_scTotCl_seq hE hI hW1 hL

/-- Iterate with the well-founded variant required by the total loop clause. -/
theorem scTotCl_loopT : (scTotCl T).LoopT :=
  proof_scTotCl_loopT hE hI hW1 hL

/-- Follow a total local action by hereditarily safe continuations at their supported entries. -/
theorem safe_stepTCl {Post : PostL T l} {A : S.Ty} {a : I.sig.Act} {d : I.ty A → T.Tr (I.lab l)}
    {P' : I.ty A → Set (LPart 𝔸 W T.Fml)} {F : CAssn T Γ} (γ : I.env Γ)
    (j : I.sig.R a → I.ty A)
    (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (Tree.op a : I.T (I.sig.R a)))
    (hA : Machine.Acts (Machine.TLocal (TyDen I.base) I.mach)
      (Tree.op a : I.T (I.sig.R a)))
    {Pre : Set W} {Qs : Set (I.sig.R a × W)} (hT : I.M.TripleTotal (Tree.op a) Pre Qs)
    (hQs : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) Qs)
    (hlink : ∀ x h, (x, h) ∈ Qs → ∀ f ∈ F.sat γ, ∀ qf : LPart 𝔸 W T.Fml,
      Join (stPart T h) f qf → qf ∈ P' (j x))
    (hds : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d)
    (hr : ∀ x : I.ty A, ∀ q ∈ P' x, ∀ D : Finset 𝔸,
      supp ((γ, x) : I.env (A :: Γ)) ⊆ D → supp q.1 ⊆ D → ∀ (m : WithTop ℕ) (O : Finset ℕ),
      q.2.Allows m O → V5f8fd950.SC.SafePTCl Post D (d x) q m O)
    {h : W} (hh : h ∈ Pre) {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPart T h) f q) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) {m : WithTop ℕ} {O : Finset ℕ} (ha : q.2.Allows m O) :
    V5f8fd950.SC.SafePTCl Post D
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (Tree.op a : I.T (I.sig.R a)))
        fun x => d (j x)) q m O :=
  proof_safe_stepTCl hE hI hW1 hL γ j hj hc hA hT hQs hlink hds hr hh hf hjq hD hqD ha

/-- Interpret one action with a valid specification. -/
theorem scTotCl_opAt {f : S.EOp} (sp : Spec I.toInterpretation f) {fr : Prop}
    (hsp : sp.Valid fr) : (scTotCl T).OpAt sp fr :=
  proof_scTotCl_opAt hE hI hW1 hL sp hsp

/-- Interpret the lifted family of valid action specifications. -/
theorem scTotCl_op {Sg : Specs I.toInterpretation}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) : Specified.Ref.SafeRel.Op (scTotCl T) Sg.lift :=
  proof_scTotCl_op hE hI hW1 hL hSg

/-- The observation clause at the total mode. -/
theorem scTotCl_observe : (scTotCl T).Observe :=
  proof_scTotCl_observe hE hI hW1 hL

/-- Spawn a hereditarily safe child at the specified level with an empty lockset. -/
theorem scTotCl_fork : (scTotCl T).ForkT :=
  proof_scTotCl_fork hE hI hW1 hL

/-- Join a child under the total level discipline. -/
theorem scTotCl_join : (scTotCl T).JoinT :=
  proof_scTotCl_join hE hI hW1 hL

/-- Detach a join handle under the calculus clause. -/
theorem scTotCl_detach : (scTotCl T).Detach :=
  proof_scTotCl_detach hE hI hW1 hL

/-- Allocate a lock under the total-mode premise. -/
theorem scTotCl_newlock {tot : Prop} (ht : tot) : (scTotCl T).Newlock tot :=
  proof_scTotCl_newlock hE hI hW1 hL ht

/-- Acquire under the total-mode lockset and level conditions. -/
theorem scTotCl_acquire {tot : Prop} (ht : tot) : (scTotCl T).Acquire tot :=
  proof_scTotCl_acquire hE hI hW1 hL ht

/-- Release under the total-mode lockset conditions. -/
theorem scTotCl_release {tot : Prop} (ht : tot) : (scTotCl T).Release tot :=
  proof_scTotCl_release hE hI hW1 hL ht

/-- Destroy a lock under the calculus clause. -/
theorem scTotCl_destroy : (scTotCl T).Destroy :=
  proof_scTotCl_destroy hE hI hW1 hL

end Model

end SSA.V5f8fd950.Ref
