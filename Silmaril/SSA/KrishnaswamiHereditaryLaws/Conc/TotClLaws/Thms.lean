module

public import Silmaril.SSA.KrishnaswamiHereditaryLaws.Conc.TotClLaws.Defs
public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelow.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.StepTot.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ThreadTot.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryLaws.Thread.PoolTotClLaws.Thms
import Silmaril.Proofs.SSA.KrishnaswamiHereditaryLaws.Conc.TotClLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/TotClLaws.lean
   Revision 591017e03a909f2d0ec8b767a7da46ed71f07c9d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open _root_.SSA.SC (SafePTCl)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {l : S.LTy}

/-- Frame a calculus part at a ceiling and lockset allowed by the combined observation. -/
theorem _root_.SSA.SC.SafePTCl.frame (hW1 : NomSepAlg.W1 𝔸 W) {Post : PostL T l}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ} (h : SafePTCl Post D c q m O)
    {F : Set (LPart 𝔸 W T.Fml)} (hf : f ∈ F) (hj : Join q f qf) (ha : qf.2.Allows m O) :
    SafePTCl (fun e => SepAlg.star (Post e) F) D c qf m O :=
  HereditaryProofs.frame hW1 h hf hj ha

/-- Enlarge the reservation covering a holding. -/
theorem _root_.SSA.Ref.scTotCl_knMono : (scTotCl T).KnMono := fun h hK => hK.trans h

/-- A supported return satisfying the post is hereditarily safe. -/
theorem _root_.SSA.Ref.scTotCl_ret : (scTotCl T).Ret :=
  HereditaryProofs.scTotCl_ret

/-- Weaken the return post. -/
theorem _root_.SSA.Ref.scTotCl_cons : (scTotCl T).Cons := fun hP h m O ha =>
  SSA.SC.Pool.TotCl.conseq (h m O ha) (fun _ _ y ⟨hy, h2⟩ => ⟨hP y.1 hy, h2⟩) fun _ _ => subset_rfl

/-- Frame a compatible assertion under the support law W1. -/
theorem _root_.SSA.Ref.scTotCl_frame (hW1 : NomSepAlg.W1 𝔸 W) : (scTotCl T).Frame :=
  HereditaryProofs.scTotCl_frame hW1

/-- Forget names outside the support of the code, part and post. -/
theorem _root_.SSA.Ref.scTotCl_forget_names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) :
    (scTotCl T).Forget :=
  HereditaryProofs.scTotCl_forget_names hE hW1

section Model

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
include hE hI hW1 hL

/-- Fold the total node clause at the return post of a calculus part. -/
theorem _root_.SSA.Ref.totCl_foldP {Post : PostL T l} {o : Obs} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {p : Part 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (h : I.Mt.SafeDTFRev True T.sem T.lvl (SSA.SC.Pool.TotCl I.Mt T.sem T.lvl)
      (fun O' _ => postPT Post o O O') (fun _ _ => ∅) D c p m O) :
    SSA.SC.Pool.TotCl I.Mt T.sem T.lvl (fun O' _ => postPT Post o O O') (fun _ _ => ∅) D c p m O :=
  HereditaryProofs.totCl_foldP hE hI hW1 hL h

/-- Sequence at the names and lockset of each exit. -/
theorem _root_.SSA.Ref.scTotCl_seq : (scTotCl T).Seq :=
  HereditaryProofs.scTotCl_seq hE hI hW1 hL

/-- Iterate with the well-founded variant required by the total loop clause. -/
theorem _root_.SSA.Ref.scTotCl_loopT : (scTotCl T).LoopT :=
  HereditaryProofs.scTotCl_loopT hE hI hW1 hL

/-- Follow a total local action by hereditarily safe continuations at their supported entries. -/
theorem _root_.SSA.Ref.safe_stepTCl {Post : PostL T l} {A : S.Ty} {a : I.sig.Act} {d : I.ty A → T.Tr (I.lab l)}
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
      q.2.Allows m O → SafePTCl Post D (d x) q m O)
    {h : W} (hh : h ∈ Pre) {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPart T h) f q) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) {m : WithTop ℕ} {O : Finset ℕ} (ha : q.2.Allows m O) :
    SafePTCl Post D
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (Tree.op a : I.T (I.sig.R a)))
        fun x => d (j x)) q m O :=
  HereditaryProofs.safe_stepTCl hE hI hW1 hL γ j hj hc hA hT hQs hlink hds hr hh hf hjq hD hqD ha

/-- Interpret one action with a valid specification. -/
theorem _root_.SSA.Ref.scTotCl_opAt {f : S.EOp} (sp : Spec I.toInterpretation f) {fr : Prop}
    (hsp : sp.Valid fr) : (scTotCl T).OpAt sp fr :=
  HereditaryProofs.scTotCl_opAt hE hI hW1 hL sp hsp

/-- Interpret the lifted family of valid action specifications. -/
theorem _root_.SSA.Ref.scTotCl_op {Sg : Specs I.toInterpretation}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) : Specified.Ref.SafeRel.Op (scTotCl T) Sg.lift :=
  HereditaryProofs.scTotCl_op hE hI hW1 hL hSg

/-- The observation clause at the total mode. -/
theorem _root_.SSA.Ref.scTotCl_observe : (scTotCl T).Observe :=
  HereditaryProofs.scTotCl_observe hE hI hW1 hL

/-- Spawn a hereditarily safe child at the specified level with an empty lockset. -/
theorem _root_.SSA.Ref.scTotCl_fork : (scTotCl T).ForkT :=
  HereditaryProofs.scTotCl_fork hE hI hW1 hL

/-- Join a child under the total level discipline. -/
theorem _root_.SSA.Ref.scTotCl_join : (scTotCl T).JoinT :=
  HereditaryProofs.scTotCl_join hE hI hW1 hL

/-- Detach a join handle under the calculus clause. -/
theorem _root_.SSA.Ref.scTotCl_detach : (scTotCl T).Detach :=
  HereditaryProofs.scTotCl_detach hE hI hW1 hL

/-- Allocate a lock under the total-mode premise. -/
theorem _root_.SSA.Ref.scTotCl_newlock {tot : Prop} (ht : tot) : (scTotCl T).Newlock tot :=
  HereditaryProofs.scTotCl_newlock hE hI hW1 hL ht

/-- Acquire under the total-mode lockset and level conditions. -/
theorem _root_.SSA.Ref.scTotCl_acquire {tot : Prop} (ht : tot) : (scTotCl T).Acquire tot :=
  HereditaryProofs.scTotCl_acquire hE hI hW1 hL ht

/-- Release under the total-mode lockset conditions. -/
theorem _root_.SSA.Ref.scTotCl_release {tot : Prop} (ht : tot) : (scTotCl T).Release tot :=
  HereditaryProofs.scTotCl_release hE hI hW1 hL ht

/-- Destroy a lock under the calculus clause. -/
theorem _root_.SSA.Ref.scTotCl_destroy : (scTotCl T).Destroy :=
  HereditaryProofs.scTotCl_destroy hE hI hW1 hL

end Model

end SSA.Designated.Ref
