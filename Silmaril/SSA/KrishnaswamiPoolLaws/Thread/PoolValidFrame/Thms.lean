module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidFrame.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## A fault with a frame -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A fault with a frame is a fault without**, of a thread that is not at `stop`. -/
theorem ThrFault.unframe {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    {o : Option Fml} (hj : Join p f pf)
    (hns : ∀ κ, c ≠ Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ)
    (h : ThrFault M sem D c pf o) : ThrFault M sem D c p o :=
  ThrFault.proof_unframe hj hns h

/-! ## After the result of `t` has gone -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of another thread leaves the result of `t` as it was. -/
theorem Step.out_val_other {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s t : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g s B N σ') (hts : t ≠ s) :
    σ'.out.val t = σ.out.val t :=
  Step.proof_out_val_other h hts

variable {E : Env 𝔸 W Fml X} {t : 𝔸} {f : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A transition beside `E` with `f` keeps it. -/
theorem FrGone.tr {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : FrGone E t v) (ht : (sys M sem (E.framed sem t f)).tr v v') : FrGone E t v' :=
  FrGone.proof_tr h ht

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem FrGone.reach {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : FrGone E t v) (hr : (sys M sem (E.framed sem t f)).Reach v v') : FrGone E t v' :=
  FrGone.proof_reach h hr

/-! ## The lines of (R), along the relation of the frame -/

/-- **A state of the pool with the frame is as (R) asks**, for the postcondition beside the frame and
a thread that does not stop, if the related state of the pool without is in order and as (R) asks, and
has no result of `t` once the environment has taken it. -/
theorem FrRelOf.okAt {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {I : Finset 𝔸 → Cfg 𝔸 S W Fml X → E.Q × Option (Part 𝔸 W Fml) →
      Tree (thrSigF 𝔸 Fml S).R X → Part 𝔸 W Fml → Prop}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (hR : FrRelOf E t f I u v) (hok : Ok M sem (E.framed sem t f) v)
    (hat : OkAt M sem Post (fun _ => ∅) t v.1 v.2.1) (hg : FrGone E t v) :
    OkAt M sem (Machine.framePostD Post f) (fun _ => ∅) t u.1 u.2.1 :=
  FrRelOf.proof_okAt hR hok hat hg

/-! ## The law -/

/-- **(frame), on runs.**  A tree that is valid on runs with the part `p`, for a thread that does not
stop, is valid with `p · f`, for the postcondition beside `f`. -/
theorem ValidRuns.frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p) (hpf : Join p f pf) :
    ValidRuns M sem (Machine.framePostD Post f) (fun _ => ∅) D c pf :=
  ValidRuns.proof_frame hW hsem hv hpf

end Pool

end SSA
