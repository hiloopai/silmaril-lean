module

public import Silmaril.SSA.SpawnLaws.Multiple.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Multiple.Local
import Silmaril.Proofs.SSA.SpawnLaws.Multiple.Order
import Silmaril.Proofs.SSA.SpawnLaws.Multiple.Typed

/-! # Sequential image of Neel Krishnaswami’s structured spawn regions -/

public section

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped Pointwise ProdAlg

attribute [local instance] Machine.instNominalPUnit

/-- Without a spawn, closing is exactly the collapsed denotation. -/
theorem close_collapse {s : STm I Γ l} (h : maySpawn s = false) (γ : I.env Γ) :
    Sched.close (s.den γ) = (collapse s).den γ :=
  Proofs.close_collapse h γ

/-- A joined syntactic prefix has no residual to schedule beside the suffix. -/
theorem close_seq_lift {A : S.Ty} {a : STm I Γ (.arr A)} (b : STm I (A :: Γ) l)
    (ha : maySpawn a = false) (γ : I.env Γ) :
    Sched.close ((STm.seq a b).den γ) =
      (Sched.close (a.den γ)).bind (fun x => Sched.close (b.den (γ, x))) :=
  Proofs.close_seq_lift b ha γ

/-- Joined inputs can be closed before the interleaving. -/
theorem close_par_lift {A B : S.Ty} {a : STm I Γ (.arr A)} {b : STm I Γ (.arr B)}
    (k : STm I (B :: A :: Γ) l) (ha : maySpawn a = false) (hb : maySpawn b = false) (γ : I.env Γ) :
    Sched.close ((STm.par a b k).den γ) =
      (I.sch.inter (Sched.close (a.den γ)) (Sched.close (b.den γ))).bind
        (fun p => Sched.close (k.den ((γ, p.1), p.2))) :=
  Proofs.close_par_lift k ha hb γ

/-- A joined body may be closed at each turn. -/
theorem close_iter_lift {A : S.Ty} (v : Tm S .pure Γ A) {a : STm I (A :: Γ) (.prod l (.arr A))}
    (ha : maySpawn a = false) (γ : I.env Γ) :
    Sched.close ((STm.iter v a).den γ) =
      Tree.dagger (fun x => Sched.close (a.den (γ, x))) (I.val v γ) :=
  Proofs.close_iter_lift v ha γ

/-- Collapse of a structured region is inhale-free. -/
theorem collapse_noInhale {s : STm I Γ l} (n : Structured s) : NoInhale (collapse s) :=
  Proofs.collapse_noInhale n

/-- Actions after closing are local or scheduler choices. -/
theorem local_closed {s : STm I Γ l} (n : Structured s) (γ : I.env Γ) :
    Acts (fun a => GLocal (TyDen I.base) I.mach a ∨ a = I.sch.ch) (Sched.close (s.den γ)) :=
  Proofs.local_closed n γ

/-- Closing a structured region gives a thread tree. -/
theorem thread_closed {s : STm I Γ l} (n : Structured s) (γ : I.env Γ) :
    Acts I.TAct (Sched.close (s.den γ)) :=
  Proofs.thread_closed n γ

/-- The environment supports the entire closed region. -/
theorem supports_closed (s : STm I Γ l) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (Sched.close (s.den γ)) :=
  Proofs.supports_closed s γ

section Order

variable {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {a a' : I.T X} {b b' : I.T Y} {d e : Finset 𝔸}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW : NomSepAlg.W1 𝔸 W) (progress : Progress I)
  {P₁ P₂ F : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}

include hE hI hW progress

/-- Serialize a pair of subtrees using their individual images, retaining both results. -/
theorem agree_pair_image
    (ta : I.M.Thread I.TAct a P₁ Q₁) (tb : I.M.Thread I.TAct b P₂ Q₂)
    (loc : Acts (fun u => GLocal (TyDen I.base) I.mach u ∨ u = I.sch.ch) a)
    (sa' : Supports (↑d : Set 𝔸) a') (sb' : Supports (↑e : Set 𝔸) b')
    {f : Finset 𝔸} (sf : Supports (↑f : Set 𝔸) P₂)
    (ha : I.M.Agree a a' P₁) (hb : I.M.Agree b b' P₂) :
    I.M.Agree (I.sch.inter a b) (a'.bind fun x => b'.bind fun y => Tree.ret (x, y))
      (star P₁ P₂) :=
  Proofs.agree_pair_image hE hI hW progress ta tb loc sa' sb' sf ha hb

/-- Use different continuations after a join, with an extra private frame. -/
theorem agree_pair_bind
    (ta : I.M.Thread I.TAct a P₁ Q₁) (tb : I.M.Thread I.TAct b P₂ Q₂)
    (loc : Acts (fun u => GLocal (TyDen I.base) I.mach u ∨ u = I.sch.ch) a)
    (sa' : Supports (↑d : Set 𝔸) a') (sb' : Supports (↑e : Set 𝔸) b')
    {f g : Finset 𝔸} (sf : Supports (↑f : Set 𝔸) P₂) (sg : Supports (↑g : Set 𝔸) F)
    (ha : I.M.Agree a a' P₁) (hb : I.M.Agree b b' P₂)
    {k k' : X × Y → I.T Z} {dk dk' : Finset 𝔸}
    (sk : FunSupports (↑dk : Set 𝔸) k) (sk' : FunSupports (↑dk' : Set 𝔸) k')
    (hk : ∀ p, I.M.Agree (k p) (k' p) {w | (p, w) ∈ starPost (parPost 𝔸 Q₁ Q₂) F}) :
    I.M.Agree ((I.sch.inter a b).bind k) (a'.bind fun x => b'.bind fun y => k' (x, y))
      (star (star P₁ P₂) F) :=
  Proofs.agree_pair_bind hE hI hW progress ta tb loc sa' sb' sf sg ha hb sk sk' hk

end Order

variable {A B : S.Ty} {L : LTyR I Γ l} {P F : Assn I Γ} {φ : Fx}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (progress : Progress I)

include hE hI hW progress

/-- Either branch may itself create threads. Agreement is for closed observations. -/
theorem image_spawn {a : STm I Γ (.arr .unit)} {b : STm I Γ l}
    (na : Structured a) (nb : Structured b)
    (va : ValidS (.arr .unit .emp φ) a P) (vb : ValidS L b F)
    (ha : ClosedAgreement a P) (hb : ClosedAgreement b F) :
    ClosedAgreement (.spawn a b) (P.star F) :=
  Proofs.image_spawn hE hI hW progress na nb va vb ha hb

/-- Sequential image including nested spawns in all environments and frames. -/
theorem serial_structured {Sg : Specs I} {𝓔 : EffAlg I}
    (hW2 : NomSepAlg.W2 𝔸 W) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {s : STm I Γ l} (d : DerS Sg 𝓔 L s P) (n : Structured s) : ClosedAgreement s P :=
  Proofs.serial_structured hE hI hW progress hW2 hSg hAx d n

/-- A parent starts two children on separately owned parts. -/
theorem image_twice {a b : STm I Γ (.arr .unit)} {r : STm I Γ l} {G : Assn I Γ} {ψ : Fx}
    (na : Structured a) (nb : Structured b) (nr : Structured r)
    (va : ValidS (.arr .unit .emp φ) a P) (vb : ValidS (.arr .unit .emp ψ) b G) (vr : ValidS L r F)
    (ha : ClosedAgreement a P) (hb : ClosedAgreement b G) (hr : ClosedAgreement r F) :
    ClosedAgreement (.spawn a (.spawn b r)) (P.star (G.star F)) :=
  image_spawn hE hI hW progress na ⟨nb, nr⟩ va (ValidS.spawn vb vr) ha
    (image_spawn hE hI hW progress nb nr vb vr hb hr)

end Silmaril.SSA.SpawnLaws
