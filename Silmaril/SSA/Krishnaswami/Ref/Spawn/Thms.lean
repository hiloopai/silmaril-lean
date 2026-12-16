module

public import Silmaril.SSA.Krishnaswami.Ref.Spawn.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ref.Spawn

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Spawn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

attribute [local instance] instNominalPUnit

/-- The loop whose body spawns is equivariant. -/
theorem Sched.smul_iterS (𝒮 : M.Sched) (π : FinPerm 𝔸)
    {c c' : X → Tree S.R ((Y ⊕ X) × Th 𝔸 S)} (h : ∀ x, π • c x = c' (π • x))
    (p : X × Th 𝔸 S) : π • 𝒮.iterS c p = 𝒮.iterS c' (π • p) :=
  Sched.proof_smul_iterS 𝒮 π h p

/-- What supports `ret x` has the names of `x`. -/
theorem supp_subset_of_supports_ret {D : Finset 𝔸} {x : X}
    (h : Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X)) : supp x ⊆ D :=
  proof_supp_subset_of_supports_ret h

omit [Nominal 𝔸 X] in
/-- A larger postcondition of the result. -/
theorem spawnPost_mono {I : Set W} {Q Q' : Finset 𝔸 → Set (X × W)} (h : ∀ D, Q D ⊆ Q' D)
    (D : Finset 𝔸) : spawnPost M I Q D ⊆ spawnPost M I Q' D :=
  proof_spawnPost_mono h D

end Machine

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

attribute [local instance] Machine.instNominalPUnit

namespace STm

/-- The denotation is equivariant in the environment. -/
theorem den_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {l : S.LTy} → (s : STm I Γ l) →
    (γ : I.env Γ) → π • s.den γ = s.den (π • γ) :=
  @proof_den_smul 𝔸 _ _ S W _ I π

theorem supports_den {l : S.LTy} (s : STm I Γ l) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (s.den γ) :=
  proof_supports_den s γ

theorem funSupports_den {l : S.LTy} {A : S.Ty} (s : STm I (A :: Γ) l) (γ : I.env Γ) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun a : I.ty A => s.den (γ, a) :=
  proof_funSupports_den s γ

theorem funSupports_den₂ {l : S.LTy} {A B : S.Ty} (s : STm I (B :: A :: Γ) l) (γ : I.env Γ) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun p : I.ty A × I.ty B =>
      s.den ((γ, p.1), p.2) :=
  proof_funSupports_den₂ s γ

/-- A region `lift r` is joined: the thread that it returns has ended. -/
theorem joined_lift {l : S.LTy} (r : RTm I Γ l .reg) (γ : I.env Γ) :
    Machine.Sched.Joined ((STm.lift r).den γ) := ⟨r.den γ, rfl⟩

end STm

section Rules

variable {l : S.LTy} {L : LTyR I Γ l}

/-- A typed region of the note whose actions are those of a thread. -/
theorem ValidS.lift (hW1 : NomSepAlg.W1 𝔸 W) {m : Mode} {ε : Fx} {r : RTm I Γ l .reg}
    {P : Assn I Γ} (h : ValidReg m L r P ε) (hr : r.Thr) : ValidS L (.lift r) P :=
  ValidS.proof_lift hW1 h hr

/-- The rule `spawn` of 1.2.  The thread takes `P` and ends with `emp`. -/
theorem ValidS.spawn {P F : Assn I Γ} {φ : Fx} {e : STm I Γ (.arr .unit)} {s : STm I Γ l}
    (he : ValidS (.arr .unit .emp φ) e P) (hs : ValidS L s F) :
    ValidS L (.spawn e s) (P.star F) :=
  ValidS.proof_spawn he hs

/-- Sequencing: the threads of the first region run beside the second. -/
theorem ValidS.seq {A : S.Ty} {Q : Assn I (A :: Γ)} {P : Assn I Γ} {φ : Fx}
    {s₁ : STm I Γ (.arr A)}
    {s₂ : STm I (A :: Γ) l} (h₁ : ValidS (.arr A Q φ) s₁ P) (h₂ : ValidS L.wk s₂ Q) :
    ValidS L (.seq s₁ s₂) P :=
  ValidS.proof_seq h₁ h₂

/-- The rule `par` of 1.2, for regions that spawn.  The threads that the two regions started
run beside what follows. -/
theorem ValidS.par {A B : S.Ty} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
    {P₁ P₂ F : Assn I Γ} {s₁ : STm I Γ (.arr A)} {s₂ : STm I Γ (.arr B)}
    {s : STm I (B :: A :: Γ) l} {φ₁ φ₂ : Fx} (h₁ : ValidS (.arr A Q₁ φ₁) s₁ P₁)
    (h₂ : ValidS (.arr B Q₂ φ₂) s₂ P₂)
    (h : ValidS L.wk.wk s ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk)) :
    ValidS L (.par s₁ s₂ s) ((P₁.star P₂).star F) :=
  ValidS.proof_par h₁ h₂ h

theorem ValidS.case {A B : S.Ty} {P : Assn I Γ} {v : Tm S .pure Γ (.sum A B)}
    {s₁ : STm I (A :: Γ) l} {s₂ : STm I (B :: Γ) l}
    (h₁ : ValidS L.wk s₁ (P.wk.and (Assn.inlTop v)))
    (h₂ : ValidS L.wk s₂ (P.wk.and (Assn.inrTop v))) : ValidS L (.case v s₁ s₂) P :=
  ValidS.proof_case h₁ h₂

/-- The loop whose body spawns (10.9 (f)).  The invariant `J` is about the value of a turn;
the threads of the turns so far have the rest. -/
theorem ValidS.iter {A : S.Ty} {J : Assn I (A :: Γ)} {φ : Fx} {v : Tm S .pure Γ A}
    {s : STm I (A :: Γ) (.prod l (.arr A))}
    (h : ValidS (.prod L.wk (.arr A (J.ren Ren.wk.lift) φ)) s J) :
    ValidS L (.iter v s) (J.subst v) :=
  ValidS.proof_iter h

theorem ValidS.conseq {P P' : Assn I Γ} {s : STm I Γ l} (h : ValidS L s P)
    (hP : P'.Entails P) : ValidS L s P' :=
  ValidS.proof_conseq h hP

theorem ValidS.narrow {L' : LTyR I Γ l} {P : Assn I Γ} {s : STm I Γ l} (h : ValidS L s P)
    (hL : L'.Sub L) : ValidS L' s P :=
  ValidS.proof_narrow h hL

/-- The frame rule: the frame goes to the result. -/
theorem ValidS.frame {P : Assn I Γ} {s : STm I Γ l} (h : ValidS L s P) (F : Assn I Γ) :
    ValidS (L.star F) s (P.star F) :=
  ValidS.proof_frame h F

theorem ValidS.or {P P' : Assn I Γ} {s : STm I Γ l} (h : ValidS L s P) (h' : ValidS L s P') :
    ValidS L s (P.or P') :=
  ValidS.proof_or h h'

theorem ValidS.bot {s : STm I Γ l} : ValidS L s .bot :=
  ValidS.proof_bot

/-- A closed program: the threads run to their end, and the tree of the note that is left
has the triple of the judgement.  So it does not fault. -/
theorem ValidS.close (hE : I.mach.Equivariant) {P : Assn I Γ} {s : STm I Γ l}
    (h : ValidS L s P) (γ : I.env Γ) :
    I.M.Triple (Machine.Sched.close (s.den γ)) (P.sat γ) (L.post γ) :=
  Machine.Safe.triple₀ (Machine.withGhost_equivariant (El := TyDen I.base) hE)
    (L.supports_post γ) fun k hk => ⟨supp γ, (h γ k hk _ subset_rfl).close monotone_const⟩

end Rules

/-- Soundness: a derivable judgement for a region that may spawn is valid. -/
theorem DerS.sound {Sg : Specs I} {𝓔 : EffAlg I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {s : STm I Γ l} {P : Assn I Γ}
    (h : DerS Sg 𝓔 L s P) : ValidS L s P :=
  DerS.proof_sound hE hI hW1 hW2 hSg hAx h

/-- A closed program that is derivable has its triple: it does not fault, and its exits,
when all its threads have ended, are in the postcondition. -/
theorem DerS.close_triple {Sg : Specs I} {𝓔 : EffAlg I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {s : STm I Γ l} {P : Assn I Γ}
    (h : DerS Sg 𝓔 L s P) (γ : I.env Γ) :
    I.M.Triple (Machine.Sched.close (s.den γ)) (P.sat γ) (L.post γ) :=
  (h.sound hE hI hW1 hW2 hSg hAx).close hE γ

/-- `ro-inv` for a region that is joined: it is the rule of the note, under `lift`, with nothing
done after the exits (`L ≤ L · 1`). -/
theorem DerS.roInv {Sg : Specs I} {𝓔 : EffAlg I} {m : Mode} {l : S.LTy} {L : LTyR I Γ l}
    {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ} (d : Der Sg 𝓔 (.reg m L r P ε))
    (hro : 𝓔.pred .ro ε) (hr : r.Thr) (F' F : Assn I Γ) :
    DerS Sg 𝓔 ((L.and F').star F) (.lift r) ((P.and F').star F) :=
  .narrow (.lift (.roInv d hro F' F 𝓔.one) hr) (SubD.seq _ _)

end Ref

end SSA
