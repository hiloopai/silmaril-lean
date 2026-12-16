module

public import Silmaril.SSA.KrishnaswamiRevised.Ref.Spawn.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Spawn.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

attribute [local instance] Machine.instNominalPUnit

/-- The threads that are still running. -/
abbrev ModelD16.Th (I : ModelD16 𝔸 S W) : Type := Machine.Th 𝔸 I.sig

/-- Regions that may spawn, with the stoup of erased type `l`. -/
inductive STmD16 (I : ModelD16 𝔸 S W) : Ctx S → S.LTy → Type
  /-- A region that does not spawn. -/
  | lift {Γ : Ctx S} {L : S.LTy} : RTmD16 I Γ L .reg → STmD16 I Γ L
  /-- `spawn (k'. e); s` -/
  | spawn {Γ : Ctx S} {L : S.LTy} : STmD16 I Γ (.arr .unit) → STmD16 I Γ L → STmD16 I Γ L
  /-- `let x = s₁; s₂`: the threads of `s₁` run beside `s₂`. -/
  | seq {Γ : Ctx S} {L : S.LTy} {A : S.Ty} : STmD16 I Γ (.arr A) → STmD16 I (A :: Γ) L → STmD16 I Γ L
  /-- `let (x, y) = par (k₁. s₁) (k₂. s₂); s`: the threads of `s₁` and `s₂` run beside `s`. -/
  | par {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      STmD16 I Γ (.arr A) → STmD16 I Γ (.arr B) → STmD16 I (B :: A :: Γ) L → STmD16 I Γ L
  /-- `case v of ιl x ⇒ s₁ | ιr y ⇒ s₂` -/
  | case {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.sum A B) → STmD16 I (A :: Γ) L → STmD16 I (B :: Γ) L → STmD16 I Γ L
  /-- `iter v (x. s)`: the body exits at the first label, or takes the next turn at the
  second. -/
  | iter {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      Tm S .pure Γ A → STmD16 I (A :: Γ) (.prod L (.arr A)) → STmD16 I Γ L

namespace STmD16

/-- `⟦s⟧_γ`: the result, and the threads that are still running. -/
noncomputable def den : {Γ : Ctx S} → {l : S.LTy} → STmD16 I Γ l → I.env Γ → I.T (I.lab l × I.Th)
  | _, _, .lift r, γ => Machine.Sched.lift 𝔸 (r.den γ)
  | _, _, .spawn e s, γ =>
      I.sch.seqS (Machine.Sched.spawnR 𝔸 (Machine.Sched.close (den e γ))) fun _ => den s γ
  | _, _, .seq s₁ s₂, γ => I.sch.seqS (den s₁ γ) fun a => den s₂ (γ, a)
  | _, _, .par s₁ s₂ s, γ =>
      I.sch.seqS (I.sch.joinP (den s₁ γ) (den s₂ γ)) fun p => den s ((γ, p.1), p.2)
  | _, _, .case v s₁ s₂, γ =>
      match I.val v γ with
      | .inl a => den s₁ (γ, a)
      | .inr b => den s₂ (γ, b)
  | _, _, .iter v s, γ =>
      I.sch.iterS (fun a => den s (γ, a)) (I.val v γ, Tree.fs 𝔸 (Tree.ret PUnit.unit))

end STmD16

/-- `Γ | k : L ⊨ˢ s : P`: with each part in `P`, the region is safe for the postcondition of
10.9, with nothing shared, knowing the names of the environment. -/
def ValidSD16 {l : S.LTy} (L : LTyRD16 I Γ l) (s : STmD16 I Γ l) (P : AssnD16 I Γ) : Prop :=
  ∀ γ, ∀ h ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
    I.M.Safe {emp} D (s.den γ) h (Machine.spawnPost I.M {emp} fun _ => L.post γ)

/-! ### The rules -/

/-- `Γ | k : L ⊢ˢ s : P`: the rules for a region that may spawn.  The leaves are the
judgements of the note for a region whose actions are those of a thread. -/
inductive DerSD16 (Sg : SpecsD16 I) (𝓔 : EffAlgD16 I) :
    {Γ : Ctx S} → {l : S.LTy} → LTyRD16 I Γ l → STmD16 I Γ l → AssnD16 I Γ → Prop
  | lift {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 I Γ l} {r : RTmD16 I Γ l .reg}
      {P : AssnD16 I Γ} {ε : 𝓔.E Γ} :
      DerD16 Sg 𝓔 (.reg m L r P ε) → r.Thr → DerSD16 Sg 𝓔 L (.lift r) P
  | spawn {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 I Γ l} {P F : AssnD16 I Γ} {φ : Fx}
      {e : STmD16 I Γ (.arr .unit)} {s : STmD16 I Γ l} :
      DerSD16 Sg 𝓔 (.arr .unit .emp φ) e P → DerSD16 Sg 𝓔 L s F → DerSD16 Sg 𝓔 L (.spawn e s) (P.star F)
  | seq {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 I Γ l} {A : S.Ty} {Q : AssnD16 I (A :: Γ)}
      {P : AssnD16 I Γ} {φ : Fx} {s₁ : STmD16 I Γ (.arr A)} {s₂ : STmD16 I (A :: Γ) l} :
      DerSD16 Sg 𝓔 (.arr A Q φ) s₁ P → DerSD16 Sg 𝓔 L.wk s₂ Q → DerSD16 Sg 𝓔 L (.seq s₁ s₂) P
  | par {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 I Γ l} {A B : S.Ty} {Q₁ : AssnD16 I (A :: Γ)}
      {Q₂ : AssnD16 I (B :: Γ)} {P₁ P₂ F : AssnD16 I Γ} {s₁ : STmD16 I Γ (.arr A)}
      {s₂ : STmD16 I Γ (.arr B)} {s : STmD16 I (B :: A :: Γ) l} {φ₁ φ₂ : Fx} :
      DerSD16 Sg 𝓔 (.arr A Q₁ φ₁) s₁ P₁ → DerSD16 Sg 𝓔 (.arr B Q₂ φ₂) s₂ P₂ →
      DerSD16 Sg 𝓔 L.wk.wk s ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) →
      DerSD16 Sg 𝓔 L (.par s₁ s₂ s) ((P₁.star P₂).star F)
  | case {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 I Γ l} {A B : S.Ty} {P : AssnD16 I Γ}
      {v : Tm S .pure Γ (.sum A B)} {s₁ : STmD16 I (A :: Γ) l} {s₂ : STmD16 I (B :: Γ) l} :
      DerSD16 Sg 𝓔 L.wk s₁ (P.wk.and (AssnD16.inlTop v)) →
      DerSD16 Sg 𝓔 L.wk s₂ (P.wk.and (AssnD16.inrTop v)) → DerSD16 Sg 𝓔 L (.case v s₁ s₂) P
  | iter {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 I Γ l} {A : S.Ty} {J : AssnD16 I (A :: Γ)} {φ : Fx}
      {v : Tm S .pure Γ A} {s : STmD16 I (A :: Γ) (.prod l (.arr A))} :
      DerSD16 Sg 𝓔 (.prod L.wk (.arr A (J.ren Ren.wk.lift) φ)) s J →
      DerSD16 Sg 𝓔 L (.iter v s) (J.subst v)
  | conseq {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 I Γ l} {P P' : AssnD16 I Γ} {s : STmD16 I Γ l} :
      DerSD16 Sg 𝓔 L s P → P'.Entails P → DerSD16 Sg 𝓔 L s P'
  | narrow {Γ : Ctx S} {l : S.LTy} {L L' : LTyRD16 I Γ l} {P : AssnD16 I Γ} {s : STmD16 I Γ l} :
      DerSD16 Sg 𝓔 L s P → SubDD16 L' L → DerSD16 Sg 𝓔 L' s P
  | frame {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 I Γ l} {P : AssnD16 I Γ} {s : STmD16 I Γ l} :
      DerSD16 Sg 𝓔 L s P → (F : AssnD16 I Γ) → DerSD16 Sg 𝓔 (L.star F) s (P.star F)
  | or {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 I Γ l} {P P' : AssnD16 I Γ} {s : STmD16 I Γ l} :
      DerSD16 Sg 𝓔 L s P → DerSD16 Sg 𝓔 L s P' → DerSD16 Sg 𝓔 L s (P.or P')
  | bot {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 I Γ l} {s : STmD16 I Γ l} : DerSD16 Sg 𝓔 L s .bot

end Ref

end SSA
