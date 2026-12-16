module

public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Par.Joined.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Spawn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Regions that spawn, as terms (lab-assertions-par.md 1.1, 10.6, 10.9, 10.11)

The calculus has two layers.  A region of the note, with `par`, is an `RTm`; it denotes a tree
of the note, and has a mode, an effect and equations (`Der`).  A region that may spawn is an
`STm`; it denotes a tree with results in `Lab(L) × Th`, the result and the threads that are
still running, and its judgement `Γ | k : L ⊢ˢ s : P` has no mode and no effect.  So it does not
look at the effects of the labels of `L`: in each rule the effect of an exit is any.

* `STm`: `lift r`, `spawn (k'. e); s`, `let x = s₁; s₂`, `par`, `case`, and the loop `iter`.
* `STm.den`: by `lift`, `spawn`, `;;` and `iter` of `Par/Spawn.lean`, and `joinP`.  `STm.den_smul`: it is
  equivariant in the environment.
* `ValidS L s P`: `s` is safe with each part in `P`, for the postcondition of 10.9, with
  nothing shared.
* One lemma for each rule: `ValidS.lift`, `.spawn`, `.seq`, `.par`, `.case`, `.iter`, `.conseq`,
  `.narrow`, `.frame`, `.or`, `.bot`.
* `DerS`: the rules.  `DerS.sound`: a derivable judgement is valid.
* `ValidS.close`, `DerS.close_triple`: a closed program has the triple of its judgement.
* `STm.joined_lift`: a region `lift r` is joined.  `DerS.roInv`: `ro-inv` for it.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

attribute [local instance] Machine.instNominalPUnit

/-- The threads that are still running. -/
abbrev Model.Th (I : Model 𝔸 S W) : Type := Machine.Th 𝔸 I.sig

/-- Regions that may spawn, with the stoup of erased type `l`. -/
inductive STm (I : Model 𝔸 S W) : Ctx S → S.LTy → Type
  /-- A region that does not spawn. -/
  | lift {Γ : Ctx S} {L : S.LTy} : RTm I Γ L .reg → STm I Γ L
  /-- `spawn (k'. e); s` -/
  | spawn {Γ : Ctx S} {L : S.LTy} : STm I Γ (.arr .unit) → STm I Γ L → STm I Γ L
  /-- `let x = s₁; s₂`: the threads of `s₁` run beside `s₂`. -/
  | seq {Γ : Ctx S} {L : S.LTy} {A : S.Ty} : STm I Γ (.arr A) → STm I (A :: Γ) L → STm I Γ L
  /-- `let (x, y) = par (k₁. s₁) (k₂. s₂); s`: the threads of `s₁` and `s₂` run beside `s`. -/
  | par {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      STm I Γ (.arr A) → STm I Γ (.arr B) → STm I (B :: A :: Γ) L → STm I Γ L
  /-- `case v of ιl x ⇒ s₁ | ιr y ⇒ s₂` -/
  | case {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.sum A B) → STm I (A :: Γ) L → STm I (B :: Γ) L → STm I Γ L
  /-- `iter v (x. s)`: the body exits at the first label, or takes the next turn at the
  second. -/
  | iter {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      Tm S .pure Γ A → STm I (A :: Γ) (.prod L (.arr A)) → STm I Γ L

namespace STm

/-- `⟦s⟧_γ`: the result, and the threads that are still running. -/
noncomputable def den : {Γ : Ctx S} → {l : S.LTy} → STm I Γ l → I.env Γ → I.T (I.lab l × I.Th)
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

end STm

/-- `Γ | k : L ⊨ˢ s : P`: with each part in `P`, the region is safe for the postcondition of
10.9, with nothing shared, knowing the names of the environment. -/
def ValidS {l : S.LTy} (L : LTyR I Γ l) (s : STm I Γ l) (P : Assn I Γ) : Prop :=
  ∀ γ, ∀ h ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
    I.M.Safe {emp} D (s.den γ) h (Machine.spawnPost I.M {emp} fun _ => L.post γ)

/-! ### The rules -/

/-- `Γ | k : L ⊢ˢ s : P`: the rules for a region that may spawn.  The leaves are the
judgements of the note for a region whose actions are those of a thread. -/
inductive DerS (Sg : Specs I) (𝓔 : EffAlg I) :
    {Γ : Ctx S} → {l : S.LTy} → LTyR I Γ l → STm I Γ l → Assn I Γ → Prop
  | lift {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {r : RTm I Γ l .reg}
      {P : Assn I Γ} {ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg m L r P ε) → r.Thr → DerS Sg 𝓔 L (.lift r) P
  | spawn {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P F : Assn I Γ} {φ : Fx}
      {e : STm I Γ (.arr .unit)} {s : STm I Γ l} :
      DerS Sg 𝓔 (.arr .unit .emp φ) e P → DerS Sg 𝓔 L s F → DerS Sg 𝓔 L (.spawn e s) (P.star F)
  | seq {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {Q : Assn I (A :: Γ)}
      {P : Assn I Γ} {φ : Fx} {s₁ : STm I Γ (.arr A)} {s₂ : STm I (A :: Γ) l} :
      DerS Sg 𝓔 (.arr A Q φ) s₁ P → DerS Sg 𝓔 L.wk s₂ Q → DerS Sg 𝓔 L (.seq s₁ s₂) P
  | par {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A B : S.Ty} {Q₁ : Assn I (A :: Γ)}
      {Q₂ : Assn I (B :: Γ)} {P₁ P₂ F : Assn I Γ} {s₁ : STm I Γ (.arr A)}
      {s₂ : STm I Γ (.arr B)} {s : STm I (B :: A :: Γ) l} {φ₁ φ₂ : Fx} :
      DerS Sg 𝓔 (.arr A Q₁ φ₁) s₁ P₁ → DerS Sg 𝓔 (.arr B Q₂ φ₂) s₂ P₂ →
      DerS Sg 𝓔 L.wk.wk s ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) →
      DerS Sg 𝓔 L (.par s₁ s₂ s) ((P₁.star P₂).star F)
  | case {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A B : S.Ty} {P : Assn I Γ}
      {v : Tm S .pure Γ (.sum A B)} {s₁ : STm I (A :: Γ) l} {s₂ : STm I (B :: Γ) l} :
      DerS Sg 𝓔 L.wk s₁ (P.wk.and (Assn.inlTop v)) →
      DerS Sg 𝓔 L.wk s₂ (P.wk.and (Assn.inrTop v)) → DerS Sg 𝓔 L (.case v s₁ s₂) P
  | iter {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {J : Assn I (A :: Γ)} {φ : Fx}
      {v : Tm S .pure Γ A} {s : STm I (A :: Γ) (.prod l (.arr A))} :
      DerS Sg 𝓔 (.prod L.wk (.arr A (J.ren Ren.wk.lift) φ)) s J →
      DerS Sg 𝓔 L (.iter v s) (J.subst v)
  | conseq {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P P' : Assn I Γ} {s : STm I Γ l} :
      DerS Sg 𝓔 L s P → P'.Entails P → DerS Sg 𝓔 L s P'
  | narrow {Γ : Ctx S} {l : S.LTy} {L L' : LTyR I Γ l} {P : Assn I Γ} {s : STm I Γ l} :
      DerS Sg 𝓔 L s P → SubD L' L → DerS Sg 𝓔 L' s P
  | frame {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {s : STm I Γ l} :
      DerS Sg 𝓔 L s P → (F : Assn I Γ) → DerS Sg 𝓔 (L.star F) s (P.star F)
  | or {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P P' : Assn I Γ} {s : STm I Γ l} :
      DerS Sg 𝓔 L s P → DerS Sg 𝓔 L s P' → DerS Sg 𝓔 L s (P.or P')
  | bot {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {s : STm I Γ l} : DerS Sg 𝓔 L s .bot

end Ref

end SSA
