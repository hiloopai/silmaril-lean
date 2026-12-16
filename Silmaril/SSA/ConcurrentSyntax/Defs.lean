module

public import Silmaril.SSA.Krishnaswami.Conc.Embed.Thms
public import Silmaril.SSA.Krishnaswami.Conc.CtxTy.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.Krishnaswami.Std.Thr.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms

/-!
# Concurrent syntax and its λ_lab fragment

Extends Neel Krishnaswami's *ssa-v2*, `notes/concurrent/theorems.md` §6.1.
See `docs/projects/compilers/ssa-concurrent-syntax.md` for scope and attribution.
-/

@[expose] public section

namespace SSA.ConcurrentSyntax

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}

/-! ## S1. Scope and erasure -/

/-- Compose partial renamings in traversal order. -/
def thenRen {Ξ : Ctx S} (ρ : PRen Γ Δ) (τ : PRen Δ Ξ) : PRen Γ Ξ :=
  fun _ x => (ρ x).bind fun y => τ y

/-- Check ordinary values against the visible variables. Ghost assertions are ignored.
    An ordinary binder adds a visible variable, a ghost binder an invisible one. -/
def visible : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTm T Γ l P → PRen Γ Δ → Bool
  | _, _, _, _, .stoup, _ => true
  | _, _, _, _, .top, _ => true
  | _, _, _, _, .fst t, ρ => visible t ρ
  | _, _, _, _, .snd t, ρ => visible t ρ
  | _, _, _, _, .pair t u, ρ => visible t ρ && visible u ρ
  | _, _, _, _, .fix s t, ρ => visible s ρ && visible t ρ
  | _, _, _, _, .slet t u, ρ => visible t ρ && visible u ρ
  | _, _, _, _, .lam r, ρ => visible r ρ.lift
  | _, _, _, _, .app t v, ρ => visible t ρ && (v.pren ρ).isSome
  | _, _, _, _, .let_ v r, ρ => (v.pren ρ).isSome && visible r ρ.lift
  | _, _, _, _, .op _ v r, ρ => (v.pren ρ).isSome && visible r ρ.lift
  | _, _, _, _, .letpair v r, ρ => (v.pren ρ).isSome && visible r ρ.lift.lift
  | _, _, _, _, .case v a b, ρ =>
      (v.pren ρ).isSome && visible a ρ.lift && visible b ρ.lift
  | _, _, _, _, .abort v, ρ => (v.pren ρ).isSome
  | _, _, _, _, .inhale _ _ r, ρ => visible r (thenRen PRen.str ρ)
  | _, _, _, _, .exhale _ _ r, ρ => visible r (thenRen PRen.str ρ)
  | _, _, _, _, .observe _ _ r, ρ => visible r (thenRen PRen.str ρ)
  | _, _, _, _, .new r, ρ => visible r (thenRen PRen.str ρ)
  | _, _, _, _, .fork _ _ _ _, _ => false
  | _, _, _, _, .join _ _, _ => false
  | _, _, _, _, .detach _ _, _ => false
  | _, _, _, _, .newlock _ _, _ => false
  | _, _, _, _, .acquire _ _, _ => false
  | _, _, _, _, .release _ _, _ => false
  | _, _, _, _, .destroy _ _, _ => false

def keep : PRen Γ Γ := fun _ x => some x

/-- At the root all context variables are ordinary. -/
def erasable (t : CTm T Γ l P) : Bool := visible t keep

/-! ## S7. Typing premises and resources -/

/-- An exit with impossible preconditions at every leaf and no effect guarantees. -/
noncomputable def dead (T : ThrModel I) (Γ : Ctx S) : (l : S.LTy) → LTyR T.parts Γ l
  | .arr A => .arr A .bot Fx.none
  | .prod l k => .prod (dead T Γ l) (dead T Γ k)
  | .top => .top

/-- Follow value lets and the selected sum branch. Resource side conditions at
    the first ghost or thread node still range over *all* environments. -/
def checks : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTm T Γ l P → I.env Γ → Prop
  | _, _, _, .let_ v r, γ => checks r (γ, I.val v γ)
  | _, _, _, .letpair v r, γ => checks r ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v r s, γ =>
      Sum.elim (fun a => checks r (γ, a)) (fun b => checks s (γ, b)) (I.val v γ)
  | _, _, _, .observe _ H _, _ => ∀ δ, (H.fam δ).Functional
  | _, _, _, .exhale _ H _, _ => ∀ δ, (H.fam δ).Determinate
  | _, _, _, .newlock R _, _ => ∀ δ, Precise T.sem (R.at δ)
  | _, _, _, .fork R _ _ _, _ => ∀ δ, Precise T.sem (R.at δ)
  | _, _, _, _, _ => True

/-- A two-element sort. -/
abbrev bit (S : Sig) : S.Ty := .sum .unit .unit

/-- Partial typability at some effect, with a unit exit accepting all states. -/
def accepts (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (Q : CAssn T Γ)
    (r : CTm T Γ (.arr .unit) .reg) : Prop :=
  ∃ ε, CDer Sg 𝓔 Ax (.reg .part (.arr .unit .top Fx.one) r Q ε)

/-- Left side of sum η. -/
noncomputable def splitSum {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
    (r : CTm T (.sum A B :: Γ) l .reg) : CTm T Γ l .reg :=
  .case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))

/-- The pure condition added to lock ownership in the release correction. -/
noncomputable def precision (R : FmlIn T Γ) : CAssn T Γ :=
  Assn.pure (fun γ => Precise T.sem (R.at γ)) fun π γ h => by
    rw [R.at_smul]
    exact h.smul T.sem_smul π

/-- Extend the pinned order at impossible preconditions, following Krishnaswami's (F9). -/
def guardedLE (𝓔 : CEffAlg T) (Q : CAssn T Γ) (e f : 𝓔.E Γ) : Prop :=
  Q.Entails .bot ∨ 𝓔.le Q e f

/-- Krishnaswami's corrected semantic subtyping tests effects only at inhabited exits. -/
def LiveSub (M N : LTyR T.parts Γ k) : Prop :=
  (∀ γ a, N.at γ a ⊆ M.at γ a) ∧ ∀ γ a, (N.at γ a).Nonempty → (M.fx a).le (N.fx a)

/-! ## S8. Equations under a shared invariant -/

derive_rule_set LEqv as LabRule, LabOn

/-- All λ_lab rules except unmeasured uniformity. -/
abbrev BasicEq (t u : LTm S Γ l P) := LabOn (fun c => c ≠ .fix_unif) t u

/-- Carry a closed resource invariant unchanged under value binders. -/
noncomputable def inv (D : CAssn T []) (Γ : Ctx S) : CAssn T Γ :=
  ⟨fun _ => D.sat PUnit.unit, fun π _ => D.smul_mem π PUnit.unit⟩

/-- Refine every exit with that invariant, forgetting effect predicates. -/
noncomputable def exits (D : CAssn T []) (Γ : Ctx S) : (l : S.LTy) → LTyR T.parts Γ l
  | .arr A => .arr A (inv D (A :: Γ)) Fx.none
  | .prod l k => .prod (exits D Γ l) (exits D Γ k)
  | .top => .top

/-- The action specification can run inside the invariant and restore it.
    Its ghost argument and frame may depend on the value argument. -/
def Preserves (Sg : Specs I) (D : CAssn T []) (f : S.EOp) : Prop :=
  ∀ (Γ : Ctx S) (v : Tm S .pure Γ (S.esrc f)),
    ∃ (e : Tm S .pure Γ (Sg.sp f).G) (F : CAssn T Γ),
      (inv D Γ).Entails ((liftA T ((Sg.sp f).preAt v e)).star F) ∧
      ((liftA T ((Sg.sp f).postAt v e)).star F.wk).Entails (inv D (S.etrg f :: Γ))

/-- Partial typing in the invariant. Effects for regions are inferred. -/
def Typed (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (D : CAssn T []) :
    {P : S.CTy} → LTm S Γ l P → Prop
  | .reg, r => ∃ ε, CDer Sg 𝓔 Ax (.reg .part (exits D Γ l) (r.emb T) (inv D Γ) ε)
  | .lab k, t => CDer Sg 𝓔 Ax (.lab .part (exits D Γ l) (t.emb T) (exits D Γ k))

/-- Closure under the pinned rules, optionally admitting the pure
    uniformity rule of decision 36. The premise relation in `step` supplies
    subderivations, including those of rules with higher-order premises. -/
inductive Der (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (uniformity : Bool) :
    CJudg T 𝓔 → Prop
  | pinned {j : CJudg T 𝓔} : CDer Sg 𝓔 Ax j → Der Sg 𝓔 Ax uniformity j
  | step {X : CJudg T 𝓔 → Prop} {c : CRule} {j : CJudg T 𝓔} :
      CStep Sg 𝓔 Ax X c j → (∀ i, X i → Der Sg 𝓔 Ax uniformity i) → Der Sg 𝓔 Ax uniformity j
  | unif {Γ : Ctx S} {l k m n : S.LTy} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
      {M : LTyR T.parts Γ m} {N : LTyR T.parts Γ n} {s : CTm T Γ l (.lab k)}
      {t : CTm T Γ (.prod k m) (.lab m)} {u : CTm T Γ (.prod k n) (.lab n)}
      {h : Lbl S Γ n m} :
      uniformity = true → h.Pure →
      CDer Sg 𝓔 Ax (.lab .part L s K) →
      CDer Sg 𝓔 Ax (.lab .part (.prod K M) t M) →
      CDer Sg 𝓔 Ax (.lab .part (.prod K N) u N) →
      CDer Sg 𝓔 Ax (.lab .part N (h.emb T) M) →
      CDer Sg 𝓔 Ax (.lab .part L ((h.emb T).ssubst (.fix s u)) M) →
      Der Sg 𝓔 Ax uniformity (.eqLab false (.prod K N)
        (t.ssubst (.pair (.fst .stoup) ((h.emb T).ssubst (.snd .stoup)))) ((h.emb T).ssubst u) M) →
      Der Sg 𝓔 Ax uniformity (.eqLab false L (.fix s t) ((h.emb T).ssubst (.fix s u)) M)

/-- The equation at the invariant, as an index into either calculus. -/
noncomputable def atInv (𝓔 : CEffAlg T) (D : CAssn T []) :
    {P : S.CTy} → LTm S Γ l P → LTm S Γ l P → CJudg T 𝓔
  | .reg, r, s => .eqReg false (exits D Γ l) (r.emb T) (s.emb T) (inv D Γ)
  | .lab k, t, u => .eqLab false (exits D Γ l) (t.emb T) (u.emb T) (exits D Γ k)

/-- Every action occurring in this term satisfies the predicate. No condition
    on signature symbols not used by the term. Loops are allowed. -/
def Within (F : S.EOp → Prop) : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → LTm S Γ l P → Prop
  | _, _, _, .stoup => True
  | _, _, _, .top => True
  | _, _, _, .fst t => Within F t
  | _, _, _, .snd t => Within F t
  | _, _, _, .pair t s => Within F t ∧ Within F s
  | _, _, _, .lam r => Within F r
  | _, _, _, .fix t s => Within F t ∧ Within F s
  | _, _, _, .slet t u => Within F t ∧ Within F u
  | _, _, _, .app t _ => Within F t
  | _, _, _, .let_ _ r => Within F r
  | _, _, _, .op f _ r => F f ∧ Within F r
  | _, _, _, .letpair _ r => Within F r
  | _, _, _, .case _ r s => Within F r ∧ Within F s
  | _, _, _, .abort _ => True

/-! ## S9. Structural equations and a separating example -/

/-- Rules admitted by the structural reflection theorem. -/
def structural : CRule → Prop
  | .eqEx | .eqBot | .rewrite | .fixUnique | .law => False
  | _ => True

/-- Two real jumps, with no actions or ghost instructions. -/
def numeralJump (n : Nat) : Reg Std.sig [] (.arr (.base .val)) :=
  .app .stoup (Tm.pop (S := Std.sig) (Std.SPOp.num n) .unit)

/-- An alternative interpretation of the standard signature. Every pure instruction
    returns zero. The action machine and base types are unchanged. -/
@[reducible] noncomputable def collapsed : Ref.Model Nat Std.sig (Heap Nat) :=
  { Std.model Nat with
    pop := fun _ _ => .num 0
    pop_smul := fun _ _ _ => rfl }

@[reducible] noncomputable def collapsedThreads : ThrModel collapsed :=
  { Std.thr Nat with
    tidN := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
    lckN := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ }

/-- Only these four rules are used by the separating example. -/
def jumpRule : CRule → Prop
  | .stoup | .app | .conseq | .rewrite => True
  | _ => False

/-! ## S8 and S12. Paths and contextual cancellation -/

/-- Local ghost cancellations. Side conditions are semantic conditions on the
    assertions. There is no equation or typing premise. -/
inductive Cancel (Q : CAssn T Γ) : CTm T Γ l .reg → CTm T Γ l .reg → Prop
  | fresh (r : CTm T Γ l .reg) : Cancel Q (.new r.wk) r
  | observe {A : S.Ty} {H : Assn I (A :: Γ)} (v : Tm S .pure Γ A) (r : CTm T Γ l .reg) :
      (∀ γ, (H.fam γ).Functional) → Q.Entails ((liftA T (H.subst v)).star .top) →
      Cancel Q (.observe A H r.wk) r
  | balanced {A : S.Ty} {H : Assn I (A :: Γ)} (r : CTm T Γ l .reg) :
      H.Avail → (∀ δ, ((H.wk (A := .unit)).fam δ).Determinate) →
      Cancel Q (.inhale A H (.exhale .unit H.wk r.wk.wk)) r
  | freshBalanced {A : S.Ty} {H : Assn I (A :: .base I.loc :: Γ)} (r : CTm T Γ l .reg) :
      H.AvailNu → (∀ δ, ((H.wk (A := .unit)).fam δ).Determinate) →
      Cancel Q (.new (.inhale A H (.exhale .unit H.wk r.wk.wk.wk))) r

/-- Output refinements for the two sorts of term. -/
inductive Goal (T : ThrModel I) (Γ : Ctx S) : S.CTy → Type
  | reg (Q : CAssn T Γ) : Goal T Γ .reg
  | lab {k : S.LTy} (M : LTyR T.parts Γ k) : Goal T Γ (.lab k)

namespace Goal

def typed (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (L : LTyR T.parts Γ l) :
    {P : S.CTy} → Goal T Γ P → CTm T Γ l P → Prop
  | _, .reg Q, r => ∃ ε, CDer Sg 𝓔 Ax (.reg .part L r Q ε)
  | _, .lab M, t => CDer Sg 𝓔 Ax (.lab .part L t M)

def equation (L : LTyR T.parts Γ l) :
    {P : S.CTy} → Goal T Γ P → CTm T Γ l P → CTm T Γ l P → CEqJ T
  | _, .reg Q, r, s => .reg L r s Q
  | _, .lab M, t, u => .lab L t u M

def context (L : LTyR T.parts Γ l) :
    {P : S.CTy} → Goal T Γ P → CCtx T Δ k Γ l P → CCtxJ T Δ k
  | _, .reg Q, C => .reg L C Q
  | _, .lab M, C => .lab L C M

end Goal

/-- An axiom, or replacement of a provably equal λ_lab value at a region. -/
inductive RealStep : {P : S.CTy} → LTm S Γ l P → LTm S Γ l P → Prop
  | ax {P : S.CTy} {u v : LTm S Γ l P} : LAx u v → RealStep u v
  | value {A : S.Ty} {v w : Tm S .pure Γ A} (r : Reg S (A :: Γ) l) :
      VEqv v w → RealStep (r.subst₁ v) (r.subst₁ w)

/-- Typings are local to vertices. Region effects need not be equal. -/
abbrev Vertex (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T)
    (L : LTyR T.parts Γ l) (G : Goal T Γ P) :=
  {u : LTm S Γ l P // G.typed Sg 𝓔 Ax L (u.emb T)}

/-- A string of local cancellations anywhere inside a typed region or label. -/
inductive GhostStep (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T)
    (L : LTyR T.parts Γ l) (G : Goal T Γ P) : CTm T Γ l P → CTm T Γ l P → Prop
  | under {Δ : Ctx S} {k : S.LTy} {K : LTyR T.parts Δ k} {Q : CAssn T Δ}
      {r s : CTm T Δ k .reg} {ε : 𝓔.E Δ} (C : CCtx T Δ k Γ l P) :
      CCtxDer Sg 𝓔 Ax (fun _ => True) K Q (G.context L C) →
      CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg .part K r Q ε) →
      Relation.ReflTransGen (Cancel Q) r s → GhostStep Sg 𝓔 Ax L G (C.plug r) (C.plug s)

end SSA.ConcurrentSyntax
