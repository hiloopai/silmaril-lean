module

public import Silmaril.SSA.Krishnaswami.Conc.CtxTy.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqPoolHoles.Thms

/-!
# Semantic programs for Neel Krishnaswami’s concurrent SSA contexts

Extends *ssa-v2*, concurrent notes P4 and T3. The interpreter adapts
`Conc/Term.lean` and `Conc/Ctx.lean`. The rules adapt `Thread/PoolHoles.lean`.
See `docs/ssa/guides/ssa-context-holes.md` for the source pin and scope.
-/

@[expose] public section

namespace SSA.Ref.ContextHoles

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ₀ : Ctx S} {l₀ : S.LTy}

/-- An arbitrary equivariant family of region trees. An obligation token indexes
the specification of a call. It is invisible to the code being called. -/
structure Filling (T : ThrModel I) (Γ : Ctx S) (l : S.LTy) where
  /-- The region tree at an environment. -/
  run : I.env Γ → T.Tr (I.lab l)
  /-- Renaming atoms commutes with the family. -/
  equivar : ∀ (π : FinPerm 𝔸) γ, π • run γ = run (π • γ)

/-- View a semantic filling at the signature of the pinned region contract. -/
def Filling.toFill (r : Filling T Γ₀ l₀) : Pool.Fill 𝔸 I.sig T.Fml (regHoles I Γ₀ l₀) :=
  fun _ γo => r.run γo.1

/-- Every syntactic region is a semantic filling. -/
noncomputable def Filling.ofTerm (r : CTm T Γ₀ l₀ .reg) : Filling T Γ₀ l₀ :=
  ⟨r.den, fun π γ => CTm.den_smul π r γ⟩

/-- Interpret a context directly on a family of trees. A label context takes
a further argument, its incoming exit. No typing derivation is needed. -/
noncomputable def eval (r : I.env Γ₀ → T.Tr (I.lab l₀)) :
    {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} → CCtx T Γ₀ l₀ Γ l p → I.env Γ → CSem T l p
  | _, _, _, .hole, γ => r γ
  | _, _, _, .fst C, γ => fun e => eval r C γ (.inl e)
  | _, _, _, .snd C, γ => fun e => eval r C γ (.inr e)
  | _, _, _, .pairL C s, γ => fun e =>
      match e with
      | .inl e => eval r C γ e
      | .inr e => s.den γ e
  | _, _, _, .pairR t C, γ => fun e =>
      match e with
      | .inl e => t.den γ e
      | .inr e => eval r C γ e
  | _, _, _, .lam C, γ => fun a => eval r C (γ, a)
  | _, _, _, .fixL C t, γ => fun e => Tree.bind (Tree.dagger (t.den γ) e) (eval r C γ)
  | _, _, _, .fixR s C, γ => fun e => Tree.bind (Tree.dagger (eval r C γ) e) (s.den γ)
  | _, _, _, .app C v, γ => eval r C γ (I.val v γ)
  | _, _, _, .let_ v C, γ => eval r C (γ, I.val v γ)
  | _, _, _, .op f v C, γ =>
      Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f (I.val v γ))) fun a => eval r C (γ, a)
  | _, _, _, .letpair v C, γ => eval r C ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .caseL v C r₂, γ =>
      match I.val v γ with
      | .inl a => eval r C (γ, a)
      | .inr b => r₂.den (γ, b)
  | _, _, _, .caseR v r₁ C, γ =>
      match I.val v γ with
      | .inl a => r₁.den (γ, a)
      | .inr b => eval r C (γ, b)
  | _, _, .lab _, .sletL C u, γ => fun e => Tree.bind (u.den γ e) (eval r C γ)
  | _, _, .lab _, .sletR t C, γ => fun e => Tree.bind (eval r C γ e) (t.den γ)
  | _, _, .reg, .sletL C u, γ => Tree.bind (u.den γ) (eval r C γ)
  | _, _, .reg, .sletR t C, γ => Tree.bind (eval r C γ) (t.den γ)
  | _, _, _, .inhale A P C, γ =>
      Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.inhale A (P.fam γ))) fun a => eval r C (γ, a)
  | _, _, _, .exhale A P C, γ =>
      Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.exhale A (P.fam γ))) fun a => eval r C (γ, a)
  | _, _, _, .observe A P C, γ =>
      Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.observe A (P.fam γ))) fun a => eval r C (γ, a)
  | _, _, _, .new C, γ =>
      Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) I.new) fun l => eval r C (γ, I.ofName l)
  | _, _, _, .forkL P Q C t, γ =>
      Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .fork (P.at γ, Q.at γ)) fun b =>
        match b with
        | .inl a => t.den (γ, T.tidN.of a)
        | .inr _ => Tree.bind (eval r C γ) fun _ => Tree.stopT
  | _, _, _, .forkR P Q c C, γ =>
      Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .fork (P.at γ, Q.at γ)) fun b =>
        match b with
        | .inl a => eval r C (γ, T.tidN.of a)
        | .inr _ => Tree.bind (c.den γ) fun _ => Tree.stopT
  | _, _, _, .join v C, γ =>
      Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .join (T.tidN.nm (I.val v γ)))
        fun _ => eval r C γ
  | _, _, _, .detach v C, γ =>
      Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .detach (T.tidN.nm (I.val v γ)))
        fun _ => eval r C γ
  | _, _, _, .newlock R C, γ =>
      Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .newlock (R.at γ))
        fun ℓ => eval r C (γ, T.lckN.of ℓ)
  | _, _, _, .acquire v C, γ =>
      Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .acquire (T.lckN.nm (I.val v γ)))
        fun _ => eval r C γ
  | _, _, _, .release v C, γ =>
      Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .release (T.lckN.nm (I.val v γ)))
        fun _ => eval r C γ
  | _, _, _, .destroy v C, γ =>
      Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .destroy (T.lckN.nm (I.val v γ)))
        fun _ => eval r C γ

/-- The least class of safe tree programs for an equivariant region hole.
The index is one function on *all* semantic fillings. The same call can
be checked with different tokens. A loop can execute a call repeatedly. -/
inductive Program (L : LTyR T.parts Γ₀ l₀) (P : CAssn T Γ₀) :
    {X : Type} → [Nominal 𝔸 X] → (Filling T Γ₀ l₀ → T.Tr X) →
    (Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)) → (Finset 𝔸 → Set (Part 𝔸 W T.Fml)) →
    Finset 𝔸 → Part 𝔸 W T.Fml → Prop
  /-- A fixed safe tree. -/
  | tree {X : Type} [Nominal 𝔸 X] {c : T.Tr X} {Q Sp D p} :
      I.Mt.SafeD T.sem Q Sp D c p → Program L P (fun _ => c) Q Sp D p
  /-- A call with its actual environment and a witness of the precondition. -/
  | call {γ : I.env Γ₀} {q : LPart 𝔸 W T.Fml} {D} :
      q ∈ P.sat γ → supp γ ⊆ D → supp q.1 ⊆ D →
      Program L P (fun r => r.run γ) (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) D q.1
  /-- Sequence a non-stopping program and a family indexed by its exits. -/
  | bind {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q Q' Sp D p} {s : Finset 𝔸}
      {c : Filling T Γ₀ l₀ → T.Tr X} {d : Filling T Γ₀ l₀ → X → T.Tr Y} :
      Monotone Q → Monotone Sp → s ⊆ D → (∀ r, FunSupports (↑s : Set 𝔸) (d r)) →
      Program L P c Q (fun _ => ∅) D p →
      (∀ D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p') ∈ Q D' →
        Program L P (fun r => d r x) Q' Sp D' p') →
      Program L P (fun r => Tree.bind (c r) (d r)) Q' Sp D p
  /-- Iterate rounds satisfying an invariant, with no bound on their number. -/
  | loop {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q D p} {s : Finset 𝔸} {x : X}
      {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
      {c : Filling T Γ₀ l₀ → X → T.Tr (Y ⊕ X)} :
      Monotone J → s ⊆ D → (∀ r, FunSupports (↑s : Set 𝔸) (c r)) →
      (∀ D' a p', s ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret a : T.Tr X) → (a, p') ∈ J D' →
        Program L P (fun r => c r a) (fun E => sumPost (Q E) (J E)) (fun _ => ∅) D' p') →
      Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Program L P (fun r => Tree.dagger (c r) x) Q (fun _ => ∅) D p
  /-- A precise fork with separate obligations for child stop and parent return. -/
  | fork {X : Type} [Nominal 𝔸 X] {Q Sp p} {D : Finset 𝔸} {pc pp : Part 𝔸 W T.Fml} {A B : T.Fml}
      {k : Filling T Γ₀ l₀ → (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr .fork, (A, B)⟩ → T.Tr X} :
      Precise T.sem A → pc ∈ T.sem A → Join pc pp p →
      (∀ r, Supports (↑D : Set 𝔸)
        (Tree.node (⟨.inr .fork, (A, B)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) (k r))) →
      (∀ a ∉ D, ∀ u v, u ∈ T.sem A → Join u v p →
        Program L P (fun r => k r (.inr PUnit.unit)) (fun _ => ∅)
          (fun _ => T.sem B) (insert a D) u) →
      (∀ a ∉ D, ∀ u v v', u ∈ T.sem A → Join u v p → Join v (hdl W a B) v' →
        Program L P (fun r => k r (.inl a)) Q Sp (insert a D) v') →
      Program L P (fun r => Tree.node ⟨.inr .fork, (A, B)⟩ (k r)) Q Sp D p
  /-- Weaken both postconditions. -/
  | conseq {X : Type} [Nominal 𝔸 X] {c : Filling T Γ₀ l₀ → T.Tr X} {Q Sp Q' Sp' D p} :
      Program L P c Q Sp D p → (∀ E, Q E ⊆ Q' E) → (∀ E, Sp E ⊆ Sp' E) →
      Program L P c Q' Sp' D p
  /-- Carry a disjoint resource through a non-stopping program. -/
  | frame {X : Type} [Nominal 𝔸 X] {c : Filling T Γ₀ l₀ → T.Tr X} {Q D p f pf} :
      Program L P c Q (fun _ => ∅) D p → Join p f pf →
      Program L P c (Machine.framePostD Q f) (fun _ => ∅) D pf
  /-- Discharge names of a ghost witness absent from the trees, part and postcondition. -/
  | forget {X : Type} [Nominal 𝔸 X] {c : Filling T Γ₀ l₀ → T.Tr X}
      {Q : Set (X × Part 𝔸 W T.Fml)} {D s : Finset 𝔸} {p} :
      Supports (↑D : Set 𝔸) Q → (∀ r, Supports (↑D : Set 𝔸) (c r)) → supp p ⊆ D →
      Program L P c (fun _ => Q) (fun _ => ∅) (D ∪ s) p →
      Program L P c (Machine.namesPost Q) (fun _ => ∅) D p

variable {Γ Δ : Ctx S} {l k : S.LTy}

/-- A program at a region exit contract, including known names on return. -/
def At (L₀ : LTyR T.parts Γ₀ l₀) (P₀ : CAssn T Γ₀) (L : LTyR T.parts Γ l)
    (γ : I.env Γ) (D : Finset 𝔸) (c : Filling T Γ₀ l₀ → T.Tr (I.lab l))
    (q : LPart 𝔸 W T.Fml) : Prop :=
  Program L₀ P₀ c (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) D q.1

/-- A family of region programs on all admissible inputs. -/
def Regions (L₀ : LTyR T.parts Γ₀ l₀) (P₀ : CAssn T Γ₀) (L : LTyR T.parts Γ l)
    (c : Filling T Γ₀ l₀ → I.env Γ → T.Tr (I.lab l)) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D, supp γ ⊆ D → supp q.1 ⊆ D →
    At L₀ P₀ L γ D (fun r => c r γ) q

/-- Label programs additionally take an incoming exit satisfying its label type. -/
def Labels (L₀ : LTyR T.parts Γ₀ l₀) (P₀ : CAssn T Γ₀) (L : LTyR T.parts Γ l)
    (c : Filling T Γ₀ l₀ → I.env Γ → I.lab k → T.Tr (I.lab l)) (M : LTyR T.parts Γ k) : Prop :=
  ∀ γ e, ∀ q ∈ M.at γ e, ∀ D, supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D →
    At L₀ P₀ L γ D (fun r => c r γ e) q

/-- Coverage of a context by semantic programs. The map `g` permits
composition through another region family. Use `id` at the original hole. -/
def Covers (L₀ : LTyR T.parts Γ₀ l₀) (P₀ : CAssn T Γ₀)
    (g : Filling T Γ₀ l₀ → Filling T Δ k) : CCtxJ T Δ k → Prop
  | .reg L C P => Regions L₀ P₀ L (fun r => eval (g r).run C) P
  | .lab L C M => Labels L₀ P₀ L (fun r => eval (g r).run C) M

/-- Open-pool comparison at all admissible entries of a region or label context. -/
def ContextLe (r r' : Filling T Γ₀ l₀) : CCtxJ T Γ₀ l₀ → Prop
  | .reg _ C P =>
      ∀ γ, ∀ q ∈ P.sat γ, ∀ D, supp γ ⊆ D → supp q.1 ⊆ D →
        Pool.Le I.Mt T.sem D (eval r.run C γ) (eval r'.run C γ) q.1
  | .lab _ C M =>
      ∀ γ e, ∀ q ∈ M.at γ e, ∀ D, supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D →
        Pool.Le I.Mt T.sem D (eval r.run C γ e) (eval r'.run C γ e) q.1

end SSA.Ref.ContextHoles
