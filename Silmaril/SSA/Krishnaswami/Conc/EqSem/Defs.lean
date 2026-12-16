module

public import Silmaril.SSA.Krishnaswami.Conc.Step.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Thread.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Ex.Thms
public import Silmaril.SSA.Krishnaswami.Conc.SameTree.Thms
public import Silmaril.SSA.Krishnaswami.Ref.RulesTotal.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSem.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# What the equations ask of a model: an equality of thread trees at a part
(notes/concurrent/model.md 5.1, (D8) to (D12); theorems.md (L4))

The equations of the concurrent calculus are sound for more than one relation on thread trees, so
their soundness is proved from an interface.

* `EqSem T`: a relation `Rel Q Sp D c c' p` on thread trees, "`c` and `c'` are equal at the part `p`,
  knowing the names `D`, for the postcondition `Q` at `ret` and `Sp` at `stop`", with the properties
  that the rules of equality use.  The indices are those of safety with the split determined
  (`Machine.SafeD`).  The fields:

  - `safe`: equal trees are safe.  With `symm`, both are.
  - `refl`, `symm`, `trans`: (D8).  `refl` is for a tree that is safe, for postconditions that are
    monotone in the names known.
  - `bind`: (D9) for `;`.  The first trees are equal for `Q`, and do not stop their thread; the
    continuations are equal at each part of `Q`, knowing the names known then, or more.
  - `dagger`: (D9) for loops, under an invariant `J`.
  - `fork`: (D9) for the node `fork`.  The children are equal at the part of the child, for the
    formula of the handle at `stop`; the parents at the other part with the handle.
  - `frame`: (D10).
  - `forget`: names that are not names of the trees or of the part can be forgotten ((K3) (i)).
    The rule `∃` and `fix-unique` use it.

  Every other node needs no field: `c ; d` with the node as `c` is `bind` with `refl`.  A weaker
  postcondition needs none either: `post` is `bind` with `ret`.

* `RelAt E L γ D c c' q`: equality at a part of the calculus, for the postcondition of `L`, with the
  names of the part known at the exit.  `CEqReg E L r r' P`: `Γ | k : L ⊨ r = r' : P`, the denotations
  are equal at each part of `P` (model.md 5.12).  `CEqLab E L t t' M`: `Γ | k : L ⊨ t = t' : M`.
  `CEqReg.left`, `CEqReg.right`: both sides are valid.

* The rules of equality, (L4), each from the fields: the structural rules of equations.md 4.3; the
  congruence rules of 4.4, of the ghost steps (4.8) and of threads and locks (4.12); `fix-unique`
  (4.6), by induction on the variant, from `trans`, `bind`, `refl` and `forget`.
  A former with one node and a continuation (an action, a ghost step, `join`, `detach`, `newlock`,
  `acquire`, `release`, `destroy`) is the node alone, typed by its rule with the stoup as its exit,
  and then the continuation: `CEqReg.seq`, `CEqReg.seqU`.

The laws are not here: `Conc/EqLaw.lean`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- An equality of thread trees at a part, with (D8), (D9), (D10) of model.md 5.1 and the law of
names. -/
structure EqSem (T : ThrModel I) where
  /-- `c` and `c'` are equal at the part `p`, knowing `D`, for `Q` at `ret` and `Sp` at `stop` -/
  Rel : {X : Type} → [Nominal 𝔸 X] → (Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)) →
    (Finset 𝔸 → Set (Part 𝔸 W T.Fml)) → Finset 𝔸 → T.Tr X → T.Tr X → Part 𝔸 W T.Fml → Prop
  /-- equal trees are safe -/
  safe : ∀ {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml}, Rel Q Sp D c c' p → I.Mt.SafeD T.sem Q Sp D c p
  /-- (D8): a safe tree is equal to itself -/
  refl : ∀ {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c : T.Tr X}
    {p : Part 𝔸 W T.Fml}, Monotone Q → Monotone Sp → supp p ⊆ D →
    I.Mt.SafeD T.sem Q Sp D c p → Rel Q Sp D c c p
  /-- (D8) -/
  symm : ∀ {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml}, Rel Q Sp D c c' p → Rel Q Sp D c' c p
  /-- (D8) -/
  trans : ∀ {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' c'' : T.Tr X}
    {p : Part 𝔸 W T.Fml}, Rel Q Sp D c c' p → Rel Q Sp D c' c'' p → Rel Q Sp D c c'' p
  /-- (D9), sequencing.  The first trees do not stop their thread.  The continuations are equal at
  each part of the postcondition of the first trees, knowing the names known then, or more. -/
  bind : ∀ {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D sd : Finset 𝔸} {c c' : T.Tr X}
    {d d' : X → T.Tr Y} {p : Part 𝔸 W T.Fml},
    Monotone Q → Monotone Q' → Monotone Sp →
    FunSupports (↑sd : Set 𝔸) d → FunSupports (↑sd : Set 𝔸) d' → sd ⊆ D → supp p ⊆ D →
    Rel Q (fun _ => ∅) D c c' p →
    (∀ D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p') ∈ Q D' →
      Rel Q' Sp D' (d x) (d' x) p') →
    Rel Q' Sp D (Tree.bind c d) (Tree.bind c' d') p
  /-- (D9), loops.  `J` is an invariant: the bodies are equal at each part of `J`, for the
  postcondition of the loop or `J` again. -/
  dagger : ∀ {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {sc : Finset 𝔸} {c c' : X → T.Tr (Y ⊕ X)},
    Monotone Q → Monotone J →
    FunSupports (↑sc : Set 𝔸) c → FunSupports (↑sc : Set 𝔸) c' →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Rel (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D (c x) (c' x) p) →
    ∀ {D : Finset 𝔸} {x : X} {p : Part 𝔸 W T.Fml}, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → supp p ⊆ D → (x, p) ∈ J D →
      Rel Q (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' x) p
  /-- (D9), the node `fork[P, Qf]`.  Both nodes are safe.  The children are equal at the sub-part in
  `P`, for `Qf` at `stop`; the parents at the other side with the handle.  Both know the id of the
  child, which is new. -/
  fork : ∀ {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    {P Qf : T.Fml}
    {κ κ' : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr .fork, (P, Qf)⟩ → T.Tr X},
    Monotone Q → Monotone Sp → supp p ⊆ D →
    I.Mt.SafeD T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ) p →
    I.Mt.SafeD T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p →
    (∀ a ∉ D, ∀ pc pp, pc ∈ T.sem P → Join pc pp p →
      Rel (fun _ => ∅) (fun _ => T.sem Qf) (insert a D) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc) →
    (∀ a ∉ D, ∀ pc pp pp', pc ∈ T.sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      Rel Q Sp (insert a D) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') →
    Rel Q Sp D (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ)
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p
  /-- (D10), the frame rule, for trees that do not stop their thread -/
  frame : ∀ {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {D : Finset 𝔸} {c c' : T.Tr X} {p f pf : Part 𝔸 W T.Fml},
    Monotone Q → supp pf ⊆ D → Rel Q (fun _ => ∅) D c c' p → Join p f pf →
    Rel (Machine.framePostD Q f) (fun _ => ∅) D c c' pf
  /-- Names that are not names of the trees, of the part or of the postcondition can be
  forgotten, and at the end the names of the part are known. -/
  forget : ∀ {X : Type} [Nominal 𝔸 X] {Q₀ : Set (X × Part 𝔸 W T.Fml)} {D s : Finset 𝔸}
    {c c' : T.Tr X} {p : Part 𝔸 W T.Fml},
    Supports (↑D : Set 𝔸) Q₀ → Supports (↑D : Set 𝔸) c → Supports (↑D : Set 𝔸) c' →
    supp p ⊆ D → Rel (fun _ => Q₀) (fun _ => ∅) (D ∪ s) c c' p →
    Rel (Machine.namesPost Q₀) (fun _ => ∅) D c c' p

variable {T : ThrModel I}

/-- A postcondition with the names of the part known grows with the names known. -/
theorem monotone_namesPost {X : Type} (Q₀ : Set (X × Part 𝔸 W T.Fml)) :
    Monotone (Machine.namesPost Q₀) := fun _ _ h _ hy => ⟨hy.1, hy.2.trans h⟩

/-- A postcondition beside a frame grows with the names known. -/
theorem monotone_framePostD {X : Type} {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    (hQ : Monotone Q) (f : Part 𝔸 W T.Fml) : Monotone (Machine.framePostD Q f) :=
  fun _ _ h _ hy => by
    obtain ⟨p, hj, hm⟩ := hy
    exact ⟨p, hj, hQ h hm⟩

variable {Γ : Ctx S}

/-- `c` and `c'` are equal at the part `q` of the calculus, knowing `D`, for the postcondition of
`L` with the names of the part known at the exit, and for the empty postcondition of `stop`. -/
def RelAt (E : EqSem T) {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (D : Finset 𝔸)
    (c c' : T.Tr (I.lab l)) (q : LPart 𝔸 W T.Fml) : Prop :=
  E.Rel (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) D c c' q.1

/-- `Γ | k : L ⊨ r = r' : P`: the denotations are equal at each part of `P`.  The names known have
those of the environment and of the part. -/
def CEqReg (E : EqSem T) {l : S.LTy} (L : LTyR T.parts Γ l) (r r' : CTm T Γ l .reg)
    (P : CAssn T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    RelAt E L γ D (r.den γ) (r'.den γ) q

/-- `Γ | k : L ⊨ t = t' : M`: at each exit of `M` the denotations are equal at each part of the
assertion of the exit. -/
def CEqLab (E : EqSem T) {l k : S.LTy} (L : LTyR T.parts Γ l) (t t' : CTm T Γ l (.lab k))
    (M : LTyR T.parts Γ k) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
    supp q.1 ⊆ D → RelAt E L γ D (t.den γ e) (t'.den γ e) q

section Rules

variable {E : EqSem T} {l k k' : S.LTy} {L : LTyR T.parts Γ l}

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-! ### A former that is a node and then a continuation -/

/-- The region that returns the newest variable to the stoup. -/
def CTm.retVar (T : ThrModel I) (Γ : Ctx S) (A : S.Ty) : CTm T (A :: Γ) (.arr A) .reg :=
  .app .stoup (.var .z)

/-- The region that returns `()` to the stoup. -/
def CTm.retUnit (T : ThrModel I) (Γ : Ctx S) : CTm T Γ (.arr .unit) .reg := .app .stoup .unit

end Rules

end Ref

end SSA
