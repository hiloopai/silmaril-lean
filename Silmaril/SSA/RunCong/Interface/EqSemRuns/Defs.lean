module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSem.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSemRuns.lean
   Revision 19b93989c0e5fa834f9d6f55e99d1fc3b8feda3f.
   See docs/ssa/ssa-v2/comparisons/run-cong-interface.md. -/

@[expose] public section
namespace SSA.Designated.SC
open Nom SepAlg SSA.Designated.Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- An equality of thread trees at a part, with (D8), (D9), (D10) of model.md 5.1 and the law of
names, for trees that are valid on runs. -/
structure _root_.SSA.SC.EqSemRuns (T : ThrModel I.toInterpretation 𝒩) where
  /-- `c` and `c'` are equal at the part `p`, knowing `D`, for `Q` at `ret` and `Sp` at `stop` -/
  Rel : {X : Type} → [Nominal 𝔸 X] → (Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)) →
    (Finset 𝔸 → Set (Part 𝔸 W T.Fml)) → Finset 𝔸 → T.Tr X → T.Tr X → Part 𝔸 W T.Fml → Prop
  /-- equal trees are valid on runs -/
  safe : ∀ {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml}, Rel Q Sp D c c' p → Pool.ValidRuns I.Mt T.sem Q Sp D c p
  /-- (D8): a tree that is valid on runs is equal to itself -/
  refl : ∀ {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c : T.Tr X}
    {p : Part 𝔸 W T.Fml}, Monotone Q → Monotone Sp → supp p ⊆ D →
    Pool.ValidRuns I.Mt T.sem Q Sp D c p → Rel Q Sp D c c p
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
  /-- (D9), the node `fork[P, Qf]`.  Both nodes are valid on runs.  The children are equal at the
  sub-part in `P`, for `Qf` at `stop`; the parents at the other side with the handle.  Both know the
  id of the child, which is new. -/
  fork : ∀ {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    {P Qf : T.Fml}
    {κ κ' : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr .fork, (P, Qf)⟩ → T.Tr X},
    Monotone Q → Monotone Sp → supp p ⊆ D →
    Pool.ValidRuns I.Mt T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ) p →
    Pool.ValidRuns I.Mt T.sem Q Sp D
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

export _root_.SSA.SC (EqSemRuns)

end SSA.Designated.SC
