module

public import Silmaril.SSA.RoundNames.Receipt.Defs
public import Silmaril.SSA.KrishnaswamiTokNamed.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Defs
public import Silmaril.SSA.RunCong.Interface.EqPoolRuns.Defs

/-!
# Reading a forgotten name during a round

Neel Krishnaswami proposed (E2) in *ssa-v2*, `notes/concurrent/refinement.md`
§4.15, third reading, at `6c4d10a5469c7167da77163bcb62081540d55578`.
This original Silmaril formulation tests a consequence before any result.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace SSA.Pool.RoundDisclosure
open _root_.SSA Nom Pool RoundNames RoundNames.Receipt PoolTraces.History
open scoped Pointwise ProdAlg

variable (A : Type) [DecidableEq A] [Infinite A]

abbrev Resource := Part A (Heap A) (Std.Fml A)
noncomputable abbrev sig := (Designated.SC.Std.model A).sig
noncomputable abbrev machine := (Designated.SC.Std.model A).Mt
abbrev Code (X : Type) := Tree (thrSigF A (Std.Fml A) (sig A)).R X

variable {A} {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

/-- Apply the state map on the feedback branch only. -/
noncomputable abbrev mapped (c : X → Code A (Y ⊕ X)) (τ : X → Z) (x : X) : Code A (Y ⊕ Z) :=
  Tree.bind (c x) (Sum.elim (fun y => Tree.ret (.inl y)) fun x' => Tree.ret (.inr (τ x')))

/-- The premises of unrestricted `EqSemRuns.Unif` at the standard SC pool.
The body comparison includes both directions of all five observations. -/
structure Square (sc : Finset A) (Q : Set (Y × Resource A)) (J : Set (X × Resource A))
    (K : Set (Z × Resource A)) (c : X → Code A (Y ⊕ X)) (b : Z → Code A (Y ⊕ Z)) (τ : X → Z) : Prop where
  exit : Supports (↑sc : Set A) Q
  inv : Supports (↑sc : Set A) J
  inv' : Supports (↑sc : Set A) K
  body : FunSupports (↑sc : Set A) c
  body' : FunSupports (↑sc : Set A) b
  project : FunSupports (↑sc : Set A) τ
  forward : ∀ x p, (x, p) ∈ J → HasStart (sig A) Z Std.Fml.sem ∅ p → (τ x, p) ∈ K
  valid : ∀ D x p, sc ⊆ D → Supports (↑D : Set A) (Tree.ret x : Code A X) →
    (x, p) ∈ Machine.namesPost J D → ValidRuns (machine A) Std.Fml.sem
      (fun d => sumPost (Machine.namesPost Q d) (Machine.namesPost J d)) (fun _ => ∅) D (c x) p
  valid' : ∀ D z p, sc ⊆ D → Supports (↑D : Set A) (Tree.ret z : Code A Z) →
    (z, p) ∈ Machine.namesPost K D → ValidRuns (machine A) Std.Fml.sem
      (fun d => sumPost (Machine.namesPost Q d) (Machine.namesPost K d)) (fun _ => ∅) D (b z) p
  round : ∀ D x p, sc ⊆ D → Supports (↑D : Set A) (Tree.ret x : Code A X) →
    (x, p) ∈ Machine.namesPost J D → SC.PoolRelRuns (Designated.SC.Std.thr A)
      (fun d => sumPost (Machine.namesPost Q d) (Machine.namesPost K d)) (fun _ => ∅) D
      (mapped c τ x) (b (τ x)) p

/-- A consequence of literal (E2) restricted to a private prefix and a
suffix of outside takes. There is no result, prior outside move, run token
or initial access. The name may occur in an initially hidden payload. -/
def BeforeResult (A : Type) [DecidableEq A] [Infinite A] : Prop :=
  ∀ {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]
    {sc : Finset A} {Q : Set (Y × Resource A)} {J : Set (X × Resource A)} {K : Set (Z × Resource A)}
    {c : X → Code A (Y ⊕ X)} {b : Z → Code A (Y ⊕ Z)} {τ : X → Z},
    Square sc Q J K c b τ →
    ∀ {D : Finset A} {x : X} {p : Resource A} {t w : A}, sc ⊆ D →
    Supports (↑D : Set A) (Tree.ret x : Code A X) → (x, p) ∈ Machine.namesPost J D →
    w ∈ supp x → w ∉ insert t (sc ∪ supp (τ x) ∪ supp p) →
    ∀ (E : Env A (Heap A) (Std.Fml A) (Y ⊕ Z)) [MulAction (FinPerm A) E.Q]
      (q : E.Q) (T : Tbl A (Heap A) (Std.Fml A)),
    Start E D T t p none q → Fits Std.Fml.sem (Cfg.one T t (mapped c τ x) p none) (E.part q) →
    w ∉ supp (E.part q) → ¬ Access Std.Fml.sem w T (E.part q) →
    ∀ {ts : List (Turn A (sig A) (Std.Fml A) (Y ⊕ Z))} {cut last : PoolScripts.Whole (sig A) E}
      {es : List (Event E)},
    Logged (machine A) Std.Fml.sem E [] ts (D, Cfg.one T t (mapped c τ x) p none, q) cut →
    (∀ s ∈ ts, ¬ s.took Std.Fml.sem w ∧ s.dst.out.dom = ∅) →
    Logged (machine A) Std.Fml.sem E es [] cut last →
    (∀ e ∈ es, ∃ (port : Port) (a : A) (r : Resource A), e.label = .node (port.take a r)) →
    ∀ e ∈ es, w ∉ e.label.given

end SSA.Pool.RoundDisclosure
