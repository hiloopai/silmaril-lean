module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSem.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms

/-!
# Equality of SC thread trees valid on runs

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 4
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. Independent Silmaril
formulation, 2026-12-17. The historical EqSem and PoolRelR are unchanged.
-/

@[expose] public section
namespace SSA.Designated.SC
open Nom SepAlg SSA.Designated.Ref
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (T : ThrModel I.toInterpretation N)

namespace RunCong

abbrev Post (X : Type) := Finset A → Set (X × Part A W T.Fml)
abbrev Stop := Finset A → Set (Part A W T.Fml)

abbrev Relation :=
  ∀ {X : Type} [Nominal A X], Post T X → Stop T → Finset A →
    T.Tr X → T.Tr X → Part A W T.Fml → Prop

/-- Row 1 changes the continuation after a common run-valid prefix. -/
def BindRight : Prop :=
  ∀ {X Y : Type} [Nominal A X] [Nominal A Y]
    {Q : Post T X} {Sp : Stop T} {D sd : Finset A} {c : T.Tr X}
    {d d' : X → T.Tr Y} {p : Part A W T.Fml},
    Monotone Q → Monotone Sp →
    FunSupports (↑sd : Set A) d → FunSupports (↑sd : Set A) d' → sd ⊆ D →
    Pool.ValidRuns I.Mt T.sem Q Sp D c p →
    (∀ D' x r, D ⊆ D' → Supports (↑D' : Set A) (Tree.ret x : T.Tr X) → (x, r) ∈ Q D' →
      Pool.LeR I.Mt T.sem Sp D' (d x) (d' x) r) →
    Pool.LeR I.Mt T.sem Sp D (Tree.bind c d) (Tree.bind c d') p

/-- Row 2 keeps the invariant on reentry. The exit post is unrestricted. -/
def Iter : Prop :=
  ∀ {X Y : Type} [Nominal A X] [Nominal A Y] {J : Post T X} {sc : Finset A}
    {c c' : X → T.Tr (Y ⊕ X)},
    Monotone J → FunSupports (↑sc : Set A) c → FunSupports (↑sc : Set A) c' →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set A) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Pool.ValidRuns I.Mt T.sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c x) p) →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set A) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Pool.ValidRuns I.Mt T.sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' x) p) →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set A) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Pool.LeRet I.Mt T.sem D (c x) (c' x) p) →
    ∀ {D x p}, sc ⊆ D → Supports (↑D : Set A) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Pool.LeRet I.Mt T.sem D (Tree.dagger c x) (Tree.dagger c' x) p

/-- Row 3 compares both directions with the same frame. -/
def Frame : Prop :=
  ∀ {X : Type} [Nominal A X] {D : Finset A} {c c' : T.Tr X} {p f pf : Part A W T.Fml},
    Pool.EquivRet I.Mt T.sem D c c' p → Join p f pf → Pool.EquivRet I.Mt T.sem D c c' pf

variable (R : Relation T)

/-- D9 changes both the prefix and its continuation. -/
abbrev BindRule : Prop :=
  ∀ {X Y : Type} [Nominal A X] [Nominal A Y] {Q : Post T X} {Q' : Post T Y}
    {Sp : Stop T} {D sd : Finset A} {c c' : T.Tr X} {d d' : X → T.Tr Y}
    {p : Part A W T.Fml},
    Monotone Q → Monotone Q' → Monotone Sp →
    FunSupports (↑sd : Set A) d → FunSupports (↑sd : Set A) d' → sd ⊆ D → supp p ⊆ D →
    R Q (fun _ => ∅) D c c' p →
    (∀ D' x r, D ⊆ D' → Supports (↑D' : Set A) (Tree.ret x : T.Tr X) → (x, r) ∈ Q D' →
      R Q' Sp D' (d x) (d' x) r) →
    R Q' Sp D (Tree.bind c d) (Tree.bind c' d') p

/-- D9 retains the requested result post at loop exits. -/
abbrev DaggerRule : Prop :=
  ∀ {X Y : Type} [Nominal A X] [Nominal A Y] {Q : Post T Y} {J : Post T X}
    {sc : Finset A} {c c' : X → T.Tr (Y ⊕ X)},
    Monotone Q → Monotone J → FunSupports (↑sc : Set A) c → FunSupports (↑sc : Set A) c' →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set A) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      R (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D (c x) (c' x) p) →
    ∀ {D x p}, sc ⊆ D → Supports (↑D : Set A) (Tree.ret x : T.Tr X) → supp p ⊆ D →
      (x, p) ∈ J D → R Q (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' x) p

/-- D9 requires validity of both fork nodes and relates every fresh
child/parent split, with the new handle on the parent side. -/
abbrev ForkRule : Prop :=
  ∀ {X : Type} [Nominal A X] {Q : Post T X} {Sp : Stop T} {D : Finset A}
    {p : Part A W T.Fml} {P Qf : T.Fml}
    {k k' : (thrSigF A T.Fml I.sig).R ⟨.inr .fork, (P, Qf)⟩ → T.Tr X},
    Monotone Q → Monotone Sp → supp p ⊆ D →
    Pool.ValidRuns I.Mt T.sem Q Sp D (Tree.node ⟨.inr .fork, (P, Qf)⟩ k) p →
    Pool.ValidRuns I.Mt T.sem Q Sp D (Tree.node ⟨.inr .fork, (P, Qf)⟩ k') p →
    (∀ a ∉ D, ∀ pc pp, pc ∈ T.sem P → Join pc pp p →
      R (fun _ => ∅) (fun _ => T.sem Qf) (insert a D) (k (.inr .unit)) (k' (.inr .unit)) pc) →
    (∀ a ∉ D, ∀ pc pp pp', pc ∈ T.sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      R Q Sp (insert a D) (k (.inl a)) (k' (.inl a)) pp') →
    R Q Sp D (Tree.node ⟨.inr .fork, (P, Qf)⟩ k) (Tree.node ⟨.inr .fork, (P, Qf)⟩ k') p

/-- D10 retains the frame in the post and excludes principal stops. -/
abbrev FrameRule : Prop :=
  ∀ {X : Type} [Nominal A X] {Q : Post T X} {D : Finset A} {c c' : T.Tr X}
    {p f pf : Part A W T.Fml}, Monotone Q → supp pf ⊆ D →
    R Q (fun _ => ∅) D c c' p → Join p f pf →
    R (Machine.framePostD Q f) (fun _ => ∅) D c c' pf

/-- Forget temporary names and record support of the returned part. -/
abbrev ForgetRule : Prop :=
  ∀ {X : Type} [Nominal A X] {Q₀ : Set (X × Part A W T.Fml)} {D s : Finset A}
    {c c' : T.Tr X} {p : Part A W T.Fml},
    Supports (↑D : Set A) Q₀ → Supports (↑D : Set A) c → Supports (↑D : Set A) c' →
    supp p ⊆ D → R (fun _ => Q₀) (fun _ => ∅) (D ∪ s) c c' p →
    R (Machine.namesPost Q₀) (fun _ => ∅) D c c' p

end RunCong

/-- D8–D10 and forgetting on the domain of run-valid trees. -/
structure EqSemRuns where
  Rel : RunCong.Relation T
  valid : ∀ {X : Type} [Nominal A X] {Q Sp D} {c c' : T.Tr X} {p},
    Rel Q Sp D c c' p → Pool.ValidRuns I.Mt T.sem Q Sp D c p
  refl : ∀ {X : Type} [Nominal A X] {Q Sp D} {c : T.Tr X} {p},
    Monotone Q → Monotone Sp → supp p ⊆ D →
    Pool.ValidRuns I.Mt T.sem Q Sp D c p → Rel Q Sp D c c p
  symm : ∀ {X : Type} [Nominal A X] {Q Sp D} {c c' : T.Tr X} {p},
    Rel Q Sp D c c' p → Rel Q Sp D c' c p
  trans : ∀ {X : Type} [Nominal A X] {Q Sp D} {c c' c'' : T.Tr X} {p},
    Rel Q Sp D c c' p → Rel Q Sp D c' c'' p → Rel Q Sp D c c'' p
  bind : RunCong.BindRule T Rel
  dagger : RunCong.DaggerRule T Rel
  fork : RunCong.ForkRule T Rel
  frame : RunCong.FrameRule T Rel
  forget : RunCong.ForgetRule T Rel

/-- Both results satisfy the actual post. EquivR compares the five
pool observations in both directions with the same stop post. -/
def PoolRelRuns {X : Type} [Nominal A X] (Q : RunCong.Post T X) (Sp : RunCong.Stop T)
    (D : Finset A) (c c' : T.Tr X) (p : Part A W T.Fml) : Prop :=
  Pool.ValidRuns I.Mt T.sem Q Sp D c p ∧ Pool.ValidRuns I.Mt T.sem Q Sp D c' p ∧
    Pool.EquivR I.Mt T.sem Sp D c c' p

namespace PoolRelRuns

variable {T} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

/-- Compare region denotations at the historical names post and empty
principal stop post. This definition does not require a congruence proof. -/
def Reg (L : LTyR T.parts Γ l) (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
    PoolRelRuns T (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) D (r.den γ) (r'.den γ) q.1

/-- At a label, reserve the names of the incoming value as well. -/
def Lab (L : LTyR T.parts Γ l) (t t' : CTm T Γ ξ l (.lab k)) (K : LTyR T.parts Γ k) : Prop :=
  ∀ γ e, ∀ q ∈ K.at γ e, ∀ D : Finset A, supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D →
    PoolRelRuns T (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) D
      (t.den γ e) (t'.den γ e) q.1

end PoolRelRuns
end SSA.Designated.SC
