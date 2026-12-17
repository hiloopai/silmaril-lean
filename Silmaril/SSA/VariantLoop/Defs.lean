module

public import Silmaril.SSA.UniformTotal.Defs

/-! # Uniform loop witnesses from decreasing ghost variants

Independent results for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` (O1) at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.Pool.VariantLoop
open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {l k : S.LTy} {ι : Type}

/-- One round exits on the left, or returns on the right with some
strictly smaller variant. The post includes the resulting obligation. -/
def post (r : ι → ι → Prop) (K : PostL T l) (J : ι → PostL T k) (n : ι) : PostL T (.prod l k) :=
  Sum.elim K (fun x => {q | ∃ m, r m n ∧ q ∈ J m x})

/-- Each round may have its own bounding tree. The next index is chosen
from the current bound and the feedback value, before seeing the holding.
On inputs where no smaller index is possible its value is immaterial. -/
structure Plan (T : ThrModel I.toInterpretation 𝒩) (l k : S.LTy) (ι : Type) where
  less : ι → ι → Prop
  wf : WellFounded less
  next : ι → I.lab k → ι
  body : ι → I.lab k → T.Tr (I.lab (.prod l k))

/-- For nested natural-number slices an upper bound can count down,
even if the actual ghost variant drops by more than one. -/
def countdown (body : ℕ → I.lab k → T.Tr (I.lab (.prod l k))) : Plan T l k ℕ :=
  ⟨(· < ·), Nat.lt_wfRel.wf, fun n _ => n - 1, body⟩

namespace Plan

variable (p : Plan T l k ι)

/-- Unroll the upper bodies, updating the ghost bound at each back edge.
A nondecreasing back edge denotes bottom. The cover excludes it from
every typed feedback post. The tree never inspects the owned part. -/
noncomputable def tree : ι → I.lab k → T.Tr (I.lab l) := by
  classical
  exact p.wf.fix fun n rec x => (p.body n x).bind
    (Sum.elim Tree.ret fun y => if h : p.less (p.next n y) n then rec (p.next n y) h y else ⊥)

open Classical in
/-- Continue after a feedback value. Only decreasing edges are used. -/
noncomputable def follow (n : ι) (x : I.lab k) : T.Tr (I.lab l) :=
  if p.less (p.next n x) n then p.tree (p.next n x) x else ⊥

/-- Every potentially smaller slice at this value is contained in
one smaller slice. This allows overlap and inexact variants. -/
def Covers (J : ι → PostL T k) : Prop :=
  ∀ n m, p.less m n → ∀ x q, q ∈ J m x → p.less (p.next n x) n ∧ q ∈ J (p.next n x) x

/-- The chosen tree families and the dispatch need no names beyond the
ambient reservation. The indices are fixed when renaming feedback values. -/
structure Supported (s : Finset A) : Prop where
  body : ∀ n, FunSupports (↑s : Set A) (p.body n)
  next : ∀ π : FinPerm A, (∀ a ∈ (↑s : Set A), π a = a) → ∀ n x, p.next n (π • x) = p.next n x

/-- Bounds on one round. The upper tree is fixed for each index and
argument. A proof can reserve additional names on each admitted part.
Total correctness ranges over every allowed ceiling and lockset. -/
def Rounds (s : Finset A) (c : I.lab k → T.Tr (I.lab (.prod l k)))
    (K : PostL T l) (J : ι → PostL T k) : Prop :=
  ∀ n x q, q ∈ J n x → ∀ D, s ⊆ D → supp x ⊆ D → supp q.1 ⊆ D → ∃ E : Finset A,
    TotalBounds.Bounds (post p.less K J n) (D ∪ E) (c x) (p.body n x) q

end Plan

/-- Fixing a value fixes every name in its support individually. This
holds for the standard model's ordered data and label arguments. -/
def Rigid (A X : Type) [DecidableEq A] [Infinite A] [Nominal A X] : Prop :=
  ∀ (π : FinPerm A) (x : X), π • x = x → ∀ a ∈ supp x, π a = a

/-- Usable upper indices at one environment. Other variants may carry
private names. Each lower union needs a covering slice, chosen before
the holding. With no feedback one can use the current index since
the decrease test is then vacuous. -/
structure Feedback {Γ : Ctx S} {B : S.Ty} (V : LTyR T.parts (B :: Γ) k)
    (r : T.parts.ty B → T.parts.ty B → Prop) (γ : I.env Γ) (C : Set (T.parts.ty B)) : Prop where
  known : ∀ n ∈ C, supp (𝔸 := A) n ⊆ supp γ
  feedback : ∀ n ∈ C, ∀ x, ∃ t ∈ C,
    ∀ m, r m n → ∀ q ∈ V.at (γ, m) x, r t n ∧ q ∈ V.at (γ, t) x

/-- Uniformity at the hidden entry requires a common witness. A
sufficient test is a single usable slice for the entire input domain
at each argument. The empty domain requires no index. -/
structure Cover {Γ : Ctx S} {B : S.Ty} (V : LTyR T.parts (B :: Γ) k)
    (r : T.parts.ty B → T.parts.ty B → Prop) (γ : I.env Γ) (C : Set (T.parts.ty B)) : Prop
    extends Feedback V r γ C where
  entry : ∀ x, (V.ex.at γ x).Nonempty → ∃ n ∈ C, V.ex.at γ x ⊆ V.at (γ, n) x

end SSA.Pool.VariantLoop
