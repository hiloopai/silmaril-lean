module

public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolHolesR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolHolesRuns.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9. See NOTICES/KrishnaswamiSSA/README.md. -/

@[expose] public section

universe u

namespace SSA.V4b3f8f5b

open Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

/-- A supported filling meets the declared return post on runs and cannot stop its principal. -/
def Fill.HasRuns (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r : Fill 𝔸 S Fml H) : Prop :=
  Fill.Supports s r ∧ ∀ k (γ : H.Arg k) D p, s ⊆ D → supp γ ⊆ D → supp p ⊆ D → p ∈ ty.pre k γ →
    ValidRuns M sem (ty.post k γ) (fun _ => ∅) D (r k γ) p

/-- Run typing of a program with holes. Bind admits arbitrary intermediate and stop posts.
At a loop both the invariant and the exit post must grow with the set of known names. -/
inductive HoledRuns (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (ty : HoleTy 𝔸 W Fml H) :
    {X : Type u} → [Nominal 𝔸 X] → (Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X) →
    (Finset 𝔸 → Set (X × Part 𝔸 W Fml)) → (Finset 𝔸 → Set (Part 𝔸 W Fml)) → Finset 𝔸 →
    Part 𝔸 W Fml → Prop
  /-- a tree with no hole, that is valid on runs -/
  | tree {X : Type u} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
      {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
      {c : Tree (thrSigF 𝔸 Fml S).R X} :
      ValidRuns M sem Q Sp D c p → HoledRuns M sem ty (fun _ => c) Q Sp D p
  /-- a hole: the part is `p₁ · f` with `p₁` in the precondition, `Q` has the exits of the
  postcondition beside `f`, and the names of the argument and of `p₁` are known -/
  | hole {k : H.Kind} {γ : H.Arg k} {Q : Finset 𝔸 → Set (H.Ret k × Part 𝔸 W Fml)}
      {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p p₁ f : Part 𝔸 W Fml} :
      Join p₁ f p → p₁ ∈ ty.pre k γ → supp γ ⊆ D → supp p₁ ⊆ D →
      (∀ D', Machine.framePostD (ty.post k γ) f D' ⊆ Q D') →
      HoledRuns M sem ty (fun r => r k γ) Q Sp D p
  /-- `Φ ; Ψ`: `Φ` does not stop its thread, and `Ψ z` is a program with holes from each exit of `Φ`
  -/
  | bind {X Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Z] {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
      {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
      {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R Z}
      {Ψ : Z → Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
      {Q₁ : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {sΨ : Finset 𝔸} :
      sΨ ⊆ D →
      (∀ (s : Finset 𝔸) (r : Fill 𝔸 S Fml H), Fill.Supports s r →
        FunSupports (↑(sΨ ∪ s) : Set 𝔸) fun z => Ψ z r) →
      HoledRuns M sem ty Φ Q₁ (fun _ => ∅) D p →
      (∀ D' z p', D ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → (z, p') ∈ Q₁ D' →
        HoledRuns M sem ty (Ψ z) Q Sp D' p') →
      HoledRuns M sem ty (fun r => Tree.bind (Φ r) fun z => Ψ z r) Q Sp D p
  /-- `fork[P, Qf]`: the child is a program with holes from the part in `P`, valid for `Qf` at
  `stop`; the parent is one from the other part and the handle -/
  | fork {X : Type u} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
      {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml} {P Qf : Fml}
      {K : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Fill 𝔸 S Fml H →
        Tree (thrSigF 𝔸 Fml S).R X}
      {sK : Finset 𝔸} {pc pp : Part 𝔸 W Fml} :
      Precise sem P → pc ∈ sem P → Join pc pp p → sK ⊆ D →
      Supports (↑D : Set 𝔸) (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) →
      (∀ (s : Finset 𝔸) (r : Fill 𝔸 S Fml H), Fill.Supports s r →
        FunSupports (↑(sK ∪ s) : Set 𝔸) fun b => K b r) →
      (∀ a ∉ D, ∀ pc pp, pc ∈ sem P → Join pc pp p →
        HoledRuns M sem ty (K (Sum.inr PUnit.unit)) (fun _ => ∅) (fun _ => sem Qf)
          (insert a D) pc) →
      (∀ a ∉ D, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
        HoledRuns M sem ty (K (Sum.inl a)) Q Sp (insert a D) pp') →
      HoledRuns M sem ty (fun r => Tree.node ⟨.inr .fork, (P, Qf)⟩ fun b => K b r) Q Sp D p
  /-- a loop under an invariant `J`: each round is a program with holes from each part of `J`, for
  `Q` where it exits and `J` where it goes on; it does not stop its thread; `J` and `Q` grow with
  the names known -/
  | loop {Y A : Type u} [Nominal 𝔸 Y] [Nominal 𝔸 A] {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
      {D : Finset 𝔸} {p : Part 𝔸 W Fml}
      {C : A → Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
      {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sC : Finset 𝔸} {a : A} :
      (∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) → (∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) → sC ⊆ D →
      (∀ (s : Finset 𝔸) (r : Fill 𝔸 S Fml H), Fill.Supports s r →
        FunSupports (↑(sC ∪ s) : Set 𝔸) fun a => C a r) →
      (∀ D' a p', sC ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p') ∈ J D' →
        HoledRuns M sem ty (C a) (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D' p') →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      HoledRuns M sem ty (fun r => Tree.dagger (fun a => C a r) a) Q (fun _ => ∅) D p
  /-- weaker postconditions -/
  | conseq {X : Type u} [Nominal 𝔸 X] {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
      {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
      {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X} :
      HoledRuns M sem ty Φ Q Sp D p → (∀ D, Q D ⊆ Q' D) → (∀ D, Sp D ⊆ Sp' D) →
      HoledRuns M sem ty Φ Q' Sp' D p

end SC.Pool
end SSA.V4b3f8f5b
