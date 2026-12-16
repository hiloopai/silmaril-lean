module

public import Silmaril.SSA.PoolTraces.Comparison.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.TermPure.Thms

/-! Name retention for label maps and loop equality with pinned safety.

Adapted from **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/Thread/PoolUnifEq.lean` at
`8d5fdbb09a099ed47c9c1ea9c8b8d451248764c4`. See `docs/projects/ssa-pool-comparison.md`. -/

@[expose] public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- What the rule `fix-unif` asks of an equality of thread trees, for the maps `τ` of the states of
the loops that keep the names of the states of the invariant of the first: it is the semantic uniformity premise, with
`Pool.KeepsNames sc J₀ τ` among the hypotheses. -/
def EqSem.UnifN (E : EqSem T) : Prop :=
  ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q₀ : Set (Y × Part 𝔸 W T.Fml)} {J₀ : Set (X × Part 𝔸 W T.Fml)}
    {J₀' : Set (Z × Part 𝔸 W T.Fml)} {sc : Finset 𝔸}
    {c : X → T.Tr (Y ⊕ X)} {c' : Z → T.Tr (Y ⊕ Z)} {τ : X → Z},
    Supports (↑sc : Set 𝔸) Q₀ → Supports (↑sc : Set 𝔸) J₀ → Supports (↑sc : Set 𝔸) J₀' →
    FunSupports (↑sc : Set 𝔸) c → FunSupports (↑sc : Set 𝔸) c' → FunSupports (↑sc : Set 𝔸) τ →
    (∀ x p, (x, p) ∈ J₀ → (τ x, p) ∈ J₀') →
    Pool.KeepsNames sc J₀ τ →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) →
      (x, p) ∈ Machine.namesPost J₀ D →
      I.Mt.SafeD T.sem
        (fun D => sumPost (Machine.namesPost Q₀ D) (Machine.namesPost J₀ D)) (fun _ => ∅) D
        (c x) p) →
    (∀ D z p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret z : T.Tr Z) →
      (z, p) ∈ Machine.namesPost J₀' D →
      I.Mt.SafeD T.sem
        (fun D => sumPost (Machine.namesPost Q₀ D) (Machine.namesPost J₀' D)) (fun _ => ∅) D
        (c' z) p) →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) →
      (x, p) ∈ Machine.namesPost J₀ D →
      E.Rel (fun D => sumPost (Machine.namesPost Q₀ D) (Machine.namesPost J₀' D)) (fun _ => ∅) D
        (Tree.bind (c x) (Sum.elim (fun y => Tree.ret (Sum.inl y))
          fun x' => Tree.ret (Sum.inr (τ x'))))
        (c' (τ x)) p) →
    ∀ {D : Finset 𝔸} {x : X} {p : Part 𝔸 W T.Fml}, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ Machine.namesPost J₀ D →
      E.Rel (Machine.namesPost Q₀) (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' (τ x)) p

section Rules

variable {Γ : Ctx S} {l k m m' : S.LTy}

/-- **The label term `h` keeps the names of `M`**: at each exit `e` with a part of `M` there, if
`h` jumps to the exit `e'`, the names of `e` are among those of the environment, of `e'` and of the
part. -/
def CTm.KeepsNames (h : CTm T Γ m' (.lab m)) (M : LTyR T.parts Γ m) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab m) (e' : I.lab m'), ∀ q ∈ M.at γ e, h.den γ e = Tree.ret e' →
    supp (𝔸 := 𝔸) e ⊆ supp γ ∪ supp e' ∪ supp q.1

end Rules

end Ref

end SSA
