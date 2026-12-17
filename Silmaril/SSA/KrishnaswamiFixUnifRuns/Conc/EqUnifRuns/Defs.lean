module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqUnif.Thms
public import Silmaril.SSA.RunCong.EqSemRunsRules.Thms
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolValidStart.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqUnifRuns.lean
   Revision 952a19cc2f180390b1094bccffd6788e76e9a6da.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fix-unif-runs.md. -/

@[expose] public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- What the rule `det` asks of an equality of thread trees on runs: a region that is valid on runs
and not blocked is equal to a region that is valid in the total mode, deterministic and not blocked,
if their ghost choice is equal to the second. -/
def _root_.SSA.SC.EqSemRuns.DetSound (E : EqSemRuns T) (Es : EffSem I) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r r' : CTm T Γ ξ l .reg}
    {δ δ' : Fx},
    (scRuns T).ValidReg L r P → CEffReg Es L r P δ → δ.has .nb →
    CValidRegT L r' P → CEffReg Es L r' P δ' → δ'.has .det → δ'.has .nb →
    CEqRegRuns E L (CTm.choice r r') r' P → CEqRegRuns E L r r' P

/-- What the rule `fix-unif` asks of an equality of thread trees on runs, for the maps of states with
`P`.  `c` and `c'` are the bodies of two loops, `τ` takes the entries of the first to those of the
second, `J₀` and `J₀'` are their invariants and `Q₀` is the postcondition of the loops; the three
have the support `sc` of the bodies, and are read with the names of the part known
(`Machine.namesPost`).  `P` is asked of `sc`, `J₀` and `τ`.  The bodies are valid on runs, and `J₀`
goes into `J₀'` along `τ` at the parts that have a start. -/
def _root_.SSA.SC.EqSemRuns.UnifOn
    (P : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z],
      Finset 𝔸 → Set (X × Part 𝔸 W T.Fml) → (X → Z) → Prop)
    (E : EqSemRuns T) : Prop :=
  ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q₀ : Set (Y × Part 𝔸 W T.Fml)} {J₀ : Set (X × Part 𝔸 W T.Fml)}
    {J₀' : Set (Z × Part 𝔸 W T.Fml)} {sc : Finset 𝔸}
    {c : X → T.Tr (Y ⊕ X)} {c' : Z → T.Tr (Y ⊕ Z)} {τ : X → Z},
    Supports (↑sc : Set 𝔸) Q₀ → Supports (↑sc : Set 𝔸) J₀ → Supports (↑sc : Set 𝔸) J₀' →
    FunSupports (↑sc : Set 𝔸) c → FunSupports (↑sc : Set 𝔸) c' → FunSupports (↑sc : Set 𝔸) τ →
    (∀ x p, (x, p) ∈ J₀ → Pool.HasStart I.sig Z T.sem ∅ p → (τ x, p) ∈ J₀') →
    P sc J₀ τ →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) →
      (x, p) ∈ Machine.namesPost J₀ D →
      Pool.ValidRuns I.Mt T.sem
        (fun D => sumPost (Machine.namesPost Q₀ D) (Machine.namesPost J₀ D)) (fun _ => ∅) D
        (c x) p) →
    (∀ D z p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret z : T.Tr Z) →
      (z, p) ∈ Machine.namesPost J₀' D →
      Pool.ValidRuns I.Mt T.sem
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

/-- An equality that has what `fix-unif` asks for the maps with `P` has it for the maps with a `P'`
that gives `P`. -/
theorem _root_.SSA.SC.EqSemRuns.UnifOn.mono {E : EqSemRuns T}
    {P P' : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z],
      Finset 𝔸 → Set (X × Part 𝔸 W T.Fml) → (X → Z) → Prop}
    (hP : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (sc : Finset 𝔸)
      (J₀ : Set (X × Part 𝔸 W T.Fml)) (τ : X → Z), P' sc J₀ τ → P sc J₀ τ)
    (hU : E.UnifOn P) : E.UnifOn P' :=
  fun hQ hJ hJ' hc hc' hτ hJJ hp hs hs' hle _ _ _ hsc hx hm =>
    hU hQ hJ hJ' hc hc' hτ hJJ (hP _ _ _ hp) hs hs' hle hsc hx hm

/-- What the rule `fix-unif` asks of an equality of thread trees on runs: `EqSemRuns.UnifOn`, for
every map of states. -/
abbrev _root_.SSA.SC.EqSemRuns.Unif (E : EqSemRuns T) : Prop :=
  E.UnifOn (fun _ _ _ => True)

/-- What the rule `fix-unif` asks of an equality of thread trees on runs, for the maps `τ` of the
states of the loops that keep the names of the states of the invariant of the first
(`Pool.KeepsNames`, `SC/Thread/PoolUnif2.lean`).  The equality of pools on runs has it
(`EqSemRuns.pool_unifN`, `SC/Thread/PoolUnifEqRuns.lean`). -/
abbrev _root_.SSA.SC.EqSemRuns.UnifN (E : EqSemRuns T) : Prop :=
  E.UnifOn (fun sc J₀ τ => ∀ a p, (a, p) ∈ J₀ → supp a ⊆ sc ∪ supp (τ a) ∪ supp p)

/-- An equality that has what `fix-unif` asks for every map has it for the maps that keep names. -/
theorem _root_.SSA.SC.EqSemRuns.Unif.unifN {E : EqSemRuns T} (hU : E.Unif) : E.UnifN :=
  fun hQ hJ hJ' hc hc' hτ hJJ _ hs hs' hle _ _ _ hsc hx hm =>
    hU hQ hJ hJ' hc hc' hτ hJJ trivial hs hs' hle hsc hx hm

end SSA.Designated.Ref

namespace SSA.Designated.SC.EqSemRuns
export _root_.SSA.SC.EqSemRuns (DetSound UnifOn Unif UnifN)
end SSA.Designated.SC.EqSemRuns

-- Register namespaces for the designated aliases of the rooted declarations.
namespace SSA.SC.EqSemRuns.UnifOn
end SSA.SC.EqSemRuns.UnifOn

namespace SSA.SC.EqSemRuns.Unif
end SSA.SC.EqSemRuns.Unif

namespace SSA.Designated.SC.EqSemRuns.UnifOn
export _root_.SSA.SC.EqSemRuns.UnifOn (mono)
end SSA.Designated.SC.EqSemRuns.UnifOn

namespace SSA.Designated.SC.EqSemRuns.Unif
export _root_.SSA.SC.EqSemRuns.Unif (unifN)
end SSA.Designated.SC.EqSemRuns.Unif
