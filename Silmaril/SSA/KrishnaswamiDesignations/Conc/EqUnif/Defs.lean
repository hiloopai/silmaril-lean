module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.TermPure.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqUnif.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- What the rule `det` asks of an equality of thread trees: a region that is valid and not
blocked is equal to a region that is valid in the total mode, deterministic and not blocked, if
their ghost choice is equal to the second. -/
def _root_.SSA.Designated.SC.EqSem.DetSound (E : EqSem T) (Es : EffSem I) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r r' : CTm T Γ ξ l .reg}
    {δ δ' : Fx},
    CValidReg L r P → CEffReg Es L r P δ → δ.has .nb →
    CValidRegT L r' P → CEffReg Es L r' P δ' → δ'.has .det → δ'.has .nb →
    CEqReg E L (CTm.choice r r') r' P → CEqReg E L r r' P

/-- What the rule `fix-unif` asks of an equality of thread trees, for the maps of states with `P`.
`c` and `c'` are the bodies of two loops, `τ` takes the entries of the first to those of the
second, `J₀` and `J₀'` are their invariants and `Q₀` is the postcondition of the loops; the three
have the support `sc` of the bodies, and are read with the names of the part known
(`Machine.namesPost`).  `P` is asked of `sc`, `J₀` and `τ`. -/
def _root_.SSA.Designated.SC.EqSem.UnifOn
    (P : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z],
      Finset 𝔸 → Set (X × Part 𝔸 W T.Fml) → (X → Z) → Prop)
    (E : EqSem T) : Prop :=
  ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q₀ : Set (Y × Part 𝔸 W T.Fml)} {J₀ : Set (X × Part 𝔸 W T.Fml)}
    {J₀' : Set (Z × Part 𝔸 W T.Fml)} {sc : Finset 𝔸}
    {c : X → T.Tr (Y ⊕ X)} {c' : Z → T.Tr (Y ⊕ Z)} {τ : X → Z},
    Supports (↑sc : Set 𝔸) Q₀ → Supports (↑sc : Set 𝔸) J₀ → Supports (↑sc : Set 𝔸) J₀' →
    FunSupports (↑sc : Set 𝔸) c → FunSupports (↑sc : Set 𝔸) c' → FunSupports (↑sc : Set 𝔸) τ →
    (∀ x p, (x, p) ∈ J₀ → (τ x, p) ∈ J₀') →
    P sc J₀ τ →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) →
      (x, p) ∈ Machine.namesPost J₀ D →
      I.Mt.SafeDRev T.sem
        (fun D => sumPost (Machine.namesPost Q₀ D) (Machine.namesPost J₀ D)) (fun _ => ∅) D
        (c x) p) →
    (∀ D z p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret z : T.Tr Z) →
      (z, p) ∈ Machine.namesPost J₀' D →
      I.Mt.SafeDRev T.sem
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
theorem _root_.SSA.Designated.SC.EqSem.UnifOn.mono {E : EqSem T}
    {P P' : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z],
      Finset 𝔸 → Set (X × Part 𝔸 W T.Fml) → (X → Z) → Prop}
    (hP : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (sc : Finset 𝔸)
      (J₀ : Set (X × Part 𝔸 W T.Fml)) (τ : X → Z), P' sc J₀ τ → P sc J₀ τ)
    (hU : E.UnifOn P) : E.UnifOn P' :=
  fun hQ hJ hJ' hc hc' hτ hJJ hp hs hs' hle _ _ _ hsc hx hm =>
    hU hQ hJ hJ' hc hc' hτ hJJ (hP _ _ _ hp) hs hs' hle hsc hx hm

/-- What the rule `fix-unif` asks of an equality of thread trees: `EqSem.UnifOn`, for every map of
states. -/
abbrev _root_.SSA.Designated.SC.EqSem.Unif (E : EqSem T) : Prop :=
  E.UnifOn (fun _ _ _ => True)

/-- What the rule `fix-unif` asks of an equality of thread trees, for the maps `τ` of the states of
the loops that keep the names of the states of the invariant of the first: a state of `J₀` has no
names but those of its image along `τ`, of its part, and of the bodies (`Pool.KeepsNames`,
`SC/Thread/PoolUnif2.lean`).  The equality of pools has it (`EqSem.pool_unifN`,
`SC/Thread/PoolUnifEq.lean`). -/
abbrev _root_.SSA.Designated.SC.EqSem.UnifN (E : EqSem T) : Prop :=
  E.UnifOn (fun sc J₀ τ => ∀ a p, (a, p) ∈ J₀ → supp a ⊆ sc ∪ supp (τ a) ∪ supp p)

/-- An equality that has what `fix-unif` asks for every map has it for the maps that keep names. -/
theorem _root_.SSA.Designated.SC.EqSem.Unif.unifN {E : EqSem T} (hU : E.Unif) : E.UnifN :=
  fun hQ hJ hJ' hc hc' hτ hJJ _ hs hs' hle _ _ _ hsc hx hm =>
    hU hQ hJ hJ' hc hc' hτ hJJ trivial hs hs' hle hsc hx hm

/-- "Both sides are safe" has what the rule `det` asks: both sides are typed. -/
theorem _root_.SSA.Designated.SC.EqSem.ofSafe_detSound (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (Es : EffSem I) : (EqSem.ofSafe T hE hW1).DetSound Es :=
  fun hv _ _ _ _ _ _ h γ q hq D hD hqD =>
    ⟨(hv γ q hq D hD hqD).names hE hW1 hD hqD, (h γ q hq D hD hqD).2⟩

end Ref

end SSA.Designated
