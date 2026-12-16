module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSafe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.TermPure.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.ValidTot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqUnif.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# What the rules `det`, `eq-meet`, `eq-∃` and `fix-unif` ask of an equality of thread trees
(notes/concurrent/equations.md 4.4, 4.6, 4.10)

* `CEqLab.meet`, `CEqLab.exLab`: the rules `eq-meet` and `eq-∃` of label terms hold of every
  equality of thread trees: an equation of label terms says something at each part of each exit
  of its type, and the exits of `M ∧ M'` and of `∃x. M` are those of `M` and `M'`, and of `M` at
  some `x`.
* `EqSem.DetSound E Es`: what the rule `det` asks.  If `r` is valid and not blocked, `r'` is valid
  in the total mode, deterministic and not blocked, and the ghost choice of `r` and `r'` is equal
  to `r'`, then `r` is equal to `r'`.  It is a hypothesis of soundness where the rule is used, as
  `EqSem.KeepsEff` is for `eq-effect`.  It holds of "both sides are safe"
  (`EqSem.ofSafe_detSound`), and of equality at a type (`EqSem.ofTEq_detSound`,
  `Conc/EqTEqDetLe.lean`).  For the equality of pools it is open, and not known to fail: it would
  need that equal pools give refinement along frames.
* `EqSem.UnifOn P E`: what the rule `fix-unif` asks, on trees, for the maps of states with `P`.
  Two loops with bodies `c` and `c'` and a map `τ` from the entries of the first to those of the
  second; the invariant `J` of the first goes into the invariant `J'` of the second along `τ`;
  `P` holds of the support of the bodies, of `J` and of `τ`; both bodies are safe from their
  invariants; and `c x ; (id + τ)` is equal to `c' (τ x)` at each part of `J`, for the
  postcondition of the loop or `J'`.  Then the loops are equal at each part of `J`.  The
  invariants and the postcondition are sets with the support of the bodies, read with the names of
  the part known.  `EqSem.UnifOn.mono`: a weaker `P` asks more.
* `EqSem.Unif E`: `EqSem.UnifOn` for every map, the `P` that is true.  It holds of "both sides
  are safe" (`EqSem.ofSafe_unif`) and of equality at a type (`EqSem.ofTEq_unif`,
  `Conc/EqTEqUnif.lean`).  `EqSem.UnifN E`: `EqSem.UnifOn` for the maps that keep the names of
  the states of the invariant; it follows from `EqSem.Unif` (`EqSem.Unif.unifN`), and the equality
  of pools has it (`EqSem.pool_unifN`, `Thread/PoolUnifEq.lean`); for every map it is open for
  pools, and not known to fail.
* `CEqLab.fixUnifOn`: the rule `fix-unif`, of an equality with `EqSem.UnifOn P`, for a pure `h`
  whose map of exits has `P` at each environment, with the invariant `M`.
  `CEqLab.fixUnif`: the case of `EqSem.Unif`, where nothing is asked of `h` but that it is pure.
  `CEqLab.fixUnifN`: the case of `EqSem.UnifN`, for an `h` that keeps the names of `M`
  (`CTm.KeepsNames`).

**`τ` may forget names.**  A pure term has `λ`, jumps and the `let`s of values, so its map of
exits can drop a part of the argument: `λx. let (a, b) = x; k(a)`.  `EqSem.Unif` asks nothing of
the names of `τ x`; `EqSem.UnifN` asks that `x` has no names but those of `τ x`, of the part and of
the bodies.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- What the rule `det` asks of an equality of thread trees: a region that is valid and not
blocked is equal to a region that is valid in the total mode, deterministic and not blocked, if
their ghost choice is equal to the second. -/
def EqSemD16.DetSound (E : EqSemD16 T) (Es : EffSemD16 I) : Prop :=
  ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {r r' : CTmD16 T Γ l .reg}
    {δ δ' : Fx},
    CValidRegD16 L r P → CEffRegD16 Es L r P δ → δ.has .nb →
    CValidRegTD16 L r' P → CEffRegD16 Es L r' P δ' → δ'.has .det → δ'.has .nb →
    CEqRegD16 E L (CTmD16.choice r r') r' P → CEqRegD16 E L r r' P

/-- What the rule `fix-unif` asks of an equality of thread trees, for the maps of states with `P`.
`c` and `c'` are the bodies of two loops, `τ` takes the entries of the first to those of the
second, `J₀` and `J₀'` are their invariants and `Q₀` is the postcondition of the loops; the three
have the support `sc` of the bodies, and are read with the names of the part known
(`Machine.namesPost`).  `P` is asked of `sc`, `J₀` and `τ`. -/
def EqSemD16.UnifOn
    (P : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z],
      Finset 𝔸 → Set (X × Part 𝔸 W T.Fml) → (X → Z) → Prop)
    (E : EqSemD16 T) : Prop :=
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
theorem EqSemD16.UnifOn.mono {E : EqSemD16 T}
    {P P' : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z],
      Finset 𝔸 → Set (X × Part 𝔸 W T.Fml) → (X → Z) → Prop}
    (hP : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (sc : Finset 𝔸)
      (J₀ : Set (X × Part 𝔸 W T.Fml)) (τ : X → Z), P' sc J₀ τ → P sc J₀ τ)
    (hU : E.UnifOn P) : E.UnifOn P' :=
  fun hQ hJ hJ' hc hc' hτ hJJ hp hs hs' hle _ _ _ hsc hx hm =>
    hU hQ hJ hJ' hc hc' hτ hJJ (hP _ _ _ hp) hs hs' hle hsc hx hm

/-- What the rule `fix-unif` asks of an equality of thread trees: `EqSem.UnifOn`, for every map of
states. -/
abbrev EqSemD16.Unif (E : EqSemD16 T) : Prop :=
  E.UnifOn (fun _ _ _ => True)

/-- What the rule `fix-unif` asks of an equality of thread trees, for the maps `τ` of the states of
the loops that keep the names of the states of the invariant of the first: a state of `J₀` has no
names but those of its image along `τ`, of its part, and of the bodies (`Pool.KeepsNames`,
`Thread/PoolUnif2.lean`).  The equality of pools has it (`EqSem.pool_unifN`,
`Thread/PoolUnifEq.lean`). -/
abbrev EqSemD16.UnifN (E : EqSemD16 T) : Prop :=
  E.UnifOn (fun sc J₀ τ => ∀ a p, (a, p) ∈ J₀ → supp a ⊆ sc ∪ supp (τ a) ∪ supp p)

/-- An equality that has what `fix-unif` asks for every map has it for the maps that keep names. -/
theorem EqSemD16.Unif.unifN {E : EqSemD16 T} (hU : E.Unif) : E.UnifN :=
  fun hQ hJ hJ' hc hc' hτ hJJ _ hs hs' hle _ _ _ hsc hx hm =>
    hU hQ hJ hJ' hc hc' hτ hJJ trivial hs hs' hle hsc hx hm

/-- "Both sides are safe" has what the rule `det` asks: both sides are typed. -/
theorem EqSemD16.ofSafe_detSound (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (Es : EffSemD16 I) : (EqSemD16.ofSafe T hE hW1).DetSound Es :=
  fun hv _ _ _ _ _ _ h γ q hq D hD hqD =>
    ⟨(hv γ q hq D hD hqD).names hE hW1 hD hqD, (h γ q hq D hD hqD).2⟩

end Ref

end SSA
