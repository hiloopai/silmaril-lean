module

public import Silmaril.SSA.Krishnaswami.Conc.EqSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.TermPure.Thms
public import Silmaril.SSA.Krishnaswami.Conc.ValidTot.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.ValidTot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqUnif.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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
* `EqSem.Unif E`: what the rule `fix-unif` asks, on trees.  Two loops with bodies `c` and `c'` and
  a map `τ` from the entries of the first to those of the second; the invariant `J` of the first
  goes into the invariant `J'` of the second along `τ`; both bodies are safe from their
  invariants; and `c x ; (id + τ)` is equal to `c' (τ x)` at each part of `J`, for the
  postcondition of the loop or `J'`.  Then the loops are equal at each part of `J`.  The
  invariants and the postcondition are sets with the support of the bodies, read with the names of
  the part known.  It holds of "both sides are safe" (`EqSem.ofSafe_unif`) and of equality at a
  type (`EqSem.ofTEq_unif`, `Conc/EqTEqUnif.lean`).  For the equality of pools it is open.
* `CEqLab.fixUnif`: the rule `fix-unif`, of an equality with `EqSem.Unif`.

**`τ` may forget names.**  A pure term has `λ`, jumps and the `let`s of values, so its map of
exits can drop a part of the argument: `λx. let (a, b) = x; k(a)`.  `EqSem.Unif` asks nothing of
the names of `τ x`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- What the rule `det` asks of an equality of thread trees: a region that is valid and not
blocked is equal to a region that is valid in the total mode, deterministic and not blocked, if
their ghost choice is equal to the second. -/
def EqSemRev.DetSound (E : EqSemRev T) (Es : EffSem I) : Prop :=
  ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {r r' : CTm T Γ l .reg}
    {δ δ' : Fx},
    CValidRegRev L r P → CEffRegRev Es L r P δ → δ.has .nb →
    CValidRegTRev L r' P → CEffRegRev Es L r' P δ' → δ'.has .det → δ'.has .nb →
    CEqRegRev E L (CTm.choice r r') r' P → CEqRegRev E L r r' P

/-- What the rule `fix-unif` asks of an equality of thread trees.  `c` and `c'` are the bodies of
two loops, `τ` takes the entries of the first to those of the second, `J₀` and `J₀'` are their
invariants and `Q₀` is the postcondition of the loops; the three have the support of the bodies,
and are read with the names of the part known (`Machine.namesPost`). -/
def EqSemRev.Unif (E : EqSemRev T) : Prop :=
  ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q₀ : Set (Y × Part 𝔸 W T.Fml)} {J₀ : Set (X × Part 𝔸 W T.Fml)}
    {J₀' : Set (Z × Part 𝔸 W T.Fml)} {sc : Finset 𝔸}
    {c : X → T.Tr (Y ⊕ X)} {c' : Z → T.Tr (Y ⊕ Z)} {τ : X → Z},
    Supports (↑sc : Set 𝔸) Q₀ → Supports (↑sc : Set 𝔸) J₀ → Supports (↑sc : Set 𝔸) J₀' →
    FunSupports (↑sc : Set 𝔸) c → FunSupports (↑sc : Set 𝔸) c' → FunSupports (↑sc : Set 𝔸) τ →
    (∀ x p, (x, p) ∈ J₀ → (τ x, p) ∈ J₀') →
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

/-- "Both sides are safe" has what the rule `det` asks: both sides are typed. -/
theorem EqSemRev.ofSafe_detSound (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (Es : EffSem I) : (EqSemRev.ofSafe T hE hW1).DetSound Es :=
  fun hv _ _ _ _ _ _ h γ q hq D hD hqD =>
    ⟨(hv γ q hq D hD hqD).names hE hW1 hD hqD, (h γ q hq D hD hqD).2⟩

end Ref

end SSA
