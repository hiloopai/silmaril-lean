module

public import Silmaril.SSA.Krishnaswami.Conc.Ex.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDTotLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDTotNames.Thms
public import Silmaril.SSA.Krishnaswami.Ref.RulesTotal.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ValidTot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Validity in the total mode, and the structural rules (notes/concurrent/model.md 5.12)

The typing judgements in the total mode, with the effects left out.  A region of type `P` is
safe in the least relation (`SafeDTot`), with every part of `P`, at each level and lockset that the
obligation token of the part allows, knowing the names of the environment and of the part.  So
no run is infinite, no step is without an outcome, and the levels are respected.

* `postT L γ o O`: the postcondition of a region whose part has the obligation token `o`, entered
  with the lockset `O`.  At the exit `x` with the part `p` and the lockset `O'` it asks `(p, o[O'])` to
  be in `L @ x`, and `O' = O` if there is no token.
* `SafeAtT L γ D c q m O`, `CValidRegT L r P`, `CValidLabT L t M`.
* `CValidRegT.forget`, `CValidLabT.forget`: forget-↓.
* `SafeAtT.names`, `SafeAtT.bind`, `SafeAtT.frame`, `SafeAtT.narrow`.
* One lemma for each typing rule that needs no property of an action, of a ghost step or of a
  thread node: stoup-var, &-elim, &-intro, ⊤-intro, ⇒-intro, fix↓ (`CValidLabT.fix`), stoup-let,
  sub, narrow, meet, frame, ∃; jump, let, let-pair, case, abort, conseq, ∨, ⊥, ∃.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

/-- The postcondition of a region whose part has the obligation token `o`, entered with the
lockset `O`: at an exit with the lockset `O'` the part, with the token at `O'`, is in the assertion
of the exit; a thread with no token has not changed its lockset. -/
def postT {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (o : Obs) (O : Finset ℕ)
    (O' : Finset ℕ) : Set (I.lab l × Part 𝔸 W T.Fml) :=
  {y | ((y.2, o.set O') : LPart 𝔸 W T.Fml) ∈ L.at γ y.1 ∧ (o = Obs.none → O' = O)}

/-- The tree `c` is safe with no infinite run with the part `q` of the calculus, knowing `D`, at
the level `m` and with the lockset `O`, for the postcondition of `L` and the empty postcondition of
`stop`. -/
def SafeAtT {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (D : Finset 𝔸) (c : T.Tr (I.lab l))
    (q : LPart 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ) : Prop :=
  I.Mt.SafeDTot True T.sem T.lvl (fun O' _ => postT L γ q.2 O O') (fun _ _ => ∅) D c q.1 m O

/-- `Γ | k : L ⊨↓ r : P`, with the effect left out.  The names known have those of the environment
and of the part; the level and the lockset are any that the token of the part allows. -/
def CValidRegT {l : S.LTy} (L : LTyR T.parts Γ l) (r : CTm T Γ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O → SafeAtT L γ D (r.den γ) q m O

/-- `Γ | k : L ⊨↓ t : M`, with the effects left out. -/
def CValidLabT {l k : S.LTy} (L : LTyR T.parts Γ l) (t : CTm T Γ l (.lab k))
    (M : LTyR T.parts Γ k) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
    supp q.1 ⊆ D → ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O →
      SafeAtT L γ D (t.den γ e) q m O

end Ref

end SSA
