module

public import Silmaril.SSA.BasePreservation.AddressTest.Thms

/-!
# Argument names in Neel Krishnaswami's base label calculus

New proofs for *ssa-v2* §4.11 and theory §1.9.
See `NOTICES/KrishnaswamiSSA` for the author and pinned release.
-/

@[expose] public noncomputable section
namespace SSA.LabelHandoffs
open Ref Nom SSA.Std BaseStructure BasePreservation.Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy} {A : sig.Ty}

/-- An equivariant choice of a finite set of names at each environment. -/
structure Names (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) where
  get : (model N).env Γ → Finset N
  map : ∀ (π : FinPerm N) γ, get (π • γ) = (get γ).map π.toEmbedding

namespace Names

def wk (D : Names N Γ) : Names N (A :: Γ) :=
  ⟨fun δ => D.get δ.1, fun π δ => D.map π δ.1⟩

/-- Names carried by the last argument. -/
def arg : Names N (A :: Γ) :=
  ⟨fun δ => supp δ.2, fun π δ => supp_smul π δ.2⟩

/-- A pure test. No constraint on the owned heap. -/
def carried (D : Names N Γ) : Assn (model N) (A :: Γ) :=
  .pure (fun δ => D.get δ.1 ⊆ supp δ.2) fun π δ h => by
    change D.get (π • δ.1) ⊆ supp (π • δ.2)
    rw [D.map, supp_smul]
    exact Finset.map_subset_map.mpr h

/-- Restrict each arrow to arguments carrying these names. -/
def inputs (D : Names N Γ) : {k : sig.LTy} → LTyR (model N) Γ k → LTyR (model N) Γ k
  | _, .arr B P φ => .arr B (P.and D.carried) φ
  | _, .prod L M => .prod (D.inputs L) (D.inputs M)
  | _, .top => .top

/-- At an internal handoff the next handler must get the names.
At a final exit it need not get them. -/
def outputs (D : Names N Γ) (keep : Bool) (L : LTyR (model N) Γ l) :=
  if keep then D.inputs L else L

/-- Every name newly exposed by the substitution is tracked. -/
def Covers (D : Names N Δ) (σ : Subst Γ Δ) : Prop :=
  ∀ δ, supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ) ∪ D.get δ

end Names

/-- These rules use or discharge another handler. For a uniform
inference, require forwarding at all its premises. -/
def internal : Rule → Bool
  | .sletLab | .congSletLab | .fix | .fixTotal | .congFix | .fixUnique | .fixSim => true
  | _ => false

/-- A derivation annotated at argument handoffs. A `true` annotation
passes the argument's names on to the stoup. At a terminal lambda
(`false`) use any original region proof. No restriction on which
rules occur in the region. -/
inductive Flow : Bool → Site.J N → Prop
  | lam {A : sig.Ty} {b m L r P φ} : Proven (.reg m (Names.arg.outputs b L.wk) r P φ) →
      Flow b (.lab m L (.lam r) (.arr A P φ))
  | congLam {A : sig.Ty} {b L r s P φ} : Proven (.eqReg (Names.arg.outputs b L.wk) r s P) →
      Flow b (.eqLab L (.lam r) (.lam s) (.arr A P φ))
  | lab {b X c m L t M} : (internal c = true → b = true) →
      Step (specs N) (HeapTypicality.effects N) X c (.lab m L t M) →
      (∀ i, X i → Flow b i) → Flow b (.lab m L t M)
  | eqLab {b X c L t u M} : (internal c = true → b = true) →
      Step (specs N) (HeapTypicality.effects N) X c (.eqLab L t u M) →
      (∀ i, X i → Flow b i) → Flow b (.eqLab L t u M)
  | done {j} : Flow true j → Flow false j
  | slet {b m L K M t s} : Flow b (.lab m L t K) → Flow true (.lab m K s M) →
      Flow b (.lab m L (.slet t s) M)
  | bind {b L K M t u r s} : Flow b (.eqLab L t u K) → Flow true (.eqLab K r s M) →
      Flow b (.eqLab L (.slet t r) (.slet u s) M)
  | fix {b L K M t s} : Flow b (.lab .part L t K) → Flow true (.lab .part (.prod K M) s M) →
      Flow b (.lab .part L (.fix t s) M)
  | loop {b L K M t u r s} : Flow b (.eqLab L t u K) → Flow true (.eqLab (.prod K M) r s M) →
      Flow b (.eqLab L (.fix t r) (.fix u s) M)
  | recheck {L K M t u} : Flow true (.lab .part L t (M.set .none)) →
      Flow true (.lab .part L u (M.set .none)) → Flow false (.eqLab K t u M) →
      Flow true (.eqLab L t u M)

end SSA.LabelHandoffs
