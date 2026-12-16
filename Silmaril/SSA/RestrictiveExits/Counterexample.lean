module

public import Silmaril.SSA.RestrictiveExits.Formula
public import Silmaril.SSA.DeterministicRule.Defs
import Silmaril.SSA.Krishnaswami.Conc.SameTree.Thms
import Silmaril.Proofs.SSA.RestrictiveExits.Endpoints
import Silmaril.Proofs.SSA.RestrictiveExits.Formula

/-!
# Two full typings do not imply S8 in Neel Krishnaswami's threaded calculus

New counterexample for the unmodified rules at the revision in
`NOTICES/KrishnaswamiSSA`. The calculation uses stoup β inside one action.
See `docs/projects/compilers/ssa-restrictive-exits.md`.
-/

public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Witness

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom
open scoped ProdAlg _root_.SSA.Conservativity.Uniformity
open ConcurrentSyntax (BasicEq)
open Conservativity (equation Typed)

variable (T : ThrModel model)

/-- Krishnaswami's three effect predicates. The read promises all three. -/
def effects : CEffAlg T := Proofs.effects T

theorem machine :
    model.mach.Equivariant ∧ model.mach.NoInvent ∧
    (∀ a, model.mach.LocalAct a) ∧ NomSepAlg.W1 ℕ State ∧ NomSepAlg.W2 ℕ State :=
  Proofs.machine

theorem valid (f : Action) : (specs.sp f).Valid (specs.fresh f) := Proofs.valid f

theorem read_only : model.ReadOnly .read := Proofs.read_only

theorem read_det : model.Deterministic .read := Proofs.read_det

theorem locks_precise {F : Type} [Nominal ℕ F] (p : Part ℕ State F) :
    LocksPrecise (threads F).sem p :=
  fun _ _ _ _ _ _ h k _ _ => h.trans k.symm

theorem inhabited : ∃ w, w ∈ (input T).sat () := Proofs.inhabited T

theorem calculation : BasicEq direct bound := Proofs.calculation

theorem unrefined : LEqv direct bound := ConcurrentSyntax.basic_leqv calculation

/-- Even the two threaded denotation trees coincide before running the machine. -/
theorem same_tree (γ : model.env []) : (direct.emb T).den γ = (bound.emb T).den γ := by
  exact congrArg (Tree.bind _) (funext fun a => (CTm.den_slet_stoup (branch.emb T) (γ, a)).symm)

/-- Both typings use the unit effect and neither needs equality-based effects. -/
theorem both_on :
    CDerOn specs (effects T) (noAx T) CRule.NoEqEffect
      (.reg .part (tight T) (direct.emb T) (input T) (effects T).one) ∧
    CDerOn specs (effects T) (noAx T) CRule.NoEqEffect
      (.reg .part (tight T) (bound.emb T) (input T) (effects T).one) :=
  Proofs.both T

theorem both :
    Typed specs (effects T) (noAx T) (tight T) direct (input T) ∧
    Typed specs (effects T) (noAx T) (tight T) bound (input T) :=
  ⟨⟨_, (both_on T).1.toCDer⟩, ⟨_, (both_on T).2.toCDer⟩⟩

/-- Changing only the exit assertion suffices to derive the equation. -/
theorem wide_eq (b : Bool) :
    CDer specs (effects T) (noAx T) (.eqReg b (wide T) (direct.emb T) (bound.emb T) (input T)) :=
  Proofs.wide_eq T

/-- Inner separation for every thread model over this machine and every effect algebra. -/
theorem separate_inner (E : CEffAlg T) :
    ¬ CDer specs E (noAx T) (.eqReg false (tight T) (direct.emb T) (bound.emb T) (input T)) :=
  Proofs.separate T E (.inl rfl)

theorem formulas_inhabited : Nonempty outer.Fml := ⟨⟨(0, 1), by decide⟩⟩

/-- No formula family over an inhabited value context in the outer witness. -/
theorem no_family {Γ : Ctx sig} (γ : model.env Γ) : IsEmpty (FmlIn outer Γ) :=
  ⟨fun P => Proofs.no_formula P γ⟩

/-- Both flags fail in a single model with inhabited formulas. -/
theorem separate (b : Bool) (E : CEffAlg outer) :
    ¬ CDer specs E (noAx outer)
      (.eqReg b (tight outer) (direct.emb outer) (bound.emb outer) (input outer)) :=
  Proofs.separate outer E (.inr Proofs.no_formula)

/-- The conclusions persist when determinism is available at *every* premise. -/
theorem separate_inner_det (E : CEffAlg T) :
    ¬ DeterministicRule.Der specs E (noAx T)
      (.eqReg false (tight T) (direct.emb T) (bound.emb T) (input T)) :=
  Proofs.separate_det T E (.inl rfl)

theorem separate_det (b : Bool) (E : CEffAlg outer) :
    ¬ DeterministicRule.Der specs E (noAx outer)
      (.eqReg b (tight outer) (direct.emb outer) (bound.emb outer) (input outer)) :=
  Proofs.separate_det outer E (.inr Proofs.no_formula)

/-- Negation of two-sided S8 even restricted to closed regions, without uniformity. -/
theorem not_lifting (b : Bool) :
    ¬ (∀ r s : Reg sig [] ret, BasicEq r s →
      Typed specs (effects outer) (noAx outer) (tight outer) r (input outer) →
      Typed specs (effects outer) (noAx outer) (tight outer) s (input outer) →
      CEq specs (effects outer) (noAx outer) b (equation (tight outer) r s (input outer))) :=
  fun liftAll => separate b _ (liftAll direct bound calculation (both outer).1 (both outer).2)

/-- Neither endpoint passes the earlier sufficient precondition test, at any ghost sort. -/
theorem neither_admitted (B : sig.Ty) :
    ¬ Admits specs B (tight T) (direct.emb T) (input T) ∧
    ¬ Admits specs B (tight T) (bound.emb T) (input T) := by
  have h := fun d : Admits specs B (tight T) (direct.emb T) (input T) =>
    separate_inner T (effects T) (lift calculation d)
  exact ⟨h, fun k => h ((admits_iff calculation).mpr k)⟩

/-- No derivation of either typing, even with a different grade, can avoid the invariant rule. -/
theorem requires_inv {E : CEffAlg T} {R : CRule → Prop} {μ : Mode}
    (h : TypedOn specs E (noAx T) R μ (tight T) direct (input T) ∨
         TypedOn specs E (noAx T) R μ (tight T) bound (input T)) : R .roInv := by
  by_contra no
  exact h.elim (fun d => (neither_admitted T _).1 (without_inv no d).choose_spec)
    (fun d => (neither_admitted T _).2 (without_inv no d).choose_spec)

end Silmaril.SSA.RestrictiveExits.Witness
