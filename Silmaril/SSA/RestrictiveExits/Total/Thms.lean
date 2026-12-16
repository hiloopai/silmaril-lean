module

public import Silmaril.SSA.RestrictiveExits.Total.Defs
import Silmaril.SSA.Krishnaswami.Conc.SameTree.Thms
import Silmaril.Proofs.SSA.RestrictiveExits.Total.Grades
import Silmaril.Proofs.SSA.RestrictiveExits.Total.Effects

/-!
# Threaded S8 fails even with two total typings

New separation result for Neel Krishnaswami's pinned rules.
See NOTICES/KrishnaswamiSSA and docs/projects/compilers/ssa-total-exits.md.
-/

public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Total

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom
open Witness (sig Action)
open scoped ProdAlg _root_.SSA.Conservativity.Uniformity
open ConcurrentSyntax (BasicEq)
variable (T : ThrModel model)

/-- The three-predicate grade algebra, with a unit grade for the read. -/
def effects : CEffAlg T := Proofs.effects T

theorem readGrade_one : readGrade (effects T) = (effects T).one := by exact id rfl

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

theorem formulas_inhabited : Nonempty outer.Fml := Witness.formulas_inhabited

theorem no_family {Γ : Ctx sig} (γ : model.env Γ) : IsEmpty (FmlIn outer Γ) :=
  ⟨fun P => Proofs.no_formula P γ⟩

/-- Every key supplies an input part. The exit requires the same class of parts. -/
theorem at_atom (i : Set ℕ) : ∃ w ∈ (input T).sat (), w.1.1 = State.atom i :=
  Proofs.at_atom i

theorem calculation : BasicEq direct bound := Proofs.calculation

theorem unrefined : LEqv direct bound := ConcurrentSyntax.basic_leqv calculation

theorem same_tree (γ : model.env []) : (direct.emb T).den γ = (bound.emb T).den γ :=
  congrArg (Tree.bind _) (funext fun a => (CTm.den_slet_stoup (jump.emb T) (γ, a)).symm)

/-- No equality-based effect transfer is needed. Both effects are the read grade. -/
theorem both_on (E : CEffAlg T) (ro : E.pred .ro (readGrade E)) :
    CDerOn specs E (noAx T) CRule.NoEqEffect
      (.reg .tot (tight T) (direct.emb T) (input T) (readGrade E)) ∧
    CDerOn specs E (noAx T) CRule.NoEqEffect
      (.reg .tot (tight T) (bound.emb T) (input T) (readGrade E)) :=
  Proofs.both T E ro

theorem both_total :
    CDer specs (effects T) (noAx T) (.reg .tot (tight T) (direct.emb T) (input T) (effects T).one) ∧
    CDer specs (effects T) (noAx T) (.reg .tot (tight T) (bound.emb T) (input T) (effects T).one) := by
  have h := both_on T (effects T) trivial
  exact ⟨h.1.toCDer, h.2.toCDer⟩

/-- Widening only the exit makes the conversion derivable, with no grade condition. -/
theorem wide_eq (b : Bool) (E : CEffAlg T) :
    CDer specs E (noAx T) (.eqReg b (wide T) (direct.emb T) (bound.emb T) (input T)) :=
  Proofs.wide_eq T E

/-- Both thread-law flags fail, for every effect algebra in the witness model. -/
theorem separate (b : Bool) (E : CEffAlg outer) :
    ¬ CDer specs E (noAx outer) (.eqReg b (tight outer) (direct.emb outer) (bound.emb outer) (input outer)) :=
  Proofs.separate b E

theorem separate_det (b : Bool) (E : CEffAlg outer) :
    ¬ DeterministicRule.Der specs E (noAx outer)
      (.eqReg b (tight outer) (direct.emb outer) (bound.emb outer) (input outer)) :=
  Proofs.separate_det b E

/-- Even the implication for closed regions with the same total grade fails. -/
theorem not_lifting (b : Bool) :
    ¬ (∀ r s : Reg sig [] ret, LEqv r s →
      CDer specs (effects outer) (noAx outer) (.reg .tot (tight outer) (r.emb outer) (input outer) (effects outer).one) →
      CDer specs (effects outer) (noAx outer) (.reg .tot (tight outer) (s.emb outer) (input outer) (effects outer).one) →
      CDer specs (effects outer) (noAx outer) (.eqReg b (tight outer) (r.emb outer) (s.emb outer) (input outer))) :=
  fun h => separate b _ (h direct bound unrefined (both_total outer).1 (both_total outer).2)

/-- Failure even without uniformity, for any algebra promising a read-only read. -/
theorem not_lifting_basic (b : Bool) (E : CEffAlg outer) (ro : E.pred .ro (readGrade E)) :
    ¬ (∀ r s : Reg sig [] ret, BasicEq r s →
      CDer specs E (noAx outer) (.reg .tot (tight outer) (r.emb outer) (input outer) (readGrade E)) →
      CDer specs E (noAx outer) (.reg .tot (tight outer) (s.emb outer) (input outer) (readGrade E)) →
      CDer specs E (noAx outer) (.eqReg b (tight outer) (r.emb outer) (s.emb outer) (input outer))) := by
  obtain ⟨h, k⟩ := both_on outer E ro
  exact fun all => separate b E (all direct bound calculation h.toCDer k.toCDer)

theorem neither_admitted (B : sig.Ty) :
    ¬ Admits specs B (tight outer) (direct.emb outer) (input outer) ∧
    ¬ Admits specs B (tight outer) (bound.emb outer) (input outer) := by
  have h := fun d : Admits specs B (tight outer) (direct.emb outer) (input outer) =>
    separate false (effects outer) (lift calculation d)
  exact ⟨h, fun k => h ((admits_iff calculation).mpr k)⟩

/-- Even allowing equality-based transfer, either typing requires roInv. -/
theorem requires_inv {E : CEffAlg outer} {R : CRule → Prop} {μ : Mode}
    (h : TypedOn specs E (noAx outer) R μ (tight outer) direct (input outer) ∨
         TypedOn specs E (noAx outer) R μ (tight outer) bound (input outer)) : R .roInv := by
  by_contra no
  exact h.elim (fun d => (neither_admitted _).1 (without_inv no d).choose_spec)
    (fun d => (neither_admitted _).2 (without_inv no d).choose_spec)

/-- With transfer disabled, even one partial typing requires a read-only grade. -/
theorem necessary {E : CEffAlg outer} {μ : Mode}
    (h : TypedOn specs E (noAx outer) CRule.NoEqEffect μ (tight outer) direct (input outer) ∨
         TypedOn specs E (noAx outer) CRule.NoEqEffect μ (tight outer) bound (input outer)) :
    E.pred .ro (readGrade E) :=
  Proofs.necessary h

theorem both_iff (E : CEffAlg outer) :
    (TypedOn specs E (noAx outer) CRule.NoEqEffect .tot (tight outer) direct (input outer) ∧
     TypedOn specs E (noAx outer) CRule.NoEqEffect .tot (tight outer) bound (input outer)) ↔
    E.pred .ro (readGrade E) :=
  ⟨fun h => necessary (.inl h.1),
    fun ro => ⟨⟨_, (both_on outer E ro).1⟩, ⟨_, (both_on outer E ro).2⟩⟩⟩

/-- The counterexample also refutes lifting for labels. -/
theorem block_eq : BasicEq (block direct) (block bound) := Proofs.block_eq

theorem blocks (E : CEffAlg T) (ro : E.pred .ro (readGrade E)) :
    CDer specs E (noAx T)
      (.lab .tot (tight T) ((block direct).emb T) (entry T (E.fx (readGrade E)))) ∧
    CDer specs E (noAx T)
      (.lab .tot (tight T) ((block bound).emb T) (entry T (E.fx (readGrade E)))) :=
  Proofs.blocks T E ro

theorem separate_lab (b : Bool) (E : CEffAlg outer) (φ : Fx) :
    ¬ CDer specs E (noAx outer)
      (.eqLab b (tight outer) ((block direct).emb outer) ((block bound).emb outer) (entry outer φ)) :=
  Proofs.separate_lab b E φ

end Silmaril.SSA.RestrictiveExits.Total
