module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relational.Defs
public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Separation
public import Silmaril.SSA.IndexedLambdaSSA.Institution.Signatures
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.Relational.Transport

/-! # Equations of finite successful λSSA outcomes over primitive relations -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relational

open CategoryTheory Silmaril.Logic.Institution Silmaril.Isotope Semantics
open Isotope.Institution (InstrSig)
open Isotope.Institution.Acyclic
open Isotope.Institution.Relational (Model)
open Isotope.SSA.FiniteSum (append)

universe v

section Control

variable {τ : Type} {D : τ → Type v} {n k : Nat} {β : BoundCtx τ n} {L : Fin k → τ}

@[simp] theorem jump_at (i : Fin k) (x : BoundEnv D β → D (L i) → Prop)
    (ρ : BoundEnv D β) (y : D (L i)) : jump i x ρ ⟨i, y⟩ ↔ x ρ y := by
  simp [jump]

theorem jump_injective (i : Fin k) : Function.Injective (jump (D := D) (β := β) (L := L) i) := by
  intro x y h
  funext ρ z
  simpa only [jump_at] using congrFun (congrFun h ρ) ⟨i, z⟩

/-- With no internal labels only the entry is run. -/
theorem loop_zero (R : Fin 0 → τ) (e : Flow D β (append R L))
    (b : ∀ i, Flow D (.snoc β (R i)) (append R L)) (ρ : BoundEnv D β) (z : Output D L) :
    loop R e b ρ z ↔ e ρ (route D R L (.inl z)) :=
  ⟨fun h => h.elim id (fun ⟨s, _⟩ => s.1.elim0), Or.inl⟩

/-- At this input, if neither the entry nor any block can leave the CFG,
it has no finite successful path. -/
theorem loop_no_return {c : Nat} (R : Fin c → τ) (e : Flow D β (append R L))
    (b : ∀ i, Flow D (.snoc β (R i)) (append R L)) (ρ : BoundEnv D β)
    (he : ∀ z, ¬ e ρ (route D R L (.inl z)))
    (hb : ∀ i v z, ¬ b i (ρ.snoc v) (route D R L (.inl z))) (z : Output D L) :
    ¬ loop R e b ρ z := by
  rintro (h | ⟨s, _, h⟩)
  · exact he z h
  · exact Relation.Iterates.not_of_no_return (fun (x : Output D R) y => hb x.1 x.2 y) h

end Control

variable {τ ε : Type} [TypeFormers τ] {P Q : InstrSig τ ε}
  {D : τ → Type v} [ProductModel D] [UnitModel D] [CoproductModel D]
  {n k c : Nat} {β : BoundCtx τ n} {L : Fin k → τ} {A B : τ} (M : Model D P)

@[simp] theorem returns_br (i : Fin k) (a : Argument P β (L i)) :
    returns M (Binary.br i a) = jump i (operand M a) := rfl

@[simp] theorem returns_let₁ (a : Argument P β A) (b : Binary P (.snoc β A) L) :
    returns M (Binary.let₁ a b) = bind (operand M a) (returns M b) := rfl

@[simp] theorem returns_let₂ (a : Argument P β (product A B)) (b : Binary P (.snoc (.snoc β A) B) L) :
    returns M (Binary.let₂ a b) = unpack (operand M a) (returns M b) := rfl

@[simp] theorem returns_case (a : Argument P β (coprod A B))
    (l : Binary P (.snoc β A) L) (r : Binary P (.snoc β B) L) :
    returns M (Binary.case a l r) = branch (operand M a) (returns M l) (returns M r) := rfl

@[simp] theorem returns_cfg (R : Fin c → τ) (e : Binary P β (append R L))
    (b : ∀ i, Binary P (.snoc β (R i)) (append R L)) :
    returns M (Binary.cfg R e b) = loop R (returns M e) (fun i => returns M (b i)) := rfl

/-- Equality of relations in all environments and at all ordered exits. -/
theorem returns_reduct (g : P ⟶ Q) (N : Model D Q) (a : Binary P β L) :
    returns N (a.map g) = returns (N.reduct g) a :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.Relational.returns_reduct g N a

/-- Every successful outcome survives enlarging the primitive relations. -/
theorem returns_mono {M N : Model D P} (f : M ⟶ N) (a : Binary P β L) :
    ∀ ρ z, returns M a ρ z → returns N a ρ z :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.Relational.returns_mono f a

variable (D)

def classic : ClassicInstitution (InstrSig τ ε) where
  Sen := sentences
  Mod := modelFunctor (Isotope.Institution.Relational.LetCase.institution D (Ctx.nil : Ctx Empty τ))
  Sat _ N e := returns N e.2.1 = returns N e.2.2
  satisfaction g N e :=
    iff_of_eq (congrArg₂ Eq (returns_reduct g N e.2.1) (returns_reduct g N e.2.2))

def binary : InstrSig τ ε ⥤ Room := (classic D).toRoomFunctor

variable (p : Profile) {i : Native.NativeIndex τ}

def indexed : InstrSig τ ε ⥤ Room := Institution.present (binary D) (equations p)

def iso : indexed (ε := ε) D p ≅ binary D := Institution.toBinary (binary D) (equations p)

theorem map_equate (g : P ⟶ Q) (a b : Side p P i) :
    ((indexed D p).map g).sen (equate a b) = equate (map g a) (map g b) :=
  (equations p Q).injective (Institution.map_expand (binary D) (equations p) g _)

theorem model_reduct (g : P ⟶ Q) : ((indexed D p).map g).mod = Model.reductFunctor D g := rfl

theorem sat (M : Model D P) (a b : Side p P i) :
    ((indexed D p).obj P).Sat M (equate a b) ↔
      ∀ ρ z, returns M a.native ρ z ↔ returns M b.native ρ z :=
  ⟨fun h ρ z => iff_of_eq (congrFun (congrFun h ρ) z),
    fun h => funext fun ρ => funext fun z => propext (h ρ z)⟩

/-- Agreement in the structural syntax model suffices for every relation model. -/
theorem sat_of_initial (M : Model D P) (a b : Side p P i)
    (h : ((Structural.indexed p).obj P).Sat (Structural.initial P) (equate a b)) :
    ((indexed D p).obj P).Sat M (equate a b) :=
  congrArg (returns M) ((Structural.sat_initial p a b).mp h)

/-- No successful exit can be observed when the exit family is empty. -/
theorem sat_no_exits (M : Model D P) (a b : Side p P i) (h : i.labels = 0) :
    ((indexed D p).obj P).Sat M (equate a b) :=
  (sat D p M a b).mpr (fun _ z => (Fin.cast h z.1).elim0)

/-- The direct return bypasses the dead block at every parameter type. -/
theorem returns_deadBlock (M : Model D P) (A : τ) (ρ : BoundEnv D (DeadBlock.index τ).ctx)
    (z : Output D (DeadBlock.index τ).exits) : returns M (DeadBlock.witness P A) ρ z := by
  rcases z with ⟨i, x⟩
  cases Fin.eq_zero i
  exact .inl ⟨x, (UnitModel.unitEquiv (D := D)).injective (Subsingleton.elim _ _), rfl⟩

theorem sat_deadBlock (M : Model D P) (A B : τ) :
    ((indexed D p).obj P).Sat M (equate (DeadBlock.quoted P p A) (DeadBlock.quoted P p B)) :=
  (sat D p M _ _).mpr fun ρ z => iff_of_true (returns_deadBlock D M A ρ z) (returns_deadBlock D M B ρ z)

def compare {α : Type} (p q : Profile) (V : Ty α → Type v)
    [ProductModel V] [UnitModel V] [CoproductModel V] :
    Signatures.reindex p (indexed V p) ≅
      ((Signatures.equivalence p α ε).trans (Signatures.equivalence q α ε).symm).functor ⋙
        Signatures.reindex q (indexed V q) :=
  Signatures.compare p q (iso V p ≪≫ (iso V q).symm)

end Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relational
