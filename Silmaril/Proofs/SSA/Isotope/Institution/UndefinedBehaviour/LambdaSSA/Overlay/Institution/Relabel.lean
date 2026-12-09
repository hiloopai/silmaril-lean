module

public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Institution.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Observational.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.UB.Overlay.Institution.Proofs

open CategoryTheory
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.Institution.Observational (Model)
open Shape.Category.FiniteIteration.Syntax (Payload StatePrimitives StateReply rawModel)
open Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedEntry CodedModel observesOutcome)

universe u v k a s

section Syntax

variable {Φ : Type u} {Ψ : Type v} {Ω : Type k} {τ : Type a} [TypeFormers τ]
  [HasTy Φ τ] [HasTy Ψ τ] [HasTy Ω τ] {Γ L : List τ}

theorem map_id (r : Region Φ Γ L) (types : InstructionMap.PreservesTypes (τ := τ) (id : Φ → Φ)) :
    r.mapInstr id types = r := by
  induction r with
  | native r => exact congrArg Region.native (Subtype.ext (LambdaSSA.Region.mapInstr_id _))
  | ub => rfl
  | lsubst r k hr hk => simp [Region.mapInstr, hr, hk]
  | feedback r k hr hk => simp [Region.mapInstr, hr, hk]

theorem map_comp (f : Φ → Ψ) (g : Ψ → Ω) (r : Region Φ Γ L)
    (hf : InstructionMap.PreservesTypes (τ := τ) f) (hg : InstructionMap.PreservesTypes (τ := τ) g)
    (hgf : InstructionMap.PreservesTypes (τ := τ) (g ∘ f)) :
    (r.mapInstr f hf).mapInstr g hg = r.mapInstr (g ∘ f) hgf := by
  induction r with
  | native r => exact congrArg Region.native (Subtype.ext (LambdaSSA.Region.mapInstr_comp f g _))
  | ub => rfl
  | lsubst r k hr hk => simp [Region.mapInstr, hr, hk]
  | feedback r k hr hk => simp [Region.mapInstr, hr, hk]

theorem denote_map (f : Φ → Ψ) (typed : InstructionMap.PreservesTypes (τ := τ) f)
    (r : Region Φ Γ L) (M : Model.{v,k,s} Ψ Γ.length) (state : M.σ) :
    denote (r.mapInstr f typed) M state = denote r (M.relabelReduct f) state := by
  induction r with
  | native r => exact congrArg WithTop.some (nativeOutcomes_mapInstr f typed r M state)
  | ub => rfl
  | lsubst r k hr hk =>
    simp only [Region.mapInstr, denote, hr]
    congr 1
    funext i value mid
    exact hk i (extendModel M value) mid
  | feedback r k hr hk =>
    simp only [Region.mapInstr, denote]
    congr 1
    funext point
    cases point with
    | entry s => exact hr M s
    | block i value s => exact hk i (extendModel M value) s

end Syntax

variable {ε : Type} {P Q U : InstrSig Shape.Category.FiniteIteration.Syntax.Ty ε}

private def castHandler {A B C D : Shape.Category.FiniteIteration.Syntax.Ty} {σ : Type s}
    (input : C = A) (output : D = B) (h : Payload C → σ → StateReply D σ) :
    Payload A → σ → StateReply B σ :=
  fun a s => cast (congrArg (fun B => StateReply B σ) output) (h (cast (congrArg Payload input.symm) a) s)

private theorem casts_comp {A B C D E F : Shape.Category.FiniteIteration.Syntax.Ty} {σ : Type s}
    (i : C = A) (o : D = B) (i' : E = C) (o' : F = D)
    (h : Payload E → σ → StateReply F σ) :
    castHandler (i'.trans i) (o'.trans o) h = castHandler i o (castHandler i' o' h) := by
  cases i; cases o; cases i'; cases o'; rfl

theorem reduct_comp (f : P ⟶ Q) (g : Q ⟶ U) {A : Shape.Category.FiniteIteration.Syntax.Ty}
    (M : CodedModel.{0,s} U.Instr A) :
    reduct (f ≫ g) M = reduct f (reduct g M) := by
  unfold reduct
  congr 1
  funext op
  exact casts_comp (f.source op) (f.target op) (g.source (f.instr op)) (g.target (f.instr op)) _

private theorem cast_instr {A B C D : Shape.Category.FiniteIteration.Syntax.Ty} {σ : Type s}
    (i : C = A) (o : D = B) (h : Payload C → σ → StateReply D σ)
    (x y : Value Unit) (s t : σ) :
    (∃ typed : Shape.ValueTyped Shape.Category.FiniteIteration.Syntax.atomType x A,
      (castHandler i o h ⟨x, typed⟩ s).returns y t) =
    (∃ typed : Shape.ValueTyped Shape.Category.FiniteIteration.Syntax.atomType x C,
      (h ⟨x, typed⟩ s).returns y t) := by cases i; cases o; rfl

private theorem cast_fault {A B C D : Shape.Category.FiniteIteration.Syntax.Ty} {σ : Type s}
    (i : C = A) (o : D = B) (h : Payload C → σ → StateReply D σ)
    (x : Value Unit) (s t : σ) :
    (∃ typed : Shape.ValueTyped Shape.Category.FiniteIteration.Syntax.atomType x A,
      castHandler i o h ⟨x, typed⟩ s = .fault t) =
    (∃ typed : Shape.ValueTyped Shape.Category.FiniteIteration.Syntax.atomType x C,
      h ⟨x, typed⟩ s = .fault t) := by cases i; cases o; rfl

private theorem cast_div {A B C D : Shape.Category.FiniteIteration.Syntax.Ty} {σ : Type s}
    (i : C = A) (o : D = B) (h : Payload C → σ → StateReply D σ)
    (x : Value Unit) (s : σ) :
    (∃ typed : Shape.ValueTyped Shape.Category.FiniteIteration.Syntax.atomType x A,
      castHandler i o h ⟨x, typed⟩ s = .diverge) =
    (∃ typed : Shape.ValueTyped Shape.Category.FiniteIteration.Syntax.atomType x C,
      h ⟨x, typed⟩ s = .diverge) := by cases i; cases o; rfl

private abbrev Relations (Op : Type) (σ : Type s) :=
  (Op → Value Unit → σ → Value Unit → σ → Prop) ×
    (Op → Value Unit → σ → σ → Prop) × (Op → Value Unit → σ → Prop)

private theorem graph_reduct (f : P ⟶ Q) {σ : Type s} (h : StatePrimitives Q.Instr σ)
    {n : Nat} (bound : Fin n → Value Unit) :
    let source := rawModel (reductHandler f h) bound
    let target := (rawModel h bound).relabelReduct f.instr
    ((source.instr, source.faults, source.prim) : Relations P.Instr σ) =
      (target.instr, target.faults, target.prim) := by
  apply Prod.ext
  · funext op x s y t
    exact cast_instr (f.source op) (f.target op) (h (f.instr op)) x y s t
  · apply Prod.ext
    · funext op x s t
      exact cast_fault (f.source op) (f.target op) (h (f.instr op)) x s t
    · funext op x s
      exact cast_div (f.source op) (f.target op) (h (f.instr op)) x s

theorem raw_reduct (f : P ⟶ Q) {σ : Type s} (h : StatePrimitives Q.Instr σ)
    {n : Nat} (bound : Fin n → Value Unit) :
    rawModel (reductHandler f h) bound = (rawModel h bound).relabelReduct f.instr :=
  congrArg (fun (g : Relations P.Instr σ) => Model.mk Unit σ g.1 g.2.1 g.2.2 bound)
    (graph_reduct f h bound)

theorem satisfaction (f : P ⟶ Q) {A : Shape.Category.FiniteIteration.Syntax.Ty}
    {L : List Shape.Category.FiniteIteration.Syntax.Ty} (M : CodedModel.{0,s} Q.Instr A)
    (e : CodedEntry P.Instr A L) :
    M.observations (mapEntry f e) = (reduct f M).observations e := by
  apply Set.ext
  rintro ⟨state, out⟩
  change observesOutcome (denote (e.region.mapInstr f.instr (preservesTypes f)) (M.atEntry (mapEntry f e)) state) out ↔
    observesOutcome (denote e.region ((reduct f M).atEntry e) state) out
  refine (congrArg (fun behaviour => observesOutcome behaviour out)
    (denote_map f.instr (preservesTypes f) e.region (M.atEntry (mapEntry f e)) state)).to_iff.trans ?_
  cases M with
  | mk σ a h =>
    let bound := fun i => (Shape.Category.FiniteIteration.Syntax.emptyBindings.push (e.decode a) i).val
    exact (congrArg (fun (g : Relations P.Instr σ) =>
      observesOutcome (denote e.region (Model.mk Unit σ g.1 g.2.1 g.2.2 bound) state) out)
        (graph_reduct f h bound).symm).to_iff

end Silmaril.Isotope.LambdaSSA.UB.Overlay.Institution.Proofs
