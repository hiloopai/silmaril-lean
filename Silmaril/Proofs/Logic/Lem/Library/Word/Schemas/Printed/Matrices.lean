module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Defs

/-! # Quantification and equality in the native Word matrices -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Proofs
open Core Elaboration
variable {w : World} (e : Exports w) {n m : Nat} {Γ : Ctx n m}

variable (δ : TyEnv n) (ρ : @Env _ _ w.types δ Γ)

theorem forall_iff (a : Ty n) (u : Term F (Γ.push a) .bool) :
    letI := w.types
    ev e δ ρ (all a u) = true ↔ ∀ x, ev e δ (ρ.push x) u = true := by
  let _ := w.types
  exact Sugar.eval_all δ ρ e.Q (fun x => ev e δ (ρ.push x) u)

theorem eq_iff (a : Ty n) (u v : Term F Γ a) :
    ev e δ ρ (eq a u v) = true ↔ ev e δ ρ u = ev e δ ρ v :=
  HOL4.FromLem.Basic.structural_true e.eq.property.1 e.eq.property.2 δ ρ (ev e δ ρ u) (ev e δ ρ v)

theorem closed (u : Closed F .bool) :
    u.close.holds (M e) ↔ ev e Fin.elim0 (fun i => i.elim0) u = true := by
  change (∀ (δ : TyEnv 0) ρ, ev e δ ρ u = true) ↔ _
  refine ⟨fun h => h _ _, fun h δ ρ => ?_⟩
  cases Subsingleton.elim δ Fin.elim0
  cases (show ρ = (fun i => i.elim0) from funext fun i => i.elim0)
  exact h

theorem integer_iff : integer.close.holds (M e) ↔ (functions e).law .integer := by
  rw [closed, integer, forall_iff]
  refine forall_congr' fun x => ?_
  erw [eq_iff]
  rfl

theorem unbounded_iff : unbounded.close.holds (M e) ↔ (functions e).law .unbounded := by
  rw [closed, unbounded, forall_iff]
  refine forall_congr' fun x => ?_
  erw [eq_iff]
  rfl

theorem length_iff : length.close.holds (M e) ↔ (functions e).law .length := by
  rw [closed, length, forall_iff]
  refine forall_congr' fun k => ?_
  erw [forall_iff]
  refine forall_congr' fun x => ?_
  erw [eq_iff]
  rfl

theorem hol_iff : (packed false).close.holds (M e) ↔ (functions e).law .nothing := by
  rw [closed, packed, forall_iff]
  refine forall_congr' fun xs => ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [eq_iff]; rfl

theorem nil_eval : ev e δ ρ (atType .nil .bool) = ([] : List Bool) := by
  let _ := w.types
  change ((Lists.nil .bool).map w.lists).eval w.runtime δ ρ = _
  rw [Term.eval_map, w.listsLaw e.on, Lists.eval_nil]; rfl

theorem isa_iff : (packed true).close.holds (M e) ↔ NoneLaw e w.runtime := by
  rw [closed, packed, forall_iff]
  refine forall_congr' fun xs => ?_
  simp only [↓reduceIte]
  erw [eq_iff]
  refine Bool.eq_iff_iff.trans ?_
  erw [eq_iff, eq_iff, nil_eval]; rfl

theorem same_eq (isa : Bool) (δ : TyEnv 1) (ρ : @Env _ _ w.types δ ctx) :
    ev e δ ρ (same isa) = (· == (show Bool from ρ 2)) := by
  let _ := w.types
  funext t
  apply Bool.eq_iff_iff.mpr
  have h := HOL4.FromLem.Basic.structural_true (a := .bool) e.eq.property.1 e.eq.property.2 δ ρ (ρ 2) t
  cases isa <;> exact h.trans (eq_comm.trans (beq_iff_eq (α := Bool)).symm)

theorem pair_eq (δ : TyEnv 1) (ρ : @Env _ _ w.types δ ctx) :
    ev e δ ρ (.global ⟨_, Import.pair, args₂ .bool bits⟩) = (@Prod.mk Bool (List Bool)) := by
  let _ := w.types
  change ((Data.pair .bool bits).map w.data).eval w.runtime δ ρ = _
  rw [Term.eval_map, w.dataLaw e.on, Data.eval_pair]; rfl

theorem trim_at (isa : Bool) (δ : TyEnv 1) (ρ : @Env _ _ w.types δ ctx) :
    let f := functions e
    ev e δ ρ (trim isa) = true ↔
      f.write (f.read (ρ 2, ρ 1)) = (ρ 2, f.rev (f.skip (· == (show Bool from ρ 2)) (f.rev (ρ 1)))) := by
  let _ := w.types
  let f := functions e
  let v : TyEnv 0 := fun i => (Fin.elim0 i : Ty 1).denote δ
  let p := ev e δ ρ (.global ⟨_, Import.pair, args₂ .bool bits⟩)
  unfold trim
  dsimp only
  erw [eq_iff]
  change (w.runtime _ e.write.val v (w.runtime _ e.read.val v (p (ρ 2) (ρ 1))) =
    p (ρ 2) (f.rev (f.skip (ev e δ ρ (same isa)) (f.rev (ρ 1))))) ↔ _
  unfold p
  erw [same_eq, pair_eq, Subsingleton.elim v Fin.elim0]; rfl

theorem trim_iff (isa : Bool) : (matrix isa .trim).holds (M e) ↔ (functions e).law .trim := by
  let _ := w.types
  change (∀ (δ : TyEnv 1) (ρ : Env δ Fin.elim0), ev e δ ρ (all .bool (all bits (all α (trim isa)))) = true) ↔ _
  simp only [forall_iff, trim_at]
  constructor
  · intro h s xs
    exact h (fun _ => ⟨Bool, false⟩) (fun i => i.elim0) s xs false
  · intro h _ _ s xs _
    exact h s xs

theorem hol_matrix (a : Law) :
    (matrix false a).holds (M e) ↔ (functions e).law a :=
  match a with
  | .length => length_iff e
  | .integer => integer_iff e
  | .trim => trim_iff e false
  | .nothing => hol_iff e
  | .unbounded => unbounded_iff e

theorem ground (u : Closed F .bool) (δ : TyEnv 0) :
    HoldsAt e u.close δ ↔ u.close.holds (M e) := by
  change _ ↔ ∀ ε : TyEnv 0, HoldsAt e u.close ε
  exact ⟨fun h ε => Subsingleton.elim δ ε ▸ h, fun h => h δ⟩

theorem trim_inst (isa : Bool) (δ : TyEnv 1) :
    HoldsAt e (matrix isa .trim) δ ↔ (matrix isa .trim).holds (M e) := by
  let _ := w.types
  rw [trim_iff]
  change (∀ (ρ : Env δ Fin.elim0), ev e δ ρ (all .bool (all bits (all α (trim isa)))) = true) ↔ _
  simp only [forall_iff, trim_at]
  exact ⟨fun h s xs => h (fun i => i.elim0) s xs (δ 0).point, fun h _ s xs _ => h s xs⟩

theorem instance_iff (isa : Bool) (a : Law) (δ : TyEnv (matrix isa a).params) :
    HoldsAt e (matrix isa a) δ ↔ (matrix isa a).holds (M e) := by
  cases a
  · exact ground e length δ
  · exact ground e (packed isa) δ
  · exact ground e integer δ
  · exact trim_inst e isa δ
  · exact ground e unbounded δ

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Proofs
