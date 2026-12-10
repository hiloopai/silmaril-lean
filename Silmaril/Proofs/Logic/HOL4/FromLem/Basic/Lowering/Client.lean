module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Client

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering.Client

open Silmaril.Logic Silmaril.Logic.Lem Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem
open Silmaril.Logic.HOL4.FromLem.Basic
open Silmaril.Logic.HOL4.FromLem.Basic.Source (functionScheme functionDecl)
open Silmaril.Logic.HOL4.FromLem.Basic.Lowering Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Client

variable {O : TypeOps} (L : Library O)

private theorem const_heq {S : Signature O} {Γ : List (Ty O 0)} {c e : Instance O 0}
    {hc : c.visible S} {he : e.visible S} (k : c.key = e.key) (t : c.type = e.type) :
    HEq (Term.const (Γ := Γ) c hc) (Term.const (Γ := Γ) e he) := by
  cases Instance.eq_of_key_type hc he k t; rfl

private theorem mk_eq {Γ : List (Ty O 0)} :
    Product.mkT (Γ := Γ) L .bool .bool =
      .const ⟨(Product.comma (O := O)).key, Product.mkScheme L, bools⟩ rfl :=
  eq_of_heq (const_heq rfl rfl)

variable {L} (N : Model (functionDecl L).target)
  (eq : ((functionDecl L).equation bools).closed N = true)
  (pairs : Product.Laws (N.reduct (functionDecl L).inclusion) .bool .bool)

include eq pairs in
theorem native_value (v : Bool) : (native L v).closed N = v := by
  let M := N.reduct (functionDecl L).inclusion
  let mk := (Product.mkT L .bool .bool).closed M
  let f : Bool → Bool := fun b => (eqT (Product.prod L .bool .bool)).closed M (mk b v) (mk true true)
  have test (b : Bool) : f b = true ↔ b = true ∧ v = true :=
    (eqT_true M _ _ _ _).trans (pairs.mk_inj b true v true)
  change ((functionDecl L).ref bools).closed N f id = v
  have call : ((functionDecl L).ref bools).closed N = (eqT (.arr .bool .bool)).closed M :=
    ((functionDecl L).equation_iff _ _).1 eq
  rw [call]
  apply Bool.eq_iff_iff.mpr
  exact (eqT_true (Δ := []) M (.arr .bool .bool) (@HOL.emptyBoundEnv _ M.families.toHOL) f id).trans
    ⟨fun h => ((test true).mp (congrFun h true)).2, fun h =>
      funext fun b => Bool.eq_iff_iff.mpr ((test b).trans (and_iff_left h))⟩

attribute [local irreducible] program

variable (B : (D : Core.TypeModel) → Elaboration.Basis D) {D : Core.TypeModel}
  (q : @Sugar.Full D _ (B D).reference)

theorem emitted (v : Bool) : closed (checked B q L v) = native L v := by
  simp only [native, mk_eq]
  rfl

open scoped Lem.Shallow
open Lem.Library.Basic (Op)

private theorem equality : Op.structural.Realized (world B q).frame := by
  lem_show Op.structural.Realized (Source.Checked.linked B q).development.world.frame
  exact Source.Checked.realized B q

private theorem value_same (δ : Core.TyEnv 2) :
    HEq ((world B q).runtime functionScheme (same B q).symbol δ) ((Source.Checked.same B q).apply δ) :=
  heq_of_eq (by lem_rfl)

include eq in
private theorem required (v : Bool)
    (coords : ∀ x y : Bool, HEq ((Product.mkT L .bool .bool).closed (N.reduct (functionDecl L).inclusion) x y) (x, y)) :
    OnUses (Required N Fin.elim0) (checked B q L v).val := by
  have call := (heq_of_eq (((functionDecl L).equation_iff N bools).1 eq)).trans
    ((Source.Checked.function_agrees B q (N.reduct (functionDecl L).inclusion) bools).trans
      (value_same B q (params N.families bools)).symm)
  have data := (world B q).dataLaw (by rw [(program B q).development.files.extension.rules_eq]; rfl)
  rw [mk_eq] at coords
  simp only [checked, shape, expression, OnUses, and_true]
  exact ⟨call, ⟨equality B q, data, coords⟩, data, coords⟩

theorem run_value (v : Bool) : (label B q v).claim.run = v := by
  let V := Family.supply 0
  let std := (V.standard (T := (world B q).types) Fin.elim0).1
  let M := Product.model std
  let d := functionDecl V.lib
  let X := d.expand M
  have eq := d.expand_models M bools
  have pair : Product.Laws (X.reduct d.inclusion) .bool .bool := by
    rw [show X.reduct d.inclusion = M from Definition.reduct_expand ..]
    exact Product.model_laws std _ _
  have coord (x y : Bool) : HEq ((Product.mkT V.lib .bool .bool).closed (X.reduct d.inclusion) x y) (x, y) := by
    rw [show X.reduct d.inclusion = M from Definition.reduct_expand ..]
    exact Product.model_coordinates std .bool .bool x y
  rw [← claim_run (N := X) std (checked B q V.lib v) (required X eq B q v coord), emitted]
  exact native_value X eq pair v

end Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering.Client
