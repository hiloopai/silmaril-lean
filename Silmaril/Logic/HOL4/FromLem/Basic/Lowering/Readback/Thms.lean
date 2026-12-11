module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Source
import all Silmaril.Logic.Lem.Shallow.Standard

@[expose] public section

/-! # Evaluation of the HOL4 terms decoded from the four assertions -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback

open Lem
open scoped Lem.Shallow

variable (q : (D : Core.TypeModel) → Lem.Standard.Predicates D)
  {O : TypeOps} (L : Library O)

attribute [local irreducible] batch Client.program

theorem accepted (call v : Bool) :
    inspect q L call v (fields call v) = some (checked q L call v) :=
  (Option.some_get _).symm

/-- The input identified a generated wrapper, even though equality also
occurs inline in its first argument. -/
theorem client (v : Bool) : (checked q L true v).native = Client.native L v := by
  rw [← Client.emitted Source.basis (Source.full .unit)]
  cases v <;> lem_rfl

/-- The curried native equality appears as a lambda in sorted HOL. -/
def observe (v : Bool) : Sentence (Product.sig L) :=
  let mk := Product.mkT L (.arr .bool .bool) .bool
  let eq := eqT (Product.prod L (.arr .bool .bool) .bool)
  hol4%[[eq] ([mk] (fun x => x) [.bool v]) ([mk] (fun b => (fun z => z) b) [.bool true])]

private theorem mk_eq {Γ : List (Ty O 0)} :
    Product.mkT (Γ := Γ) L (.arr .bool .bool) .bool =
      .const ⟨(Product.comma (O := O)).key, Product.mkScheme L, fun i => ty L (Core.args₂ bitfun .bool i)⟩ rfl :=
  Product.mkT_args L (fun i => ty L (Core.args₂ bitfun .bool i))

theorem observed (v : Bool) : (checked q L false v).native = (observe L v).map (Source.functionDecl L).inclusion := by
  simp only [observe, mk_eq]
  cases v <;> lem_rfl

/-- Instantiate the abstract predicate interpretation only in the value proofs. -/
private theorem run_eq (call v : Bool) : (claim q call v).claim.run =
    if call then (Client.label Source.basis (Source.full .unit) v).claim.run else (Source.claim v).run := by
  have eq : q = Lem.Standard.fullPredicates := funext fun T => (q T).eq_full
  subst q; cases call <;> cases v <;> lem_rfl

theorem run_value (call v : Bool) : (claim q call v).claim.run = v := by
  rw [run_eq, Client.run_value, Source.run_value, ite_self]

theorem same_value (δ : Core.TyEnv 2) :
    (same q).apply δ = (Source.Checked.same Source.basis (Source.full .unit)).apply δ := by
  have eq : q = Lem.Standard.fullPredicates := funext fun T => (q T).eq_full
  subst q; lem_rfl

variable (K : KernelModel O)
  (ν : @HOL.FreeEnv _ K.families.toHOL)

/-- A generated declaration is correct at an arbitrary instance exactly
when the kernel model satisfies its defining equation there. -/
theorem wrapper_iff (σ : Fin 2 → Ty O 0) :
    letI := K.families.toHOL
    letI := K.terms
    let d := Source.functionDecl L
    (∃ f, HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (d.ref (Γ := []) σ).lower.tm
      (d.scheme.type.subst σ).lower f ∧ HEq f ((same q).apply (params K.families σ))) ↔
      (kernelRoom O).Sat (.mk K) (d.equation σ).lower :=
  (Source.functionDecl L).eval_heq_iff (Γ := []) K σ
    ((Source.Checked.function_agrees Source.basis (Source.full .unit)
      ((K.restrict (Source.functionDecl L).target).reduct (Source.functionDecl L).inclusion) σ).trans
      (heq_of_eq (same_value q (params K.families σ)).symm)) ν (@HOL.emptyBoundEnv _ K.families.toHOL)

/-- Observe only needs the imported product laws at its one instance. -/
theorem observe_kernel (v : Bool)
    (pairs : (kernelRoom O).Sat (.mk K) (Product.equations L (.arr .bool .bool) .bool).lower) :
    letI := K.families.toHOL
    letI := K.terms
    HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (checked q L false v).native.lower.tm .boolTy
      (claim q false v).claim.run := by
  rw [observed, Term.lower_map, run_eq, ite_eq_right Bool.false_ne_true]
  apply ((observe L v).eval_lower_iff K ν _ _).2
  exact ((Source.native L v).eval_lower_iff K ν _ _).1
    (Source.linked_kernel K ((Product.equations_iff _ _ _).1 ((sat_lower K _).1 pairs)) ν v)

/-- The conditions on the Client terms use only the Boolean instance. -/
theorem client_kernel (v : Bool)
    (wrapper : (kernelRoom O).Sat (.mk K) ((Source.functionDecl L).equation Client.bools).lower)
    (pairs : (kernelRoom O).Sat (.mk K) (Product.equations L .bool .bool).lower) :
    letI := K.families.toHOL
    letI := K.terms
    HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (checked q L true v).native.lower.tm .boolTy
      (claim q true v).claim.run := by
  rw [client, run_eq, ite_eq_left rfl, ← Client.emitted Source.basis (Source.full .unit)]
  exact Client.kernel Source.basis (Source.full .unit) v K wrapper pairs ν

private theorem restrict_products (M : Model (Source.functionDecl L).target) :
    M.toKernel.restrict (Product.sig L) = M.reduct (Source.functionDecl L).inclusion :=
  congrArg (Model.reduct (Source.functionDecl L).inclusion) M.restrict_toKernel

/-- One kernel model realizes all the premises together, including
every ground instance of the generated function. -/
theorem kernel_models (sep : L.Separated) :
    ∃ K : KernelModel O, (∀ σ, (kernelRoom O).Sat (.mk K) ((Source.functionDecl L).equation σ).lower) ∧
      (∀ A B, (kernelRoom O).Sat (.mk K) (Product.equations L A B).lower) := by
  obtain ⟨M, hw, hp⟩ := Source.function_models sep
  exact ⟨M.toKernel, fun σ => (sat_lower _ _).2 (by rw [Model.restrict_toKernel]; exact hw σ),
    fun A B => (sat_lower _ _).2 (by rw [restrict_products]; exact hp A B)⟩

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback
