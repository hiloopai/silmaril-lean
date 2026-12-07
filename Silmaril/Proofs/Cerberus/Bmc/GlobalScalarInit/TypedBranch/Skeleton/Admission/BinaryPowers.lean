module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BinaryPowers.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BinaryPowers

open ExactRf.Semantics (Value evalWith)

private theorem keep (a fallback : Algebra) (op nm : String) (s : MemoryAssertions.AstSort)
    (args : List Value) (v : Value) (h : a op nm s args = some v) :
    merge a fallback op nm s args = some v := by
  simp [merge, h]

private theorem mapKeep (f g : Nat → Option Value)
    (ext : ∀ i v, f i = some v → g i = some v) (is : List Nat) (vs : List Value)
    (value : is.mapM f = some vs) : is.mapM g = some vs := by
  induction is generalizing vs with
  | nil => exact value
  | cons i is ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at value ⊢
    obtain ⟨v, hv, rest, hr, rfl⟩ := value
    exact ⟨v, ext i v hv, rest, ih rest hr, rfl⟩

theorem evalKeep (a fallback : Algebra) (c : MemoryAssertions.Capture) (fuel term : Nat) (v : Value)
    (value : evalWith a c fuel term = some v) : evalWith (merge a fallback) c fuel term = some v := by
  induction fuel generalizing term v with
  | zero => simp [evalWith] at value
  | succ fuel ih =>
    rw [evalWith] at value ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at value ⊢
    obtain ⟨node, hn, value⟩ := value
    refine ⟨node, hn, ?_⟩
    cases node with
    | int _ => exact value
    | app d args =>
      simp only [Option.bind_eq_some_iff] at value ⊢
      obtain ⟨decl, hd, sort, hs, value⟩ := value
      refine ⟨decl, hd, sort, hs, ?_⟩
      by_cases h : decl.op == "is"
      · simp only [h, ite_true, Option.bind_eq_some_iff] at value ⊢
        obtain ⟨nm, hm, vs, hv, result⟩ := value
        exact ⟨nm, hm, vs, mapKeep _ _ ih args vs hv, keep a fallback _ _ _ _ _ result⟩
      · simp only [h] at value ⊢
        change (args.mapM (evalWith a c fuel)).bind (a decl.op decl.name sort) = some v at value
        change (args.mapM (evalWith (merge a fallback) c fuel)).bind
          (merge a fallback decl.op decl.name sort) = some v
        simp only [Option.bind_eq_some_iff] at value ⊢
        obtain ⟨vs, hv, result⟩ := value
        exact ⟨vs, mapKeep _ _ ih args vs hv, keep a fallback _ _ _ _ _ result⟩

theorem previousKeep {a : Algebra} {src : Inputs} {p : CommonWindow.Prior}
    {en : Enumerator.Capture} {it : Enumerator.Iteration} (fallback : Algebra)
    (h : BindSupport.Holds a src p en it) : BindSupport.Holds (merge a fallback) src p en it := by
  refine ⟨⟨h.previous.inventory, ?_, ?_, ?_⟩, h.inventory, ?_⟩
  · exact fun r hr => evalKeep a fallback _ _ _ _ (h.previous.retained r hr)
  · exact evalKeep a fallback _ _ _ _ h.previous.returned
  · intro r hr
    obtain ⟨ha, hv⟩ := h.previous.common r hr
    exact ⟨ha, evalKeep a fallback _ _ _ _ hv⟩
  · intro r hr
    obtain ⟨q, hq, ha, hv⟩ := h.added r hr
    exact ⟨q, hq, ha, evalKeep a fallback _ _ _ _ hv⟩

theorem preserve {a : Algebra} {src : Inputs} {p : CommonWindow.Prior}
    {en : Enumerator.Capture} {it : Enumerator.Iteration} (fallback : Algebra)
    (h : Holds a src p en it) : Holds (merge a fallback) src p en it :=
  ⟨previousKeep fallback h.previous, h.inventory, h.count, fun ri hr =>
    (h.binary ri hr).imp_right (evalKeep a fallback _ _ _ _)⟩

theorem certify {a : Algebra} {src : Inputs} {p : CommonWindow.Prior}
    {en : Enumerator.Capture} {it : Enumerator.Iteration} (previous : BindSupport.Holds a src p en it)
    (inventory : indexed src p en it = true) (ok : check (apply a) en it = true) :
    Holds (apply a) src p en it := by
  simp only [check, Bool.and_eq_true] at ok
  refine ⟨previousKeep supplement previous, inventory, beq_iff_eq.mp ok.1.2, ?_⟩
  intro ri hr
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.2 ri hr)
  exact ⟨h.1, beq_iff_eq.mp h.2⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BinaryPowers
