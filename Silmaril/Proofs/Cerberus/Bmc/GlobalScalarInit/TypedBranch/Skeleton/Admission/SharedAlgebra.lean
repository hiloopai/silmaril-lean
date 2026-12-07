module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra

open ExactRf.Semantics (Value evalWith)

private theorem mapPreserved (f g : Nat → Option Value)
    (ext : ∀ i v, f i = some v → g i = some v) (is : List Nat) (vs : List Value)
    (h : is.mapM f = some vs) : is.mapM g = some vs := by
  induction is generalizing vs with
  | nil => exact h
  | cons i is ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨v, hv, rest, hr, rfl⟩ := h
    exact ⟨v, ext i v hv, rest, ih rest hr, rfl⟩

theorem evalPreserved (f g : Algebra)
    (ext : ∀ op name sort args v, f op name sort args = some v → g op name sort args = some v)
    (a : MemoryAssertions.Capture) (fuel term : Nat) (v : Value)
    (h : evalWith f a fuel term = some v) : evalWith g a fuel term = some v := by
  induction fuel generalizing term v with
  | zero => simp [evalWith] at h
  | succ fuel ih =>
    rw [evalWith] at h ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨node, hn, h⟩ := h
    refine ⟨node, hn, ?_⟩
    cases node with
    | int _ => exact h
    | app d args =>
      simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨decl, hd, sort, hs, h⟩ := h
      refine ⟨decl, hd, sort, hs, ?_⟩
      by_cases isTester : decl.op == "is"
      · simp only [isTester, ite_true, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨name, hm, vs, hv, result⟩ := h
        exact ⟨name, hm, vs, mapPreserved _ _ ih args vs hv, ext _ _ _ _ _ result⟩
      · simp only [isTester] at h ⊢
        change (args.mapM (evalWith f a fuel)).bind (f decl.op decl.name sort) = some v at h
        change (args.mapM (evalWith g a fuel)).bind (g decl.op decl.name sort) = some v
        obtain ⟨vs, hv, result⟩ := Option.bind_eq_some_iff.mp h
        exact Option.bind_eq_some_iff.mpr ⟨vs, mapPreserved _ _ ih args vs hv, ext _ _ _ _ _ result⟩

theorem compatibleTransport (f g : Algebra) (a : MemoryAssertions.Capture) (fuel term : Nat)
    (ok : compatible f g a fuel term = true) (v : Value)
    (value : evalWith f a fuel term = some v) : evalWith g a fuel term = some v := by
  unfold compatible at ok
  cases h : evalWith (agreement f g) a fuel term with
  | none => simp [h] at ok
  | some w =>
    have base (op name sort args u) (hu : agreement f g op name sort args = some u) :
        f op name sort args = some u ∧ g op name sort args = some u := by
      simp only [agreement, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
      obtain ⟨z, hz, hu⟩ := hu
      split at hu <;> simp_all
    have hv := evalPreserved _ f (fun _ _ _ _ _ hu => (base _ _ _ _ _ hu).1) a fuel term w h
    rw [value] at hv
    have h' := evalPreserved _ g (fun _ _ _ _ _ hu => (base _ _ _ _ _ hu).2) a fuel term w h
    exact h'.trans hv.symm

open OrdinaryVerdicts.Reverse in
theorem jointHolds (w : ReturnJoin.Valuation) (x : Extension) (s : Slice) (r : ReturnJoin.Slice)
    (en : Enumerator.Capture) (it : Enumerator.Iteration) (g : GuardBinding.Capture) (payload : WritePayload.Capture)
    (tid race release : ClockJoint.Slice) (ok : checkScalar w x s r = true)
    (decisions : DecisionBinds.Holds w s en it g) (stores : StoreBinds.Holds w s en it payload)
    (prefixRoots : ∀ q ∈ r.slots, ReturnJoin.eval w r q.installed = some (.bool true))
    (returned : ReturnJoin.eval w r r.original = some (.loadedInt (.specified 23)))
    (cat : JointWindow.Holds tid race release x) : Holds (apply w x) s r en it g payload tid race release := by
  simp only [checkScalar, Bool.and_eq_true] at ok
  have slot (i : Nat) (hi : i ∈ DecisionBinds.ordinals ++ StoreBinds.ordinals)
      (q : Slot) (hq : atSlot s i = some q) : compatible (ReturnJoin.apply w) (apply w x) s.ast 56 q.term = true := by
    simpa [hq] using List.all_eq_true.mp ok.1.1 i hi
  constructor
  · intro i hi
    obtain ⟨q, hq, ht, hv⟩ := decisions i hi
    exact ⟨q, hq, ht, compatibleTransport _ _ _ _ _ (slot i (List.mem_append_left _ hi) q hq) _ hv⟩
  · intro p hp
    obtain ⟨q, hq, ht, hv⟩ := stores.2 p hp
    have hi : 93 + p.slot ∈ StoreBinds.ordinals := by
      rw [← (List.isPerm_iff.mp stores.1).mem_iff]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    exact ⟨q, hq, ht, compatibleTransport _ _ _ _ _ (slot _ (List.mem_append_right _ hi) q hq) _ hv⟩
  · exact fun q hq => compatibleTransport _ _ _ _ _ (List.all_eq_true.mp ok.1.2 q hq) _ (prefixRoots q hq)
  · exact compatibleTransport _ _ _ _ _ ok.2 _ returned
  · exact fun q hq => evalPreserved _ _ (fun _ _ _ _ _ h => by simp [apply, merge, h]) _ _ _ _ (cat q hq)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra
