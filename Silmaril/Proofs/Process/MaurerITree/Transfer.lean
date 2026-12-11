module

public import Silmaril.Process.MaurerITree.Defs
public import Silmaril.Process.ITreeTrace.Thms
public import Silmaril.Semantics.Maurer.Thms

public section

namespace Silmaril.Proofs.Process.MaurerITree

open Silmaril.Process
open Silmaril.Process.MaurerITree
open Silmaril.Semantics
open TypedSyscall (Kernel Completion)
open ITreeTrace (Flatten)

variable {left right : TypedSyscall.Signature} {S T L R : Type}
  {kl : Kernel left S L} {kr : Kernel right T R} in
theorem sumKernel_frame_left {req : left.Request} {s : S} {t : T} {l : L}
    {done : Completion ((SumSig left right).Response (.inl req)) (S × T)}
    (h : sumKernel kl kr (.inl req) (s, t) (.inl l) done) :
    mapStore Prod.snd done = mapStore (fun _ : S => t) (mapStore Prod.fst done) := by
  obtain ⟨a, _, rfl⟩ := h
  cases a <;> rfl

variable {left right : TypedSyscall.Signature} {S T L R : Type}
  {kl : Kernel left S L} {kr : Kernel right T R} in
theorem sumKernel_frame_right {req : right.Request} {s : S} {t : T} {r : R}
    {done : Completion ((SumSig left right).Response (.inr req)) (S × T)}
    (h : sumKernel kl kr (.inr req) (s, t) (.inr r) done) :
    mapStore Prod.fst done = mapStore (fun _ : T => s) (mapStore Prod.snd done) := by
  obtain ⟨a, _, rfl⟩ := h
  cases a <;> rfl

private theorem map_cancel {R S T : Type} (e : S ≃ T) (a : Completion R S) :
    mapStore e.symm (mapStore e a) = a := by
  cases a <;> simp [mapStore]

private theorem map_injective {R S T : Type} (e : S ≃ T) :
    Function.Injective (mapStore (R := R) e) :=
  Function.LeftInverse.injective (map_cancel (R := R) e)

private theorem map_surjective {R S T : Type} (e : S ≃ T) :
    Function.Surjective (mapStore (R := R) e) :=
  fun a => ⟨mapStore e.symm a, map_cancel e.symm a⟩

variable {sig : TypedSyscall.Signature} {S T Label Tid A Obs : Type} [DecidableEq Tid]
  {k : Kernel sig S Label} {k' : Kernel sig T Label}

private theorem flatten_forward (e : S ≃ T)
    (same : ∀ req s l a, k req s l a ↔ k' req (e s) l (mapStore e a))
    {observe : Tid → Label → Obs} {schedule : List Tid} {pool : ITreeTrace.Pool sig Tid A}
    {before after : S} {trace : List Obs} {stop : ITreeTrace.End sig Tid A}
    (run : Flatten k observe schedule pool before trace stop after) :
    Flatten k' observe schedule pool (e before) trace stop (e after) := by
  induction run with
  | returned h => exact .returned h
  | exhausted h => exact .exhausted h
  | silent h => exact .silent h
  | blocked root blocked =>
    refine .blocked root ?_
    rintro ⟨l, a, h⟩
    obtain ⟨b, rfl⟩ := map_surjective e a
    exact blocked ⟨l, b, (same _ _ _ _).mpr h⟩
  | exited root h => exact .exited root ((same _ _ _ _).mp h)
  | exchange root h _ ih => exact .exchange root ((same _ _ _ _).mp h) ih
  | skip root h _ ih => exact .skip root h ih

theorem flatten_iff (e : S ≃ T)
    (same : ∀ req s l a, k req s l a ↔ k' req (e s) l (mapStore e a))
    {observe : Tid → Label → Obs} {schedule : List Tid} {pool : ITreeTrace.Pool sig Tid A}
    {before after : S} {trace : List Obs} {stop : ITreeTrace.End sig Tid A} :
    Flatten k observe schedule pool before trace stop after ↔
      Flatten k' observe schedule pool (e before) trace stop (e after) := by
  refine ⟨flatten_forward e same, fun h => ?_⟩
  have back : ∀ req t l a, k' req t l a ↔ k req (e.symm t) l (mapStore e.symm a) := by
    intro req t l a
    have h := (same req (e.symm t) l (mapStore e.symm a)).symm
    have cancel : mapStore e (mapStore e.symm a) = a := map_cancel e.symm a
    rw [Equiv.apply_symm_apply, cancel] at h
    exact h
  simpa only [Equiv.symm_apply_apply] using flatten_forward e.symm back h

variable {M M' B Ops Tests : Type} {os : TypedSyscall.Signature}

theorem reindex_step (machine : Machine M B Ops Tests) (e : M ≃ M')
    (req : (signature Ops Tests).Request) (s : Maurer.State M B) :
    (machine.reindex e).step req (storeEquiv e B s) =
      ((machine.step req s).1, storeEquiv e B (machine.step req s).2) := by
  cases req with
  | inl op =>
    change (true, Maurer.reindexOp e (machine.op op) (Maurer.reindexState e s)) = _
    rw [Maurer.reindexOp_apply]
    rfl
  | inr test =>
    change (Maurer.reindexTest e (machine.test test) (Maurer.reindexState e s), _) = _
    rw [Maurer.reindexTest_apply]
    rfl

private theorem service_reindex (machine : Machine M B Ops Tests) (e : M ≃ M')
    (osKernel : Kernel os T Label) (req : (Service Ops Tests os).Request)
    (s : Maurer.State M B × T) (l : Unit ⊕ Label)
    (a : Completion ((Service Ops Tests os).Response req) (Maurer.State M B × T)) :
    sumKernel machine.kernel osKernel req s l a ↔
      sumKernel (machine.reindex e).kernel osKernel req
        ((storeEquiv e B).prodCongr (Equiv.refl T) s) l
        (mapStore ((storeEquiv e B).prodCongr (Equiv.refl T)) a) := by
  obtain ⟨s, t⟩ := s
  let store := (storeEquiv e B).prodCongr (Equiv.refl T)
  cases req with
  | inl req =>
    cases l with
    | inl l =>
      change (∃ done, done = .returned (machine.step req s).1 (machine.step req s).2 ∧
        a = mapStore (·, t) done) ↔
        (∃ done, done = .returned ((machine.reindex e).step req (storeEquiv e B s)).1
          ((machine.reindex e).step req (storeEquiv e B s)).2 ∧
          mapStore store a = mapStore (·, t) done)
      rw [reindex_step]
      constructor
      · rintro ⟨_, rfl, rfl⟩
        exact ⟨_, rfl, rfl⟩
      · rintro ⟨_, rfl, eq⟩
        exact ⟨_, rfl, map_injective store eq⟩
    | inr _ => rfl
  | inr req =>
    cases l with
    | inl _ => rfl
    | inr l =>
      change (∃ done, osKernel req t l done ∧ a = mapStore (s, ·) done) ↔
        (∃ done, osKernel req t l done ∧ mapStore store a =
          mapStore (storeEquiv e B s, ·) done)
      have map_eq (done : Completion (os.Response req) T) :
          mapStore store (mapStore (s, ·) done) = mapStore (storeEquiv e B s, ·) done := by
        cases done <;> rfl
      simp only [← map_eq]
      exact exists_congr fun _ => and_congr_right fun _ =>
        ⟨congrArg (mapStore store), fun h => map_injective store h⟩

theorem reindex_flatten (machine : Machine M B Ops Tests) (e : M ≃ M')
    (osKernel : Kernel os T Label) {observe : Tid → (Unit ⊕ Label) → Obs}
    {schedule : List Tid} {pool : ITreeTrace.Pool (Service Ops Tests os) Tid A}
    {before after : Maurer.State M B × T} {trace : List Obs}
    {stop : ITreeTrace.End (Service Ops Tests os) Tid A} :
    Flatten (sumKernel machine.kernel osKernel) observe schedule pool before trace stop after ↔
      Flatten (sumKernel (machine.reindex e).kernel osKernel) observe schedule pool
        ((storeEquiv e B).prodCongr (Equiv.refl T) before) trace stop
        ((storeEquiv e B).prodCongr (Equiv.refl T) after) :=
  flatten_iff _ (service_reindex machine e osKernel)

end Silmaril.Proofs.Process.MaurerITree
