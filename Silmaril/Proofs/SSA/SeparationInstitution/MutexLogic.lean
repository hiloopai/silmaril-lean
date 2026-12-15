module

public import Silmaril.SSA.SeparationInstitution.MutexLogic.Defs

public section

namespace Silmaril.Proofs.SSA.SeparationInstitution.MutexLogic

open CategoryTheory Silmaril.Logic Silmaril.SSA.SeparationInstitution
open Silmaril.SSA.SeparationInstitution.MutexLogic

variable {A B : Signature vocabulary} {H : Set (Sentence A)} {s : Sentence A}

theorem bank_denote (M : Model semantics A) (l : Formula A) :
    (fun b => (bank l b).denote M.base) = Mutex.bank M.base.resource (l.denote M.base) := by
  funext b
  cases b <;> rfl

theorem exclusive_iff (M : Model semantics A) (l : Formula A) :
    (exclusive l).Satisfies M ↔ M.base.resource.sep (l.denote M.base) (l.denote M.base) = ∅ := by
  constructor
  · intro h
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ hx => (h hx).2 (h hx).1
  · intro h w hw
    exact (Set.eq_empty_iff_forall_notMem.mp h w hw).elim

theorem sound (h : Derives H s) : ((institution semantics).obj A).Entails H s := by
  intro M hM
  change Model semantics A at M
  change s.Satisfies M
  induction h with
  | hyp hs => exact hM _ hs
  | base he => exact he M.base (fun _ ha => hM _ ha)
  | consequence _ _ _ hp ht hq => exact Process.Triple.consequence ht hp (fun _ => hq)
  | frame f _ ht => exact Process.Triple.frame ht (f.denote M.base)
  | seq _ _ ht hu => exact Process.Triple.seq ht hu
  | forkJoin _ _ ht hu => exact Process.Triple.forkJoin ht hu
  | acquire l =>
    have h := Mutex.acquire_triple (l.denote M.base)
    rw [← bank_denote M l] at h
    exact h
  | @release l _ hex =>
    have h := (Mutex.release_iff (l.denote M.base)).mpr ((exclusive_iff M l).mp hex)
    rw [← bank_denote M l] at h
    exact h

theorem critical {l p q : Formula A} {t : Term A}
    (he : Derives H (exclusive l))
    (hb : Derives H (judgment (bank l) (.sep l p) t (.sep l q))) :
    Derives H (judgment (bank l) p (MutexLogic.critical t) q) := by
  have enter := (Derives.acquire (H := H) l).frame p
  have leave := he.release.frame q
  refine Derives.consequence ?_ (enter.seq (hb.seq leave)) ?_
  · exact .base (fun M _ => (M.resource.emp_sep (p.denote M)).symm.subset)
  · exact .base (fun M _ => (M.resource.emp_sep (q.denote M)).subset)

private theorem bank_map (f : A ⟶ B) (l : Formula A) :
    (fun s => (bank l s).map f.predicates) = bank (l.map f.predicates) := by
  funext b
  cases b <;> rfl

theorem map (h : Derives H s) (f : A ⟶ B) :
    Derives (Sentence.map f '' H) (s.map f) := by
  induction h with
  | hyp hs => exact .hyp ⟨_, hs, rfl⟩
  | @base e he =>
    apply Derives.base
    intro M hM
    apply (e.satisfaction f.predicates M).mpr
    apply he
    intro a ha
    exact (a.satisfaction f.predicates M).mp (hM _ ⟨.entails a, ha, rfl⟩)
  | consequence _ _ _ hp ht hq => exact Derives.consequence hp ht hq
  | frame g _ ht => exact Derives.frame (g.map f.predicates) ht
  | seq _ _ ht hu => exact Derives.seq ht hu
  | forkJoin _ _ ht hu => exact Derives.forkJoin ht hu
  | acquire l =>
    have h := Derives.acquire (H := Sentence.map f '' H) (l.map f.predicates)
    rw [← bank_map f l] at h
    exact h
  | @release l _ he =>
    have h := Derives.release (l := l.map f.predicates) he
    rw [← bank_map f l] at h
    exact h

end Silmaril.Proofs.SSA.SeparationInstitution.MutexLogic
