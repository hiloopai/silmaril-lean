module

public import Silmaril.Logic.Lem.Development.Source.Defs

public section

namespace Silmaril.Logic.Lem.Development.Proofs

open Core
open Elaboration (World Extension Primitives)

variable {u v : World} (P : InstallPolicy) (e : Extension u v) (C : Contract u.frag)

theorem inclusion_hom : (inclusion P e C).hom = e.hom := by
  induction e with
  | id | note | replace | add | install => rfl
  | comp a b ia ib => exact congrArg₂ Hom.comp (ia C) (ib _)

theorem surjective (h : Covers P e C) : Function.Surjective (inclusion P e C).reduct := by
  induction e with
  | id | note | replace => exact fun M => ⟨M, rfl⟩
  | add w k s t fresh =>
    intro M
    obtain ⟨N, ⟨hn, eq⟩, _⟩ := define_unique (Elaboration.define t) C M.val M.property
    exact ⟨⟨N, hn⟩, Subtype.ext eq⟩
  | install w p enabled =>
    intro M
    obtain ⟨a, ha⟩ := h M.val M.property
    refine ⟨⟨join M.val a, ?_⟩, rfl⟩
    change join _ _ ∈ (C.extend Hom.left (P p)).admitted
    erw [Contract.admitted_extend]
    exact ⟨M.property, ha⟩
  | comp a b ia ib => exact (ia C h.1).comp (ib _ h.2)

theorem stock_no_install (h : u.rules = none) : installs e = false := by
  induction e with
  | id | add | note | replace => rfl
  | install _ _ enabled => simp [h] at enabled
  | comp a b ia ib => simp [installs, ia h, ib (a.rules_eq.trans h)]

theorem no_install_bijective (h : installs e = false) : Function.Bijective (inclusion P e C).reduct := by
  induction e with
  | id | note | replace => exact ⟨fun _ _ e => e, fun M => ⟨M, rfl⟩⟩
  | add w k s t fresh =>
    exact (inclusion P (.add w k s t fresh) C).bijective_of_unique (define_unique (Elaboration.define t) C)
  | install => cases h
  | comp a b ia ib =>
    obtain ⟨ha, hb⟩ := Bool.or_eq_false_iff.mp h
    exact (ia C ha).comp (ib _ hb)

theorem stock_models (h : u.rules = none) (base : C.admitted = Set.range (generic u)) :
    (follow P e C).admitted = Set.range (generic v) := by
  induction e with
  | id | note | replace => exact base
  | add w k s t fresh =>
    change (C.define _).admitted = _
    rw [define_image, base, ← Set.range_comp]
    rfl
  | install _ _ enabled => simp [h] at enabled
  | comp a b ia ib => exact ib _ (a.rules_eq.trans h) (ia C h base)

theorem runtime_reduct : (runtime v).reduct e.hom = runtime u := by
  induction e with
  | id | note | replace | add | install => rfl
  | comp a b ia ib => exact (congrArg (Interpretation.reduct a.hom) ib).trans ia

theorem runtime_admitted : runtime v ∈ (follow pinned e C).admitted ↔ runtime u ∈ C.admitted := by
  induction e with
  | id | note | replace => rfl
  | add w k s t fresh =>
    exact (define_iff (Elaboration.define t) C _).trans ⟨And.left, fun h => ⟨h, rfl⟩⟩
  | install w p _ =>
    change runtime (w.install p) ∈ (C.extend Hom.left (pinned p)).admitted ↔ _
    erw [Contract.admitted_extend]
    exact ⟨And.left, fun h => ⟨h, congrArg (join (runtime w)) p.correct, fun _ he => he.elim⟩⟩
  | comp a b ia ib => exact (ib _).trans (ia C)

private theorem pinned_subset
    (h : installs e = true ∨ C.admitted ⊆ {runtime u}) :
    (follow pinned e C).admitted ⊆ {runtime v} := by
  induction e with
  | id | note | replace => exact h.resolve_left Bool.false_ne_true
  | add w k s t fresh =>
    change (C.define _).admitted ⊆ _
    rw [define_image]
    rintro _ ⟨M, hm, rfl⟩
    rw [Set.mem_singleton_iff.mp (h.resolve_left Bool.false_ne_true hm)]
    rfl
  | install w p _ =>
    change (C.extend Hom.left (pinned p)).admitted ⊆ _
    erw [Contract.admitted_extend]
    exact fun _ hn => hn.2.1.trans (congrArg (join (runtime w)) p.correct.symm)
  | comp a b ia ib =>
    apply ib
    rcases h with h | old
    · exact (Bool.or_eq_true_iff.mp h).elim (fun ha => Or.inr (ia C (.inl ha))) Or.inl
    · exact .inr (ia C (.inr old))

theorem installed_models (yes : installs e = true) (N : Interpretation v.frag) :
    N ∈ (follow pinned e C).admitted ↔ runtime u ∈ C.admitted ∧ N = runtime v :=
  ⟨fun h => let eq := Set.mem_singleton_iff.mp (pinned_subset e C (.inl yes) h)
    ⟨(runtime_admitted e C).mp (eq ▸ h), eq⟩,
   fun h => h.2.symm ▸ (runtime_admitted e C).mpr h.1⟩

theorem pinned_range (M : (Signature.mk u C).Model) :
    M ∈ Set.range (inclusion pinned e C).reduct ↔ installs e = false ∨ M.val = runtime u := by
  cases hi : installs e with
  | false => exact ⟨fun _ => .inl rfl, fun _ => (no_install_bijective pinned e C hi).2 M⟩
  | true =>
    have eq : (runtime v).reduct (inclusion pinned e C).hom = runtime u := by
      rw [inclusion_hom]
      exact runtime_reduct e
    constructor
    · rintro ⟨N, rfl⟩
      exact .inr ((congrArg (Interpretation.reduct _) ((installed_models e C hi _).mp N.property).2).trans eq)
    · intro h
      have old := h.resolve_left (Ne.symm Bool.false_ne_true)
      exact ⟨⟨runtime v, (runtime_admitted e C).mpr (old ▸ M.property)⟩, Subtype.ext (eq.trans old.symm)⟩

theorem pinned_injective : Function.Injective (inclusion pinned e C).reduct := by
  cases hi : installs e with
  | false => exact (no_install_bijective pinned e C hi).1
  | true =>
    have hv := pinned_subset e C (.inl hi)
    exact fun x y _ => Subtype.ext ((hv x.property).trans (hv y.property).symm)

theorem pinned_bijective_iff : Function.Bijective (inclusion pinned e C).reduct ↔
    installs e = false ∨ C.admitted ⊆ {runtime u} := by
  constructor
  · intro h
    by_cases hi : installs e = false
    · exact .inl hi
    · exact .inr fun M hm => ((pinned_range e C ⟨M, hm⟩).mp (h.2 _)).resolve_left hi
  · intro h
    exact ⟨pinned_injective e C, fun M => (pinned_range e C M).mpr
      (h.imp_right fun subset => subset M.property)⟩

theorem pinned_models (base : C.admitted = {runtime u}) :
    (follow pinned e C).admitted = {runtime v} :=
  Set.Subset.antisymm (pinned_subset e C (.inr base.subset))
    (Set.singleton_subset_iff.mpr ((runtime_admitted e C).mpr (base.symm ▸ Set.mem_singleton _)))

open Elaboration (Claim Build Key)

variable {t : Surface.Target} {fs : List Surface.File} {reg : Elaboration.Registry}

theorem append_contract {gs : List Surface.File} {s l : Elaboration.Registry} {z : World}
    (a : Elaboration.Files t reg u fs s v) (b : Elaboration.Files t s v gs l z) (base : Contract u.frag) :
    follow P (a.append b).extension base = follow P b.extension (follow P a.extension base) := by
  induction a with
  | nil => rfl
  | cons f rest ih => exact ih b (follow P f.code.extension base)

theorem after_definition {k : Key} {s : Scheme} (t : Elaboration.Body u.frag s)
    (tail : Extension (u.extend k s t) v)
    (N : (Signature.mk v (follow P tail (C.define (Elaboration.define t)))).Model) :
    v.lookup k = some ⟨s, tail.hom s (.inr .fresh)⟩ ∧
      (letI := N.val.types
       N.val.terms s (tail.hom s (.inr .fresh)) =
         (Elaboration.define t).model (N.val.terms.reduct (Hom.left.comp tail.hom)) s .fresh) := by
  let f := inclusion P tail (C.define (Elaboration.define t))
  have law : Lem.ToHOL.family.holds (N.val.reduct tail.hom)
      (definition (Elaboration.define t) s .fresh) := by
    rw [← inclusion_hom P tail (C.define (Elaboration.define t))]
    exact (f.reduct N).property.2 _ (Or.inr ⟨s, .fresh, rfl⟩)
  exact ⟨tail.lookup (c := ⟨s, .inr .fresh⟩) (by simp [World.extend]),
    (definition_iff _ _ _ _).mp law⟩

variable {k : Key} {ns : Elaboration.Namespace} {spec : Option Elaboration.Signature}
  {rhs : Surface.Expr}

private theorem code_presents {jobs : List Elaboration.Job} {z : World}
    (a : Elaboration.Code u jobs v) (tail : Extension v z)
    (h : Elaboration.Job.definition k ns spec rhs ∈ jobs) :
    Presents ⟨z, follow P tail (follow P a.extension C)⟩ k ns spec rhs := by
  induction a with
  | done => cases h
  | install i _ _ ih => exact ih (follow P i.extension C) tail ((List.mem_cons.mp h).resolve_left (by simp))
  | claim _ _ ih => exact ih C tail ((List.mem_cons.mp h).resolve_left (by simp))
  | defn sig b ok fresh rest ih =>
    let base := C.define (Elaboration.define (s := sig.scheme) b.term)
    rcases List.mem_cons.mp h with eq | mem
    · cases eq
      let f := rest.extension.comp tail
      refine ⟨_, sig, b, f, fresh.1, ok, f.lookup (c := ⟨sig.scheme, .inr .fresh⟩) (by simp [World.extend]), ?_⟩
      rw [← inclusion_hom P f base]
      exact (inclusion P f base).laws (Or.inr ⟨_, .fresh, rfl⟩)
    · exact ih base tail mem

theorem presents {out : Elaboration.Registry} (files : Elaboration.Files t reg u fs out v)
    (h : Elaboration.Job.definition k ns spec rhs ∈ files.jobs) :
    Presents ⟨v, follow P files.extension C⟩ k ns spec rhs := by
  induction files with
  | nil => cases h
  | cons a rest ih =>
    rcases List.mem_append.mp h with first | later
    · exact code_presents P C a.code rest.extension first
    · exact ih (follow P a.code.extension C) later

theorem lookup_run (cs : List (Claim v)) (key : Key) :
    (cs.map fun c => (c.key, c.run)).lookup key = (cs.find? fun c => c.key == key).map Claim.run := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    by_cases e : key = c.key
    · simp [e]
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr e, Ne.symm e, ih]

theorem assertion_iff (p : Claim v) (N : Interpretation v.frag) :
    (assertion p).holds N ↔ @Term.value _ N.types _ _ N.terms p.term Fin.elim0 = true := by
  let _ := N.types
  constructor
  · exact fun h => h Fin.elim0 (fun i => i.elim0)
  · intro h δ ξ
    have e : δ = Fin.elim0 := funext fun i => i.elim0
    subst δ
    have e' : ξ = fun i => i.elim0 := funext fun i => i.elim0
    subst ξ
    exact h

end Silmaril.Logic.Lem.Development.Proofs
