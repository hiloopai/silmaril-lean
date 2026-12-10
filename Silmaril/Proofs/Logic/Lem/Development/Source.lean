module

public import Silmaril.Logic.Lem.Development.Source.Defs

public section

namespace Silmaril.Logic.Lem.Development.Proofs

open Core
open Elaboration (World Extension Primitives)

variable {u v : World} (P : InstallPolicy) (e : Extension u v) (C : Contract u.frag)

theorem inclusion_hom : (inclusion P e C).hom = e.hom := by
  induction e with
  | id | add | install => rfl
  | comp a b ia ib => exact congrArg₂ Hom.comp (ia C) (ib _)

theorem surjective (h : Covers P e C) : Function.Surjective (inclusion P e C).reduct := by
  induction e with
  | id => exact fun M => ⟨M, rfl⟩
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

theorem stock_bijective (h : u.rules = none) : Function.Bijective (inclusion P e C).reduct := by
  induction e with
  | id => exact ⟨fun _ _ e => e, fun M => ⟨M, rfl⟩⟩
  | add w k s t fresh =>
    exact (inclusion P (.add w k s t fresh) C).bijective_of_unique (define_unique (Elaboration.define t) C)
  | install _ _ enabled => simp [h] at enabled
  | comp a b ia ib => exact (ia C h).comp (ib _ (a.rules_eq.trans h))

theorem stock_models (h : u.rules = none) (base : C.admitted = Set.range (generic u)) :
    (follow P e C).admitted = Set.range (generic v) := by
  induction e with
  | id => exact base
  | add w k s t fresh =>
    change (C.define _).admitted = _
    rw [define_image, base, ← Set.range_comp]
    rfl
  | install _ _ enabled => simp [h] at enabled
  | comp a b ia ib => exact ib _ (a.rules_eq.trans h) (ia C h base)

theorem pinned_models (base : C.admitted = {runtime u}) :
    (follow pinned e C).admitted = {runtime v} := by
  induction e with
  | id => exact base
  | add w k s t fresh =>
    change (C.define _).admitted = _
    rw [define_image, base, Set.image_singleton]
    rfl
  | install w p enabled =>
    change (C.extend Hom.left (pinned p)).admitted = _
    erw [Contract.admitted_extend, base]
    have eq : join (runtime w) p.reference = runtime (w.install p) :=
      congrArg (join (runtime w)) p.correct.symm
    ext M
    exact ⟨fun h => h.2.1.trans eq, fun he => he ▸ ⟨rfl, eq.symm, fun _ hp => hp.elim⟩⟩
  | comp a b ia ib => exact ib _ (ia C base)

theorem pinned_bijective (base : C.admitted = {runtime u}) :
    Function.Bijective (inclusion pinned e C).reduct := by
  have hv := pinned_models e C base
  have uniq {F : Fragment} (A : Contract F) (M : Interpretation F) (eq : A.admitted = {M})
      (x y : ↥A.admitted) : x = y := by
    exact Subtype.ext (((Set.ext_iff.mp eq _).mp x.property).trans
      ((Set.ext_iff.mp eq _).mp y.property).symm)
  exact ⟨fun x y _ => uniq _ _ hv x y, fun M =>
    ⟨⟨runtime v, hv.symm ▸ Set.mem_singleton _⟩, uniq _ _ base _ M⟩⟩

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
      refine ⟨_, sig, b, f, fresh, ok, f.lookup (c := ⟨sig.scheme, .inr .fresh⟩) (by simp [World.extend]), ?_⟩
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

theorem named_origin (a : Build t reg u fs) {k : Key} {s : Sentence a.world.frag}
    (h : named a k = some s) :
    ∃ c : Claim a.world, a.claim? k = some c ∧ assertion c = s ∧
      ∃ path ts n, Elaboration.InSources fs path (.claim c.kind ts n c.source) ∧
        k = path ++ [n.val] ∧ Elaboration.selected t (Elaboration.claimTargets c.kind ts) = true := by
  obtain ⟨c, hc, eq⟩ := Option.map_eq_some_iff.mp h
  have hk : c.key = k := eq_of_beq (List.find?_some (p := fun c : Claim a.world => c.key == k) hc)
  obtain ⟨path, ts, n, origin, key, active⟩ := a.claim_origin (List.mem_of_find?_eq_some hc)
  exact ⟨c, hc, eq, path, ts, n, origin, hk.symm.trans key, active⟩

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
