module

public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Defs

namespace Silmaril.Logic.Lem.Standard.Denotation.Whole.Proofs
open Core Elaboration Development CrossTarget.Scheduled
open VerifiedTargets Development.Target

variable {w u v z : World} {k : Key} {s : Scheme} {P : InstallPolicy}

private theorem missing {F : Fragment} (e : Extension w z) (m : Hom z.frag F) (empty : w.bodyAt k = none)
    (absent : k ∉ (Development.Target.hol.equationsInto e m).map Prod.fst) : z.bodyAt k = none := by
  induction e generalizing F with
  | id | replace | note => exact empty
  | add _ j _ _ _ _ =>
    have ne : k ≠ j := by rintro rfl; exact absent (.head _)
    simp [World.extend, World.extendAt, ne, empty]; rfl
  | install => simp [World.install, World.batch, World.batchAt, empty]; rfl
  | comp a b ih jh =>
    rw [EquationCompiler.equationsInto, Compilation.equationsInto, List.map_append, List.mem_append, not_or] at absent
    exact jh _ (ih _ empty absent.1) absent.2

public theorem no_body (e : Extension w z) (free : w.lookup k = none)
    (absent : k ∉ (Development.Target.hol.equations e).map Prod.fst) : z.bodyAt k = none := by
  apply missing e (.id _) _ absent
  cases h : w.bodyAt k with
  | none => rfl
  | some u => cases free.symm.trans u.found

public theorem fresh_at (k : Key) : ReferenceAt freshReference k := by
  intro u p s x _ M a h
  obtain ⟨eq, v⟩ := (admitted_primitives _ _ _).mp h
  cases M with
  | mk T m =>
    cases eq
    exact ⟨rfl, heq_of_eq (congrFun (congrFun v.symm s) x)⟩

private theorem project {F : Fragment} {A B : Interpretation F} (eq : A = B) (x : F.Const s) :
    HEq (A.terms s x) (B.terms s x) := by cases eq; rfl

public theorem pinned_at (k : Key) : ReferenceAt pinned k := by
  intro u p s x _ M a h
  have eq : join M a = join (runtime u) p.reference := h.1
  exact ⟨(congrArg Interpretation.types eq).symm, project eq (.inr x)⟩

public theorem opaque_value (ref : ReferenceAt P k) (e : Extension w z) (C : Development.Contract w.frag)
    {c : z.frag.Const s} (old : w.lookup k = none) (key : z.lookup k = some ⟨s, c⟩)
    (absent : z.bodyAt k = none) (N : Interpretation z.frag) (h : N ∈ (follow P e C).admitted) :
    z.types = N.types ∧ HEq (N.terms s c) (z.runtime s c) := by
  cases introduction e old key with
  | @defined u pre rhs fresh g post cut eq =>
    have b : Stored (u.extend k s rhs g) k (s := s) (rhs.map Hom.left) := World.saves _ k s rhs
    obtain ⟨_, ha, _⟩ := b.map post
    cases absent.symm.trans ha
  | @primitive u pre p ok x post cut name eq =>
    let R : PrimitiveRelation u.frag p.frag := fun M a => u.types = M.types ∧ HEq (a s x) (p.reference s x)
    have law := (cut.primitive_iff P C R).mpr (fun M _ a hm _ => ref p x name M a hm) N h
    have eqn := project (runtime_reduct post) (s := s) (.inr x)
    rw [eq]
    refine ⟨post.types_eq.trans law.1, law.2.trans ?_⟩
    exact (heq_of_eq (congrFun (congrFun p.correct.symm s) x)).trans eqn.symm

public theorem assignment (P : InstallPolicy) (e : Extension w z) (C : Development.Contract w.frag)
    (bij : Function.Bijective (inclusion P e C).reduct) (M : (Development.Signature.mk w C).Model) :
    ∃! I : Interpretation (Imports e), permitted P e C I ∧ (restore e I).reduct e.hom = M.val := by
  obtain ⟨N, hn⟩ := bij.2 M
  have h : N.val ∈ (follow P e C).admitted := N.property
  let I := N.val.reduct (includeImports e)
  have eq : restore e I = N.val := restore_reduct e h
  have old (Y : (Development.Signature.mk z (follow P e C)).Model) :
      ((inclusion P e C).reduct Y).val = Y.val.reduct e.hom :=
    congrArg (fun f => Y.val.reduct f) (inclusion_hom P e C)
  refine ⟨I, ⟨(permitted_iff P e C I).mpr (eq.symm ▸ h), ?_⟩, ?_⟩
  · rw [eq, ← old, hn]
  · rintro J ⟨allow, inputs⟩
    let Y : (Development.Signature.mk z (follow P e C)).Model :=
      ⟨restore e J, (permitted_iff P e C J).mp allow⟩
    have same : Y = N := bij.1 ((Subtype.ext ((old Y).trans inputs)).trans hn.symm)
    exact (restore_free e J).2.symm.trans (congrArg (fun y => y.val.reduct (includeImports e)) same)

end Silmaril.Logic.Lem.Standard.Denotation.Whole.Proofs
