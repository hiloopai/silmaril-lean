module

public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs.Proofs
open Core Development
open Elaboration (World Frame Extension Entry Key)
open Reconstruction.Expression (Installed)
open Standard.Denotation (HasData)

variable {w v : World} {s d p} (a : Evidence w v s d p) (f : Extension w v)

open CrossTarget.Scheduled (sites)

theorem source_site {r D fs path ts ms rs} (own : Adapter.OwnsRelations r)
    (b : Elaboration.DevelopmentWith r D fs)
    (src : Elaboration.InSources fs path (.relations ts ms rs)) (sel : Elaboration.selected r.target ts) :
    ∃ z ∈ sites b.files, z.scope.path = path ∧ z.decl.val = .relations ts ms rs ∧
      ∃ x : Reconstruction.Whole.Installation contract z.install.extension z.scope z.decl z.pub, law x := by
  obtain ⟨_, _, _, pathEq, _, job⟩ := b.adaptedJob src sel rfl
  obtain ⟨z, hz, site⟩ := (Standard.Denotation.installation b job).2.2
  obtain ⟨sc, hd, _⟩ := Elaboration.Job.install.inj site
  have active : z.before.rules = some r := z.through.rules_eq.symm.trans b.files.extension.rules_eq
  have eq : z.decl.val = .relations ts ms rs := congrArg (·.val) hd
  exact ⟨z, hz, sc ▸ pathEq, eq, ready z.install.extension active own eq z.install.justified⟩

private theorem noBatch (k : Key) (no : installs f = false) (old : w.lookup k = none)
    (absent : v.bodyAt k = none) : v.lookup k = none := by
  induction f with
  | id | note | replace => exact old
  | install => cases no
  | add w j ty rhs _ g =>
    by_cases eq : k = j
    · subst j
      simp [World.extend, World.extendAt] at absent
    · simp [World.extend, eq, old]
  | @comp u z v f g ih jh =>
    have h := Bool.or_eq_false_iff.mp no
    have mid : z.bodyAt k = none := by
      cases q : z.bodyAt k with
      | none => rfl
      | some c => obtain ⟨_, found, _⟩ := g.body c q; cases absent.symm.trans found
    exact jh h.2 (ih h.1 old mid) absent

theorem opaqueKey (x : Entry (Adapter.fragment a.group.linked)) :
    let k := s.key (Adapter.spelling a.group.linked x)
    w.lookup k = none ∧ v.bodyAt k = none := by
  let b := a.group.linked
  let k := s.key (Adapter.spelling b x)
  have found := Adapter.lookup_exact b a.advertised x
  have free : a.prev.frame.lookup k = none := Adapter.fresh b a.advertised _ _ found
  have empty : (Adapter.frame b a.assignment).bodyAt k = none := by
    simp [Adapter.frame, World.frame, World.batch, World.batchAt, k, found]; rfl
  exact ⟨(congrArg (fun x : Frame => x.lookup k = none) a.same).mpr free,
    (congrArg (fun x : Frame => x.bodyAt k = none) a.after).mpr empty⟩

include a in
theorem batch : installs f = true := by
  let x : Entry (Adapter.fragment a.group.linked) := ⟨_, .rel ⟨0, a.group.linked.wf.1⟩⟩
  cases h : installs f with
  | true => rfl
  | false =>
    obtain ⟨free, absent⟩ := opaqueKey a x
    exact nomatch (noBatch f _ h free absent).symm.trans (a.canonical f (.id v) x)

theorem facts_eq (M : Interpretation a.prev.frag) (data : HasData a.prev M)
    (lists : @Model.reduct M.types _ _ a.prev.lists M.terms = @Lists.model M.types)
    (δ : TyEnv a.group.linked.ps.length) :
    letI := M.types
    facts a M.terms δ = a.group.linked.block.denotes M.terms δ := by
  let _ := M.types
  funext i; apply Set.ext
  exact fun xs => a.reading.derives_iff ⟨data, lists, Installed.realizes _ _⟩ i xs

include f in
theorem designated : specification a (runtime a.prev) a.assignment := by
  let _ := a.prev.types
  let g := a.retained f (.id v)
  let δ : TyEnv a.group.linked.ps.length := fun _ => ⟨Bool, false⟩
  have h := g.laws δ
  refine ⟨h.data, h.lists, ?_, a.meaning.2⟩
  intro i ν
  rw [facts_eq a (runtime a.prev) h.data h.lists]
  exact a.meaning.1 i ν

private theorem move {F : Fragment} {T U : TypeModel} (h : T = U) (M : @Model T F) :
    Interpretation.mk T M = Interpretation.mk U (h ▸ M) := by cases h; rfl

theorem runtime_eq :
    (runtime v).reduct (a.embed f) = join (runtime a.prev) a.assignment := by
  have eq := congrArg Frame.types a.after
  have moved := congrArg (Interpretation.reduct (a.embed f)) (move eq v.runtime)
  exact moved.trans (congrArg (Interpretation.mk a.prev.types) (a.reduct f (.id v)))

open Standard.Denotation.Whole (ReferenceAt opaque_value)

private theorem moved_value {F} {N M : Interpretation F} (h : N = M) {t} (c : F.Const t) :
    HEq (N.terms t c) (M.terms t c) := by cases h; rfl

theorem reference {P : InstallPolicy} (ref : ∀ x : Entry (Adapter.fragment a.group.linked),
    ReferenceAt P (s.key (Adapter.spelling a.group.linked x)))
    (C : Development.Contract w.frag) (N : Interpretation v.frag) (ok : N ∈ (follow P f C).admitted) :
    N.reduct (Hom.right.comp (a.embed f)) = ⟨a.prev.types, a.assignment⟩ := by
  have saved (t) (x : (Adapter.fragment a.group.linked).Const t) :=
    opaque_value (ref ⟨t, x⟩) f C (opaqueKey a ⟨t, x⟩).1 (a.canonical f (.id v) ⟨t, x⟩)
      (opaqueKey a ⟨t, x⟩).2 N ok
  have types : a.prev.types = N.types :=
    (congrArg Frame.types a.after).symm.trans (saved _ (.rel ⟨0, a.group.linked.wf.1⟩)).1
  cases N with
  | mk T M =>
    cases types
    apply congrArg (Interpretation.mk a.prev.types)
    funext t c
    exact eq_of_heq ((saved t c).2.trans (moved_value (runtime_eq a f) (Sum.inr c)))

theorem candidate_eq (N : Interpretation v.frag) (M : @Model a.prev.types a.prev.frag)
    (prev : N.reduct (Hom.left.comp (a.embed f)) = ⟨_, M⟩)
    (new : N.reduct (Hom.right.comp (a.embed f)) = ⟨_, a.assignment⟩) :
    N.reduct (a.embed f) = join ⟨_, M⟩ a.assignment := by
  cases N with
  | mk T Y =>
    have types : T = a.prev.types := congrArg Interpretation.types prev
    cases types
    apply congrArg (Interpretation.mk a.prev.types)
    funext ty c
    cases c with
    | inl c => exact eq_of_heq (moved_value prev c)
    | inr c => exact eq_of_heq (moved_value new c)

theorem predicate_only (plain : ¬ generates a.group.members)
    (M : Interpretation a.prev.frag) (Y : @Model M.types (Adapter.fragment a.group.linked))
    (data : HasData a.prev M) (lists : @Model.reduct M.types _ _ a.prev.lists M.terms = @Lists.model M.types) :
    specification a M Y ↔ Y = Adapter.logicalModel a.group.linked plain M.terms := by
  let _ := M.types
  have predicates (i) (δ) :
      Adapter.logicalModel a.group.linked plain M.terms _ (.rel i) δ = characteristic (facts a M.terms δ) i := by
    rw [facts_eq a M data lists, Adapter.logical_value]
  constructor
  · intro ok
    funext t c δ
    cases c with
    | rel i => exact (ok.2.2.1 i δ).trans (predicates i δ).symm
    | extra h _ => exact (plain h).elim
  · rintro rfl
    exact ⟨data, lists, predicates, fun h => (plain h).elim⟩

theorem generated_table (M : Interpretation a.prev.frag)
    (data : HasData a.prev M) (lists : @Model.reduct M.types _ _ a.prev.lists M.terms = @Lists.model M.types)
    (hg : generates a.group.members = true) (C : Adapter.Carriers a.group.linked M.types)
    (eqs : ∀ δ, Generation.EqualArgs M.types a.group.linked.sig δ)
    (level : Fin a.group.members.length → Nat) (ready : Adapter.ModesReady a.group.linked)
    (total : ∀ δ, Adapter.Totality.Checked a.group.linked (T := M.types) M.terms level δ (eqs δ)) :
    letI := M.types
    ∃! Y, specification a M Y ∧
      ∀ x δ, Adapter.Meaning a.group.linked C M.terms δ x (Y _ (.extra hg x) δ) := by
  let _ := M.types
  let b := a.group.linked
  let Y : Model (Adapter.fragment b)
    | _, .rel i, δ => (Compile.declaration b.block i).value (Compile.model M.terms) δ
    | _, .extra _ x, δ => Adapter.evaluate b C M.terms δ (eqs δ) level ready (total δ) x
  have rel i δ : Y _ (.rel i) δ = characteristic (facts a M.terms δ) i := by
    rw [facts_eq a M data lists]; exact Compile.value_eq M.terms δ b.block i
  have ops x δ : Adapter.Meaning b C M.terms δ x (Y _ (.extra hg x) δ) :=
    Adapter.evaluate_correct b C M.terms δ (eqs δ) level ready (total δ) x
  refine ⟨Y, ⟨⟨data, lists, rel, fun _ => ⟨C, ops⟩⟩, ops⟩, ?_⟩
  rintro Z ⟨ok, ops'⟩
  funext t c δ
  cases c with
  | rel i => exact (ok.2.2.1 i δ).trans (rel i δ).symm
  | extra _ x => exact Adapter.meaning_unique b C M.terms δ x (ops' x δ) (ops x δ)

theorem frozen_iff (plain : ¬ generates a.group.members) (M : @Model a.prev.types a.prev.frag)
    (data : HasData a.prev ⟨_, M⟩) (lists : @Model.reduct a.prev.types _ _ a.prev.lists M = @Lists.model a.prev.types) :
    letI := a.prev.types
    specification a ⟨_, M⟩ a.assignment ↔
      ∀ δ, a.group.linked.block.denotes M δ = a.group.linked.block.denotes a.prev.runtime δ := by
  let _ := a.prev.types
  have eq (δ) := facts_eq a ⟨_, M⟩ data lists δ
  constructor
  · intro ok δ
    have forms := funext fun i => (ok.2.2.1 i δ).symm.trans (a.meaning.1 i δ)
    simpa only [eq, relations_characteristic] using congrArg relations forms
  · intro same
    refine ⟨data, lists, ?_, fun h => (plain h).elim⟩
    intro i δ
    rw [eq, same]
    exact a.meaning.1 i δ

end Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs.Proofs
