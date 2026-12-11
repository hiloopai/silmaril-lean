module

public import Silmaril.Proofs.Logic.Lem.Indreln.Source.Mapped.Whole.Inputs.Table
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage.Inputs.Proofs
open Core Development
open Elaboration (World Frame Extension Entry)
open Standard.Denotation.Whole (ReferenceAt opaque_value)

variable {w v : World} {f : Extension w v} {t level s ts rs cs p}
  (u : Site t level f s ts rs cs p)

theorem operations : Operations (s := s) u.world.runtime u.group.lib :=
  ⟨u.laws.data, u.laws.lists, rfl, rfl, fun _ _ _ h => h⟩

theorem installed : Matches u.world.runtime u.group (u.full.eqArgs u.group.sig _ Fin.elim0) u.codecs
    (u.group.model u.full u.codecs) := by
  rw [← runtime_table]
  exact correctness _ _ _ _ (operations u)

private theorem move {F : Fragment} {T U : TypeModel} (h : T = U) (M : @Model T F) :
    Interpretation.mk T M = Interpretation.mk U (h ▸ M) := by cases h; rfl

theorem runtime_eq :
    (runtime v).reduct u.embed = join (runtime u.world) (u.group.model u.full u.codecs) := by
  have moved := congrArg (Interpretation.reduct u.embed) (move u.types v.runtime)
  exact moved.trans (congrArg (Interpretation.mk u.world.types) (u.reduct (.id v)))

theorem designated : realizes u (runtime v) := by
  unfold realizes
  rw [runtime_eq]
  exact (admitted_primitives _ _ _).mpr ⟨rfl, operations u, installed u⟩

theorem fresh (x : Entry u.group.fragment) : w.lookup (s.key (u.group.spelling x)) = none :=
  (congrArg (fun a : Frame => a.lookup (s.key (u.group.spelling x)) = none) u.same).mpr
    (u.group.new_key u.advertised _ x (u.group.lookup_exact u.advertised x))

private theorem value {F} {N M : Interpretation F} (h : N = M) {ty} (c : F.Const ty) :
    HEq (N.terms ty c) (M.terms ty c) := by cases h; rfl

theorem reference {P : InstallPolicy} (ref : ∀ x : Entry u.group.fragment, ReferenceAt P (s.key (u.group.spelling x)))
    (absent : ∀ x : Entry u.group.fragment, v.bodyAt (s.key (u.group.spelling x)) = none)
    (C : Development.Contract w.frag) (N : Interpretation v.frag) (ok : N ∈ (follow P f C).admitted) :
    N.reduct (Hom.right.comp u.embed) = ⟨u.world.types, u.group.model u.full u.codecs⟩ := by
  have saved (ty) (x : u.group.fragment.Const ty) :=
    opaque_value (ref ⟨ty, x⟩) f C (fresh u ⟨ty, x⟩) (u.canonical (.id v) ⟨ty, x⟩) (absent ⟨ty, x⟩) N ok
  have types := u.types.symm.trans (saved _ (.rel ⟨0, u.group.wf.1⟩)).1
  cases N with
  | mk T M =>
    cases types
    apply congrArg (Interpretation.mk u.world.types)
    funext ty c
    exact eq_of_heq ((saved ty c).2.trans (value (runtime_eq u) (Sum.inr c)))

theorem candidate_eq (N : Interpretation v.frag) (M : @Model u.world.types u.world.frag)
    (prev : N.reduct (Hom.left.comp u.embed) = ⟨_, M⟩)
    (new : N.reduct (Hom.right.comp u.embed) = ⟨_, u.group.model u.full u.codecs⟩) :
    N.reduct u.embed = join ⟨_, M⟩ (u.group.model u.full u.codecs) := by
  cases N with
  | mk T Y =>
    have types : T = u.world.types := congrArg Interpretation.types prev
    cases types
    apply congrArg (Interpretation.mk u.world.types)
    funext ty c
    cases c with
    | inl c => exact eq_of_heq (value prev c)
    | inr c => exact eq_of_heq (value new c)

open Standard.Denotation.Whole (inputLaw)

theorem nested_union {r span} (on : w.rules = some r) (hit : hasNested rs cs) (batch : installs f)
    (x : Reconstruction.Whole.Installation (Reconstruction.Whole.Contract.union (contract t level) Source.Coverage.contract)
      f s ⟨span, .relations ts rs cs⟩ p) :
    inputLaw pinned (Standard.Denotation.Whole.Meaning.union (meaning t level) Source.Coverage.Inputs.meaning) x ↔
      Reconstruction.Whole.Contract.Law.union (law t level) Source.Coverage.law x := by
  rw [Standard.Denotation.Whole.pinned_input_iff x batch]
  have no : ¬ Source.Coverage.contract f s ⟨span, .relations ts rs cs⟩ p x.plan :=
    fun ⟨a, _⟩ => no_direct hit (Adapter.realized_of_justified ((Source.Coverage.evidence_iff on).mp ⟨a⟩) (.id v))
  constructor
  · intro ok
    have h := x.authorized.resolve_right no
    exact .inl ⟨⟨x.plan, h, x.trees⟩, rfl, (ok.1 h).1⟩
  · intro ok
    obtain ⟨a, rfl⟩ := (nested_matches hit on x).mp ok
    exact ⟨fun _ => ⟨a.matched _, fun _ _ _ _ b _ => designated b⟩, fun h => (no h).elim⟩

theorem at_job {r d} (own : Adapter.OwnsRelations r) (hit : hasNested rs cs)
    (hr : w.rules = some ((policy r.target level).union r rfl)) (i : Elaboration.CheckedInstallation w s d p)
    (src : d.val = .relations ts rs cs) : Nonempty (Site r.target level i.extension s ts rs cs p) := by
  cases d with
  | mk span node =>
    cases src
    exact Coverage.nested own hit i.extension hr i.justified

theorem issued {r span} (incl : (policy t level).Included r) (on : w.rules = some r)
    (hook : Elaboration.GroupExpressionHook w) (supply : Supply w.types) (hints : Surface.Rule → Option Surface.Ty)
    (a : Elaboration.Installation w s ⟨span, .relations ts rs cs⟩ p)
    (ok : Mapped.install incl on s ⟨span, .relations ts rs cs⟩ p hook supply hints = .ok a) :
    installs a.extension = true ∧ (Development.Target.hol.equations a.extension) = [] := by
  cases hg : withHints w s hook hints span rs cs with
  | error h => simp [Mapped.install, hg, Except.bind] at ok
  | ok g =>
    simp only [Mapped.install, hg, Except.bind] at ok
    split at ok
    · contradiction
    · split at ok
      · cases ok; exact ⟨rfl, rfl⟩
      · contradiction

end Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage.Inputs.Proofs
