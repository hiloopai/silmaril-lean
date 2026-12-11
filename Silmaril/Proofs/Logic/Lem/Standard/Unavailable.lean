module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # Inverting ordinary type-only Lem installations -/

namespace Silmaril.Logic.Lem.Standard.Proofs
open Elaboration

private abbrev owners := ["BitwiseCompatibility"] :: Library.Adapter.libraryOwners.map fun n => [n]

variable {t : Surface.Target} {w v : Frame} {s : Scope} {l : Surface.Span}
variable {x : Surface.Name} {ascii : Option String} {ty : Surface.Scheme} {sig : Signature}
variable {p : Publication}

private theorem atOwner {k} (ordinary : s.path ∉ owners) (key : s.key x.val = k)
    (owner : k.dropLast ∈ owners) : False :=
  ordinary (by simpa [← key, Scope.key] using owner)

private theorem direct (a : Prepared t) (ordinary : s.path ∉ owners)
    (h : a.rules.declaration w s ⟨l, .spec x ascii ty⟩ p v)
    (absent : p.unavailable = some (x.val, ascii, sig)) (no : p.awaitUndefined = false) :
    Unavailable.Inactive.Origin t x.val ascii s.remaining.tail := by
  change ((a.numberRules.declaration .. ∨ a.externalRules.declaration ..) ∨ _) ∨ _ at h
  rw [a.external_iff, Prepared.numberRules, numbersAt_rules] at h
  rcases h with ((arith | (rep | wait | localSpec | missing) | ((sites | basic | structural | desc) | word) | coll) | qualified) |
    ((lib | ls | recurs) | ((((dt | n) | pat) | sug) | cls)) | (rel | ((ord | dir) | (tok | comb)))
  · cases arith; cases absent
  · obtain ⟨_, site, _⟩ := rep; cases site
  · cases wait
  · rcases localSpec.2.1 (by simp [absent]) with bad | ⟨_, _, _, eq, body⟩
    · simp [no] at bad
    · cases Option.some.inj (eq.symm.trans absent); exact body
  · rcases missing.1 with unbound | extremum
    · cases unbound with
      | spec o _ key => exact (atOwner ordinary key (by cases o <;> decide)).elim
    · cases extremum; cases absent
  · cases sites.1 with
    | missing key =>
      unfold Library.Numbers.Sites.unavailable at key
      split at key <;> first | contradiction | exact (atOwner ordinary ‹_ = ["Num_extra", _]› (by decide)).elim
  · cases basic.2 <;> cases ‹Library.Basic.Specifies ..› <;> simp_all [owners, Library.Adapter.libraryOwners]
  · cases structural.1
  · cases desc.2.2.2.1; cases absent
  · cases word with
    | symbol => cases absent
    | inactive _ src =>
      cases src with
      | intro _ _ path => exact (ordinary (path.symm ▸ List.mem_cons_self ..)).elim
    | site eq =>
      cases ascii with
      | some => simp [Library.Word.site?] at eq
      | none => exact (atOwner ordinary (Library.Word.ocaml_spec eq).2.1 (by decide)).elim
  · cases coll; cases absent
  · cases qualified; cases absent
  · cases lib.2; cases absent
  · cases ls.2.1 with
    | missing key =>
      unfold Library.Transform.unavailable? at key
      split at key
      all_goals first
        | exact (atOwner ordinary ‹_ = ["Transform", _]› (show ["Transform"] ∈ owners by decide)).elim
        | simp [guard] at key
  · rcases recurs with ⟨_, _, _, _, _, _, e, _⟩ |
      ⟨_, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, pub, _⟩
    all_goals first | cases e | subst p; cases absent
  · obtain ⟨_, _, _, e, _⟩ := dt; cases e
  · cases n with | spec h => cases h; cases absent
  · contradiction
  · contradiction
  · cases cls with
    | mk _ _ _ _ inst => cases inst <;> contradiction
  · obtain ⟨_, src, _⟩ := rel; cases src.original
  · cases ord.1
  · cases dir <;> cases ‹Directives.Linker.Plans ..› <;> cases absent
  · contradiction
  · contradiction

private theorem noStep (a : Prepared t) {cs}
    (h : a.rules.declarationStep w s ⟨l, .spec x ascii ty⟩ p v cs) : False := by
  rcases h with imp | ((lib | ls | recurs) | ((((dt | n) | pat) | sug) | cls)) | (rel | ((ord | dir) | (tok | comb)))
  all_goals try contradiction
  · exact a.noImportDeclStep imp
  · obtain ⟨_, _, _, _, _, _, eq, _⟩ := pat; cases eq
  · cases ord.1 <;> cases ‹Directives.Linker.Plans ..›
    all_goals cases ‹Directives.Linker.TemplateAt ..›; cases ‹Directives.Linker.BindingAt ..›

  · rcases dir with dir | field
    · cases dir <;> cases ‹Directives.Linker.Plans ..›
      all_goals cases ‹Directives.Linker.TemplateAt ..›; cases ‹Directives.Linker.BindingAt ..›
    · cases field

public theorem inactiveSpec {ss} (b : Linked t ss) {s d x ascii sig prior}
    (job : Job.install s d (Unavailable.specPub x ascii sig) ∈ b.development.files.jobs)
    (ordinary : s.path ∉ (["BitwiseCompatibility"] :: Library.Adapter.libraryOwners.map fun n => [n]))
    (checked : b.development.separated) (ext : Extension prior b.development.world) :
    prior.lookup (s.key x) = none ∧ prior.familyAt (s.key x) = none ∧
    ∃ n ty, d.val = .spec n ascii ty ∧ n.val = x ∧ SpecifiesIn s.visible ty sig ∧
    ∃ f ∈ b.source.inputs, ∃ owner, moduleName f = some owner ∧ s.sourceFile = some f ∧
      BlockIn [owner] f.decls s.path s.block ∧
      ∃ pre rest, s.block = pre ++ d :: rest ∧ s.remaining = d :: rest ∧
        Unavailable.Inactive.Origin t x ascii rest := by
  obtain ⟨n, ty, form, name, typed, _, mem⟩ :=
    b.development.unavailableSpec job (x := x) (ascii := ascii) (sig := sig) rfl
  obtain ⟨hv, hf⟩ := b.development.noImplementation checked mem ext
  obtain ⟨f, member, owner, modName, file, block, pre, rest, _, _, pos, cursor, _⟩ :=
    b.development.install_site job
  refine ⟨hv, hf, n, ty, form, name, typed, f, member, owner, modName, file, block, pre, rest, pos, cursor, ?_⟩
  obtain ⟨before, i, tail, _⟩ := b.development.installed job
  have hr := (i.extension.comp tail).rules_eq.symm.trans b.development.files.extension.rules_eq
  cases d; cases form; subst x
  have law := i.direct hr (fun _ => noStep b.prepared)
  have body := direct b.prepared ordinary law (sig := sig) rfl rfl
  simpa [cursor] using body

end Silmaril.Logic.Lem.Standard.Proofs
