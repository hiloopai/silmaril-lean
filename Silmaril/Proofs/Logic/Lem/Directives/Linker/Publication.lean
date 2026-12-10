module

public import Silmaril.Logic.Lem.Directives.Linker.Presentation
public import Silmaril.Logic.Lem.Directives.Linker.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Proofs
open Elaboration

theorem promised_shape {t w s l x y src p v b}
    (h : Preserves t w s ⟨l, .spec x (some y) src⟩ p v)
    (found : (s.install p (.spec x (some y) src)).promisedKey x.val = some b) :
    ∃ sig, SpecifiesIn s.visible src sig ∧ ∃ key : Shape.Scheme sig.scheme,
      Shape.TypeOf s.visible sig.params src.body.val key.val ∧ b = ⟨sig.scheme, key⟩ := by
  cases h with
  | ignore h | metadata h _ _ => cases h
  | typeRep h => cases h with | typeRep h => cases h
  | spec h =>
    cases h with
    | spec _ hs shape =>
      cases shape with
      | none =>
        simp [Scope.install, specPub, Scope.advance, Scope.promisedKey, Scope.specify] at found
        obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp found
        have mem : (x.val, b) ∈ s.pendingKeys.filter (fun e => e.1 != x.val) := by rw [eq]; simp
        simp at mem
      | some k =>
        refine ⟨_, hs, k.val, k.property, ?_⟩
        simpa [Scope.install, specPub, Scope.advance, Scope.promisedKey, Scope.specify] using found.symm

theorem published_alias (s : Scope) (d : Surface.DeclNode) (sym : Subject) (x : String) :
    let out := s.install (adminPub s sym (.ascii x true)) d
    out.visible.values.lookup x = some sym.key ∧ out.exports.values.lookup x = some sym.key := by
  by_cases pending : localPromise s sym.key
  · have key := of_decide_eq_true (Bool.and_eq_true_iff.mp pending).1
    simp [Scope.install, Scope.publish, adminPub, pending, Namespace.overlay, Namespace.values, ← key]
  · simp [Scope.install, Scope.publish, adminPub, pending, Namespace.overlay, Namespace.values]

private theorem rows (s : Scope) (d : Surface.DeclNode) (sym : Subject) (op : Admin) :
    (s.install (adminPub s sym op) d).visible.symbols.sources =
      (sym.key, d) :: s.visible.symbols.sources := by
  cases op <;> try rfl
  case ascii _ publicName =>
    cases publicName <;> simp only [adminPub] <;> first | rfl | (split <;> rfl)

theorem published_metadata {s d sym op t} (m : Metadata s d sym op) (on : installs t d) :
    operations (s.install (adminPub s sym op) (.directive d)).visible t sym =
      op :: operations s.visible t sym := by
  have same : (sym.kind == sym.kind) = true := by cases sym.kind <;> rfl
  simp [operations, annotations, rows, on, m.operation, same]

private theorem no_template {t s p name k x count rhs}
    (h : TemplateAt t s (.directive (.asciiRep .all .function p name)) k x count rhs) : False := by
  cases h with | binding h => cases h

private theorem no_step {t s p name l pub a v cs}
    (h : Installs t a s ⟨l, .directive (.asciiRep .all .function p name)⟩ pub v cs) : False := by
  cases h with
  | fresh _ plan | replace _ plan => cases plan with | template h => exact no_template h

private theorem ascii_site {t s p name l pub a v}
    (h : Preserves t a s ⟨l, .directive (.asciiRep .all .function p name)⟩ pub v) :
    ∃ k, Address s.visible .function p k ∧ simpleAscii name ∧
      pub = adminPub s ⟨.function, k⟩ (.ascii name true) := by
  cases h with
  | spec h | ignore h => cases h
  | typeRep h => cases h with | typeRep bad => cases bad
  | metadata h => cases h with | admin _ m => cases m with | ascii addr ok => exact ⟨_, addr, ok, rfl⟩

private theorem linked_value {r : Rules} {D : Core.TypeModel} {inputs owner p name s pub l a v}
    (b : DevelopmentWith r D inputs) (path : s.path = owner) (valid : pub.valid s)
    (job : Job.install s ⟨l, .directive (.asciiRep .all .function p name)⟩ pub ∈ b.files.jobs)
    (h : Preserves r.target a s ⟨l, .directive (.asciiRep .all .function p name)⟩ pub v) :
    LinkedAlias b.world owner p name := by
  obtain ⟨_, _, _, _, _, alts⟩ := b.installed job
  obtain ⟨k, addr, ok, rfl⟩ := ascii_site h
  obtain ⟨vis, exp⟩ := published_alias s (.directive (.asciiRep .all .function p name)) ⟨.function, k⟩ name
  refine ⟨s, k, _, path, addr, ok, valid, vis, exp, ?_⟩
  by_cases wait : localPromise s k
  · have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp wait).1
    rcases b.pendingAlias (x := k.getLast?.getD "") (y := name) job (by simp [adminPub, wait]) with
      ⟨sig, c, old, actual⟩ | ⟨sig, z, old, actual, profile⟩
    · exact .inr (.inl ⟨_, sig, c, eq, old, eq.symm ▸ actual⟩)
    · exact .inr (.inr ⟨_, sig, z, eq, old, eq.symm ▸ actual, profile⟩)
  · left
    refine ⟨?_, ?_⟩
    · intro x eq
      simp [localPromise, eq, Scope.key, Scope.promised] at wait ⊢
      grind
    · rcases alts (name, k) (by simp [adminPub, wait]) with ⟨_, _, _, hk⟩ | ⟨_, _, _, hk⟩
      · exact .inl (Option.isSome_iff_exists.mpr ⟨_, hk⟩)
      · exact .inr (Option.isSome_iff_exists.mpr ⟨_, hk⟩)

theorem linked_ascii {r : Rules} {D : Core.TypeModel} {inputs owner p name}
    (b : DevelopmentWith r D inputs)
    (covers : Accounts r.target r (.directive (.asciiRep .all .function p name)))
    (src : InSources inputs owner (.directive (.asciiRep .all .function p name))) :
    LinkedAlias b.world owner p name := by
  obtain ⟨s, l, pub, path, valid, job⟩ := b.adaptedJob src rfl rfl
  obtain ⟨w, i, f, _, _, _⟩ := b.installed job
  have hr := (i.extension.comp f).rules_eq.symm.trans b.files.extension.rules_eq
  have h := covers.direct (i.direct hr (fun _ h => no_step (covers.step h)))
  exact linked_value b path valid job h

theorem linked_ascii_or_unavailable {r : Rules} {D : Core.TypeModel} {inputs owner p name}
    (b : DevelopmentWith ((Unavailable.rules r.target).union r rfl) D inputs) (checked : b.separated)
    (covers : Accounts r.target r (.directive (.asciiRep .all .function p name)))
    (src : InSources inputs owner (.directive (.asciiRep .all .function p name))) :
    LinkedAlias b.world owner p name ∨ UnavailableAlias b.world owner p name := by
  obtain ⟨s, l, pub, path, valid, job⟩ := b.adaptedJob src rfl rfl
  obtain ⟨w, i, f, _, _, _⟩ := b.installed job
  have hr := (i.extension.comp f).rules_eq.symm.trans b.files.extension.rules_eq
  rcases i.direct hr (fun _ h => h.elim False.elim (fun ok => no_step (covers.step ok))) with h | h
  · cases h.1 with
    | «alias» hm hx hk hs ascii =>
      obtain ⟨_, sig, _, typed, vis, exp, recorded⟩ := b.unavailableAlias job (.head [])
      exact .inr ⟨s, _, sig, path, .value hm hx hk, ascii, typed, valid, vis, exp,
        b.noImplementation checked recorded (.id _)⟩
  · exact .inl (linked_value b path valid job (covers.direct h))

end Silmaril.Logic.Lem.Directives.Linker.Proofs
