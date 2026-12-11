module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites.Thms

/-! # Reading original library headers at the preceding world -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites
open Core Elaboration Reconstruction Library

local instance : DecidableEq Surface.Target := fun t u =>
  decidable_of_iff (t == u) (by cases t <;> cases u <;> simp +decide)

variable (P : Word.Profile) (t : Surface.Target)

variable {w v : World}

def header? (s : Scope) (d : Surface.Decl) (pub : Publication) (f : Extension w v) :
    Option (PLift (Header P t s f d pub)) :=
  match f with
  | .id w =>
    match d with
    | ⟨_, .directive (.typeRep dst id ps ⟨l, .backend text args⟩)⟩ =>
      match known : s.visible.typeAt (components id) with
      | none => none
      | some c =>
        if ok : dst = t ∧ s.path = c.modulePath ∧ pub = typePub c ∧
            (wordToken t).isSome ∧ Word.typeRepOK t P c ps (.backend text args) then
          have h := (spelling_iff ok.2.2.2.1).mp ok.2.2.2.2
          some ⟨.carrier ⟨id, ps, l, text, args, by rw [ok.1], c, known, ok.2.1, h, ok.2.2.1⟩⟩
        else none
    | ⟨_, .directive (.renameModule ts name)⟩ =>
      if ok : selected t ts ∧ wordModule s.path name.val ∧ pub = Adapter.renameSite then
        some ⟨ok.2.2.symm ▸ .rename ok.1 ok.2.1⟩
      else none
    | ⟨_, .directive (.termination ts id auto)⟩ =>
      match found : Directives.resolver w s.visible .function (components id) with
      | none => none
      | some info =>
        if ok : selected t ts ∧ info.arity > 0 ∧ pub = {} then
          some ⟨.request ⟨w, ts, id, auto, info, rfl, rfl, ok.1, found, ok.2.1, ok.2.2, rfl⟩⟩
        else none
    | ⟨_, .directive (.compileMessage ts ⟨x, []⟩ _)⟩ =>
      match found : Numbers.Sites.unavailable t (s.key x.val), vacant : w.lookup (s.key x.val) with
      | some a, none =>
        if ok : selected t ts ∧ s.exports.unavailableAt (s.key x.val) = some ⟨[], a⟩ ∧
            pub = Numbers.Sites.warningSite x.val then
          some ⟨ok.2.2.symm ▸ .warning ok.1 found ok.2.1 vacant⟩
        else none
      | _, _ => none
    | _ => none
  | _ => none

/-- Combine with any expression reader. The word profile and its
realization in the prepared type model are fixed for the entire run. -/
def reader {r : Rules} {D : TypeModel} (ht : r.target = t) (m : P.Realizes D) :
    Whole.InstallReaderAt (law P t (table P)) (some r) D :=
  fun {w s d pub} hr hd i => (header? P t s d pub i.extension).map fun ⟨h⟩ =>
    let x := certificate (by rw [hr, Option.map_some, ht]) h
    ⟨x, certified x (hd.symm ▸ m)⟩

end Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites
