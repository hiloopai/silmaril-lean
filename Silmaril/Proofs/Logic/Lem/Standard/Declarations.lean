module
public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Coverage

namespace Silmaril.Logic.Lem.Standard.Proofs
open Elaboration

/-- Only dedicated declaration nodes have an exclusive owner.
Plain definitions, specifications and directives can have several. -/
private def owner (t : Surface.Target) (w : Frame) (s : Scope) (d : Surface.Decl)
    (p : Publication) (v : Frame) : Prop :=
  match d.val with
  | .relations .. => Indreln.Source.Adapter.Justified t w s d p v
  | .value (.recursive ..) => (Recursion.Source.policy t).declaration w s d p v
  | .classDef .. | .instanceDef .. => Classes.Adapter.DeclarationRule t w s d p v
  | _ => True

variable {t : Surface.Target} {w v : Frame} {s : Scope} {d : Surface.Decl} {p : Publication}

private theorem lib {D} (h : Library.Adapter.Declaration t D w s d p v) : owner t w s d p v := by
  cases h <;> try trivial
  case symbol =>
    cases ‹Library.Adapter.Origin ..› with
    | external eq _ => cases d; cases eq; trivial
    | boolean eq _ _ _ _ =>
      unfold Library.Boolean.binding? at eq
      split at eq <;> simp_all [owner]

private theorem recurs (h : (Recursion.Source.policy t).declaration w s d p v) : owner t w s d p v := by
  have orig := h
  rcases h with (⟨_, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, e, _⟩)
  · simpa [owner, e] using orig
  · simp [owner, e]

private theorem classes (h : Classes.Adapter.DeclarationRule t w s d p v) : owner t w s d p v := by
  have orig := h
  cases h with
  | mk _ _ _ _ inst =>
    cases inst with
    | cls _ eq _ _ _ => simpa [owner, eq] using orig
    | instanceDef _ _ e _ _ _ _ => cases d; cases e; exact orig
    | specification _ _ _ _ eq => simp [owner, eq]
    | value _ _ _ eq _ _ => unfold Classes.Adapter.binding at eq; split at eq <;> simp_all [owner]

private theorem dirs {cmd} (h : Directives.Linker.Plans t s d.val cmd) : owner t w s d p v := by
  cases d
  cases h <;> try trivial
  case typeRep eq => cases eq; trivial
  case template eq =>
    cases eq <;> try trivial
    case binding => cases ‹Directives.Linker.BindingAt ..› <;> trivial

private theorem dispatch (a : Prepared t)
    (h : a.rules.declaration w s d p v ∨ ∃ cs, a.rules.declarationStep w s d p v cs) :
    owner t w s d p v := by
  rcases h with h | ⟨cs, h⟩
  · rcases h with ((l | r) | ((((dt | n) | pat) | sug) | cls)) | (rel | (dir | comb))
    · exact lib l.2
    · exact recurs r
    · obtain ⟨_, _, _, e, _⟩ := dt; simp [owner, e]
    · cases d; cases n.1; trivial
    · exact pat.elim
    · exact sug.elim
    · exact classes cls
    · have orig : Indreln.Source.Adapter.Justified t w s d p v := rel
      obtain ⟨_, src, _⟩ := rel
      simpa [owner, src.original] using orig
    · cases dir <;> apply dirs <;> assumption
    · exact comb.elim
  · rcases h with ((l | r) | ((((dt | n) | pat) | sug) | cls)) | (rel | (dir | comb))
    all_goals try contradiction
    · obtain ⟨_, _, _, _, _, _, eq, _⟩ := pat
      unfold Pattern.Linker.lhs? at eq
      split at eq <;> simp_all [owner]
    · cases dir <;> apply dirs <;> assumption

public theorem relations (a : Prepared t) : Indreln.Source.Adapter.OwnsRelations a.rules :=
  fun _ _ _ _ _ _ _ _ h => dispatch a h

public theorem recursion (a : Prepared t) (ts bs) :
    Recursion.Source.Governed a.rules (.value (.recursive ts bs)) :=
  fun _ _ _ _ _ h => dispatch a h

public theorem classDef (a : Prepared t) (flag x arg ms) :
    Classes.Adapter.Governed a.rules (.classDef flag x arg ms) :=
  fun _ _ _ _ _ h => dispatch a h

public theorem instanceDef (a : Prepared t) (flag q c arg ds) :
    Classes.Adapter.Governed a.rules (.instanceDef flag q c arg ds) :=
  fun _ _ _ _ _ h => dispatch a h

end Silmaril.Logic.Lem.Standard.Proofs
