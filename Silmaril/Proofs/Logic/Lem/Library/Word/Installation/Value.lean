module

public import Silmaril.Logic.Lem.Library.Word.Installation.Defs
public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Thms

namespace Silmaril.Logic.Lem.Library.Word.Installation.Proofs
open Core Elaboration Development CrossTarget.Scheduled
variable {t : Surface.Target} {p : Standard.Prepared t} {r : Rules} {inc : Component p.rules r p.types}
    {w v : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}

private theorem recognized {P : Profile} {D : TypeModel} (h : P.Realizes D)
    {src : Surface.TypeDef} {c : TypeCtor} (ok : opaque? P src = some c) :
    D.interpret c = (P.extend .unit).interpret c := by
  unfold opaque? at ok
  split at ok
  · split at ok
    · cases ok; exact h.word
    · split at ok
      · cases ok; exact h.witness
      · cases ok
  · obtain ⟨n, hit, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact (h.widths _ n hit).trans (P.index_operator .unit _ n hit).symm
  · cases ok

public theorem carrier (a : Carrier p f s d pub) : a.Agrees w.types :=
  recognized (a.types.symm ▸ p.machine) a.recognized

private theorem wrapper {on : w.rules = some r} {hd : w.types = p.types} {e : Symbol}
    (h : Numbers.Installation.Defines e.key (e.body.map (inclusion p inc on hd)) f) :
    w.lookup e.key = none ∧ installs f = false ∧
    Stored v e.key (s := e.scheme) (e.body.map ((inclusion p inc on hd).comp f.hom)) ∧
    e.Realized p.backend (Standard.wordProfile p.size) p.types v.frame := by
  cases h with
  | add fresh =>
    refine ⟨fresh, rfl, ?_, e.realize (imports p inc on hd)⟩
    rw [Term.map_comp]
    exact World.saves w e.key e.scheme _

public theorem saved (b : Binding p inc f s d pub) :
    w.lookup b.op.key = none ∧ installs f = false ∧
    Stored v b.op.key (s := b.op.scheme) (b.op.body.map ((inclusion p inc b.on b.types).comp f.hom)) ∧
    b.op.Realized p.backend (Standard.wordProfile p.size) p.types v.frame := by
  obtain ⟨on, hd, e, _, _, _, effect⟩ := b
  cases effect with
  | plain _ h => exact wrapper h
  | sized g n _ _ h _ =>
    obtain ⟨old, no, stored, meaning⟩ := wrapper h
    exact ⟨old, by simpa [installs] using no, stored, meaning⟩

private theorem value {D : TypeModel} (M : @Model D fragment) (e : Symbol) :
    letI := D
    e.body.value M = M e.scheme (.symbol e) := by
  let _ := D
  funext δ
  exact eq_of_heq (e.ref.eval_term e.scheme.body.subst_id M δ _)

public theorem agrees (b : Binding p inc f s d pub) (P : InstallPolicy) (C : Contract w.frag)
    {N : Interpretation v.frag} (h : N ∈ (follow P f C).admitted) : b.Agrees N := by
  let _ := N.types
  obtain ⟨old, _, syntaxEq, _, c, found, _⟩ := saved b
  refine ⟨c, found, ?_⟩
  exact (Standard.Denotation.template P f C old found _ _ syntaxEq h _ rfl).trans (value _ b.op)

public theorem recorded (b : Binding p inc f s d pub) {o : SizeOp} (op : b.op = .sized o) :
    SizeHeader s (Classes.Reconstruction.Declarations.prior (p.classes.trans inc) b.on s) o d.val ∧
    Classes.Reconstruction.Declarations.Recorded (p.classes.trans inc) b.on f (.definition o.key o.qualified) := by
  obtain ⟨on, hd, e, _, _, _, effect⟩ := b
  change e = .sized o at op
  cases effect with
  | plain no _ => rw [op] at no; cases no
  | sized g n eq sig add posted =>
    cases Symbol.sized.inj (eq.symm.trans op)
    refine ⟨sig, ?_⟩
    cases add
    change ((cast (congrArg NoteType on) n :: w.notesFor on).filterMap (p.classes.trans inc).notes.get?) = _
    erw [List.filterMap_cons, posted]; rfl

end Silmaril.Logic.Lem.Library.Word.Installation.Proofs
