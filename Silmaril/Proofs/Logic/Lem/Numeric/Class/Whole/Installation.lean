module

public import Silmaril.Logic.Lem.Numeric.Class.Whole.Defs
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Thms
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Opening
public import Silmaril.Logic.Lem.Numeric.Class.Standard

public section
namespace Silmaril.Logic.Lem.Numeric.Class.Whole.Proofs
open Elaboration (Frame World Extension Scope Publication bindingRhs)
open Reconstruction.Whole (Plan)
open Source.Whole (Outer Trees open_body recover)
variable {t : Surface.Target} {s : Scope} {w v : Frame} {d : Surface.Decl} {pub : Publication}

private def Witness (t : Surface.Target) (s : Scope) (w v : Frame) (d : Surface.Decl) (p : Publication) :=
  ∃ plan law, Clause t s w v d p plan law ∧ ∃ ys, law ys w.runtime v.runtime

private theorem project {c : Class.Header} {A : Core.TypeModel} (hd : v.types = A)
    (h : ∀ i ∈ c.active t, ∃ f : Core.Hom (c.selector i).fragment v.frag,
      v.familyAt (c.key i) = some ⟨0, 1, c.selector i, f⟩ ∧
      @Core.Model.reduct A _ _ f (v.runtimeAt hd) = @Class.Header.meaning A c i) :
    Projects t c v v.runtime := by
  cases hd; exact h

private theorem witness (h : Declaration t w s d pub v) : Witness t s w v d pub := by
  cases d with | mk sp node =>
  cases h with
  | cls w hr m src fresh selectors =>
    cases src
    refine ⟨_, _, .header w hr m (.mk ‹_› ‹_› ‹_›) fresh selectors, fun j => j.elim0, ?_⟩
    obtain ⟨f⟩ := selectors.conservative
    exact project f.types_eq (selectors.realized f)
  | spec w hr m node src =>
    cases node
    exact ⟨_, _, .spec w hr m src, fun j => j.elim0, Qualified.admits_iff src⟩
  | @family r T w hr m _ _ ts b x rhs v body hd hv i node selected shape ctor fresh absent found =>
    cases node
    let _ := Vector.types T
    let out : Source.Whole.Export T v (s.key x.val) body.sig.lower := ⟨hv, i.hom, found⟩
    obtain ⟨u, j, hdr, src, agrees⟩ := open_body body.checked.lowers (Outer.binding shape)
    obtain ⟨a, ys, law⟩ := recover (w := w.frame) (X := Qualified.Form w (history hr m) s.visible body.sig.needs)
      hd body.inhabited (fun _ _ => Qualified.Form.value (w.runtimeAt hd)) hdr agrees
      (fun _ ok => Qualified.reads hd ok src)
    let one : (j : Fin 1) → Trees w.frame s.visible ([b.body].get j).val (family w (history hr m) body.inhabited a) :=
      Fin.cases ys (fun j => j.elim0)
    refine ⟨_, _, .binding w hr m body.inhabited hd out a selected shape body.source ctor fresh absent, one, ?_⟩
    apply i.denote.trans
    funext ν ok δ
    have eq := funext (law ν ok δ)
    have same := (congrArg (fun f => Qualified.curry (s := body.sig.plain) ν δ [] _ body.sig.needs f (fun j => j.elim0)) eq).trans
      (Qualified.curry_eq (s := body.sig.plain) hd ok δ body.sig.needs [] body.checked.term (fun j => j.elim0))
    exact congrArg (cast (congrArg HOL.Pointed.carrier (body.sig.lower.scheme.body.denote_erase ν δ))) same.symm

theorem ready {w v : World} (f : Extension w v) (h : Declaration t w.frame s d pub v.frame) :
    Ready t f s d pub := by
  obtain ⟨plan, law, rule, ys, val⟩ := witness h
  exact ⟨⟨plan, ⟨law, rule⟩, ys⟩, f.runtime_reduct, law, rule, val⟩

private theorem noHeader (a : Standard.Prepared t) {l flag x n ms}
    (h : a.rules.declaration w s ⟨l, .classDef flag x (.length n) ms⟩ pub v ∨
      ∃ cs, a.rules.declarationStep w s ⟨l, .classDef flag x (.length n) ms⟩ pub v cs) : False := by
  have g := a.governsClass flag x (.length n) ms
  rcases h with h | ⟨cs, h⟩
  · cases g.1 _ _ _ _ _ h with
    | mk _ _ _ _ rule =>
      cases rule <;> contradiction
  · cases g.2 _ _ _ _ _ _ h with
    | mk _ _ _ _ rule =>
      cases rule <;> contradiction

private theorem base (a : Standard.Prepared t) (mark : site d pub)
    (h : a.rules.declaration w s d pub v ∨ ∃ cs, a.rules.declarationStep w s d pub v cs) :
    Source.Whole.site d pub := by
  cases d with | mk l node =>
  cases node <;> try exact mark
  case classDef flag x arg ms =>
    cases arg
    · exact mark
    · exact (noHeader a h).elim

private theorem noStep {cs} (mark : site d pub) (h : Step w s d pub v cs) : False := by
  cases d; cases h with | factory _ _ _ _ _ _ src _ _ => cases src; contradiction

theorem authorized (a : Standard.Prepared t) {w v : World} (f : Extension w v)
    (hr : w.rules = some (policy a)) (h : Reconstruction.Authorized w v s d pub) (mark : site d pub) :
    Source.Whole.Ready t a.types f s d pub ∨ Ready t f s d pub := by
  obtain ⟨_, eq, h⟩ := h
  cases Option.some.inj (eq.symm.trans hr)
  rcases h with (decl | decl) | ⟨cs, step | step, _⟩
  · exact .inl (Source.Whole.of_standard a f (.inl decl) (base a mark (.inl decl)))
  · exact .inr (ready f decl)
  · exact .inl (Source.Whole.of_standard a f (.inr ⟨cs, step⟩) (base a mark (.inr ⟨cs, step⟩)))
  · exact (noStep mark step).elim

open Source.Whole (Populated)
variable {t : Surface.Target} {s : Scope} {l : Surface.Span} {ts : Surface.Targets} {b : Surface.Binding Surface.Expr}
    {x : Surface.Name} {rhs : Surface.Expr} {sig : Source.Signature}
    {plan : Plan ⟨l, .value (.plain ts b)⟩} {p : Publication}

theorem domain {w v : Frame} {eqn}
    (h : Clause t s w v ⟨l, .value (.plain ts b)⟩ p plan eqn)
    (shape : bindingRhs b = some (x, rhs)) (pending : s.pendingFamilies.lookup x.val = some sig) :
    Populated sig ∧ (plan (0 : Fin 1)).Index = {ν // Satisfies sig.scheme.ranges ν} := by
  cases h with | binding _ _ _ inh _ _ _ _ eq origin _ _ _ =>
    cases Option.some.inj (eq.symm.trans shape)
    cases origin with
    | signed _ _ promise _ => cases Option.some.inj (promise.symm.trans pending); exact ⟨inh, rfl⟩
    | forward _ _ absent _ _ _ _ _ _ _ => rw [absent] at pending; cases pending

end Silmaril.Logic.Lem.Numeric.Class.Whole.Proofs
