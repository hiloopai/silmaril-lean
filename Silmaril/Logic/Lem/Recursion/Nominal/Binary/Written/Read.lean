module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written.Contract
public import Silmaril.Logic.Lem.Reconstruction.Whole.Bundle
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Binary.Written.Inputs

/-! # Whole callback for the original constrained binary fold -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written
open Core Elaboration Reconstruction
open Standard.Denotation.Whole (inputLaw input_iff)
variable {t : Surface.Target} {P : Datatype.Adapter.Prepared} {w v : World} {s : Scope}
  {span : Surface.Span} {ts : Surface.Targets} {b : Source.Binding} {pub : Publication}
  {e : Extension w v} (g : Reading P t e s ts b pub)

theorem Reading.runtime (δ : TyEnv 1) (dm : @Val 1 w.types δ g.ops.profile.dict)
    (f : @Val 1 w.types δ (oracle g.layout g.ops.profile)) :
    Equation (g.types.symm ▸ g.layout.realizes P) δ g.ops g.heads w.runtime dm f ↔
      f = v.runtimeAt e.types_eq _ g.fn.symbol δ dm :=
  Proofs.runtime g δ dm f

theorem Reading.valid (A : Development.InstallPolicy) :
    inputLaw A (meaning P t) (g.installation (span := span)) :=
  (input_iff _).mpr fun _ _ ok => .fold g (Proofs.solves g ok)

def heads? {info} {x : LayoutAt P t s ts b} (m : Methods w info s x.tree x.clause) : Option (Heads m) := do
  let read : Expression.Read.Reader (X := profile m) w s.visible Classes.Reconstruction.code
      Classes.Reconstruction.ready :=
    Expression.Read.read _ _ _ _ (Classes.Reconstruction.proposer w info.context s.visible).step 8
  let l ← read [dictName m.profile] _ (.ident x.clause.method) m.leaf.val
  let n ← read [dictName m.profile] _ (.ident x.clause.op) m.node.val
  return ⟨l, n⟩

variable {r : Elaboration.Rules} (part : Component (Binary.rules P t) r P.types)
  (cls : Component (Classes.Adapter.rules t) r P.types)

def read? (on : w.rules = some r) (hd : w.types = P.types) (e : Extension w v) (s : Scope)
    (ts : Surface.Targets) (b : Source.Binding) (pub : Publication) :
    Option (Reading P t e s ts b pub) := do
  let some x := layout? P t s (.value (.recursive ts [b])) | none
  let k := s.key x.clause.fn
  letI : Decidable (Imports w.frame x.tree) := by unfold Imports; infer_instance
  if ok : pub = x.publication ∧ Imports w.frame x.tree then do
    let some m := (methods w (Classes.Adapter.inventory (cls.readNotes on) s.visible) s x.tree x.clause).toOption | none
    let some ⟨(q, ns), note⟩ := prior? k (cls.readNotes (e.rules_eq.trans on)) | none
    if eq : q = m.profile.qualified x.tree then
      let some u := heads? m | none
      let some f := Source.Written.Inputs.definition? e k (m.body (embed part on hd) (x.realizes P)) | none
      return ⟨r, on, hd, cls, part, x, ok.1, ok.2, m, u, ⟨ns, eq ▸ note⟩, f⟩
    else none
  else none

def reader (A : Development.InstallPolicy) :
    Whole.InstallReaderAt (inputLaw A (meaning P t)) (some r) P.types :=
  fun {_ s d p} hr hd i => match d, i with
    | ⟨_, .value (.recursive ts [b])⟩, i =>
      (read? part cls hr hd i.extension s ts b p).map fun x => ⟨x.installation, x.valid A⟩
    | _, _ => none

def bundle (A : Development.InstallPolicy := Development.pinned) : Whole.Bundle (some r) P.types :=
  .ofInstall (reader part cls A)

end Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written
