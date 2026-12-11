module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Read

/-! # The two dictionary expression rules in a whole-source contract -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole
open Core Elaboration Lem.Reconstruction.Expression

variable {w v : World} {t : Surface.Target} {r : Elaboration.Rules} {D : TypeModel}
    (inc : Component (Adapter.rules t) r D)

theorem separate_exposes {ctx ns ps} : Binding.Exposes (Form w ctx ns ps) := by
  intro q n qs h; cases h; trivial

theorem indexed_exposes {ctx ns ps} : Binding.Exposes (Indexed.Form w ctx ns ps) := by
  intro q n qs h; cases h; trivial

def classes : Profile r D := fun w hr _ ns ps =>
  let ctx := (Adapter.inventory (inc.readNotes hr) ns).context
  { forms := Forms.sum (Form w ctx ns ps) (Indexed.Form w ctx ns ps)
    code := Handler.sum Reconstruction.code Indexed.code
    ready := Condition.sum Reconstruction.ready Indexed.ready
    exposes := separate_exposes.sum indexed_exposes
    licensed := Licensed.sum (Reconstruction.licensed inc hr rfl) (Indexed.licensed inc hr rfl) }

def propose (hr : w.rules = some r) (hd : w.types = D) (ns : Namespace) (ps : List String) (fuel : Nat) :
    Read.Proposer w (classes inc w hr hd ns ps).code (classes inc w hr hd ns ps).ready :=
  let ctx := (Adapter.inventory (inc.readNotes hr) ns).context
  (Reconstruction.proposer w ctx ns fuel).sum (Indexed.proposer w ctx ns fuel)

def meaning (on : w.rules = some r) (hd : w.types = D) (ns : Namespace) {ps : List String}
    {T : TypeModel} (M : @Model T w.frag) (δ : TyEnv ps.length) :
    Handler (classes inc w on hd ns ps).forms (Site.Value δ) :=
  Handler.sum (Reconstruction.meaning M δ) (Indexed.meaning M δ)

theorem realizes (on : w.rules = some r) (hd : w.types = D) (ns : Namespace) {ps : List String}
    {T : TypeModel} (M : @Model T w.frag) (δ : TyEnv ps.length) (data : M.reduct w.data = Data.model) :
    Realizes M δ (classes inc w on hd ns ps).code (classes inc w on hd ns ps).ready (meaning inc on hd ns M δ) :=
  Realizes.sum (Reconstruction.realizes M δ data) (Indexed.realizes M δ data)

abbrev contract : Lem.Reconstruction.Whole.Contract := contractWith inc (classes inc)
abbrev law : Lem.Reconstruction.Whole.Contract.Law (contract inc) := lawWith inc (classes inc)

variable (f : Extension w v) (s : Scope) (d : Surface.Decl) (p : Publication)

abbrev Certificate (P : Profile r D) := Σ x : Header inc f s d p, Body P x

/-- A whole-source client supplies the actual map and scope for this
job. It need not find a public spelling in the final export table. -/
def readWith? (on : w.rules = some r) (hd : w.types = D) (P : Profile r D)
    (ext : ∀ ps, Read.Step w s.visible (P w on hd s.visible ps).code (P w on hd s.visible ps).ready)
    (fuel := 256) : Option (Certificate inc f s d p P) := do
  let some x := discover? inc f on hd s d p | none
  let b ← x.read? P (ext x.sig.params) fuel
  return ⟨x, b⟩

def read? (on : w.rules = some r) (hd : w.types = D) (fuel := 256) :
    Option (Certificate inc f s d p (classes inc)) :=
  readWith? inc f s d p on hd (classes inc) (fun ps => (propose inc on hd s.visible ps fuel).step) fuel

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole
