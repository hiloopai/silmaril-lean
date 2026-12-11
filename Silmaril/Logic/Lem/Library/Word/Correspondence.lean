module

public import Silmaril.Logic.Lem.Library.Word.Link
public import Silmaril.Logic.Lem.Library.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
import Silmaril.Proofs.Logic.Lem.Library.Word.Link

/-! # From a word installation job to its value in the induced target models -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word

open Core Elaboration

variable {b : Backend} {P : Profile} {D : TypeModel} {e : Symbol}

theorem Symbol.Realized.map {w v} (f : Extension w v) (h : e.Realized b P D w.frame) :
    e.Realized b P D v.frame :=
  Proofs.realized f h

/-- The first selected sibling of the val is its matching printer.
`Build.install_site` locates this suffix in the original source block. -/
theorem Origin.compatibility {t s op node} (h : Origin t s (.compat32 op) node) :
    t = .isabelle ∧ s.path = ["BitwiseCompatibility"] ∧
    ∃ l x xs rhs, s.remaining.tail.find? (fun d => active t d.val) =
      some ⟨l, .directive (.termRep t .function ⟨x, []⟩ xs rhs)⟩ ∧
      x.val = (Symbol.compat32 op).name ∧ Template.read xs rhs = some ((Symbol.compat32 op).template t) :=
  Proofs.compatibility h

/-- It suffices to invert the declaration rules at the requested site. -/
theorem installedOf {r A inputs s d} (dev : DevelopmentWith r A inputs)
    (job : Job.install s d e.publication ∈ dev.files.jobs)
    (key : find? b.target (s.key e.name) = some e)
    (only : ∀ w v, (r.declaration w s d e.publication v ∨
      ∃ cs, r.declarationStep w s d e.publication v cs) → Declaration b P D w s d e.publication v) :
    Origin b.target s e d.val ∧ e.Realized b P D dev.world.frame :=
  Proofs.installed dev job key only

/-- Supply the job and canonical name, with no premise about the native value. -/
theorem installed {inputs s d} (dev : DevelopmentWith (rules b P D) (P.types D) inputs)
    (job : Job.install s d e.publication ∈ dev.files.jobs)
    (key : find? b.target (s.key e.name) = some e) :
    Origin b.target s e d.val ∧ e.Realized b P D dev.world.frame :=
  installedOf dev job key (fun _ _ h => h.resolve_right fun ⟨_, no⟩ => no)

/-- In a union the competing policy must not publish this particular binding. -/
theorem installedUnion {r inputs s d same}
    (dev : DevelopmentWith ((rules b P D).union r same) (P.types D) inputs)
    (job : Job.install s d e.publication ∈ dev.files.jobs)
    (key : find? b.target (s.key e.name) = some e)
    (other : ∀ w v, ¬ r.declaration w s d e.publication v)
    (steps : ∀ w v cs, ¬ r.declarationStep w s d e.publication v cs) :
    Origin b.target s e d.val ∧ e.Realized b P D dev.world.frame := by
  apply installedOf dev job key
  rintro w v ((h | h) | ⟨cs, h | h⟩)
  exacts [h, (other _ _ h).elim, h.elim, (steps _ _ _ h).elim]

theorem Symbol.shallow_eq {r inputs path} {dev : DevelopmentWith r (P.types D) inputs}
    (u : Shallow.Value dev path e.scheme) (key : u.key = e.key) (h : e.Realized b P D dev.world.frame)
    (δ : TyEnv e.scheme.arity) : u.apply δ = e.meaning b P D δ := by
  obtain ⟨_, c, found, law⟩ := h
  have eq := Option.some.inj (u.found.symm.trans ((congrArg dev.world.lookup key).trans found))
  cases eq_of_heq (Sigma.mk.inj eq).2; exact law δ

def Symbol.instanceValue {n} (e : Symbol) (b : Backend) (P : Profile) (D : TypeModel)
    (args : Fin e.scheme.arity → Ty n) (δ : TyEnv n) :
    @Val _ (P.types D) δ (e.scheme.body.subst args) :=
  letI := P.types D
  cast (congrArg HOL.Pointed.carrier (e.scheme.body.denote_subst args δ).symm)
    (e.meaning b P D (fun i => (args i).denote δ))

variable {v : Frame} {n : Nat} (hd : v.types = P.types D) (c : v.frag.Const e.scheme)
  (found : v.lookup e.key = some ⟨e.scheme, c⟩) (args : Fin e.scheme.arity → Ty n) (δ : TyEnv n)

include found in
theorem Symbol.reference_value (h : e.Realized b P D v) :
    letI := P.types D
    (⟨e.scheme, c, args⟩ : Ref v.frag n).eval (v.runtimeAt hd) δ = e.instanceValue b P D args δ := by
  obtain ⟨_, c', h', law⟩ := h
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (h'.symm.trans found))).2
  simp only [Ref.eval, instanceValue, law]; rfl

include found in
theorem Symbol.hol4_value {indices} (h : e.Realized (.hol indices) P D v)
    (V : HOL4.FromLem.Family.Vocabulary n) :
    letI := P.types D
    HOL4.FromLem.Family.read V (.global ⟨e.scheme, c, args⟩) e.name (v.runtimeAt hd) δ =
      e.instanceValue (.hol indices) P D args δ := by
  let _ := P.types D
  exact (HOL4.FromLem.Family.read_eq ..).trans (reference_value hd c found args δ h)

include found in
theorem Symbol.isabelle_value (h : e.Realized .isabelle P D v) :
    letI := P.types D
    ToIsabelle.value (ToIsabelle.encodeTable (v.runtimeAt hd)) (.global ⟨e.scheme, c, args⟩) δ =
      ToIsabelle.nativeEquiv (P.types D) δ _ (e.instanceValue .isabelle P D args δ) := by
  let _ := P.types D
  rw [ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable, ← reference_value hd c found args δ h]
  rfl

end Silmaril.Logic.Lem.Library.Word
