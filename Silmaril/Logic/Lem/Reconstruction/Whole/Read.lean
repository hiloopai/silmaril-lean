module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms

/-! # Check coverage of all jobs using existing expression and declaration readers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Elaboration Expression

variable {P : Profile} {A : Alignment P} {C : Contract} {r : Option Rules} {D : Core.TypeModel}

abbrev InstallReader (L : Contract.Law C) (r : Option Rules) :=
  ∀ {w s d p}, w.rules = r → (i : CheckedInstallation w s d p) →
    Option (PLift (∃ x : Installation C i.extension s d p, L x))

abbrev InstallReaderAt (L : Contract.Law C) (r : Option Rules) (D : Core.TypeModel) :=
  ∀ {w s d p}, w.rules = r → w.types = D → (i : CheckedInstallation w s d p) →
    Option (PLift (∃ x : Installation C i.extension s d p, L x))

/-- Both callbacks may decline. Installations receive the actual
declaration evidence at the same policy as the first file. -/
structure Reader (A : Alignment P) (r : Option Rules) where
  expression : ∀ w ns ps, Read.Reader w ns (A.code w ns ps) (A.ok w ns ps)
  install : InstallReader A.install r

def Reader.ordinary (r : Option Rules) : Reader Alignment.ordinary r where
  expression w ns _ ls Γ e _ term :=
    Read.read w ns noForms (fun _ _ => True) (fun _ => Read.decline w ns _ _) (Read.depth e) ls Γ e term
  install _ _ := none

/-- Callbacks at a prepared policy and type model. The lexical world
changes at each extension. Its two equalities follow the actual history. -/
structure ReaderAt (A : Alignment P) (r : Option Rules) (D : Core.TypeModel) where
  expression : ∀ w, w.rules = r → w.types = D → ∀ ns ps, Read.Reader w ns (A.code w ns ps) (A.ok w ns ps)
  install : InstallReaderAt A.install r D

def Reader.atTypes (R : Reader A r) (D : Core.TypeModel) : ReaderAt A r D :=
  ⟨fun w _ _ => R.expression w, fun hr _ => R.install hr⟩

def readClaim? {w ns} (read : ∀ ps, Read.Reader w ns (A.code w ns ps) (A.ok w ns ps))
    (e : Surface.Expr) (c : ClaimBody w ns e.val) :
    Option (PLift (∃ x, (Saved.claim ns e (eraseMatrix c)).Matches A x)) :=
  match c with
  | .concrete t => do
    let some u := read [] [] Fin.elim0 e.val t.term | none
    return ⟨u.tree, congrArg Core.Term.erase u.emits, u.meets⟩
  | .schema ls ds src _ t => do
    let some u := read ds.params ls ds.ctx src t.term | none
    return ⟨u.tree, congrArg Core.Term.erase u.emits, u.meets⟩

namespace ReaderAt
variable (R : ReaderAt A r D)

/-- Visit each job once. No expressions are elaborated or inferred. -/
def code? {w js v} (c : Code w js v) (hr : w.rules = r) (hd : w.types = D) :
    Option (PLift (Ready A (eraseCode c))) :=
  match c with
  | .done _ => some ⟨fun i => i.elim0⟩
  | .install i _ tail => do
    let ⟨ok⟩ ← R.install hr hd i
    let ⟨rest⟩ ← code? tail (i.extension.rules_eq.trans hr) (i.extension.types_eq.trans hd)
    return ⟨Fin.cases ok rest⟩
  | .defn (ns := ns) (e := e) sig t _ _ tail => do
    let some u := R.expression w hr hd ns sig.params [] Fin.elim0 e.val t.term | none
    let ⟨rest⟩ ← code? tail hr hd
    return ⟨Fin.cases ⟨⟨u.tree⟩, congrArg Core.Term.erase u.emits, u.meets⟩ rest⟩
  | .claim (ns := ns) (e := e) t tail => do
    let ⟨ok⟩ ← readClaim? (R.expression w hr hd ns) e t
    let ⟨rest⟩ ← code? tail hr hd
    return ⟨Fin.cases (ok.elim fun x m => ⟨⟨x⟩, m⟩) rest⟩

def files? {t reg w fs out v} (c : Files t reg w fs out v) (hr : w.rules = r) (hd : w.types = D) :
    Option (PLift (ChainReady A (eraseFiles c))) :=
  match c with
  | .nil .. => some ⟨trivial⟩
  | .cons a tail => do
    let ⟨first⟩ ← R.code? a.code hr hd
    let ⟨rest⟩ ← files? tail (a.code.extension.rules_eq.trans hr) (a.code.extension.types_eq.trans hd)
    return ⟨first, rest⟩

/-- This is a sufficient test. Declining says nothing about existence
of other source derivations or correctness of the original linker. -/
theorem covers {t reg w fs} (b : Build t reg w fs) (hr : w.rules = r) (hd : w.types = D)
    (ok : (R.files? b.files hr hd).isSome) : ∃ x : BatchTree P t fs (eraseBuild b), x.Matches A :=
  (build_ready_iff b).mp ((R.files? b.files hr hd).get ok).down

end ReaderAt

namespace Reader
variable (R : Reader A r)

def claim? {w ns} (e : Surface.Expr) (c : ClaimBody w ns e.val) :
    Option (PLift (∃ x, (Saved.claim ns e (eraseMatrix c)).Matches A x)) :=
  readClaim? (R.expression w ns) e c

def code? {w js v} (c : Code w js v) (h : w.rules = r) : Option (PLift (Ready A (eraseCode c))) :=
  (R.atTypes w.types).code? c h rfl

def files? {t reg w fs out v} (c : Files t reg w fs out v) (h : w.rules = r) :
    Option (PLift (ChainReady A (eraseFiles c))) :=
  (R.atTypes w.types).files? c h rfl

theorem covers {t reg w fs} (b : Build t reg w fs) (h : w.rules = r)
    (ok : (R.files? b.files h).isSome) : ∃ x : BatchTree P t fs (eraseBuild b), x.Matches A :=
  (R.atTypes w.types).covers b h rfl ok

end Reader
end Silmaril.Logic.Lem.Reconstruction.Whole
