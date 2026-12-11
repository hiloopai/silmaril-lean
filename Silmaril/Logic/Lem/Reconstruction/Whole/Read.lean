module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms

/-! # Check coverage of all jobs using existing expression and declaration readers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Elaboration Expression

variable {P : Profile} {A : Alignment P} {r : Option Rules}

/-- Both callbacks may decline. Installations receive the actual
declaration evidence at the same policy as the first file. -/
structure Reader (A : Alignment P) (r : Option Rules) where
  expression : ∀ w ns ps, Read.Reader w ns (A.code w ns ps) (A.ok w ns ps)
  install : ∀ {w s d p}, w.rules = r → (i : CheckedInstallation w s d p) →
    Option (PLift (∃ x : Installation P.install i.extension s d p, A.install x))

def Reader.ordinary (r : Option Rules) : Reader Alignment.ordinary r where
  expression w ns _ ls Γ e _ term :=
    Read.read w ns noForms (fun _ _ => True) (fun _ => Read.decline w ns _ _) (Read.depth e) ls Γ e term
  install _ _ := none

namespace Reader
variable (R : Reader A r)

def claim? {w ns} (e : Surface.Expr) (c : ClaimBody w ns e.val) :
    Option (PLift (∃ x, (Saved.claim ns e (eraseMatrix c)).Matches A x)) :=
  match c with
  | .concrete t => do
    let some u := R.expression w ns [] [] Fin.elim0 e.val t.term | none
    return ⟨u.tree, congrArg Core.Term.erase u.emits, u.meets⟩
  | .schema ls ds src _ t => do
    let some u := R.expression w ns ds.params ls ds.ctx src t.term | none
    return ⟨u.tree, congrArg Core.Term.erase u.emits, u.meets⟩

/-- Visit each job once. No expressions are elaborated or inferred. -/
def code? {w js v} (c : Code w js v) (h : w.rules = r) : Option (PLift (Ready A (eraseCode c))) :=
  match c with
  | .done _ => some ⟨fun i => i.elim0⟩
  | .install i _ tail => do
    let ⟨ok⟩ ← R.install h i
    let ⟨rest⟩ ← code? tail (i.extension.rules_eq.trans h)
    return ⟨Fin.cases ok rest⟩
  | .defn (ns := ns) (e := e) sig t _ _ tail => do
    let some u := R.expression w ns sig.params [] Fin.elim0 e.val t.term | none
    let ⟨rest⟩ ← code? tail h
    return ⟨Fin.cases ⟨⟨u.tree⟩, congrArg Core.Term.erase u.emits, u.meets⟩ rest⟩
  | .claim (e := e) t tail => do
    let ⟨ok⟩ ← R.claim? e t
    let ⟨rest⟩ ← code? tail h
    return ⟨Fin.cases (ok.elim fun x m => ⟨⟨x⟩, m⟩) rest⟩

def files? {t reg w fs out v} (c : Files t reg w fs out v) (h : w.rules = r) :
    Option (PLift (ChainReady A (eraseFiles c))) :=
  match c with
  | .nil .. => some ⟨trivial⟩
  | .cons a tail => do
    let ⟨first⟩ ← R.code? a.code h
    let ⟨rest⟩ ← files? tail (a.code.extension.rules_eq.trans h)
    return ⟨first, rest⟩

/-- This is a sufficient test. Declining says nothing about existence
of other source derivations or correctness of the original linker. -/
theorem covers {t reg w fs} (b : Build t reg w fs) (h : w.rules = r)
    (ok : (R.files? b.files h).isSome) : ∃ x : BatchTree P t fs (eraseBuild b), x.Matches A :=
  (build_ready_iff b).mp ((R.files? b.files h).get ok).down

end Reader
end Silmaril.Logic.Lem.Reconstruction.Whole
