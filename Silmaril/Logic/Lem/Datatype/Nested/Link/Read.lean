module

public import Silmaril.Logic.Lem.Datatype.Nested.Link.Patterns
public import Silmaril.Logic.Lem.Datatype.Nested.Link.Whole
public import Silmaril.Logic.Lem.Datatype.Patterns.Read
import Silmaril.Proofs.Logic.Lem.Datatype.Nested.Publication

/-! # Whole source trees with installed iterated unary constructors -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Link.Matching
open Core Elaboration Reconstruction.Expression
/-- The spelling used by the resolver at each tag is precisely the
original qualified constructor key. -/
theorem keys {path E d S} {b : Declaration path E d} (e : b.family = S)
    (xs : S.Tag → String) (names : (publication b).values = List.ofFn xs) (c : b.family.Tag) :
    b.key c = S.path ++ [xs (e ▸ c)] := Proofs.keys e xs names c

variable {S : Family} {D : TypeModel} (h : S.Realizes D) (xs : S.Tag → String)
    (ledger : Source.Env) (t : Surface.Target)

def part : Component (Pattern.Linker.rulesWith (patterns h xs) t D) (policy h xs ledger t) D :=
  Component.right (a := base h xs ledger t) (b := Pattern.Linker.rulesWith (patterns h xs) t D) rfl

def reading : PatternReader (policy h xs ledger t) D where
  profile := patterns h xs
  part := part h xs ledger t
  evidence := supply h xs ledger t (Component.left (a := base h xs ledger t)
    (b := Pattern.Linker.rulesWith (patterns h xs) t D) rfl)

variable (w : World) (ns : Namespace) (ps : List String)

def resolver (hr : w.rules = some (policy h xs ledger t)) (hd : w.types = D) :=
  (reading h xs ledger t).resolver w ns ps hr hd

structure Form (q : Site ps) {k : Nat} (cs : Fin k → Site ps) : Type 1 where
  hr : w.rules = some (policy h xs ledger t)
  hd : w.types = D
  tag : Pattern.Source.Form (resolver h xs ledger t w ns ps hr hd) q cs

variable {h xs ledger t w ns ps} in
def Form.read {q k} {cs : Fin k → Site ps} (x : Form h xs ledger t w ns ps q cs) :
    (reading h xs ledger t).Form w ns ps q cs := ⟨x.hr, x.hd, x.tag⟩

def code : Handler (Form h xs ledger t w ns ps) (Site.Code w.frag) :=
  fun x => (reading h xs ledger t).code w ns ps x.read

def ready : Condition (Form h xs ledger t w ns ps) w.frag :=
  fun x => (reading h xs ledger t).ready w ns ps x.read

noncomputable def meaning (δ : TyEnv ps.length) : Handler (Form h xs ledger t w ns ps) (@Site.Value _ w.types δ) :=
  fun x => (reading h xs ledger t).meaning w ns ps δ x.read

theorem licensed : Licensed w ns (code h xs ledger t w ns ps) (ready h xs ledger t w ns ps) :=
  fun x bs ok => (reading h xs ledger t).licensed w ns ps x.read bs ok

theorem realizes (δ : TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (code h xs ledger t w ns ps) (ready h xs ledger t w ns ps)
      (meaning h xs ledger t w ns ps δ) :=
  fun x bs ok => (reading h xs ledger t).realizes w ns ps δ x.read bs ok

def propose (hr : w.rules = some (policy h xs ledger t)) (hd : w.types = D) (fuel : Nat) :
    Read.Proposer w (code h xs ledger t w ns ps) (ready h xs ledger t w ns ps) := fun q u => do
  let a ← (reading h xs ledger t).propose w ns ps (withPatterns h xs ledger t).hooks hr hd fuel q u
  return ⟨a.count, a.sites, ⟨hr, hd, a.tag.tag⟩, a.children, a.emits, a.ready⟩

def profile : Reconstruction.Whole.Profile :=
  ⟨Form h xs ledger t, Link.contract S ledger⟩

def installLaw : Reconstruction.Whole.Contract.Law (Link.contract S ledger) :=
  fun {_ _ _ _ _ p} i => p.values = List.ofFn xs ∧ Link.law S ledger i

def alignment : Reconstruction.Whole.Alignment (profile h xs ledger t) :=
  ⟨code h xs ledger t, ready h xs ledger t, installLaw xs ledger⟩

theorem typeJob {s l ds p} (hr : w.rules = some (policy h xs ledger t))
    (i : CheckedInstallation w s ⟨l, .types ds⟩ p) :
    p.values = List.ofFn xs ∧ Installed S ledger s ⟨l, .types ds⟩ p i.world.frame :=
  Proofs.typeJob h xs ledger t w hr i

def reader (fuel := 128) :
    Reconstruction.Whole.ReaderAt (alignment h xs ledger t) (some (policy h xs ledger t)) D where
  expression w hr hd ns ps := Read.read w ns _ _ (propose h xs ledger t w ns ps hr hd fuel).step fuel
  install {w _ d _} hr _ i := match d, i with
    | ⟨_, .types _⟩, i => some ⟨by
        obtain ⟨names, ok⟩ := typeJob h xs ledger t w hr i
        obtain ⟨x, law⟩ := Link.certificate S ledger i.extension ok
        exact ⟨x, names, law⟩⟩
    | _, _ => none

end Silmaril.Logic.Lem.Datatype.Nested.Link.Matching
