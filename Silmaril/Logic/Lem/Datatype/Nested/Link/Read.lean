module

public import Silmaril.Logic.Lem.Datatype.Nested.Link.Patterns
public import Silmaril.Logic.Lem.Datatype.Nested.Link.Whole
public import Silmaril.Logic.Lem.Pattern.Source.Thms
public import Silmaril.Logic.Lem.Pattern.Source.Read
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

variable (w : World) (ns : Namespace) (ps : List String)

def resolver (hr : w.rules = some (policy h xs ledger t)) (hd : w.types = D) :=
  let left := Component.left (D := D) (a := base h xs ledger t) (b := Pattern.Linker.rulesWith (patterns h xs) t D) rfl
  (patterns h xs).resolver (supply h xs ledger t left w hr hd)
    (Pattern.Linker.imports (part h xs ledger t) hr hd) ns ps

structure Form (q : Site ps) {k : Nat} (cs : Fin k → Site ps) : Type 1 where
  hr : w.rules = some (policy h xs ledger t)
  hd : w.types = D
  tag : Pattern.Source.Form (resolver h xs ledger t w ns ps hr hd) q cs

def code : Handler (Form h xs ledger t w ns ps) (Site.Code w.frag) :=
  fun x => Pattern.Source.code (w.listsIncludes x.hr rfl) x.tag

def ready : Condition (Form h xs ledger t w ns ps) w.frag :=
  fun x => Pattern.Source.strict x.tag

noncomputable def meaning (δ : TyEnv ps.length) : Handler (Form h xs ledger t w ns ps) (@Site.Value _ w.types δ) :=
  fun x => Pattern.Source.meaning δ x.tag

theorem licensed : Licensed w ns (code h xs ledger t w ns ps) (ready h xs ledger t w ns ps) :=
  fun x bs ok => Pattern.Source.licensed (part h xs ledger t).rules x.hr _ _ _ x.tag bs ok

theorem realizes (δ : TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (code h xs ledger t w ns ps) (ready h xs ledger t w ns ps)
      (meaning h xs ledger t w ns ps δ) :=
  fun x bs ok => Pattern.Source.realizes _ δ x.tag bs ok

def propose (hr : w.rules = some (policy h xs ledger t)) (hd : w.types = D) (fuel : Nat) :
    Read.Proposer w (code h xs ledger t w ns ps) (ready h xs ledger t w ns ps) := fun q u => do
  let go := synthUsing w ((withPatterns h xs ledger t).hooks.runGroup w hr hd) ns ps fuel
  let a ← Pattern.Source.propose (resolver h xs ledger t w ns ps hr hd) (w.listsIncludes hr rfl)
    (Pattern.Linker.lower go) q u
  return ⟨a.count, a.sites, ⟨hr, hd, a.tag⟩, a.children, a.emits, a.ready⟩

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
