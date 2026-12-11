module

public import Silmaril.Logic.Lem.Recursion.Clauses.Sum
public import Silmaril.Logic.Lem.Recursion.Clauses.Adapter
public import Silmaril.Logic.Lem.Shallow.Targets
import Silmaril.Proofs.Logic.Lem.Recursion.Clauses.Sum

/-! # Recover a shifted sum from the actual saved definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Clauses.Sum
open Core Elaboration
open Directives

section
open Library.Scalar
variable {F : Fragment} {B : TypeModel} (i : Inputs F) (M : @Model (types B) F)
  (hd : @Model.reduct (types B) _ _ i.data M = @Data.model (types B))
  (hs : @Model.reduct (types B) _ _ i.scalar M = model B)

include hd hs

theorem Inputs.binary_eq (δ : TyEnv 0) : @Term.value _ (types B) _ _ M i.binary δ = Nat.add :=
  Proofs.binary i M hd hs δ

theorem Inputs.group_eq (L : Hom Lists.fragment F) (hl : @Model.reduct (types B) _ _ L M = @Lists.model (types B))
    (k : Nat) (q : Spine.Compiled (i.group k).arms) (δ : TyEnv 0) :
    letI := types B
    (q.body i.data L).value M δ = total k ∧ (i.group k).peer.value M δ = (fun x : Nat => x + k) :=
  Proofs.group i M hd hs L hl k q δ
end

variable {w : World} {D : TypeModel} {s : Scheme}

def expand (u : Elaboration.Body w.frag s) : Elaboration.Body w.frag s :=
  Inline.expand (Ranked.savedRules w).templates u

theorem expand_eq (hd : w.types = D) (u : Elaboration.Body w.frag s) :
    @Term.value _ D _ _ (w.runtimeAt hd) (expand u) = @Term.value _ D _ _ (w.runtimeAt hd) u := by
  subst D
  let _ := w.types
  exact funext fun δ => Inline.eval_rules w.runtime δ _ (Ranked.saved_agrees w) u _

variable {t : Surface.Target} {r : Elaboration.Rules} {fs : List Surface.File}
    {b : DevelopmentWith r D fs} {key : Elaboration.Key}

/-- Unfold the selected dictionary and its named implementation.
Check every primitive, instance and variable in the complete body. -/
def matches? {I : TypeModel} (v : Shallow.Value b key s) (hd : b.world.types = I)
    (u : Elaboration.Body b.world.frag s) :
    Option (PLift (∀ δ, HEq (v.apply δ) (@Term.value _ I _ _ (b.world.runtimeAt hd) u δ))) := do
  if h : (b.world.bodyAt v.key).isSome then
    let body := v.saved h
    let ⟨eq⟩ ← Linker.compareBodiesWith b.world.symbolEq (expand (expand body)) (Linker.beta u)
    have law := (expand_eq b.files.extension.types_eq body).symm.trans
      ((expand_eq b.files.extension.types_eq (expand body)).symm.trans ((eq D _).trans (Linker.beta_value _ u)))
    have same : D = I := b.files.extension.types_eq.symm.trans hd
    return ⟨fun δ => by cases same; exact heq_of_eq ((v.saved_eq h δ).symm.trans (congrFun law δ))⟩
  else none

variable (p : Standard.Prepared t) (std : Component p.rules r p.types) (b : DevelopmentWith r p.types fs)
    {op main other : Elaboration.Key}

/-- All three values are obtained at their public spellings in the same development. -/
def Correct (k : Nat) (a : Shallow.Value b op ⟨0, add⟩) (f : Shallow.Value b main ⟨0, fold⟩)
    (h : Shallow.Value b other ⟨0, step⟩) : Prop :=
  ∀ δ, a.apply δ = Nat.add ∧ f.apply δ = total k ∧ h.apply δ = (fun x : Nat => x + k)

def primitives : Library.Adapter.Imports p.types b.world
    (b.files.extension.types_eq.trans p.scalars.eq_types.symm) :=
  letI := Library.Scalar.types p.types
  let hr := b.files.extension.rules_eq
  let basis := p.scalars.eq_types.symm ▸ (p.scalarPart (p.expressionPart.trans std)).primitives
  includeThrough (b.world.includes hr _) (includeThrough basis (Library.Adapter.ownBasis t p.types))

/-- One family of comparisons with the final symbols on both sides
of the recursive equation. The arithmetic is the interpreted primitive
arithmetic, which is checked against the selected dictionaries below. -/
def Targets (k : Nat) (f : Shallow.Value b main ⟨0, fold⟩) (h : Shallow.Value b other ⟨0, step⟩) : Prop :=
  let scalar := letI := Library.Scalar.types p.types; (primitives p std b).scalar.hom
  letI := p.types
  let hr := b.files.extension.rules_eq
  let hd := b.files.extension.types_eq
  let i : Inputs b.world.frag := ⟨(b.world.dataIncludes hr hd).hom, scalar⟩
  ClosedTargets ((i.group k).sides (Hom.id _) (b.world.listsIncludes hr hd).hom f.symbol h.symbol)
    (b.world.runtimeAt b.files.extension.types_eq)

theorem Correct.targets {k : Nat} {a : Shallow.Value b op ⟨0, add⟩} {f : Shallow.Value b main ⟨0, fold⟩}
    {h : Shallow.Value b other ⟨0, step⟩} (ok : Correct p b k a f h) : Targets p std b k f h :=
  Proofs.joint b.world b.files.extension.types_eq p.scalars.eq_types.symm (primitives p std b)
    (b.world.dataIncludes b.files.extension.rules_eq _) (b.world.listsIncludes b.files.extension.rules_eq _)
    f.symbol h.symbol k (fun δ => (ok δ).2)

def check? (k : Nat) (a : Shallow.Value b op ⟨0, add⟩) (f : Shallow.Value b main ⟨0, fold⟩)
    (h : Shallow.Value b other ⟨0, step⟩) : Option (PLift (Correct p b k a f h)) := do
  let _ := Library.Scalar.types p.types
  let hd := b.files.extension.types_eq.trans p.scalars.eq_types.symm
  let hr := b.files.extension.rules_eq
  let lib := primitives p std b
  let data := b.world.dataIncludes hr hd
  let lists := b.world.listsIncludes hr hd
  let i : Inputs b.world.frag := ⟨data.hom, lib.scalar.hom⟩
  let q ← Spine.compile (i.group k).arms
  let ⟨ha⟩ ← matches? a hd i.binary
  let ⟨hf⟩ ← matches? f hd (q.body i.data lists.hom)
  let ⟨hh⟩ ← matches? h hd (i.group k).peer
  return ⟨fun δ =>
    let eq := i.group_eq _ data.agrees lib.scalar.agrees _ lists.agrees k q δ
    ⟨(eq_of_heq (ha δ)).trans (i.binary_eq _ data.agrees lib.scalar.agrees δ),
      (eq_of_heq (hf δ)).trans eq.1, (eq_of_heq (hh δ)).trans eq.2⟩⟩

end Silmaril.Logic.Lem.Recursion.Clauses.Sum
