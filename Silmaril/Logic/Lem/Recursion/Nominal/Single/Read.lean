module

public import Silmaril.Logic.Lem.Recursion.Nominal.Single.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Bundle

/-! # Composable readers for single nominal recursive jobs -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Single
open Core Elaboration Reconstruction.Whole
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {r : Elaboration.Rules}
    {w v : World} {s : Scope} {d : Surface.Decl} {p : Publication}

def Parameters.one? (ns : Namespace) : (d : Surface.DeclNode) → Option {x // Parameters ns d x none}
  | .value (.recursive _ [⟨.function _ [_], _, ⟨_, .cases (some e) _⟩⟩]) => do
    let x ← (Traversal.localName e).attach
    return ⟨x.val, .one x.property⟩
  | _ => none

def Parameters.two? (ns : Namespace) :
    (d : Surface.DeclNode) → Option {xy : String × String // Parameters ns d xy.1 (some xy.2)}
  | .value (.recursive _ [⟨.function _ [_, b], none, ⟨_, .cases (some e) _⟩⟩]) => do
    let x ← (Traversal.localName e).attach
    let y ← (Traversal.binder ns b).attach
    return ⟨(x.val, y.val), .two x.property y.property⟩
  | _ => none

/-- Recheck the saved term against the actual fold primitive and
prior predicate. A policy inclusion suffices, even with overlap. -/
def Matrix.check? (i : CheckedInstallation w s d p) (hr : w.rules = some r) (target : t = r.target)
    (hd : w.types = P.types) (m : Matrix P t w s d.val) (c : m.Slot) (ok : w.runtime _ c = m.reference) :
    Option (PLift (∃ x : Installation (contract P t) i.extension s d p, Matches P t x)) := do
  let k := s.key m.name
  if h : p = m.publication ∧ w.lookup k = none ∧ w.familyAt k = none then
    let fn ← Library.Lists.Inline.Check.resolve i.world k m.type
    let ⟨saved⟩ ← CrossTarget.Scheduled.checkStored i.world k (s := m.scheme) ((m.body c).map i.extension.hom)
    let j : Job P t i.extension s d p :=
      ⟨⟨r, hr, target.symm⟩, hd, m, h.1, h.2, c, ok, fn.sym, fn.found, saved⟩
    return ⟨j.installation, j, rfl⟩
  else none

def collect? (inc : Component (Collect.rules P t) r P.types) : InstallReaderAt (Matches P t) (some r) P.types :=
  fun {w s d _} hr hd i => do
    let _ := w.types
    let x ← Parameters.one? s.visible d.val
    let u ← Collect.layout? P t s d.val
    if ctors : u.program.variant.imported w.frame then
      let lib ← Collect.library? w (by simp [hr])
      have h : u.program.variant.group.Realizes w.types := hd.symm ▸ u.realizes P
      let m := Matrix.collect u x.val x.property h ctors lib
      let a : Component (Collect.rules P t) r w.types := hd.symm ▸ inc
      let b := a.includes hr rfl
      let slot : (Collect.basis w.types).frag.Const u.program.scheme := ⟨u.program, rfl, h⟩
      Matrix.check? i hr inc.rules.1 hd m (b.hom _ slot) (congrFun (congrFun b.agrees _) slot)
    else none

def predicate? (inc : Component (Predicate.rules P t) r P.types) : InstallReaderAt (Matches P t) (some r) P.types :=
  fun {w s d _} hr hd i => do
    let _ := w.types
    let x ← Parameters.one? s.visible d.val
    let u ← Predicate.layout? P t s d.val
    if ctors : u.program.subject.imported w.frame then
      let lib ← Predicate.library? w (by simp [hr])
      let g ← Predicate.argument? w u.program.prior
      have h : u.program.subject.group.Realizes w.types := hd.symm ▸ u.realizes P
      let m := Matrix.predicate u x.val x.property h ctors lib g
      let a : Component (Predicate.rules P t) r w.types := hd.symm ▸ inc
      let b := a.includes hr rfl
      let slot : (Predicate.basis w.types).frag.Const u.program.foldScheme := ⟨u.program, rfl, h⟩
      Matrix.check? i hr inc.rules.1 hd m (b.hom _ slot) (congrFun (congrFun b.agrees _) slot)
    else none

def traversal? (inc : Component (Traversal.rules P t) r P.types) : InstallReaderAt (Matches P t) (some r) P.types :=
  fun {w s d _} hr hd i => do
    let _ := w.types
    let xy ← Parameters.two? s.visible d.val
    let u ← Traversal.layout? P s d.val t
    let all ← Traversal.All.check? w (by simp [hr])
    let l ← Library.Lists.Inline.Check.resolve w (u.tree.path ++ [u.tree.leaf]) (u.tree.result.arr u.tree.self)
    let n ← Library.Lists.Inline.Check.resolve w (u.tree.path ++ [u.tree.node]) (u.tree.edge.list.arr u.tree.self)
    have ctors : Traversal.Imports w.frame u.tree :=
      ⟨congrArg (Option.map Sigma.fst) l.found, congrArg (Option.map Sigma.fst) n.found, all.val.sym, all.val.found, all.property⟩
    have h : u.tree.group.Realizes w.types := hd.symm ▸ u.realizes P
    let m := Matrix.traversal u xy.val.1 xy.val.2 xy.property h ctors all
    let a : Component (Traversal.rules P t) r w.types := hd.symm ▸ inc
    let b := a.includes hr rfl
    let slot : (Traversal.basis w.types).frag.Const u.tree.scheme := ⟨u.tree, rfl, h⟩
    Matrix.check? i hr inc.rules.1 hd m (b.hom _ slot) (congrFun (congrFun b.agrees _) slot)

/-- Use the same checked operand at all admitted primitive assignments. -/
def bundle (read : InstallReaderAt (Matches P t) (some r) P.types)
    (policy : Development.InstallPolicy := Development.freshReference) : Bundle (some r) P.types :=
  Bundle.ofInstall (L := Standard.Denotation.Whole.inputLaw policy (meaning P t))
    fun hr hd i => (read hr hd i).map fun ⟨h⟩ => ⟨h.elim fun x hx => ⟨x, input_law x hx⟩⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Single
