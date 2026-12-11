module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Library.Numbers.Thms
public import Silmaril.Logic.Lem.ToHOL.Defs

/-! # Reading scalar occurrences in linked String definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Proofs.Occurrence
open Core Elaboration

variable {t : Surface.Target}

-- Conversions are installed by the declaration hook. String literals
-- use the expression hook's reducible map over the same component.
def basis (p : Standard.Prepared t) : Library.Adapter.BasisIn p.types p.rules :=
  let i := p.scalarPart p.expressionPart
  includeThrough (p.scalars.eq_types.symm ▸ i.primitives) (Library.Adapter.ownBasis t p.types)

def imports (p : Standard.Prepared t) {w} (e : Extension (World.start p.rules p.types) w)
    {s} (op : Scalar.Sym s) : Library.Adapter.Imports p.types w (e.types_eq.trans p.scalars.eq_types.symm) :=
  match op with
  | .string _ => Library.Adapter.importsAt p.scalars.eq_types (p.scalarPart p.expressionPart) e.rules_eq e.types_eq
  | _ => includeThrough (w.includes e.rules_eq (e.types_eq.trans p.scalars.eq_types.symm)) (basis p)

def readAt (p : Standard.Prepared t) {w} (e : Extension (World.start p.rules p.types) w)
    {s} (op : Scalar.Sym s) (δ : TyEnv s.arity) : @Val _ (Scalar.types p.types) δ s.body :=
  letI := Scalar.types p.types
  let hd := e.types_eq.trans p.scalars.eq_types.symm
  let i := imports p e op
  cast (congrArg (fun T => @Val _ T δ s.body) hd) (w.runtime s (i.hom s (.inl op)) δ)

private theorem cast_runtime {w : World} {D} (hd : w.types = D) {s} (c : w.frag.Const s) (δ : TyEnv s.arity) :
    cast (congrArg (fun T => @Val _ T δ s.body) hd) (w.runtime s c δ) = w.runtimeAt hd s c δ := by cases hd; rfl

theorem readAt_eq (p : Standard.Prepared t) {w} (e : Extension (World.start p.rules p.types) w)
    {s} (op : Scalar.Sym s) (δ : TyEnv s.arity) : readAt p e op δ = Scalar.model p.types s op δ := by
  unfold readAt
  dsimp only
  rw [cast_runtime]
  let _ := Scalar.types p.types
  let i := imports p e op
  exact congrFun (congrFun (congrFun i.agrees s) (.inl op)) δ

def read (p : Standard.Prepared t) {fs} (b : DevelopmentWith p.rules p.types fs)
    {s} (op : Scalar.Sym s) (δ : TyEnv s.arity) : @Val _ (Scalar.types p.types) δ s.body :=
  readAt p b.files.extension op δ

theorem read_eq (p : Standard.Prepared t) {fs} (b : DevelopmentWith p.rules p.types fs)
    {s} (op : Scalar.Sym s) (δ : TyEnv s.arity) : read p b op δ = Scalar.model p.types s op δ :=
  readAt_eq p b.files.extension op δ

theorem realize {w : World} {D} (hd : w.types = D) (op : Numbers.Op D)
    (c : w.frag.Const op.scheme) (key : w.lookup op.key = some ⟨_, c⟩)
    (h : cast (congrArg (fun T => @Val _ T Fin.elim0 op.ty) hd)
      (w.runtime _ c Fin.elim0) = op.value) : op.Realized w.frame := by
  refine ⟨hd, c, key, fun δ => ?_⟩
  cases show δ = Fin.elim0 from funext fun i => i.elim0
  exact (cast_runtime hd c Fin.elim0).symm.trans h

abbrev Args := Fin 0 → Ty 0

def refs? (w : World) (key : Key) : Option (List (Ref w.frag 0)) := do
  let b ← w.bodyAt key
  if h : b.scheme.arity = 0 then some (h ▸ ToHOL.refs b.term) else none

def arguments? {F : Fragment} (rs : List (Ref F 0)) (i : Nat)
    (e : Scalar.External) : Option Args := do
  let r ← rs[i]?
  if eq : r.scheme = e.scheme then
    some (cast (congrArg (fun s => Fin s.arity → Ty 0) eq) r.args)
  else none

end Silmaril.Logic.Lem.Library.Strings.Proofs.Occurrence
