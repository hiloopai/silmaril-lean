module

public import Silmaril.Logic.Lem.Library.Strings.Concat.Defs
import all Silmaril.Logic.Lem.Library.Strings.Concat.Defs
import all Silmaril.Logic.Lem.Library.Strings.Source.Defs
import Silmaril.Logic.Lem.Library.Strings.Source.Thms
import Silmaril.Logic.Lem.ToHOL.Defs

/-! # The Standard link of the two Lem string concatenations -/

namespace Silmaril.Logic.Lem.Library.Strings.Concat.Proofs
open Core Shallow Elaboration
set_option maxRecDepth 40000

variable {t : Surface.Target}

-- Use the scalar component of Standard.expressionHooks. Reading at the
-- occurrence's own assignment leaves only the carrier cast to discharge.
private def basis (p : Standard.Prepared t) : Library.Adapter.BasisIn p.types p.rules :=
  let lib : Component (Library.Adapter.rules t p.types) p.coreRules p.types :=
    by unfold Standard.Prepared.coreRules; apply Component.left
  let h : p.coreRules.target = p.termRules.target := rfl
  let i := lib.trans ((Component.left h).trans p.expressionPart)
  includeThrough (p.scalars.eq_types.symm ▸ i.primitives) (Library.Adapter.ownBasis t p.types)

private def read (p : Standard.Prepared t) {fs} (b : DevelopmentWith p.rules p.types fs)
    {s} (op : Scalar.Sym s) (δ : TyEnv s.arity) : @Val _ (Scalar.types p.types) δ s.body :=
  letI := Scalar.types p.types
  let hd := b.files.extension.types_eq.trans p.scalars.eq_types.symm
  let i := includeThrough (b.world.includes b.files.extension.rules_eq hd) (basis p)
  cast (congrArg (fun T => @Val _ T δ s.body) hd) (b.world.runtime s (i.hom s (.inl op)) δ)

private theorem cast_runtime {w : World} {D} (hd : w.types = D) {s} (c : w.frag.Const s) (δ : TyEnv s.arity) :
    cast (congrArg (fun T => @Val _ T δ s.body) hd) (w.runtime s c δ) = w.runtimeAt hd s c δ := by cases hd; rfl

private theorem read_eq (p : Standard.Prepared t) {fs} (b : DevelopmentWith p.rules p.types fs)
    {s} (op : Scalar.Sym s) (δ : TyEnv s.arity) : read p b op δ = Scalar.model p.types s op δ := by
  unfold read
  dsimp only
  rw [cast_runtime]
  let _ := Scalar.types p.types
  let hd := b.files.extension.types_eq.trans p.scalars.eq_types.symm
  let i := includeThrough (b.world.includes b.files.extension.rules_eq hd) (basis p)
  exact congrFun (congrFun (congrFun i.agrees s) (.inl op)) δ

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

-- Replay the List import and the relevant String prefix on the *same*
-- table. The conversions are installed after declarations 1 and 2.
-- The two empty literals are lowered after 5 and 7, respectively.
private def prior (k : Nat) := files.val.take 1 ++
  ((files.val.drop 1).take 1).map fun f => { f with decls := f.decls.take k }
private abbrev plan := (linked t on).prepared

private def before (k : Nat) := linkFilesWith (plan t on).rules (plan t on).types (plan t on).hooks (prior k)
private def lists := (success (before t on 1) (by rcases on with rfl | rfl <;> lem_rfl)).val
private def chars := (success (before t on 2) (by rcases on with rfl | rfl <;> lem_rfl)).val
private def strings := (success (before t on 5) (by rcases on with rfl | rfl <;> lem_rfl)).val
private def extra := (success (before t on 7) (by rcases on with rfl | rfl <;> lem_rfl)).val

private def assign (δ : TyEnv 0) (σ : Fin 0 → Ty 0) : TyEnv 0 :=
  fun i => @Ty.denote _ (plan t on).types δ (σ i)

private def zero : Bytes := read (plan t on) (strings t on) (.string []) (assign t on Fin.elim0 Fin.elim0)
private def rest : Bytes := read (plan t on) (extra t on) (.string []) (assign t on Fin.elim0 Fin.elim0)

-- The inlined operator contains three monomorphic conversions. Their
-- substitutions agree extensionally but may differ by conversion. Read
-- their three assignments from the stored body in occurrence order.
private abbrev Args := Fin 0 → Ty 0

private def args? (w : World) (key : Key) (k : Nat) : Option (Args × Args × Args) := do
  let b ← w.bodyAt key
  if h : b.scheme.arity = 0 then
    let rs : List (Ref w.frag 0) := h ▸ ToHOL.refs b.term
    let get (i : Nat) (e : Scalar.External) : Option Args := do
      let r ← rs[i]?
      if eq : r.scheme = e.scheme then
        some (cast (congrArg (fun s => Fin s.arity → Ty 0) eq) r.args)
      else none
    -- toString, (++), toCharList on the left, toCharList on the right.
    return (← get k .toString, ← get (k+2) .toCharList, ← get (k+3) .toCharList)
  else none

private def withHead := (args? (linked t on).development.world ["String_extra", "stringConcat"] 1).get
  (by rcases on with rfl | rfl <;> lem_rfl)
private def withItem := (args? (linked t on).development.world ["String", "concat"] 9).get
  (by rcases on with rfl | rfl <;> lem_rfl)
private def withSep := (args? (linked t on).development.world ["String", "concat"] 13).get
  (by rcases on with rfl | rfl <;> lem_rfl)

private def explode (σ : Args) : Bytes → Bytes :=
  read (plan t on) (lists t on) (.external .toCharList)
    (assign t on (assign t on Fin.elim0 σ) Fin.elim0)
private def implode (σ : Args) : Bytes → Bytes :=
  read (plan t on) (chars t on) (.external .toString)
    (assign t on (assign t on Fin.elim0 σ) Fin.elim0)
private def plus (σ : Args × Args × Args) (s r : Bytes) :=
  implode t on σ.1 (Source.append t on (explode t on σ.2.1 s) (explode t on σ.2.2 r))

-- The list recursor retains both the tail and the smaller curried
-- answer. The inner conditional tests the first nested pattern.
private abbrev StrOp := Bytes → Bytes → Bytes
private abbrev JoinState := List Bytes × (Bytes → List Bytes → Bytes)
private def runJoin (left right : StrOp) (z : Bytes) (xs : List Bytes) : JoinState :=
  xs.foldr (fun x (p : JoinState) =>
    (x :: p.1, fun sep _ => if (if p.1.isEmpty then true else false) then x else left x (right sep (p.2 sep p.1))))
    ([], fun _ _ => z)

private theorem join_eq (sep : Bytes) (xs : List Bytes) :
    concat t on sep xs =
      (runJoin (plus t on (withItem t on)) (plus t on (withSep t on)) (zero t on) xs).2 sep xs := by
  rcases on with rfl | rfl <;> lem_rfl

private abbrev FlatState := List Bytes × (StrOp → Bytes → List Bytes → Bytes)
private def fold (xs : List Bytes) : FlatState :=
  xs.foldr (fun hd (p : FlatState) => (hd :: p.1, fun f b _ => f hd (p.2 f b p.1)))
    ([], fun _ b _ => b)

private theorem flat_eq (xs : List Bytes) :
    stringConcat t on xs = (fold xs).2 (plus t on (withHead t on)) (rest t on) xs := by
  rcases on with rfl | rfl <;> lem_rfl

private theorem plus_eq (σ : Args × Args × Args) : plus t on σ = fun a b => a ++ b := by
  have ch (δ) : explode t on δ = id := read_eq _ _ _ _
  have st (δ) : implode t on δ = id := read_eq _ _ _ _
  funext a b
  simp only [plus, ch, st, id_eq, Source.append_eq]

private theorem runJoin_eq (xs arg : List Bytes) (sep : Bytes) :
    (runJoin (fun x y => x ++ y) (fun x y => x ++ y) [] xs).2 sep arg = sep.intercalate xs := by
  induction xs generalizing arg with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rw [List.intercalate_singleton]; rfl
    | cons y ys =>
      rw [List.intercalate_cons_cons, List.append_assoc]
      exact congrArg (fun zs => x ++ (sep ++ zs))
        (ih (runJoin (fun a b => a ++ b) (fun a b => a ++ b) [] (y :: ys)).1)

public theorem concat_eq (sep : Bytes) (xs : List Bytes) :
    concat t on sep xs = sep.intercalate xs := by
  have z : zero t on = [] := read_eq _ _ _ _
  rw [join_eq, plus_eq, plus_eq, z, runJoin_eq]

private theorem fold_eq (xs arg : List Bytes) :
    (fold xs).2 (fun x y => x ++ y) [] arg = xs.flatten := by
  induction xs generalizing arg with
  | nil => rfl
  | cons x xs ih => exact congrArg (x ++ ·) (ih (fold xs).1)

public theorem stringConcat_eq (xs : List Bytes) :
    stringConcat t on xs = xs.flatten := by
  have r : rest t on = [] := read_eq _ _ _ _
  rw [flat_eq, plus_eq, r, fold_eq]

public theorem empty_separator (xs : List Bytes) :
    concat t on [] xs = stringConcat t on xs := by
  rw [concat_eq, stringConcat_eq]
  induction xs with
  | nil => rfl
  | cons x xs ih => cases xs <;> simp_all

public theorem boundary (sep x y : Bytes) (xs ys : List Bytes) :
    sep.intercalate ((x :: xs) ++ y :: ys) = sep.intercalate (x :: xs) ++ sep ++ sep.intercalate (y :: ys) := by
  induction xs generalizing x with
  | nil => simp
  | cons z zs ih =>
    rw [List.cons_append, List.cons_append, List.intercalate_cons_cons, ← List.cons_append, ih z,
      List.intercalate_cons_cons]
    simp only [List.append_assoc]

private theorem realize {w : World} {D} (hd : w.types = D) (op : Numbers.Op D)
    (c : w.frag.Const op.scheme) (key : w.lookup op.key = some ⟨_, c⟩)
    (h : cast (congrArg (fun T => @Val _ T Fin.elim0 op.ty) hd)
      (w.runtime _ c Fin.elim0) = op.value) : op.Realized w.frame := by
  refine ⟨hd, c, key, fun δ => ?_⟩
  cases show δ = Fin.elim0 from funext fun i => i.elim0
  exact (cast_runtime hd c Fin.elim0).symm.trans h

public theorem separated_realized :
    (separated (linked t on).prepared.types).Realized (linked t on).development.world.frame := by
  refine realize (types_eq t on) _ (concatRef t on).symbol ?_ ?_
  · have k : (concatRef t on).key = ["String", "concat"] := by rcases on with rfl | rfl <;> lem_rfl
    exact (congrArg (linked t on).development.world.lookup k.symm).trans (concatRef t on).found
  · exact funext fun sep => funext (concat_eq t on sep)

public theorem flat_realized :
    (flat (linked t on).prepared.types).Realized (linked t on).development.world.frame := by
  refine realize (types_eq t on) _ (flatRef t on).symbol ?_ ?_
  · have k : (flatRef t on).key = ["String_extra", "stringConcat"] := by rcases on with rfl | rfl <;> lem_rfl
    exact (congrArg (linked t on).development.world.lookup k.symm).trans (flatRef t on).found
  · exact funext (stringConcat_eq t on)

end Silmaril.Logic.Lem.Library.Strings.Concat.Proofs
