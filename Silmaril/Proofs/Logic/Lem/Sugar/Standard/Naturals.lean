module

public import Silmaril.Logic.Lem.Sugar.Standard.Logical.Backend
import Silmaril.Logic.Lem.Library.Standard.Thms
import all Silmaril.Logic.Lem.Sugar.Source.Names
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
import all Init.Data.List.Sort.Basic
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The natural numbers in the cons chain, dependent ranges and record projection

External operations are installed by standard library specification jobs.
A literal uses the earlier world's scalar payload and the selected
Numeral dictionary. At arity zero all parameter assignments are equal,
but conversion of an opaque imported value needs the exact argument
function of its caller. The proofs below recover these functions from
the saved bodies and use the library laws at *every* such assignment.
-/

public section
namespace Silmaril.Logic.Lem.Sugar.Standard.Logical.Backend.Proofs
open scoped Silmaril.Logic.Lem.Shallow
open Core Elaboration

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : TypeModel) → Lem.Standard.Predicates D)

private abbrev fromOp := Library.Adapter.Symbol.scalar (.fromNumeral .nat)
private abbrev lessOp := Library.Adapter.Symbol.scalar (.comparison .nat .lt)
private def fromRef := (Shallow.value? (linked t ok q).development ["Num", "natFromNumeral"] fromOp.scheme).get
  (by rcases ok with rfl | rfl <;> lem_rfl)
private def ltRef := (Shallow.value? (linked t ok q).development ["Num", "natLess"] lessOp.scheme).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

private def component (p : Lem.Standard.Prepared t) : Component (Library.Adapter.rules t p.types) p.rules p.types :=
  let lib : Component (Library.Adapter.rules t p.types) p.coreRules p.types :=
    by unfold Lem.Standard.Prepared.coreRules; apply Component.left
  lib.trans ((Component.left (a := p.coreRules) (b := p.termRules) rfl).trans p.expressionPart)

inductive Test where
  | image | universal

private def Test.path : Test → Key
  | .image => ["Exps", "test30"]
  | .universal => ["Exps", "test38"]

-- Recover the world in which the checker lowered each definition.
private structure Stage (p : Lem.Standard.Prepared t) where
  world : World
  hr : world.rules = some p.rules
  hd : world.types = p.types

private def before? (p : Lem.Standard.Prepared t) (k : Key) {u v : World} (e : Extension u v)
    (hr : u.rules = some p.rules) (hd : u.types = p.types) : Option (Stage t p) :=
  match e with
  | .add w a .. => if a == k then some ⟨w, hr, hd⟩ else none
  | .comp f g => before? p k f hr hd <|> before? p k g (f.rules_eq.trans hr) (f.types_eq.trans hd)
  | _ => none

private def stage (test : Test) :=
  let d := linked t ok q
  (before? t d.prepared test.path d.development.files.extension rfl rfl).get
    (by rcases ok with rfl | rfl <;> cases test <;> lem_rfl)

private def symbols (p : Lem.Standard.Prepared t) (s : Stage t p) :=
  let h := p.scalars.eq_types.symm
  let i : Component (Library.Adapter.rules t p.types) p.rules (Library.Scalar.types p.types) := h ▸ component t p
  includeThrough (i.includes s.hr (s.hd.trans h)) (Library.Adapter.ownBasis t p.types)

private abbrev raw (T : TypeModel) := @Val _ T Fin.elim0 Library.Scalar.numeral

private def payload (p : Lem.Standard.Prepared t) (s : Stage t p) (k : Nat) : raw p.types :=
  let _ := Library.Scalar.types p.types
  let f := (Library.Adapter.Imports.scalar (symbols t p s)).hom
  let a : Body s.world.frag ⟨0, Library.Scalar.numeral⟩ :=
    (Library.Scalar.payload k).map f
  @Term.value 0 p.types _ _ (s.world.runtimeAt s.hd) a Fin.elim0

-- `Fin.elim0` and every argument vector found below are extensionally
-- identical. No search result is used as an interpretation of an import.
private abbrev Args := Fin 0 → Ty 0
private def args? {F d} (a : Ty 0) : Core.Linked F 0 d → Option Args
  | .global ⟨⟨0, b⟩, _, σ⟩ => if a = b then some σ else none
  | .app f x => args? a f <|> args? a x
  | .lam _ body => args? a body
  | _ => none

private def args (w : World) (k : Key) (a : Ty 0) : Args :=
  match w.bodyAt k with
  | some ⟨⟨0, _⟩, _, _, b, _⟩ => (args? a b.erase).getD Fin.elim0
  | _ => Fin.elim0

private def env {target ss} (b : Lem.Standard.Linked target ss) (name : Key) (a : Ty 0)
    (δ : TyEnv 0) : TyEnv 0 :=
  fun i => @Ty.denote _ b.prepared.types δ (args b.development.world name a i)

private def instanceKey : Key :=
  ["Num", Classes.Adapter.factoryName ((query.val[0]'(by decide)).decls[2]'(by decide)).span]

private def numAt {ss} (d : Lem.Standard.Linked t ss) (s : Stage t d.prepared)
    (ref : Shallow.Value d.development ["Num", "natFromNumeral"] fromOp.scheme)
    (instanceKey key : Key) (k : Nat) : Nat :=
  let dict : Ty 0 := Classes.Adapter.numeralClass.dict .nat
  let δ := env d instanceKey fromOp.scheme.body (env d key dict Fin.elim0)
  ref.apply δ (payload t d.prepared s k)

def num (test : Test) (k : Nat) : Nat :=
  numAt t (linked t ok q) (stage t ok q test) (fromRef t ok q) instanceKey test.path k

def lt (test : Test) : Nat → Nat → Bool :=
  let a := lessOp.scheme.body
  let d := linked t ok q
  (ltRef t ok q).apply (env d ["Exps", "<"] a (env d test.path a Fin.elim0))

private def installs (e : Library.Adapter.Symbol) : Job → Bool
  | .install s ⟨_, .spec ..⟩ p => decide (s.key e.name = e.key ∧ p = e.publication)
  | _ => false

private theorem native {target ss path} {e : Library.Adapter.Symbol}
    (d : Lem.Standard.Linked target ss)
    (ref : Shallow.Value d.development path e.scheme)
    (h : d.development.files.jobs.any (installs e)) (hk : ref.key = e.key)
    (δ : TyEnv e.scheme.arity) :
    cast (congrArg (fun T => @Val _ T δ e.scheme.body) d.prepared.scalars.eq_types.symm)
      (ref.apply δ) = e.meaning d.prepared.types δ := by
  obtain ⟨⟨s, ⟨l, n⟩, p⟩ | _ | _, mem, hit⟩ := List.any_eq_true.mp h <;> try cases hit
  cases n <;> try cases hit
  obtain ⟨scope, rfl⟩ := of_decide_eq_true hit
  exact Library.Adapter.standardShallow d mem scope ref hk δ

private theorem less_spec (δ : TyEnv 0) :
    (ltRef t ok q).apply δ = (fun (a b : Nat) => decide (a < b)) :=
  native (linked t ok q) (ltRef t ok q) (by rcases ok with rfl | rfl <;> lem_rfl)
    (by rcases ok with rfl | rfl <;> lem_rfl) δ

private theorem cast_apply {D E} (h : D = E) (f : raw D → Nat) (x : raw D) :
    f x = (cast (congrArg (fun T => raw T → Nat) h) f) (cast (congrArg raw h) x) := by
  cases h; rfl

private theorem move {D E} {w : World} (h : w.types = D) (k : D = E)
    (a : Body w.frag ⟨0, Library.Scalar.numeral⟩) :
    cast (congrArg raw k) (@Term.value 0 D _ _ (w.runtimeAt h) a Fin.elim0) =
      @Term.value 0 E _ _ (w.runtimeAt (h.trans k)) a Fin.elim0 := by
  cases k; rfl

private theorem payload_eq (p : Lem.Standard.Prepared t) (s : Stage t p) (k : Nat) :
    cast (congrArg raw p.scalars.eq_types.symm) (payload t p s k) = k := by
  let _ := Library.Scalar.types p.types
  dsimp only [payload]
  rw [move s.hd p.scalars.eq_types.symm]
  simp only [Term.value, (Library.Adapter.Imports.scalar (symbols t p s)).eval]
  rfl

private theorem numAt_spec {ss} (d : Lem.Standard.Linked t ss) (s : Stage t d.prepared)
    (ref : Shallow.Value d.development ["Num", "natFromNumeral"] fromOp.scheme)
    (installed : d.development.files.jobs.any (installs fromOp)) (found : ref.key = fromOp.key)
    (instanceKey key : Key) (k : Nat) : numAt t d s ref instanceKey key k = k :=
  (cast_apply d.prepared.scalars.eq_types.symm _ _).trans
    (congr (native d ref installed found _) (payload_eq t _ _ k))

theorem numeral_spec (test : Test) (k : Nat) : num t ok q test k = k :=
  numAt_spec t (linked t ok q) (stage t ok q test) (fromRef t ok q)
    (by rcases ok with rfl | rfl <;> lem_rfl) (by rcases ok with rfl | rfl <;> lem_rfl) instanceKey test.path k

theorem lt_spec (test : Test) : lt t ok q test = (fun (a b : Nat) => decide (a < b)) :=
  less_spec t ok q _

end Silmaril.Logic.Lem.Sugar.Standard.Logical.Backend.Proofs

namespace Silmaril.Logic.Lem.Sugar.Standard.Logical.Projection.Proofs
open scoped Shallow
open Core Elaboration Backend.Proofs

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : TypeModel) → Lem.Standard.Predicates D)

private def key := ["Basic_exprs", "test66"]
private def instanceKey : Key :=
  ["Num", Classes.Adapter.factoryName ((query.val[1]'(by decide)).decls[2]'(by decide)).span]

private def stage :=
  let d := linked t ok q
  (before? t d.prepared key d.development.files.extension rfl rfl).get
    (by rcases ok with rfl | rfl <;> lem_rfl)

private def fromRef := (Shallow.value? (linked t ok q).development ["Num", "natFromNumeral"] fromOp.scheme).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

def num (k : Nat) : Nat :=
  numAt t (linked t ok q) (stage t ok q) (fromRef t ok q) instanceKey key k

theorem num_spec (k : Nat) : num t ok q k = k :=
  numAt_spec t (linked t ok q) (stage t ok q) (fromRef t ok q)
    (by rcases ok with rfl | rfl <;> lem_rfl) (by rcases ok with rfl | rfl <;> lem_rfl) instanceKey key k

end Silmaril.Logic.Lem.Sugar.Standard.Logical.Projection.Proofs

namespace Silmaril.Logic.Lem.Sugar.Standard.Logical.Chain.Proofs
open scoped Shallow
open Core Elaboration Backend.Proofs

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)

private def key := ["Exps","test8"]
private def instanceKey : Key :=
  ["Num", Classes.Adapter.factoryName ((query.val[1]'(by decide)).decls[2]'(by decide)).span]

private def stage :=
  let d := linked t ok
  (before? t d.prepared key d.development.files.extension rfl rfl).get
    (by rcases ok with rfl | rfl <;> lem_rfl)

private def fromRef := (Shallow.value? (linked t ok).development ["Num", "natFromNumeral"] fromOp.scheme).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

private def num (k : Nat) : Nat :=
  numAt t (linked t ok) (stage t ok) (fromRef t ok) instanceKey key k

private theorem num_spec (k : Nat) : num t ok k = k :=
  numAt_spec t (linked t ok) (stage t ok) (fromRef t ok)
    (by rcases ok with rfl | rfl <;> lem_rfl) (by rcases ok with rfl | rfl <;> lem_rfl) instanceKey key k

theorem test8_eq : (test8 t ok).apply Fin.elim0 = ([1,2,3,4,5] : List Nat) := by
  have h : (test8 t ok).apply Fin.elim0 = [1,2,3,4,5].map (num t ok) := by
    rcases ok with rfl | rfl <;> lem_rfl
  rw [h, funext (num_spec t ok)]
  rfl

end Silmaril.Logic.Lem.Sugar.Standard.Logical.Chain.Proofs
