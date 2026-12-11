module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Install
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Flip.File
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Imported application in a group with three distinct public schemes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap
open Core
open scoped Shallow

def lib := lem_files% ["lib.lem" => "let relay f b = f b\n"]
def decreasing := lem_files% ["probe.lem" =>
"import Lib
val ping : forall 'a 'b. bool -> 'a -> 'b -> 'a
val pong : forall 'b 'a. bool -> 'b -> 'a -> 'a
val checkbit : bool -> bool
let rec ping b x y = if b then x else Lib.relay pong (checkbit b) y x
and pong b y x = if b then x else Lib.relay ping true x y
and checkbit b = if b then false else checkbit true
"]
def looping := lem_files% ["probe.lem" =>
"import Lib
val ping : forall 'a 'b. bool -> 'a -> 'b -> 'a
val pong : forall 'b 'a. bool -> 'b -> 'a -> 'a
val checkbit : bool -> bool
let rec ping b x y = if b then x else Lib.relay pong (checkbit b) y x
and pong b y x = if b then x else Lib.relay ping true x y
and checkbit b = if b then false else checkbit b
"]

def library := lib.val[0]'(by decide)
def file : Bool → Surface.File
  | false => decreasing.val[0]'(by decide)
  | true => looping.val[0]'(by decide)

variable (isa : Bool)
def start := Elaboration.World.start (rules (Flip.target isa)) .unit
def initial := Elaboration.fileScope [] (start isa) library "Lib"
def libLayout := Shallow.success (Elaboration.layout (Flip.target isa) (Elaboration.origin library) 64
  (initial isa) library.decls) (by cases isa <;> lem_rfl)

def rhs? : List Elaboration.Job → Option Surface.Expr
  | [.definition _ _ _ e] => some e
  | _ => none

def rhs := (rhs? (libLayout false).val.val.2).get (by lem_rfl)
def relay : Elaboration.Body (start isa).frag Flip.sig.scheme := Flip.applyTerm (Flip.target isa)
def defs := Elaboration.define (relay isa)
def previous := (start isa).extend ["Lib","relay"] Flip.sig.scheme (relay isa)
def checked := Shallow.success (Elaboration.checkDefinition 32 (start isa) (initial isa).visible rhs none)
  (by cases isa <;> lem_rfl)

theorem inferred : (⟨(checked isa).val.sig, (checked isa).val.body.term⟩ :
    Σ a : Elaboration.Signature, Elaboration.Body (start isa).frag a.scheme) = ⟨Flip.sig, relay isa⟩ := by
  cases isa <;> lem_rfl

def relayTree := (Reconstruction.Expression.Read.ordinary? (start isa) (initial isa).visible (ps := Flip.sig.params)
  [] Fin.elim0 rhs.val (relay isa)).get (by cases isa <;> lem_rfl)

def libJobs := [Elaboration.Job.definition ["Lib","relay"] (initial isa).visible none rhs]

def libCode : Elaboration.Code (start isa) (libJobs isa) (previous isa) :=
  let u := relayTree isa
  have ok := Eq.mp (congrArg (fun a => Elaboration.Admitted (start isa) (initial isa).visible rhs.val none a.1 a.2)
    (inferred isa)) (checked isa).val.agrees
  .defn Flip.sig ⟨relay isa, u.property ▸ u.val.ordinary_lowers⟩ ok ⟨rfl, rfl⟩ (.done _)

def imported : Elaboration.TypedFile (Flip.target isa) [] (start isa) library (previous isa) :=
  have eq : (libLayout isa).val.val.2 = libJobs isa := by cases isa <;> lem_rfl
  ⟨"Lib", by lem_rfl, rfl, by decide +kernel, (libLayout isa).val.val.1, libJobs isa,
    eq ▸ (libLayout isa).val.property, libCode isa, fun bad => (bad rfl).elim⟩

universe u
def three {P : Fin 3 → Sort u} (a : P 0) (b : P 1) (c : P 2) : ∀ i, P i :=
  Fin.cases a (Fin.cases b (Fin.cases c fun i => i.elim0))

abbrev ps := ["a","b"]
abbrev xs := ["ping","pong","checkbit"]
abbrev sig : Signature 2 3 := ⟨fun _ => .bool,
  three (.arr (.param 0) (.arr (.param 1) (.param 0))) (.arr (.param 1) (.arr (.param 0) (.param 0))) .bool⟩

def exports : Exports ps sig where
  sig := three ⟨ps, ctx sig 0⟩ ⟨["b","a"], .arr .bool (.arr (.param 0) (.arr (.param 1) (.param 1)))⟩
    ⟨[], .arr .bool .bool⟩
  index := three id Fin.rev Fin.elim0
  injective := by refine three ?_ ?_ ?_ <;> decide +kernel
  named := by refine three ?_ ?_ ?_ <;> decide +kernel
  typed := by refine three ?_ ?_ ?_ <;> rfl

def pub : Elaboration.Publication := {values := xs}
variable (cycle : Bool)
def before := Elaboration.fileScope (imported isa).register (previous isa) (file cycle) "Probe"
def layout := Shallow.success
  (Elaboration.layoutWith (fun _ _ d => match d.val with
    | .value (.recursive ..) => some (.ok pub)
    | _ => none) (Flip.target isa) (Elaboration.origin (file cycle)) 64 (before isa cycle) (file cycle).decls)
  (by cases isa <;> cases cycle <;> lem_rfl)

def site? : List Elaboration.Job → Option (Elaboration.Scope × Surface.Decl)
  | [.install s d _] => some (s, d)
  | _ => none

def site := (site? (layout isa cycle).val.val.2).get (by cases isa <;> cases cycle <;> lem_rfl)
def scope := (site isa cycle).1
def decl := (site false cycle).2
def jobs := [Elaboration.Job.install (scope isa cycle) (decl cycle) pub]

theorem issued : (layout isa cycle).val.val.2 = jobs isa cycle := by
  cases isa <;> cases cycle <;> lem_rfl

def triple? : Surface.DeclNode → Option (Fin 3 → Source.Binding)
  | .value (.recursive .all [a,b,c]) => some (three a b c)
  | _ => none

def bindings := (triple? (decl cycle).val).get (by cases cycle <;> lem_rfl)
theorem shape : (decl cycle).val = .value (.recursive .all (List.ofFn (bindings cycle))) := by
  cases cycle <;> lem_rfl

def row? (i : Fin 3) := read? (previous isa) (scope isa cycle) ps xs sig i (bindings cycle i)
  (Elaboration.synth (previous isa) (scope isa cycle).visible ps 32)

theorem reads : ∀ i, (row? isa cycle i).isSome := by
  refine three ?_ ?_ ?_ <;> cases isa <;> cases cycle <;> lem_rfl

def origin : Origin (previous isa) (scope isa cycle) ps xs sig exports where
  nonempty := by decide
  params := by decide
  spec := by refine three ?_ ?_ ?_ <;> cases isa <;> cases cycle <;> exact .signed (by lem_rfl) (by lem_rfl)
  slot := by refine three ?_ ?_ ?_ <;> cases isa <;> cases cycle <;> lem_rfl
  fresh := by refine three ?_ ?_ ?_ <;> cases isa <;> cases cycle <;> exact ⟨by lem_rfl, by lem_rfl⟩
  binding := bindings cycle
  row i := (row? isa cycle i).get (reads isa cycle i)

/-- Demand the Boolean argument of pong before making that call.
Both selectors then exchange the two remaining arguments. -/
def group (F : Fragment) : Group F sig where
  rules := three
    (.plain (.branch (.var 0) (.ret (.lam (.lam (.var 1))))
      (.call 2 (.var 0) (.call 1 (.var 0) (.ret (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1)))))))))
    (.plain (.branch (.var 0) (.ret (.lam (.lam (.var 0))))
      (.call 0 (.bool true) (.ret (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1))))))))
    (.plain (.branch (.var 0) (.ret (.bool false)) (.tail 2 (if cycle then .var 0 else .bool true))))

variable {D : TypeModel}

def answer (extra : Bool) : (i : Fin 3) → (δ : TyEnv (exports.sig i).params.length) →
    Val δ (exports.sig i).result :=
  three (fun _ _ x _ => x) (fun _ _ _ x => x) (fun _ b => if (show Bool from b) then false else extra)

def candidate (extra : Bool) : Model exports.fragment := fun _ c => c.property ▸ answer extra c.val

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap
