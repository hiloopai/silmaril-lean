module

public import Silmaril.Logic.Lem.Datatype
public import Silmaril.Logic.Lem.Datatype.Patterns.Groups
public import Silmaril.Logic.Lem.Inference.Defs
public import Silmaril.Logic.Lem.Surface.Defs

/-! # From parsed mutual declarations to an inferred value and compiled match -/

public section
namespace Silmaril.Logic.Lem.Datatype.Examples
open Core
open Elaboration (Check reject)

def declarations := "
type packet ''n 'a = vector 'a (''n + 1)
type cell ''w 'a = <| payload : 'a; next : term 'a ''w |>
and term 'b ''k =
  | End
  | More of cell ''k 'b * nat * term 'b ''k * list (nat * term 'b ''k)
  | Chunk of packet ''k 'b
type box 'b = Box of term 'b 4
"

def vector : Source.Profile := ⟨[.ty, .length], ["a"], ["n"]⟩

def initial := Source.Env.initial.external ["Library"] "vector" vector

@[instance_reducible] def types : TypeModel :=
  TypeModel.unit.bind (vector.head ["Library"] "vector")
    (fun ν δ => ⟨Fin (ν (0 : Fin 1)) → (δ (0 : Fin 1)).carrier, fun _ => (δ (0 : Fin 1)).point⟩)

abbrev base := (Data.fragment.sum Lists.fragment).sum Pattern.Primitives.fragment

def model {I : TypeModel} : @Model I base :=
  (Data.model.sum Lists.model).sum Pattern.Primitives.model

variable {dss : Source.Decls} (gs : Source.Groups ["Demo"] initial dss)

private def sym (op : Group.Operation) (name : String) (widths := [4]) :
    Check (Inference.Expr (gs.fragment base) 0) := do
  let some entry := gs.entry? op widths ["Demo", name] | reject default s!"missing {name}"
  return .global entry.2

/-- Feed actual exported symbols through rank-one inference, including a phantom
parameter of End. The generated record update changes the payload to true. -/
def sample (t : Ty 0) : Check (Term (gs.fragment base) Fin.elim0 t) := do
  let stop ← sym gs .ctor "End"
  let more ← sym gs .ctor "More"
  let cell ← sym gs .record "cell"
  let put ← sym gs .set "payload"
  let box ← sym gs .ctor "Box" []
  let data : Hom Data.fragment (gs.fragment base) := (Hom.left (G := Lists.fragment)).comp (Hom.left.comp gs.embedding)
  let lists : Hom Lists.fragment (gs.fragment base) := (Hom.right (F := Data.fragment)).comp (Hom.left.comp gs.embedding)
  let num := fun k => Inference.Expr.global (d := 0) (data _ (.numeral k))
  let pair := Inference.Expr.global (data _ .pair)
  let cons := Inference.Expr.global (lists _ .cons)
  let nil := Inference.Expr.global (lists _ .nil)
  let record := (put.app ((cell.app (.bool false)).app stop)).app (.bool true)
  let children := (cons.app ((pair.app (num 42)).app stop)).app nil
  let body := box.app ((((more.app record).app (num 7)).app stop).app children)
  let some result := Inference.check Fin.elim0 body t | reject default "constructor type mismatch"
  return result

private def body {F : Fragment} (data : Hom Data.fragment F) : Pattern.Resolver.Body F (.nat : Ty 0) :=
  fun l x => do
    match x.val with
    | .lit (.num _ k) => return (Data.numeral k).map data
    | .ident ⟨name, []⟩ =>
      let some i := l.lookup name.val | reject x.span "unbound variable"
      let some t := (Linked.var i : Linked F 0 _).check l.ctx .nat | reject x.span "expected nat"
      return t
    | _ => reject x.span "expected a variable or numeral"

def run (rows : String) : Check (Option Nat) := do
  let file ← Surface.parseFile (declarations ++ s!"let demo x = match x with {rows} end")
  let gs ← Source.elaborateGroups ["Demo"] initial (Source.typeGroups file)
  let some ⟨_, .value (.plain _ b)⟩ := file.decls.getLast? | reject default "expected definition"
  let .cases (some _) arms := b.body.val | reject default "expected match"
  let _ := gs.install types
  let h := gs.realizes types
  let M := gs.model h model
  let data : Pattern.Includes M Data.model :=
    ⟨Hom.left.comp (Hom.left.comp gs.embedding),
     congrArg (Model.reduct (Hom.left.comp Hom.left)) (gs.reduct h model)⟩
  let prim : Pattern.Includes M Pattern.Primitives.model :=
    ⟨Hom.right.comp gs.embedding, congrArg (Model.reduct Hom.right) (gs.reduct h model)⟩
  let key := fun p => some (["Demo"] ++ Elaboration.components p)
  let R : Pattern.Resolver M 0 :=
    gs.resolver h model ⟨Hom.id _, rfl⟩ {data := data, primitives := prim} key key
  let t : Ty 0 := .named ⟨["Demo"], "box", 1, 0⟩ Fin.elim0 (fun _ => .bool)
  let u ← sample gs t
  let cs ← R.arms [] t .nat (body data.hom) arms
  let result := Pattern.compile (l := []) data u ((Data.numeral 0).map data.hom) cs
  return result.run M Fin.elim0 (fun i => i.elim0)

end Silmaril.Logic.Lem.Datatype.Examples
