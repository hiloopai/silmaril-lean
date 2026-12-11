module

public import Silmaril.Logic.Lem.Library.Lists.Fold.Check
public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Thms

/-! # The saved polymorphic traversals in List

The counter test and increment may contain dictionaries. Both arms
compute the same tail, so their meanings need no arithmetic assumptions.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Mapping
open Core Elaboration Recursion.Spine Inline.Check

abbrev src : Ty 2 := .param 0
abbrev dst : Ty 2 := .param 1
abbrev elem : Ty 1 := .param 0
abbrev fn := src.arr dst
abbrev mapTy := fn.arr (src.list.arr dst.list)
abbrev tailTy := dst.list.arr mapTy
abbrev countTy := fn.arr (src.list.arr (.arr .nat dst.list))
abbrev flatTy := elem.list.list.arr elem.list

abbrev Certified (w : World) {n : Nat} (name : String) (a : Ty n)
    (f : (δ : TyEnv n) → @Val n w.types δ a) :=
  {g : Symbol w ["List", name] a // ∀ δ, g.value δ = f δ}

abbrev ConsLaw (w : World) := Certified w "::" Cons.scheme.body (fun _ => List.cons)
abbrev MapLaw (w : World) := Certified w "map" mapTy (fun _ => List.map)
abbrev TailLaw (w : World) := Certified w "map_tr" tailTy (fun _ acc f xs => acc.reverse ++ xs.map f)
abbrev CountLaw (w : World) := Certified w "count_map" countTy (fun _ f xs _ => xs.map f)
abbrev ConcatLaw (w : World) := Certified w "concat" flatTy (fun _ => List.flatten)

variable {w : World}

def consRef (c : ConsLaw w) : Ref w.frag 2 := ⟨_, c.val.sym, fun _ => dst⟩
def reverseRef (r : Reverse w) : Ref w.frag 2 := ⟨_, r.val.sym, fun _ => dst⟩

/-- In the cons arm the locals are list, function, accumulator, tail, head. -/
def tailArms (c : ConsLaw w) (r : Reverse w) : Arms w.frag src tailTy :=
  let cons := ((consRef c).term (a := dst.arr (dst.list.arr dst.list)) rfl).map Hom.left
  let rev := ((reverseRef r).term (a := dst.list.arr dst.list) rfl).map Hom.left
  ⟨.next _ (.next _ (.here _)), .lam (.lam (.lam (.app rev (.var 2)))),
    .lam (.lam (.lam (.app (.app (.app (self tailTy)
      (.app (.app cons (.app (.var 1) (.var 4))) (.var 2))) (.var 1)) (.var 3))))⟩

abbrev stepScope := (((stepCtx src).push fn).push src.list).push .nat

/-- Both controls refer only to old symbols. The recursive function
is unavailable in this context. -/
structure Control (F : Fragment) where
  test : Term F stepScope .bool
  next : Term F stepScope .nat

def countArms (c : ConsLaw w) (tr : TailLaw w) (ctr : Control w.frag) : Arms w.frag src countTy :=
  let cons := ((consRef c).term (a := dst.arr (dst.list.arr dst.list)) rfl).map Hom.left
  let branch := ((Data.cond dst.list).map w.data).map Hom.left
  let recur := Term.app (.app (.app (self countTy) (.var 2)) (.var 3)) (ctr.next.map Hom.left)
  let rest := Term.app (.app (.app ((Indreln.Binders.global tr.val.sym).map Hom.left)
    (((Core.Lists.nil dst).map w.lists).map Hom.left)) (.var 2)) (.var 3)
  ⟨.next _ (.here _), .lam (.lam (.lam (((Core.Lists.nil dst).map w.lists).map Hom.left))),
    .lam (.lam (.lam (.app (.app cons (.app (.var 2) (.var 4)))
      (.app (.app (.app branch (ctr.test.map Hom.left)) recur) rest))))⟩

abbrev mapScope := (Ctx.push Fin.elim0 fn).push src.list

def mapBody (g : CountLaw w) (initial : Term w.frag mapScope .nat) : Inline.Closed w.frag mapTy :=
  .lam (.lam (.app (.app (.app (Indreln.Binders.global g.val.sym) (.var 1)) (.var 0)) initial))

def foldRef (g : Fold.Resolved w .right) : Ref w.frag 1 := ⟨_, g.val.sym, fun _ => elem.list⟩

def concatBody (f : Fold.Resolved w .right) (ap : Binary w .append) : Inline.Closed w.frag flatTy :=
  .app (.app ((foldRef f).term (a := Fold.right.ty elem.list elem.list) rfl)
    ap.val.term) ((Core.Lists.nil elem).map w.lists)

end Silmaril.Logic.Lem.Library.Lists.Mapping
