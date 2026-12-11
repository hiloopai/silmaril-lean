module

public import Silmaril.Logic.Lem.Pattern.Source.Guard.Unary.Thms
public import Silmaril.Logic.Lem.Pattern.Source.Read

/-! # Recover a unary let without identifying distinct copies of a constructor -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source.Guard.Unary
open Core Linker Reconstruction.Expression Elaboration

variable {w : World} {obs : @Observations w.types} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {l : Locals ps.length} {b a r : Ty ps.length}
    (R : @Resolver w.types obs _ w.runtime ps.length) (ns : Namespace)
    (go : Pattern.Expression.Lower w.frag ps.length) (maker : Maker w)

/-- A bare or qualified name must be free here. Compare the entire
specialized introduction, including its scheme and all type arguments. -/
def names? (l : Locals ps.length) (path : Surface.Path) (make : Closed w.frag (.arr b a)) :
    Option (PLift (Names R l path make)) :=
  letI := w.types
  letI := obs
  if free : (l.map Prod.fst).finIdxOf? path.root.val = none then
    match found : R.head? path with
    | some h =>
      if one : h.arity = 1 then
        match inst : h.instantiate a with
        | some (.applied 0 t m v) =>
          if eq : t = b then do
            let ⟨same⟩ ← Read.same? w (eq ▸ m) make
            return ⟨by subst t; cases same; exact ⟨free,h,v,found,one,inst⟩⟩
          else none
        | _ => none
      else none
    | none => none
  else none

def local? (bind : Surface.Binding Surface.Expr) (rhs : Surface.Expr) (t : Term w.frag Γ r) :
    Option (Read.Proposal w (code (R := R)) (ready ns) ⟨ls,Γ,.letIn bind rhs,r⟩ t) :=
  letI := w.types
  letI := obs
  do
    let v := Pattern.Expression.localBinding R bind
    match input : v.2 with
    | ⟨span, .app ⟨loc, .ident path⟩ arg⟩ =>
      let ⟨l,s⟩ := locals ls Γ
      let rows : Pattern.Expression.Rows := [(v.1,rhs)]
      let hint := rowDomain R rows (constructorDomain? R ns ls)
      let some ⟨a,_⟩ := (go l v.2 none).toOption <|> (go l v.2 hint).toOption | none
      let some ar := (TupleArity.check span rows.arities).toOption | none
      match resolved : R.resolve l v.1 a with
      | .ok ⟨.via (b := b) (s := .ctor make) view p, lin⟩ =>
        if hit : p.irrefutable then
          let some ⟨names⟩ := names? R l path make | none
          let some ⟨fn,hf,law⟩ := maker ns ps l loc path b a make | none
          let u : Row R l bind rhs b a := ⟨span,loc,path,arg,input,make,names,view,p,lin,resolved,ar.down⟩
          let some y := (Pattern.Expression.expect go b l arg).toOption | none
          let some bs := u.arms.candidates? go r | none
          let xs : ∀ i, (u.sites r i).Code w.frag := Fin.cases ((scope l).property.outward y) bs
          let tag := Form.localLet (r := r) s u
          let some ⟨eq⟩ := Read.same? w (code tag xs) t | none
          return ⟨2,_,tag,xs,eq,hit,fn,hf,law⟩
        else none
      | _ => none
    | _ => none

def propose (f : Option (Maker w)) : Read.Proposer w (code (R := R)) (ready ns)
  | ⟨_,_,.letIn bind rhs,_⟩, t => do
    let some m := f | none
    local? R ns go m bind rhs t
  | _, _ => none

end Silmaril.Logic.Lem.Pattern.Source.Guard.Unary
