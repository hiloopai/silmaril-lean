module

public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Defs
public import Silmaril.Logic.Lem.Recursion.Iteration.Retained

/-! # Dictionary-lowered bodies of the PPC downward closure -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Down
open Core Elaboration Library.Collections

abbrev A : Ty 2 := .param 0
abbrev B : Ty 2 := .param 1
abbrev pair := A.prod B
abbrev relTy := set pair
abbrev cmpTy {n} (a : Ty n) := eqType.dict a
abbrev st := Classes.Adapter.emptyClass setType
def utils (name : String) : Key := ["MachineDefUtils",name]

def projectQ (j : Fin 2) : Classes.Qualified :=
  ⟨⟨2, relTy.arr (set (.param j))⟩, [⟨st,0⟩,⟨st,1⟩]⟩
def edgeQ : Classes.Qualified :=
  ⟨⟨2, A.arr (B.arr (relTy.arr .bool))⟩, [⟨st,0⟩,⟨st,1⟩,⟨eqType,0⟩,⟨eqType,1⟩]⟩
def predQ : Classes.Qualified :=
  ⟨⟨2, relTy.arr (B.arr (set A))⟩, [⟨eqType,0⟩,⟨eqType,1⟩,⟨st,0⟩,⟨st,1⟩]⟩
def fixQ : Classes.Qualified :=
  ⟨⟨1, Recursion.Iteration.countdown xsTy⟩, [⟨st,0⟩]⟩
def downQ : Classes.Qualified :=
  ⟨⟨1, (rel elt).arr (elt.arr xsTy)⟩, [⟨eqType,0⟩,⟨st,0⟩]⟩

variable {D : TypeModel} {F : Fragment} {M : @Model D F} {n d : Nat}

structure Kit (M : Model F) where
  logic : Sugar.Library M
  codec : Sugar.Sets.Codec M
  full : Sugar.Full M

section
variable (k : Kit M) {Γ : Ctx n d} {a b : Ty n}

def Kit.dom (s : Term F Γ (set a)) : Domain M Γ a :=
  .set (.full k.full) (.app k.codec.read s)

def Kit.singleton (t : Term F Γ a) : Term F Γ (set a) :=
  .app k.codec.write (k.logic.setLiteral (.full k.full) [t])

/-- Include the successful variable-pattern test and its unreachable miss arm. -/
def Kit.image (s : Term F Γ (set a)) (t : Term F (Γ.push a) b) (p : Term F (Γ.push a) .bool) :
    Term F Γ (set b) :=
  let yes := k.logic.setLiteral (.full k.full) [t]
  let no := k.logic.setLiteral (.full k.full) []
  let keep := Pattern.branch k.logic.data p yes no
  .app k.codec.write ((k.dom s).union k.logic
    (.lam (Pattern.branch k.logic.data (.bool true) keep (.lam (.bool false)))))

def Kit.any (s : Term F Γ (set a)) (t : Term F (Γ.push a) .bool) : Term F Γ .bool :=
  .app ((k.dom s).someWhere k.logic) (.lam (Pattern.branch k.logic.data (.bool true) t (.bool false)))

end

def inst {s : Scheme} {Γ : Ctx s.arity d} (c : F.Const s) : Term F Γ s.body :=
  (Ref.mk s c Ty.param).term (Ty.subst_id _)

def subsetAlias (sub : F.Const Op.subset.profile.lower) : Body F Op.subset.profile.lower :=
  .lam (.app (inst sub) (.var 0))

def kernel (sub : F.Const Op.subset.profile.lower) (un : F.Const Op.union.profile.lower) :
    Recursion.Iteration.Kernel F .bool xsTy :=
  let fx : Term F (Recursion.Iteration.inputs .bool xsTy) xsTy := .app (a := xsTy) (.var 1) (.var 0)
  ⟨lem_app% (inst sub) [.var 2, fx, .var 0], lem_app% (inst un) [.var 2, fx, .var 0]⟩

variable (k : Kit M)

abbrev proCtx : Ctx 2 3 := ((Ctx.push Fin.elim0 .bool).push .bool).push relTy

def projection (j : Fin 2) (op : Term F (proCtx.push pair) (.arr pair (.param j))) :
    Body F (projectQ j).lower :=
  let test : Term F (proCtx.push pair) .bool := Pattern.branch k.logic.data (.bool true) (.bool true) (.bool false)
  let v := Term.app op (.var 0)
  let field := Pattern.branch k.logic.data (Pattern.branch k.logic.data test test (.bool false)) v v
  .lam (.lam (.lam (k.image (a := pair) (.var 0) field (.bool true))))

def domain := projection k 0 ((Data.fst A B).map k.logic.data.hom)
def range := projection k 1 ((Data.snd A B).map k.logic.data.hom)

def member {Γ : Ctx n d} (c : F.Const Op.member.profile.lower) (a : Ty n) :
    Term F Γ (.arr .bool (a.arr ((set a).arr .bool))) :=
  (Ref.mk _ c (fun _ => a)).term rfl

abbrev edgeCtx : Ctx 2 7 :=
  ((((((Ctx.push Fin.elim0 .bool).push .bool).push (cmpTy A)).push (cmpTy B)).push A).push B).push relTy

def edge (c : F.Const Op.member.profile.lower) (dict : Term F edgeCtx .bool) : Body F edgeQ.lower :=
  let p : Term F edgeCtx pair := lem_app% ((Data.pair A B).map k.logic.data.hom) [.var 2, .var 1]
  .lam (.lam (.lam (.lam (.lam (.lam (.lam (lem_app% (member c pair) [dict, p, .var 0])))))))

abbrev predCtx : Ctx 2 6 :=
  (((((Ctx.push Fin.elim0 (cmpTy A)).push (cmpTy B)).push .bool).push .bool).push relTy).push B

def immediate (dom : F.Const (projectQ 0).lower) (inRel : F.Const edgeQ.lower) : Body F predQ.lower :=
  let s : Term F predCtx (set A) := lem_app% (inst dom) [.var 3, .var 2, .var 1]
  let g : Term F (predCtx.push A) .bool :=
    lem_app% (inst inRel) [.var 4, .var 3, .var 6, .var 5, .var 0, .var 1, .var 2]
  .lam (.lam (.lam (.lam (.lam (.lam (k.image s (.var 0) g))))))

structure Calls (F : Fragment) where
  dom : F.Const (projectQ 0).lower
  ran : F.Const (projectQ 1).lower
  size : F.Const Op.size.profile.lower
  union : F.Const Op.union.profile.lower
  mem : F.Const Op.member.profile.lower
  pred : F.Const predQ.lower
  fix : F.Const fixQ.lower

abbrev ctx : Ctx 1 4 := (((Ctx.push Fin.elim0 (cmpTy elt)).push .bool).push (rel elt)).push elt
abbrev inner := ((ctx.push xsTy).push elt).push elt

def diagonal {Γ : Ctx 1 d} {j : Fin 2} (op : F.Const (projectQ j).lower) :
    Term F Γ (.arr .bool (.arr .bool ((rel elt).arr xsTy))) :=
  (Ref.mk _ op (fun _ => elt)).term rfl

def predOp (op : F.Const predQ.lower) :
    Term F inner ((cmpTy elt).arr ((cmpTy elt).arr (.arr .bool (.arr .bool ((rel elt).arr (elt.arr xsTy)))))) :=
  (Ref.mk _ op (fun _ => elt)).term rfl

variable (c : Calls F)

def bound : Term F ctx .nat :=
  let left := lem_app% (diagonal c.dom) [.var 2, .var 2, .var 1]
  let right := lem_app% (diagonal c.ran) [.var 2, .var 2, .var 1]
  lem_app% (inst c.size) [.var 2, lem_app% (inst c.union) [.var 2, left, right]]

/-- The inner x shadows the seed. Both Eq arguments precede both SetType arguments. -/
def step : Term F ctx (.arr xsTy xsTy) :=
  let pred := lem_app% (predOp c.pred) [.var 6, .var 6, .var 5, .var 5, .var 4, .var 0]
  let hit : Term F inner .bool := lem_app% (inst c.mem) [.var 5, .var 1, pred]
  let s : Term F (ctx.push xsTy) xsTy := lem_app% (diagonal c.dom) [.var 3, .var 3, .var 2]
  .lam (k.image s (.var 0) (k.any (a := elt) (.var 1) hit))

def body : Body F downQ.lower :=
  .lam (.lam (.lam (.lam (lem_app% (inst (s := fixQ.lower) c.fix) [.var 2, bound c, step k c, k.singleton (.var 0)]))))

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Down
