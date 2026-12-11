module

public import Silmaril.Logic.Lem.Standard.Cmm.Defs

/-! # Core templates for the original polymorphic Relation definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Cmm
open Core Elaboration Directives.Cmm Sugar
open Library.Collections.Client

variable {w : World}

structure Sets (w : World) where
  subset : Schemas.Symbol w .subset
  union : Schemas.Symbol w .union
  member : Schemas.Symbol w .member

variable (i : Inputs w.frame) (u : Sets w) {d : Nat} {Γ : Ctx 1 d}
abbrev pair := elt.prod elt

/-- The ordinary Tuple projection is a successful pair pattern. -/
def project (second : Bool) (x : Term w.frag Γ pair) : Term w.frag Γ elt :=
  letI := w.types
  let g := i.lib.data
  let test := Pattern.branch g (.bool true) (.bool true) (.bool false)
  let v := .app ((if second then Data.snd elt elt else Data.fst elt elt).map g.hom) x
  Pattern.branch g (Pattern.branch g test test (.bool false)) v v

/-- Set.map uses a restricted display of singletons. The two guards
are the variable pattern and the literal true in the source. -/
def image (second : Bool) (r : Term w.frag Γ rel) : Term w.frag Γ set :=
  letI := w.types
  let dom := Domain.set (.full i.full) (.app (i.sets.read (a := pair)) r)
  let point : Term _ (Γ.push pair) (setTy elt) := i.lib.setLiteral (.full i.full) [project i second (.var 0)]
  let empty := i.lib.setLiteral (.full i.full) []
  .app (i.sets.write (a := elt)) (dom.union i.lib (.lam (Pattern.branch i.lib.data (.bool true)
    (Pattern.branch i.lib.data (.bool true) point empty) (.lam (.bool false)))))

def overBody : Term w.frag Fin.elim0 overType :=
  .lam (.lam (.lam (lem_app% (Schemas.inst u.subset) [.var 2,
    lem_app% (Schemas.inst u.union) [.var 2, image i false (.var 1), image i true (.var 1)], .var 0])))

def every (s : Term w.frag Γ set) (b : Term w.frag (Γ.push elt) .bool) : Term w.frag Γ .bool :=
  letI := w.types
  let dom := Domain.set (.full i.full) (.app (i.sets.read (a := elt)) s)
  .app (dom.every i.lib) (.lam (Pattern.branch i.lib.data (.bool true) b (.bool true)))

def edge (m : Schemas.Symbol w .member) (r : Term w.frag Γ rel) (x y : Term w.frag Γ elt) : Term w.frag Γ .bool :=
  letI := w.types
  let member := Term.global (Γ := Γ) ⟨_, m.sym, fun _ => pair⟩
  lem_app% member [.bool true, lem_app% ((Data.pair elt elt).map i.lib.data.hom) [x, y], r]

def bin (op : Connective) (x y : Term w.frag Γ .bool) : Term w.frag Γ .bool :=
  letI := w.types
  lem_app% (i.lib.binary op) [x, y]

abbrev ctx := (((Ctx.push Fin.elim0 .bool).push eqDict).push rel).push set

def reflexive : Term w.frag ctx .bool :=
  every i (.var 0) (edge i u.member (.var 2) (.var 0) (.var 0))

def transitive : Term w.frag ctx .bool :=
  every i (.var 0) (every i (.var 1) (every i (.var 2)
    (bin i .imp (edge i u.member (.var 4) (.var 2) (.var 1))
      (bin i .imp (edge i u.member (.var 4) (.var 1) (.var 0)) (edge i u.member (.var 4) (.var 2) (.var 0))))))

def antisymmetric : Term w.frag ctx .bool :=
  letI := w.types
  every i (.var 0) (every i (.var 1)
    (bin i .imp (edge i u.member (.var 3) (.var 1) (.var 0))
      (bin i .imp (edge i u.member (.var 3) (.var 0) (.var 1))
        (.app (i.lib.singleton (.full i.full) (.var 1)) (.var 0)))))

def total : Term w.frag ctx .bool :=
  every i (.var 0) (every i (.var 1)
    (bin i .disj (edge i u.member (.var 3) (.var 1) (.var 0)) (edge i u.member (.var 3) (.var 0) (.var 1))))

def totalBody : Term w.frag Fin.elim0 totalType :=
  .lam (.lam (.lam (.lam (bin i .conj
    (bin i .conj (reflexive i u) (bin i .conj (transitive i u) (antisymmetric i u))) (total i u)))))

end Silmaril.Logic.Lem.Standard.Cmm
