module

public import Silmaril.Logic.Lem.Sugar.Standard.Defs
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The original fifth do block with an imported option monad

The module exports two typed symbols. The numeral policy accepts natural
numbers only where the surrounding checker determines that type. The
missing case is a third symbol with no source name.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.MaybeBlock
open scoped Silmaril.Logic.Lem.Shallow
open Core Elaboration

def src := lem_files% ["blocks.lem" =>
"let test5 =
  (do M
    (x,y) <- M.return (1,true) ;
    z <- M.return x ;
    y <- M.return 1 ;
    1 <- M.return y ;
  in
    M.return (x,y,z)\x20
  end : maybe (nat * nat * nat))\n\n"]

def mismatch := lem_files% ["miss.lem" =>
"let probe = (do M true <- M.return false; in M.return (1,1,1) end : maybe (nat * nat * nat))"]

def expression {ss} (src : Shallow.Parsed ss) : Option Surface.Expr := do
  let [⟨_, .value (.plain _ b)⟩] := (← src.val.head?).decls | none
  return b.body

def expr := (expression src).get (by lem_rfl)
def missExpr := (expression mismatch).get (by lem_rfl)

abbrev head : TypeCtor := Indreln.Source.Adapter.maybeHead
def t : Ty 1 := Indreln.Source.Adapter.maybeTy (.param 0)
abbrev opts := Indreln.Source.Adapter.Layouts.types []
abbrev carriers := opts.bind Sets.head Sets.meaning
local instance : TypeModel := carriers

inductive Sym : Scheme → Type
  | ret : Sym (Source.returnScheme t)
  | bind : Sym (Source.bindScheme t false)
  | miss : Sym arbitraryScheme

def model (choose : (A : HOL.Pointed) → A.carrier) : Model ⟨Sym⟩
  | _, .ret, _ => some
  | _, .bind, _ => Option.bind
  | _, .miss, δ => choose (δ 0)

/-- An independently typed numeral, also used by the collection replay. -/
inductive Natural (f : Frame) {n d : Nat} (Γ : Ctx n d) :
    Surface.ExprNode → (a : Ty n) → Term f.frag Γ a → Prop where
  | numeral {raw k t} : (∀ δ ρ, @Term.eval _ f.types _ f.runtime δ _ _ _ t ρ = k) →
      Natural f Γ (.lit (.num raw k)) .nat t

def literals (target : Surface.Target) : Rules where
  target
  expression f _ _ _ Γ := Natural f Γ

def numbers {D : TypeModel} (target : Surface.Target) : Elaboration.Adapter (literals target) D :=
  fun _ c => {
    expression w hr _ ns ps _ ls Γ src hint :=
      match src, hint with
      | ⟨_, .lit (.num raw k)⟩, some .nat =>
        let _ := w.types
        let i := w.dataIncludes hr rfl
        let t : Term _ Γ .nat := (Data.numeral k).map i.hom
        have h : Natural w.frame Γ (.lit (.num raw k)) .nat t :=
          .numeral fun δ ρ => (i.eval δ (Data.numeral k) ρ).trans rfl
        some (.ok ⟨.nat, Checked.adapt t hr (c.rules.2.1 _ ns ps ls _ _ _ _ h)⟩)
      | _, _ => none }

variable (choose : (A : HOL.Pointed) → A.carrier)

/-- Keep the empty size vector and singleton argument of the imported
scheme for kernel reduction after checking the module's type. -/
def profile : Adapter.Profile where
  monadType? md := do
    let x ← Adapter.monadType md
    if eq : x.val = t then some ⟨t, eq ▸ x.property⟩ else none

def sugarRules := Adapter.standardRules .hol (Sets.realizes_bind opts) profile
def common := (literals .hol).union sugarRules rfl
def policy := Standard.extendBasis (Basis.on (model choose)) common
def base := World.start (policy choose) carriers
def code {s} (c : Sym s) : (base choose).frag.Const s := .inr (.inr ⟨c, rfl⟩)

def w : World :=
  { base choose with
    lookup := fun k => if k == ["M", "return"] then some ⟨_, code choose .ret⟩
      else if k == ["M", "bind"] then some ⟨_, code choose .bind⟩ else none
    inlineAt := fun _ => none, bodyAt := fun _ => none }

def ns :=
  let exports := [("return", ["M", "return"]), ("bind", ["M", "bind"])]
  let md := Namespace.table ["M"] exports [] {types := [("t", head)]}
  Namespace.table ["Blocks"] [] [("M", md)] {types := [("maybe", head)]}

def hook : ExpressionHook (w choose) :=
  let part := Standard.original (D := carriers) (Basis.on (model choose)) common
  let h : (literals .hol).target = sugarRules.target := rfl
  let nums := numbers .hol _ ((Component.left h).trans part)
  let i := (Component.right h).trans part
  let law := Sets.realizes_bind opts
  let seed := includeThrough (i.includes (w := w choose) rfl rfl) (Basis.onSelf (Adapter.seedModel law))
  let kit := Adapter.worldKit (w choose) (r := policy choose) rfl rfl law seed
  let sugar := Adapter.expression (target := .hol) (p := profile) i.rules (w choose) rfl
    (some {kit with arbitrary? := some (code choose .miss)})
  fun ns ps go ls Γ e ty => nums.expression (w choose) rfl rfl ns ps go ls Γ e ty <|> sugar ns ps go ls Γ e ty

def resultTy : Ty 0 := Source.applyT t (.prod .nat (.prod .nat .nat))

/-- Retain the same nominal type vectors when checking the ascription.
Only the type formation proof is transported. The nested block and all
its operands go to the common checker, with no prescribed input types. -/
def checkTyped (e : Surface.Expr) : Check (Checked (w choose) ns [] [] Fin.elim0 e.val resultTy) :=
  match e with
  | ⟨_, .typed body ty⟩ => do
    checkTupleShape 40 ty body
    let ⟨a, ha⟩ ← lowerTypeIn ns [] 40 ty
    if h : a = resultTy then
      let v ← checkBodyWith 40 (w choose) (hook choose) ns ⟨[], resultTy⟩ body
      return ⟨v.term, .typed (h ▸ ha) v.lowers⟩
    else reject ty.span "expected a Maybe triple"
  | _ => reject e.span "missing ascription"

def block := Shallow.success (checkTyped choose expr) (by lem_rfl)
def probe := Shallow.success (checkTyped choose missExpr) (by lem_rfl)

def value : Option (Nat × Nat × Nat) := (block choose).val.term.value (w choose).runtime Fin.elim0
def missed : Option (Nat × Nat × Nat) := (probe choose).val.term.value (w choose).runtime Fin.elim0

end Silmaril.Logic.Lem.Sugar.MaybeBlock
