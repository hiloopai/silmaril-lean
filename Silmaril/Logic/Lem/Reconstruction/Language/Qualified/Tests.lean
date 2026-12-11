module

import all Init.Data.String.Defs
import all Init.Data.Repr
import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Realization
import Silmaril.Logic.Lem.Reconstruction.Language.Scopes

/-! # Two classes with the same dictionary type in a mixed qualification -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Tests
open Core Elaboration
private def name (x : String) : Surface.Name := ⟨default, x⟩
private def path (x : String) : Surface.Path := ⟨name x, []⟩
private def bool : Surface.Ty := ⟨default, .app (path "bool") []⟩
private def flag (x : String) : Surface.Method := ⟨.all, name x, none, bool⟩

private abbrev c : Classes.Class := ⟨["M", "C"], [("first", .bool)], false⟩
private abbrev d : Numeric.Class.Header := ⟨["M", "D"], false, "n", [(flag "second", .bool)]⟩
private def home : Scope := {path := ["M"], visible := .mk [] [] []}
private def tc : Surface.Decl := ⟨default, .classDef false (name "C") (.ty (name "a")) [flag "first"]⟩
private def cp := Classes.Adapter.classNames home "C" [flag "first"]
private def afterC := home.install cp tc.val
private def gc := add {} (.cls c [0])
private def lc : Surface.Decl := ⟨default, .classDef false (name "D") (.length (name "n")) [flag "second"]⟩
private def dp := Numeric.Class.publication .hol afterC "D" [flag "second"]
private def ns := (afterC.install dp lc.val).exports
private def g := lengthClass .hol gc d

example : Rule .hol {} home tc cp gc (Plan.empty _ rfl) :=
  .cls c [] (.mk _ _ _ _ _ (.cons (.bool rfl) .nil) (by decide)) rfl (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩)

example : Rule .hol gc afterC lc dp g (Plan.empty _ rfl) :=
  .lengthClass d (.mk ⟨rfl, by rintro _ h; rw [List.mem_singleton] at h; cases h; exact .ordinary (.bool rfl)⟩
    (by decide) rfl) (by intro i _; have eq : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
                         cases eq; exact ⟨rfl, rfl, rfl, rfl⟩)

private def source : Surface.Scheme :=
  ⟨some ⟨[.ty (name "a"), .length (name "n")],
    [(path "C", .ty (name "a")), (path "D", .length (name "n"))], []⟩, bool⟩
private abbrev q : Numeric.Class.Qualified :=
  ⟨⟨⟨["a"], ["n"]⟩, [], .bool⟩, [.ordinary ⟨c, 0⟩, d.need 0]⟩

private theorem formed : Specifies g ns source q :=
  ⟨⟨rfl, rfl, by decide, by decide, .nil, .ordinary (.bool rfl)⟩,
   .ordinary rfl rfl rfl (.cons rfl rfl rfl .nil), by decide⟩

private def base : Scope := {path := ["Test"], visible := ns}
private def spec : Surface.Decl := ⟨default, .spec (name "run") none source⟩
private def pub := sizePublication source "run" none q
private def before := record g (.pending ["Test", "run"] q)
private def pre := base.install pub spec.val
private def binding : Binding := ⟨.value ⟨default, .app (path "run") []⟩, none,
  ⟨default, .ite ⟨default, .ident (path "first")⟩ ⟨default, .ident (path "second")⟩ ⟨default, .lit (.bool false)⟩⟩⟩
private def decl : Surface.Decl := ⟨default, .value (.plain .all binding)⟩
private def body : SizeBody q before pre binding "run" :=
  fun _ => .value (x := name "run") (ann := none) rfl rfl (.inr (.inl rfl))
    (by intro _ h; cases h) (by intro _ h; cases h)
private theorem populated : Nonempty (Width q) := ⟨⟨fun _ => 0, fun _ h => nomatch h⟩⟩
private def plan : Plan decl := sizePlan populated body

example : Rule .hol g base spec pub before (Plan.empty _ rfl) :=
  .sizeSpec q ⟨rfl, rfl, rfl, rfl⟩ (by decide) formed

example : Rule .hol before pre decl {families := ["run"]} (record before (.signature ["Test", "run"] q)) plan :=
  .sizeValue q populated body ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, by decide, rfl, rfl⟩

private abbrev locals : List String := ["#length-class:M.D#0", "#dictionary:1:M1:C:0"]
private def ctx : Ctx 1 locals.length := (Ctx.push (Ctx.push Fin.elim0 (.prod .bool .bool)) (.prod .bool .bool))

private def first : Head before 1 := .method c 0 rfl Ty.param
private def second (w : Nat) : Head before 1 :=
  .family ["M", "second"] (d.qualified 0) rfl (fun _ => w) (fun _ h => nomatch h) Fin.elim0

private def firstArg (w : Nat) : Argument before locals ctx [("n", w)] (.type ⟨c, .param 0⟩) :=
  .ordinary (fun _ h => nomatch h) rfl ⟨.need ⟨c, 0⟩, .need _, by
    intro p hp; have h : p = ⟨c, 0⟩ := List.mem_singleton.mp hp; cases h; decide +kernel⟩

private def secondArg (w : Nat) : Argument before locals ctx [("n", w)] (.length d.path w (.prod .bool .bool)) :=
  .bound 0 0 rfl (by
    change locals.finIdxOf? ("#length-class:" ++ String.intercalate "." d.path ++ "#" ++ toString (0 : Nat)) = some 0
    decide +kernel) rfl

private def useFirst (w : Nat) : Form before pre.visible ["a"] [("n", w)]
    ⟨locals, ctx, .ident (path "first"), .bool⟩ Fin.elim0 :=
  Form.call (g := before) (ps := ["a"]) (ls := locals) (p := path "first") first rfl rfl (.value rfl)
    (Fin.cons (firstArg w) (fun i => i.elim0))

private def useSecond (w : Nat) : Form before pre.visible ["a"] [("n", w)]
    ⟨locals, ctx, .ident (path "second"), .bool⟩ Fin.elim0 :=
  Form.call (g := before) (ps := ["a"]) (ls := locals) (p := path "second") (second w) (.inr rfl) rfl (.value rfl)
    (Fin.cons (secondArg w) (fun i => i.elim0))

private theorem typed : plan.Judges before pre := by
  intro i ν
  have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
  cases hi
  change Judges before pre.visible ["a"] (forms before pre.visible ["a"] [("n", ν.val 0)] false) locals ctx binding.body.val .bool
  exact .ite (.form (.inr (.inr (useFirst (ν.val 0)))) (fun i => i.elim0))
    (.form (.inr (.inr (useSecond (ν.val 0)))) (fun i => i.elim0)) .bool

/-- Equal carriers cannot justify a call at a different width. -/
example (w v : Nat) (bad : w ≠ v) :
    ¬ Nonempty (Argument before locals ctx [("n", w)] (.length d.path v (.prod .bool .bool))) := by
  rintro ⟨arg⟩
  generalize d.path = k at arg
  cases arg with
  | bound i _ h _ _ => have z : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0; cases z; exact bad h
  | instanceDef _ reg _ _ => cases reg

namespace Hidden

private def hidden : Surface.Decl :=
  ⟨default, .classDef false (name "C") (.ty (name "a")) [{flag "first" with targets := .only [.isabelle]}]⟩
private def scope := home.install (Classes.Adapter.classNames home "C" []) hidden.val
private def prior := add {} (.cls c [])

example : Rule .hol {} home hidden (Classes.Adapter.classNames home "C" []) prior (Plan.empty _ rfl) :=
  .cls c [] (.mk _ _ _ _ _ (.cons (.bool rfl) .nil) (by decide)) rfl (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩)

private def rhs : Surface.Expr := ⟨default, .lit (.bool false)⟩
private def method : Binding := ⟨.value ⟨default, .app (path "first") []⟩, none, rhs⟩
private def inst : Surface.Decl := ⟨default, .instanceDef false none (path "C") bool [.plain .all method]⟩
private def arg : Classes.Source.SignatureIn scope.visible ((inventory prior).constraints scope.visible) ⟨none, bool⟩ :=
  ⟨⟨[], .bool⟩, ⟨rfl, .nil, .bool rfl⟩, [], .nil, by decide, none⟩
private def a : Instance := ⟨⟨arg.sig, arg.needs⟩, c, false, by decide +kernel, fun _ => rhs⟩
private theorem head : (inventory prior).Instance scope.visible inst.val a.parsed :=
  .mk arg [("first", rhs)] _ a.valid rfl rfl (.cons (x := name "first") rfl rfl .nil)
    (by decide) (.refl _) (by intro i; have h := Subsingleton.elim (α := Fin 1) i 0; cases h; rfl)

private def rows : a.Bodies prior scope inst where
  binding _ := method
  field := Equiv.refl _
  original i := by have h := Subsingleton.elim (α := Fin 1) i 0; cases h; rfl
  same i := by have h := Subsingleton.elim (α := Fin 1) i 0; cases h; rfl
  body i := by
    have h := Subsingleton.elim (α := Fin 1) i 0; cases h
    exact .value (x := name "first") (ann := none) rfl rfl (.inr (.inl rfl))
      (by intro _ h; cases h) (by intro _ h; cases h)
  slot i := Fin.elim0 i
  named i := Fin.elim0 i
  typed i := Fin.elim0 i

example : Rule .hol prior scope inst (Classes.Adapter.instanceNames inst.span)
    (add prior (.factory (factoryKey scope inst) (a.retained prior) none)) rows.plan :=
  .instanceDef a rows head (fun i => Fin.elim0 i) rfl

example : rows.plan.Judges prior scope := by
  intro i ν
  have h := Subsingleton.elim (α := Fin 1) i 0; cases h
  exact .bool

/-- The class retained no fields. No equation for the omitted operand
is used in constructing this dictionary. -/
example {D : TypeModel} (δ : TyEnv 0) (obs : @Patterns.Ops D _ δ) (ops : rows.plan.Value (D := D)) :
    rows.Holds obs (fun i => i.elim0) ops true :=
  ⟨rfl, fun i => Fin.elim0 i⟩

end Hidden
end Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Tests
