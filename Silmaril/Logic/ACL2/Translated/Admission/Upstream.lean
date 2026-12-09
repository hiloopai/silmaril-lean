module

public import Silmaril.Logic.ACL2.Translated.Admission.Thms
public import Silmaril.Logic.ACL2.Translated.BStar.Upstream.Thms
public import Silmaril.Logic.ACL2.Books.Thms
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
Books admission of ACL2 8.7's pinned translated bodies for the three synthetic `b*` definitions.

The translated body is lowered by the existing checker and converted by `toTerm`. Its value is
then admitted as a `defun` event in a `Book`. `toTerm_eval` connects the admitted body to the
exported body's evaluation, and #7820's `Upstream` theorems connect that to the `b*` fragment.

ACL2's own admission, guard checking and macro expansion are not assumed or reproduced here.
`SILMARIL-BSTAR-WHEN` quotes `4`, which becomes the core integer literal `Term.int 4`.
-/

namespace Silmaril.Logic.ACL2.Translated.Admission.Upstream

open Standard BStar.Upstream.Source

/-! `SILMARIL-BSTAR-SHADOW` over the initial world. -/

def shadowChecked : Checked Signature.empty shadowFormals shadowBody :=
  (lower Signature.empty shadowFormals shadowBody).get rfl

def shadowTerm : Term Signature.empty 1 := (toTerm shadowChecked).get rfl

/-- The converted body is `(cons (cons x 'nil) 'nil)`. -/
theorem shadowTerm_eq : shadowTerm = .cons (.cons (.var 0) .nil) .nil := rfl

def shadowName : Name := ⟨"ACL2", "SILMARIL-BSTAR-SHADOW"⟩

theorem shadowFresh : World.initial.Fresh shadowName := ⟨rfl, rfl⟩

def shadowWorld : World := World.initial.define shadowFresh shadowTerm

def shadowSymbol : shadowWorld.signature.Symbol 1 := World.initial.signature.addSymbol shadowName 1

theorem shadowDefinition :
    definitionEquation shadowSymbol (shadowTerm.map (Signature.addInclusion shadowFresh.1 1)) ∈
      shadowWorld.theory :=
  Or.inl ⟨1, shadowSymbol, _, World.initial.presentation.define_body_new shadowFresh.1 shadowTerm, rfl⟩

/-- A theorem over the admitted function: `(car (silmaril-bstar-shadow x)) = (cons x 'nil)`. -/
def carShadow : Sentence shadowWorld.signature :=
  .eq (.car (.app shadowSymbol .var)) (.cons (.var (0 : Fin 1)) .nil)

theorem carShadowProof : shadowWorld.Provable carShadow :=
  Derives.trans
    (Derives.congr (.car (.var (0 : Fin 1))) (fun _ => .app shadowSymbol .var)
      (fun _ => shadowTerm.map (Signature.addInclusion shadowFresh.1 1))
      (fun _ => Derives.hyp shadowDefinition))
    (.carCons _ _)

def carShadowName : Name := ⟨"ACL2", "CAR-OF-SILMARIL-BSTAR-SHADOW"⟩

def shadowBook : Book World.initial
    (shadowWorld.addTheorem carShadowName ⟨rfl, rfl⟩ carShadow carShadowProof) :=
  .cons (.defun shadowFresh shadowTerm) (.cons (.defthm ⟨rfl, rfl⟩ carShadow carShadowProof) (.nil _))

theorem shadowBook_checked : (shadowWorld.addTheorem carShadowName ⟨rfl, rfl⟩ carShadow carShadowProof).Checked :=
  shadowBook.checked (World.checked_bare _)

theorem shadowBook_valid : (shadowWorld.addTheorem carShadowName ⟨rfl, rfl⟩ carShadow carShadowProof).Valid :=
  shadowBook.valid (World.valid_bare _)

/-- Over standard objects, the admitted body evaluates as ACL2's exported translated body and as
the `b*` fragment's meaning of the submitted form. -/
theorem shadowTerm_eval (I : Interpretation Signature.empty) (env : Name → Object) :
    some (shadowTerm.eval (objectModel Signature.empty I) (BStar.named env shadowFormals)) =
      BStar.eval? I shadowFormals env shadowForm.binders shadowForm.body := by
  have lowered : lower Signature.empty shadowFormals shadowBody = some shadowChecked :=
    (Option.some_get _).symm
  have converted : shadowTerm.eval (objectModel Signature.empty I) (BStar.named env shadowFormals) =
      shadowChecked.eval I (BStar.named env shadowFormals) :=
    toTerm_eval I (fun d => nomatch d) shadowChecked _ (t := shadowTerm) (Option.some_get _).symm
  rw [← BStar.Upstream.shadow_agrees, lowered, Option.map_some, converted]
  rfl

/-! `SILMARIL-BSTAR-BIND` over a world that declares BINARY-+. -/

/-- BINARY-+ is declared with arity two and left uninterpreted by the Books world. -/
def addSignature : Signature :=
  ⟨fun f => if f = Primitive.binaryAdd.name then some 2 else none⟩

def addInterpretation : Interpretation addSignature := fun {n} _ args =>
  if h : n = 2 then (args (Fin.cast h.symm 0)).binaryAdd (args (Fin.cast h.symm 1)) else .nil

theorem addLaw : AddLaw addInterpretation := fun _ _ => rfl

def bindChecked : Checked addSignature bindFormals bindBody :=
  (lower addSignature bindFormals bindBody).get rfl

def bindTerm : Term addSignature 2 := (toTerm bindChecked).get rfl

def addSymbol : addSignature.Symbol 2 := ⟨Primitive.binaryAdd.name, rfl⟩

/-- The converted body is `(cons (cons (binary-+ x y) x) y)`. -/
theorem bindTerm_eq : bindTerm = .cons (.cons (.app addSymbol ![.var 0, .var 1]) (.var 0)) (.var 1) :=
  rfl

def bindName : Name := ⟨"ACL2", "SILMARIL-BSTAR-BIND"⟩

theorem bindFresh : (World.bare addSignature).Fresh bindName := ⟨rfl, rfl⟩

def bindBook : Book (World.bare addSignature) ((World.bare addSignature).define bindFresh bindTerm) :=
  .cons (.defun bindFresh bindTerm) (.nil _)

theorem bindBook_checked : ((World.bare addSignature).define bindFresh bindTerm).Checked :=
  bindBook.checked (World.checked_bare _)

theorem bindBook_valid : ((World.bare addSignature).define bindFresh bindTerm).Valid :=
  bindBook.valid (World.valid_bare _)

/-- With BINARY-+ read as the standard sum, the admitted body evaluates as ACL2's exported
translated body and as the `b*` fragment's meaning of the submitted form. -/
theorem bindTerm_eval (env : Name → Object) :
    some (bindTerm.eval (objectModel addSignature addInterpretation) (BStar.named env bindFormals)) =
      BStar.eval? addInterpretation bindFormals env bindForm.binders bindForm.body := by
  have lowered : lower addSignature bindFormals bindBody = some bindChecked := (Option.some_get _).symm
  have converted :
      bindTerm.eval (objectModel addSignature addInterpretation) (BStar.named env bindFormals) =
        bindChecked.eval addInterpretation (BStar.named env bindFormals) :=
    toTerm_eval addInterpretation addLaw bindChecked _ (t := bindTerm) (Option.some_get _).symm
  rw [← BStar.Upstream.bind_agrees, lowered, Option.map_some, converted]
  rfl

/-! `SILMARIL-BSTAR-WHEN` over the same world. Its quoted `4` is the core literal `Term.int 4`,
whose standard-object value is `Object.integer 4` (`objectPrimitives.integer`). -/

/-- The standard-object model reads a core integer literal as the standard integer. -/
theorem integerLaw (value : Int) : objectPrimitives.integer value = Object.integer value := rfl

def whenReturnChecked : Checked addSignature whenReturnFormals whenReturnBody :=
  (lower addSignature whenReturnFormals whenReturnBody).get rfl

def whenReturnTerm : Term addSignature 2 := (toTerm whenReturnChecked).get rfl

/-- The converted body is `(if (equal y 'nil) (binary-+ x 4) (cons (cons (binary-+ x 4) y) x))`. -/
theorem whenReturnTerm_eq : whenReturnTerm =
    .ite (.equal (.var 1) .nil) (.app addSymbol ![.var 0, .int 4])
      (.cons (.cons (.app addSymbol ![.var 0, .int 4]) (.var 1)) (.var 0)) := rfl

def whenReturnName : Name := ⟨"ACL2", "SILMARIL-BSTAR-WHEN"⟩

theorem whenReturnFresh : (World.bare addSignature).Fresh whenReturnName := ⟨rfl, rfl⟩

def whenReturnBook :
    Book (World.bare addSignature) ((World.bare addSignature).define whenReturnFresh whenReturnTerm) :=
  .cons (.defun whenReturnFresh whenReturnTerm) (.nil _)

theorem whenReturnBook_checked :
    ((World.bare addSignature).define whenReturnFresh whenReturnTerm).Checked :=
  whenReturnBook.checked (World.checked_bare _)

theorem whenReturnBook_valid :
    ((World.bare addSignature).define whenReturnFresh whenReturnTerm).Valid :=
  whenReturnBook.valid (World.valid_bare _)

/-- With BINARY-+ read as the standard sum, the admitted body evaluates as ACL2's exported
translated body and as the `b*` fragment's meaning of the submitted form. -/
theorem whenReturnTerm_eval (env : Name → Object) :
    some (whenReturnTerm.eval (objectModel addSignature addInterpretation)
        (BStar.named env whenReturnFormals)) =
      BStar.eval? addInterpretation whenReturnFormals env whenReturnForm.binders
        whenReturnForm.body := by
  have lowered : lower addSignature whenReturnFormals whenReturnBody = some whenReturnChecked :=
    (Option.some_get _).symm
  have converted :
      whenReturnTerm.eval (objectModel addSignature addInterpretation)
          (BStar.named env whenReturnFormals) =
        whenReturnChecked.eval addInterpretation (BStar.named env whenReturnFormals) :=
    toTerm_eval addInterpretation addLaw whenReturnChecked _ (t := whenReturnTerm)
      (Option.some_get _).symm
  rw [← BStar.Upstream.whenReturn_agrees, lowered, Option.map_some, converted]
  rfl

end Silmaril.Logic.ACL2.Translated.Admission.Upstream
