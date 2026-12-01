module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

/-- The callee receives and returns a one-cell tagged unit box. -/
def moveBoxSignature : FunctionSignature 1 :=
  ⟨#v[.owned (.sum [.unit])], .owned (.sum [.unit])⟩

/-- Move the input to fresh storage and free the moved-from allocation. -/
def moveBoxFunctionBody : Expr :=
  .letIn (.named "moved") (newExpr 1) <|
  .letIn .anon (memcpyExpr (.var "moved") (.lit (.int 1)) (.var "input")) <|
  .letIn .anon (deleteExpr 1 (.var "input")) <|
  .app (.var "calleeReturn") [.var "moved"]

/-- The frozen result continuation receives the callee's box and captures
the separate caller allocation. It ends the restored child lifetime and frees both boxes. -/
def ordinaryCallBody : Expr :=
  .letIn (.named "arg") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "arg")) <|
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "moveBox") (.recursive .anon [.named "calleeReturn", .named "input"] moveBoxFunctionBody) <|
  .letIn .anon newLifetimeExpr <|
  Typing.letCall (.var "moveBox") [.var "arg"] (.named "result") <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "result")) <|
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- The lifetime of the boxed unique input is fixed to the caller's child. -/
def borrowedBoxSignature (κ : Lifetime.Lft) : FunctionSignature 1 :=
  ⟨#v[.unique κ (.sum [.unit])], .owned (.sum [.unit])⟩

theorem borrowed_box_signature_external (κ call : Lifetime.Lft) :
    (borrowedBoxSignature κ).external call = [(call, κ)] := rfl

def borrowedBoxReturn : Expr :=
  .letIn (.named "tagged") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "tagged")) <|
  .app (.var "calleeReturn") [.var "tagged"]

/-- Move the view out of its argument box, free the wrapper, and read the
tag through the live unique view before returning an initialized box. -/
def borrowedBoxFunctionBody : Expr :=
  .letIn (.named "view") (.read .na1 (.var "input")) <|
  .letIn .anon (deleteExpr 1 (.var "input")) <|
  .case (.read .na1 (.var "view")) [borrowedBoxReturn]

/-- The blocked original stays in the caller's result frame. Only the
argument wrapper and its unique view enter the callee. -/
def borrowedCallBody : Expr :=
  .letIn (.named "owner") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "owner")) <|
  .letIn (.named "frame") (newExpr 2) <|
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "readBox") (.recursive .anon [.named "calleeReturn", .named "input"] borrowedBoxFunctionBody) <|
  .letIn (.named "argument") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "argument") (.var "owner")) <|
  Typing.letCall (.var "readBox") [.var "argument"] (.named "result") <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "result")) <|
  .letIn .anon (deleteExpr 1 (.var "owner")) <|
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- The input and result use the same caller-selected lifetime. -/
def returnedBorrowSignature (κ : Lifetime.Lft) : FunctionSignature 1 :=
  ⟨#v[.unique κ (.sum [.unit])], .unique κ (.sum [.unit])⟩

theorem returned_borrow_signature_external (κ call : Lifetime.Lft) :
    (returnedBorrowSignature κ).external call = [(call, κ), (call, κ)] := rfl

/-- Transfer the unique view to a fresh result wrapper and free its input wrapper. -/
def returnedBorrowFunctionBody : Expr :=
  .letIn (.named "view") (.read .na1 (.var "input")) <|
  .letIn .anon (deleteExpr 1 (.var "input")) <|
  .letIn (.named "outgoing") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "outgoing") (.var "view")) <|
  .app (.var "calleeReturn") [.var "outgoing"]

def returnedBorrowCleanup : Expr :=
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "owner")) <|
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- The installed result continuation reads the returned view while its
caller lifetime is live, then recovers and frees the original owner. -/
def returnedBorrowBody : Expr :=
  .letIn (.named "owner") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "owner")) <|
  .letIn (.named "frame") (newExpr 2) <|
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "roundTrip")
    (.recursive .anon [.named "calleeReturn", .named "input"] returnedBorrowFunctionBody) <|
  .letIn (.named "argument") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "argument") (.var "owner")) <|
  Typing.letCall (.var "roundTrip") [.var "argument"] (.named "result") <|
  .letIn (.named "returned") (.read .na1 (.var "result")) <|
  .letIn .anon (deleteExpr 1 (.var "result")) <|
  .case (.read .na1 (.var "returned")) [returnedBorrowCleanup]

/-- Both boxes mention the same bound external borrow lifetime. -/
def lifetimeRoundTrip : FunctionScheme 1 :=
  .forLifetimes (m := 1) ⟨#v[.unique (.bound 0) (.sum [.unit])], .unique (.bound 0) (.sum [.unit])⟩

def useInstantiatedResult (result view : String) (next : Expr) : Expr :=
  .letIn (.named view) (.read .na1 (.var result)) <|
  .letIn .anon (deleteExpr 1 (.var result)) <|
  .case (.read .na1 (.var view)) [next]

/-- Bind the callee once. Both owners are blocked at the first call; the
shorter lifetime ends and recovers its owner before the other call. -/
def lifetimeInstantiationBody : Expr :=
  .letIn (.named "roundTrip")
    (.recursive .anon [.named "calleeReturn", .named "input"] returnedBorrowFunctionBody) <|
  .letIn (.named "leftOwner") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "leftOwner")) <|
  .letIn (.named "rightOwner") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "rightOwner")) <|
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "leftArg") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "leftArg") (.var "leftOwner")) <|
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "rightArg") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "rightArg") (.var "rightOwner")) <|
  Typing.letCall (.var "roundTrip") [.var "rightArg"] (.named "rightResult") <|
  useInstantiatedResult "rightResult" "rightView" <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "rightOwner")) <|
  Typing.letCall (.var "roundTrip") [.var "leftArg"] (.named "leftResult") <|
  useInstantiatedResult "leftResult" "leftView" <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "leftOwner")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- The result repeats the first lifetime index of the two-input signature. -/
def indexedBorrowSignature : FunctionSignature 2 (LifetimeRef 2) :=
  ⟨#v[.unique (.bound 0) (.sum [.unit]), .unique (.bound 1) (.sum [.unit])],
    .unique (.bound 0) (.sum [.unit])⟩

def indexedBorrowScheme : FunctionScheme 2 :=
  .forLifetimes indexedBorrowSignature

theorem indexed_borrow_external (left right call : Lifetime.Lft) :
    (indexedBorrowScheme.instantiate #v[left, right]).external call =
      [(call, left), (call, right), (call, left)] := by
  simp [indexedBorrowScheme, indexedBorrowSignature, FunctionScheme.instantiate, FunctionArgument.mapLifetime,
    LifetimeRef.resolve, FunctionSignature.external, FunctionSignature.borrowLifetimes, FunctionArgument.lifetime]

/-- A fixed lifetime and repeated bound position contribute edges in the
signature's order, even when the bound indices occur out of order. -/
theorem mixed_borrow_external (left right fixed call : Lifetime.Lft) :
    let signature : FunctionSignature 3 (LifetimeRef 2) :=
      ⟨#v[.unique (.bound 1) .unit, .unique (.fixed fixed) .unit, .unique (.bound 0) .unit],
        .unique (.bound 1) .unit⟩
    ((FunctionScheme.forLifetimes signature).instantiate #v[left, right]).external call =
      [(call, right), (call, fixed), (call, left), (call, right)] := by
  simp [FunctionScheme.instantiate, FunctionArgument.mapLifetime, LifetimeRef.resolve,
    FunctionSignature.external, FunctionSignature.borrowLifetimes, FunctionArgument.lifetime]

/-- Read and discharge the other borrow, then return the selected box intact. -/
def indexedBorrowFunctionBody : Expr :=
  useInstantiatedResult "otherInput" "otherView" <|
  .app (.var "calleeReturn") [.var "selectedInput"]

/-- Select index zero from the explicit vector while the index-one lifetime
heads the caller context. Ending that shorter lifetime leaves the selected
borrow's owner blocked until its own end. -/
def indexedBorrowCallBody : Expr :=
  .letIn (.named "selectFirst")
    (.recursive .anon [.named "calleeReturn", .named "selectedInput", .named "otherInput"]
      indexedBorrowFunctionBody) <|
  .letIn (.named "leftOwner") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "leftOwner")) <|
  .letIn (.named "rightOwner") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "rightOwner")) <|
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "leftArg") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "leftArg") (.var "leftOwner")) <|
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "rightArg") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "rightArg") (.var "rightOwner")) <|
  Typing.letCall (.var "selectFirst") [.var "leftArg", .var "rightArg"] (.named "result") <|
  useInstantiatedResult "result" "selectedView" <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "rightOwner")) <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "leftOwner")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
