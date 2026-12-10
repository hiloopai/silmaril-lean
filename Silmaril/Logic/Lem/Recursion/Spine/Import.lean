module

public import Silmaril.Logic.Lem.Elaboration.Expression.Check
public import Silmaril.Logic.Lem.Core.Library.Thms

/-! # Explicit List.(::) import for recursive library clauses -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Cons

open Core Elaboration

def key : Elaboration.Key := ["List", "::"]

abbrev scheme : Scheme := ⟨1, .arr (.param 0) (.arr (.list (.param 0)) (.list (.param 0)))⟩

def body (w : World) : Elaboration.Body w.frag scheme :=
  (Lists.cons (.param 0)).map w.lists

/-- Only the external specification from List installs the canonical
constructor. Ordinary expression resolution still governs its use. -/
def Imports (before : Frame) (s : Scope) (d : Surface.Decl) (p : Publication) (after : Frame) : Prop :=
  ∃ (w : World) (x : Surface.Name) (ty : Surface.Scheme) (sig : Elaboration.Signature),
    w.frame = before ∧ d.val = .spec x none ty ∧
    s.key x.val = key ∧ s.available x.val = true ∧ SpecifiesIn s.visible ty sig ∧
    sig.scheme = scheme ∧ w.lookup key = none ∧ p = {values := [x.val]} ∧
    after = (w.extend key scheme (body w)).frame

theorem value {I : TypeModel} (w : World) (M : Model w.frag)
    (std : M.reduct w.lists = Lists.model) (δ : TyEnv 1) :
    (body w).value M δ = List.cons := by
  unfold body Term.value
  erw [Term.eval_map, std, Lists.eval_cons]

def install {r : Rules} (w : World) (hr : w.rules = some r)
    (s : Scope) (d : Surface.Decl) (p : Publication)
    (inc : ∀ v, Imports w.frame s d p v → r.declaration w.frame s d p v) :
    Check (Installation w s d p) :=
  match src : d.val with
  | .spec x none ty =>
    (signatureIn s.visible (1 + (d.span.stop.offset - d.span.start.offset)) ty).bind fun ⟨sig, spec⟩ => do
      if ok : s.key x.val = key ∧ s.available x.val = true ∧ sig.scheme = scheme ∧
          p = {values := [x.val]} then
        match fresh : w.lookup key with
        | none =>
          return ⟨_, .add w key scheme (body w) fresh, r, hr, inc _
            ⟨w, x, ty, sig, rfl, src, ok.1, ok.2.1, spec, ok.2.2.1, fresh, ok.2.2.2, rfl⟩⟩
        | some _ => reject d.span "duplicate List.(::)"
      else reject d.span "wrong List.(::) specification"
  | _ => reject d.span "expected the external List.(::) specification"

end Silmaril.Logic.Lem.Recursion.Spine.Cons
