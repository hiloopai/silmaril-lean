module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Installed
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Typing
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Lowering

/-! # Source typing, syntax erasure and preservation of open values -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression
open Core Elaboration
variable {F : Fragment} {get : Lookup F} {w : World} {ns : Namespace} {ps ls : List String}
    {X : Forms ps} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}

/-- The global environment can supply more keys than the typing derivation uses. -/
theorem Typed.intrinsic {known : Key → Scheme → Prop}
    (h : Typed known ns ps X ls Γ e a) (symbols : ∀ k s, known k s → registered get k s) :
    Nonempty (Tree get ns ps X ls Γ e a) := Proofs.intrinsic symbols h

theorem Tree.typing (t : Tree get ns ps X ls Γ e a) : Typed (registered get) ns ps X ls Γ e a :=
  Proofs.typed t

/-- Erasing the typing and resolution data has exactly this image, with
the original locations, spelling and grouping. It need not be injective. -/
theorem typed_iff_source (s : Surface.Expr) :
    Typed (registered get) ns ps X ls Γ s.val a ↔
      ∃ t : Located get ns ps X ls Γ a, t.source = s := by
  constructor
  · intro h; obtain ⟨t⟩ := h.intrinsic fun _ _ p => p; exact ⟨⟨s, t⟩, rfl⟩
  · rintro ⟨t, rfl⟩; exact t.tree.typing

variable {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}

theorem Tree.lowers (t : Tree w.lookup ns ps X ls Γ e a)
    (h : Licensed w ns code ok) (m : t.Meets code ok) :
    Lowers w ns ps ls Γ e a (t.emit code).erase :=
  Proofs.lowers t h m

/-- Preservation uses the designated meanings of conditional, product
and list constructors. It imposes no law on other global symbols. -/
theorem Tree.eval_emit [TypeModel] (t : Tree w.lookup ns ps X ls Γ e a)
    {M : Model w.frag} {δ : TyEnv ps.length} {meaning : Handler X (Site.Value δ)}
    (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model)
    (ext : Realizes M δ code ok meaning) (m : t.Meets code ok) :
    (t.emit code).eval M δ = t.denote M δ meaning :=
  Proofs.eval_emit data lists ext t m

theorem Tree.ordinary_lowers (t : Tree w.lookup ns ps (ordinary ps) ls Γ e a) :
    Lowers w ns ps ls Γ e a (t.emit noForms).erase :=
  t.lowers (fun op => nomatch op) (Proofs.ordinary_meets t (fun _ _ => True))

theorem Tree.ordinary_eval [TypeModel] (t : Tree w.lookup ns ps (ordinary ps) ls Γ e a)
    {M : Model w.frag} (δ : TyEnv ps.length)
    (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model) :
    (t.emit noForms).eval M δ = t.denote M δ noForms :=
  t.eval_emit data lists (fun op => nomatch op) (Proofs.ordinary_meets t (fun _ _ => True))

end Silmaril.Logic.Lem.Reconstruction.Expression
