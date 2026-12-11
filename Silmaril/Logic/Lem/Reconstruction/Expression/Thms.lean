module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Installed
public import Silmaril.Logic.Lem.Reconstruction.Expression.Profiles
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Profiles
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Typing
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Lowering
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Installed
import Silmaril.Logic.Lem.Core.Thms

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

/-- An ordinary ascription preserves its child at exactly the same
type. The partial case requires a name-preserving template instance. -/
theorem Typed.ascription_iff {known} {src : Surface.Expr} {ty : Surface.Ty} :
    Typed known ns ps (ordinary ps) ls Γ (.typed src ty) a ↔
      Annotation.Fits ns ps ty a ∧ Typed known ns ps (ordinary ps) ls Γ src.val a := by
  constructor
  · intro h; cases h with | typed ann child => exact ⟨ann, child⟩ | form op _ => exact nomatch op
  · rintro ⟨ann, child⟩; exact .typed ann child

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

/-- The declaration's lexical scope stays fixed. The later model may
reinterpret globals. Laws are required in its reduct to that scope. -/
theorem Tree.linked_eval [TypeModel] {v : World} (u : Tree w.lookup ns ps X ls Γ e a)
    (f : Extension w v) (M : Model v.frag) (δ : TyEnv ps.length) (h : Handler X (Site.Value δ))
    (data : (M.reduct f.hom).reduct w.data = Data.model)
    (lists : (M.reduct f.hom).reduct w.lists = Lists.model)
    (law : Realizes (M.reduct f.hom) δ code ok h) (m : u.Meets code ok) (ρ : Env δ Γ) :
    ((u.emit code).map f.hom).eval M δ ρ = u.denote (M.reduct f.hom) δ h ρ :=
  (Term.eval_map f.hom M δ _ ρ).trans (congrFun (u.eval_emit data lists law m) ρ)

theorem Tree.ordinary_lowers (t : Tree w.lookup ns ps (ordinary ps) ls Γ e a) :
    Lowers w ns ps ls Γ e a (t.emit noForms).erase :=
  t.lowers (fun op => nomatch op) (Proofs.ordinary_meets t (fun _ _ => True))

theorem Tree.ordinary_eval [TypeModel] (t : Tree w.lookup ns ps (ordinary ps) ls Γ e a)
    {M : Model w.frag} (δ : TyEnv ps.length)
    (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model) :
    (t.emit noForms).eval M δ = t.denote M δ noForms :=
  t.eval_emit data lists (fun op => nomatch op) (Proofs.ordinary_meets t (fun _ _ => True))

theorem Installed.licensed : Licensed w ns (X := Installed w ns ps) Installed.code Installed.matches :=
  Proofs.licensed

theorem Installed.realizes [TypeModel] (M : Model w.frag) (δ : TyEnv ps.length) :
    Realizes (X := Installed w ns ps) M δ Installed.code Installed.matches (Installed.interpret M δ) :=
  Proofs.realizes M δ

/-- Exact syntax of the lowering, including every global instance and
the children of every installed rule. No success of search is assumed. -/
theorem lowers_iff {l : Linked w.frag ps.length ls.length} :
    Lowers w ns ps ls Γ e a l ↔ Represents w ns ps ls Γ e a l :=
  ⟨Proofs.represents, fun ⟨t, h, eq⟩ => eq ▸ t.lowers Installed.licensed h⟩

theorem checked_tree (b : Checked w ns ps ls Γ e a) :
    ∃ t : Derivation w ns ps ls Γ e a, t.Valid ∧ t.emit Installed.code = b.term := by
  obtain ⟨t, h, eq⟩ := lowers_iff.mp b.lowers
  exact ⟨t, h, Term.erase_injective eq⟩

variable {Y : Forms ps}

theorem Tree.emit_mapForms (t : Tree w.lookup ns ps X ls Γ e a) (f : X.Map Y)
    (h : Handler Y (Site.Code w.frag)) :
    (t.mapForms f).emit h = t.emit (h.pull f) := Proofs.map_emit f h t

theorem Tree.meets_mapForms (t : Tree w.lookup ns ps X ls Γ e a) (f : X.Map Y)
    (h : Handler Y (Site.Code w.frag)) (p : Condition Y w.frag) :
    (t.mapForms f).Meets h p ↔ t.Meets (h.pull f) (p.pull f) := Proofs.map_meets f h p t

theorem Tree.denote_mapForms [TypeModel] (t : Tree get ns ps X ls Γ e a)
    (M : Model F) (δ : TyEnv ps.length) (f : X.Map Y) (h : Handler Y (Site.Value δ)) :
    (t.mapForms f).denote M δ h = t.denote M δ (h.pull f) := Proofs.map_denote M δ f h t

theorem Licensed.sum {other : Handler Y (Site.Code w.frag)} {p : Condition Y w.frag}
    (l : Licensed w ns code ok) (r : Licensed w ns other p) :
    Licensed w ns (code.sum other) (ok.sum p) := by
  rintro q n qs (op | op) cs h sub
  · exact l op cs h sub
  · exact r op cs h sub

/-- Each clause handles children from either profile in the same model. -/
theorem Realizes.sum [TypeModel] {M : Model F} {δ : TyEnv ps.length}
    {l : Handler X (Site.Code F)} {r : Handler Y (Site.Code F)}
    {p : Condition X F} {q : Condition Y F} {s : Handler X (Site.Value δ)} {t : Handler Y (Site.Value δ)}
    (hl : Realizes M δ l p s) (hr : Realizes M δ r q t) :
    Realizes M δ (l.sum r) (p.sum q) (s.sum t) := by
  rintro root n qs (op | op) cs h
  · exact hl op cs h
  · exact hr op cs h

/-- In the adapter-free world, source typing characterizes existence
of a lowering. This permits explicit instances that search may reject. -/
theorem ordinary_iff (off : w.rules = none) :
    Typed (registered w.lookup) ns ps (ordinary ps) ls Γ e a ↔ ∃ l, Lowers w ns ps ls Γ e a l := by
  constructor
  · intro h; obtain ⟨t⟩ := h.intrinsic fun _ _ p => p; exact ⟨_, t.ordinary_lowers⟩
  · rintro ⟨_, h⟩; obtain ⟨t, _, _⟩ := lowers_iff.mp h; exact (t.mapForms fun op => (Proofs.no_adapter off op).elim).typing

/-- Even for closed Boolean expressions, a Core lowering cannot
determine the original syntax. -/
theorem no_decoder (w : World) (ns : Namespace) :
    ¬ ∃ decode : Linked w.frag 0 0 → Surface.ExprNode,
      ∀ e l, Lowers w ns [] [] Fin.elim0 e .bool l → decode l = e :=
  Proofs.no_decoder w ns

end Silmaril.Logic.Lem.Reconstruction.Expression
