module

public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Meaning
public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Cases
public import Silmaril.Logic.Lem.Reconstruction.Language.Transport
public import Silmaril.Logic.Lem.Directives.Linker.Hooks

/-! # Refined declaration steps from open source operands -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings
open Core Elaboration Expression Directives.Linker

variable {w : World} {t : Surface.Target} {s : Scope} {d : Surface.Decl}
  {sig : Signature} {src rhs : Surface.Expr} {j : Field.Input sig.params.length}
  {X : Forms sig.params} {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}
  (a : Opening s.visible sig.params src.val (.start sig.result) rhs.val j)
  (u : Tree w.lookup s.visible sig.params X j.locals j.ctx src.val j.result)

def Opening.checked (licensed : Licensed w s.visible code ok) (meets : u.Meets code ok) :
    Checked w s.visible sig.params [] Fin.elim0 rhs.val sig.result :=
  ⟨(a.tree u).emit code, (a.tree u).lowers licensed ((a.meets u code ok).mpr meets)⟩

variable {r : Rules} {D : TypeModel} (inc : Component (rules t) r D) (hr : w.rules = some r)
  {count : Nat} {k : Key} {x : String} (b : Checked w s.visible sig.params [] Fin.elim0 rhs.val sig.result)

include inc hr in
/-- Realize a fresh definition by the ordinary definitional extension.
There is no equation to postulate about the new symbol. -/
theorem template_fresh (h : TemplateAt t s d.val (s.key x) (some x) count rhs)
    (fits : count ≤ Directives.arity sig.result) (vacant : w.lookup (s.key x) = none)
    (promise : s.pending.lookup x = none ∨ s.pending.lookup x = some sig) :
    Authorized w (w.extend (s.key x) sig.scheme b.term) s d (templatePub (s.key x) (some x)) :=
  (commit inc hr (.add w _ sig.scheme b.term vacant) b
    (Installs.fresh (w := w.frame) (sig := sig) b.term (.template h) vacant fits promise (fresh_denotes (s.key x) sig b.term))).justified

include inc hr in
/-- An override can be installed only with the actual equation, at
every assignment, for the previously resolved symbol. -/
theorem template_replace (h : TemplateAt t s d.val k none count rhs)
    (fits : count ≤ Directives.arity sig.result) (c : w.frag.Const sig.scheme)
    (seen : w.lookup k = some ⟨sig.scheme, c⟩)
    (same : w.runtime _ c = @Term.value _ w.types _ _ w.runtime b.term) :
    Authorized w (w.replace k ⟨_, c, seen, b.term, congrFun same⟩) s d (annotateKey k) :=
  (commit inc hr (.replace w k ⟨_, c, seen, b.term, congrFun same⟩) b
    (Installs.replace (w := w.frame) (sig := sig) b.term (.template h) fits ⟨rfl, c, seen, same⟩)).justified

variable {g : Store} {f : Hom g.frag w.frag} (map : g.lookup.Preserves w.lookup f)
  (b : Tree g.lookup s.visible sig.params X j.locals j.ctx src.val j.result)

/-- The closed implementation denotes the original open source tree
under the symbol map. This applies in any lexical reduct. -/
theorem Opening.value {M : @Model D w.frag}
    (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model)
    (μ : ∀ δ, Handler X (Site.Value δ)) (laws : ∀ δ, Realizes M δ code ok (μ δ))
    (meets : (b.linkSymbols map).Meets code ok) :
    ((a.tree (b.linkSymbols map)).emit code).value M =
      closed a (fun δ => b.denote (M.reduct f) δ (μ δ)) :=
  funext fun δ => congrFun (((a.tree _).eval_emit data lists (laws δ) ((a.meets _ code ok).mpr meets)).trans
    ((a.denote (b.linkSymbols map) M δ (μ δ)).trans
      (congrArg a.close (link_denote map b M δ (μ δ))))) (fun i => i.elim0)

/-- Check the subject against a closed Core equation or against the
original operand. The interpretation may be the reduct of a later model. -/
theorem template_iff {pub out fresh} (I : Interpretation D)
    (h : TemplateAt t s d.val k fresh count rhs) (one : Whole.operands d.val = [src])
    (fits : sig.params.Nodup ∧ count ≤ Directives.arity sig.result)
    (dest : Destination g s k sig fresh pub out) (M : @Model D w.frag) (N : Model out.frag)
    (Q : Model (Qualified.fragment g)) (R : Model (Qualified.fragment out))
    (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model)
    (μ : ∀ δ, Handler X (Site.Value δ)) (laws : ∀ δ, Realizes M δ code ok (μ δ))
    (meets : (b.linkSymbols map).Meets code ok) :
    (Rule.template sig j h one fits a dest).Means I (M.reduct f) N Q R
        (fun _ _ δ => b.denote (M.reduct f) δ (μ δ)) ↔
      dest.live.Agrees N R (((a.tree (b.linkSymbols map)).emit code).value M) :=
  iff_of_eq (congrArg (dest.live.Agrees N R) (a.value map b data lists μ laws meets).symm)

end Silmaril.Logic.Lem.Reconstruction.Language.Settings
