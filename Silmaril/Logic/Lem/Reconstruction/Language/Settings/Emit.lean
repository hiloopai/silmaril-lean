module

public import Silmaril.Logic.Lem.Reconstruction.Language.Install
public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Thms

/-! # Realizing fresh definitions by abstracting their original operands -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings
open Core Elaboration Directives.Linker
variable {F : Fragment} {D : TypeModel} {w : World} {ns : Namespace} {ps : List String}
  {src e : Surface.ExprNode} {i j : Field.Input ps.length}

/-- Abstract the emitted operand in the same order as the source template. -/
def Opening.term {i j : Field.Input ps.length} {e : Surface.ExprNode} : Opening ns ps src i e j →
    Term F j.ctx j.result → Term F i.ctx i.result
  | .here, b => b
  | .typed _ sub, b => sub.term b
  | .lam _ _ sub, b => .lam (sub.term b)

theorem Opening.emit_eq (a : Opening ns ps src i e j) {X : Expression.Forms ps}
    (u : Expression.Tree w.lookup ns ps X j.locals j.ctx src j.result)
    (h : Expression.Handler X (Expression.Site.Code w.frag)) :
    (a.tree u).emit h = a.term (u.emit h) := by
  induction a <;> simp only [Opening.term, Opening.tree, Expression.Tree.emit, *]

/-- Licensing just the used expression steps suffices after closing. -/
theorem Opening.lowers (a : Opening ns ps src i e j) {node} (same : node = src)
    (u : Expression.Tree w.lookup ns ps (Packet w ns ps) j.locals j.ctx node j.result)
    (ok : u.Meets Packet.emit Packet.permitted) :
    Lowers w ns ps i.locals i.ctx e i.result (a.term (u.emit Packet.emit)).erase := by
  subst node
  rw [← a.emit_eq]
  exact (a.tree u).lowers (fun _ _ h sub => h sub) ((a.meets ..).mpr ok)

theorem Opening.eval_term (a : Opening ns ps src i e j) (b : Term F j.ctx j.result)
    (M : @Model D F) (δ : TyEnv ps.length) :
    (a.term b).eval M δ = a.close (b.eval M δ) := by
  induction a <;> simp only [Opening.term, Opening.close, Term.eval, *]
  rfl

abbrev templatePlan (d : Surface.Decl) (ps : List String) (input : Field.Input ps.length) : Plan d :=
  single ps input (d.val matches .directive (.termRep ..))

variable {g out : Store} {s : Scope} {d : Surface.Decl} {k : Key} {t : Surface.Target} {p : Publication}
  {sig : Signature} {operand body : Surface.Expr} {input : Field.Input sig.params.length} {count : Nat}
  {xs : (templatePlan d sig.params input).Terms g s} {f : Symbols g w}

theorem first_eq (one : Whole.operands d.val = [operand]) :
    (Whole.operands d.val).get (first one) = operand := by
  have aux (l : List Surface.Expr) (eq : l = [operand]) :
      l.get (Fin.cast (congrArg List.length eq.symm) (0 : Fin 1)) = operand := by subst l; rfl
  exact aux _ one

/-- Feed this closed body to `template_fresh` or `template_replace`. -/
def implementation (one : Whole.operands d.val = [operand])
    (a : Opening s.visible sig.params operand.val (.start sig.result) body.val input)
    (es : Plan.Emissions xs f) (ok : (es (first one) ()).Permitted) :
    Checked w s.visible sig.params [] Fin.elim0 body.val sig.result :=
  ⟨a.term (es (first one) ()).code, a.lowers (congrArg Surface.Located.val (first_eq one)) (es (first one) ()).tree ok⟩

/-- For a live override the two interpretations agree on the earlier
canonical identity, even when it has hidden dictionary arguments. -/
theorem Live.stable {m} (h : Live g k m) {A B : Valuation D g} (old : A.Retains B) (u : Value D m) :
    h.Agrees A.plain A.qualified u ↔ h.Agrees B.plain B.qualified u := by
  cases h with
  | plain seen => simp only [Live.Agrees, old.plain k _ seen seen]
  | @qualified q seen => simp only [Live.Agrees, old.qualified (.value (k := k) (q := q) (x := seen) (y := seen))]

/-- Compare the destination symbol with the actual emitted body. -/
theorem template_implements_iff {fresh} (written : TemplateAt t s d.val k fresh count body)
    (one : Whole.operands d.val = [operand]) (fits : sig.params.Nodup ∧ count ≤ Directives.arity sig.result)
    (a : Opening s.visible sig.params operand.val (.start sig.result) body.val input)
    (dest : Destination g s k sig fresh p out) (es : Plan.Emissions xs f)
    (I : Basis D) (M : Model w.frag) (B : Valuation D out) :
    let h := Language.Header.settings (Rule.template sig input written one fits a dest)
    h.Implements I (f.read M) B (Plan.values es M) ↔
      dest.live.Agrees B.plain B.qualified ((a.term (es (first one) ()).code).value M) :=
  iff_of_eq (congrArg (dest.live.Agrees B.plain B.qualified)
    (funext fun δ => congrFun (a.eval_term _ M δ).symm (fun i => i.elim0)))

/-- The definitional extension supplies the equation at every type
assignment, without a semantic hypothesis about the new symbol. -/
theorem fresh_implements {x group} (written : TemplateAt t s d.val k (some x) count body)
    (one : Whole.operands d.val = [operand]) (fits : sig.params.Nodup ∧ count ≤ Directives.arity sig.result)
    (a : Opening s.visible sig.params operand.val (.start sig.result) body.val input)
    (dest : Destination g s k sig (some x) (templatePub k (some x)) (g.add [(k, sig.scheme)]))
    (es : Plan.Emissions xs f) (I : Basis D) (hd : w.types = D)
    (b : Symbols (g.add [(k, sig.scheme)]) (w.extend k sig.scheme (a.term (es (first one) ()).code) group)) :
    let h := Language.Header.settings (Rule.template sig input written one fits a dest)
    let v := w.extend k sig.scheme (a.term (es (first one) ()).code) group
    h.Implements I (f.read (w.runtimeAt hd)) (b.read (v.runtimeAt hd)) (Plan.values es (w.runtimeAt hd)) := by
  apply (template_implements_iff written one fits a dest es I _ _).mpr
  cases dest
  exact b.definition hd _

end Silmaril.Logic.Lem.Reconstruction.Language.Settings
