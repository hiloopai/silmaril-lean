module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Whole.Thms
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Whole.Printers.Meaning

/-! # What a library printer installation establishes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
open Core Elaboration Reconstruction Expression
variable {t : Surface.Target} {p : Standard.Prepared t} {w v : World}
  {s : Scope} {f : Extension w v} {d : Surface.Decl} {pub : Publication}

theorem Entry.no_install (u : Entry p s f d pub) : Development.installs f = false := by cases u <;> rfl

/-- Even a constructor replacement preserves *all* primitive assignments. -/
theorem bijective {plan} (h : contract p f s d pub plan) (Q : Development.InstallPolicy)
    (C : Development.Contract w.frag) : Function.Bijective (Development.inclusion Q f C).reduct :=
  Development.no_install_bijective Q f C (h.2.2.2.2.elim fun a _ => a.no_install)

/-- The compared saved code means the indicated constructor even in a
different assignment. Native resolution of LESS, EQUAL or GREATER is separate. -/
theorem ordering_value {k} (c : w.frag.Const OrderingTokens.sig.scheme)
    (b : SavedBody w.runtime w.lookup k) (eq : b.scheme = OrderingTokens.sig.scheme)
    (same : eq ▸ b.term = OrderingTokens.body c) (M : Interpretation w.frag) :
    letI := M.types
    (eq ▸ b.term : Body w.frag OrderingTokens.sig.scheme).value M.terms = M.terms _ c := by
  let _ := M.types
  rw [same, OrderingTokens.body_value]

variable {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {e : Surface.ExprNode} {a : Ty ps.length} {K L : Operations w.types} {σ : Fin ps.length → Ty 0}

/-- Agreement is local to the typed, instantiated entries. A reinterpretation
elsewhere, including a different overload, cannot change the result. -/
theorem Template.local_value (u : Template p w ns ps ls Γ e a)
    (h : Supplied K t σ u.needs) (g : Supplied L t σ u.needs)
    (agrees : ∀ x ∈ u.needs, K t x.1 (x.2.subst σ) = L t x.1 (x.2.subst σ)) :
    u.value K σ h = u.value L σ g :=
  Proofs.local_value u h g agrees

theorem Supplied.append {xs ys : Needs ps.length} (h : Supplied K t σ xs) (k : Supplied K t σ ys) :
    Supplied K t σ (xs ++ ys) :=
  fun x mem => (List.mem_append.mp mem).elim (h x) (k x)

theorem Template.app_value {g x : Surface.Expr} {b} (u : Template p w ns ps ls Γ g.val (.arr a b))
    (v : Template p w ns ps ls Γ x.val a) (h : Supplied K t σ u.needs) (k : Supplied K t σ v.needs)
    (ρ : @Env _ _ w.types (environment w.types σ) Γ) :
    (u.app v).value K σ (h.append k) ρ = u.value K σ h ρ (v.value K σ k ρ) :=
  congr (congrFun (Proofs.extend u _ (h.append k) h) ρ) (congrFun (Proofs.extend v _ (h.append k) k) ρ)

/-- A checked source subexpression uses the preceding primitive assignment.
The source reader's licensing and realization theorems supply the laws. -/
theorem source_value (on : w.rules.isSome) {b : Term w.frag Γ a}
    (q : Read.Result w ns (Read.Combined.Guarded.code p w ns ps) (Read.Combined.Guarded.ready p w ns ps) ls Γ e b)
    {needs} (h : Supplied K t σ needs) :
    letI := w.types
    (q.tree.mapForms Form.source).denote w.runtime (environment w.types σ) (meaning K σ h) =
      b.eval w.runtime (environment w.types σ) := by
  let _ := w.types
  rw [Tree.denote_mapForms]
  exact (q.eval (w.dataLaw on) (w.listsLaw on) (Read.Combined.Guarded.realizes p w ns ps _)).symm

/-- Under any continuation the final model restricts to the same
preceding assignment. The token table remains a separate input. -/
theorem Template.after (u : Template p w ns ps ls Γ e a) (h : Supplied K t σ u.needs) (tail : Extension w v) :
    letI := w.types
    u.tree.denote ((v.runtimeAt tail.types_eq).reduct tail.hom) (environment w.types σ) (meaning K σ h) =
      u.value K σ h := by
  let _ := w.types
  rw [tail.runtime_reduct]; rfl

/-- Compare independently emitted code with a typed open body. The
caller's actuals are substituted only into the resulting Core code.
Realization concerns the individual extension forms, not the whole call. -/
theorem Template.call (u : Template p w ns ps ls Γ e a)
    (on : w.rules.isSome) (h : Supplied K t σ u.needs)
    (code : Handler (Form p w ns ps u.needs) (Site.Code w.frag))
    (ok : Condition (Form p w ns ps u.needs) w.frag) (ready : u.tree.Meets code ok)
    (body : Term w.frag Γ a) (eq : (beta (u.tree.emit code)).erase = (beta body).erase)
    {m} {Δ : Ctx ps.length m} (actuals : Inline.Sub w.frag Γ Δ) :
    letI := w.types
    let δ := environment w.types σ
    Realizes w.runtime δ code ok (meaning K σ h) → ∀ ρ : Env δ Δ,
      u.value K σ h (fun i => (actuals i).eval w.runtime δ ρ) =
        (Inline.subst actuals body).eval w.runtime δ ρ :=
  Proofs.call u on h code ok ready body eq actuals

variable (r : Size) (τ : Fin 1 → Ty 0)
  (h : Supplied K t τ (r.body p w ns).needs)

theorem Size.checked_printed {loc} (on : t = .hol ∨ t = .isabelle)
    (check : Library.Word.Template.read [] (.replacement ⟨loc, r.rhs⟩) =
      some (Library.Word.Symbol.nativeSize.template t)) : r.printed t := by
  rcases on with rfl | rfl
  · exact .inl ⟨rfl, Library.Word.Template.size.inj (Option.some.inj check)⟩
  · exact .inr ⟨rfl, Library.Word.Template.size.inj (Option.some.inj check)⟩

theorem Size.supplied (P : Library.Word.Profile) (ok : r.printed t) :
    Supplied (Size.table P w.types) t τ (r.body p w ns).needs :=
  Proofs.supplied r τ P ok

/-- The value is independent of the witness when the interpreted
size operation returns the width of this particular phantom parameter.
An omitted witness still fails the supply condition. -/
theorem Size.width (P : Library.Word.Profile)
    (op : lookup K t τ r.head (.arr Size.index .nat) = some (fun _ => P.width (environment w.types τ 0))) :
    (r.body p w ns).value (ps := ["a"]) K τ h (fun i => i.elim0) = P.width (environment w.types τ 0) := by
  exact congrFun (Option.get_of_eq_some (h _ (.head _)) op)
    ((lookup K t τ r.witness Size.index).get (h _ (.tail _ (.head _))))

/-- A realized Word symbol gives the source side of the comparison
without assuming equality of the replacement and the source expression. -/
theorem Size.implements {z : Library.Word.Backend} {P : Library.Word.Profile} {D : TypeModel}
    (installed : Library.Word.Symbol.Realized z P D .nativeSize w.frame)
    (op : lookup K t τ r.head (.arr Size.index .nat) = some (fun _ => P.width (environment w.types τ 0))) :
    ∃ c : w.frag.Const Library.Word.Symbol.nativeSize.scheme,
      w.lookup Library.Word.Symbol.nativeSize.key = some ⟨_, c⟩ ∧
      (r.body p w ns).value (ps := ["a"]) K τ h (fun i => i.elim0) = w.runtime _ c (environment w.types τ) := by
  obtain ⟨hd, c, hc, value⟩ := installed
  exact ⟨c, hc, (r.width τ h P op).trans (Proofs.size_value hd c (value _)).symm⟩

namespace Unsigned
open Core Elaboration
variable {w : World} {p : Standard.Prepared .isabelle} {ns : Namespace}
  (u : Unsigned) {x y : String} (slots : u.Slots x y)
  {K : Operations w.types} {o : Library.Word.Shift} {repr : Value w.types ≃ BitVec 32}

theorem spelling {x y : Surface.Name} {pos : Surface.Span}
    (check : Library.Word.Template.read [x,y] (.replacement ⟨pos, u.rhs⟩) =
      some ((symbol o).template .isabelle)) : (symbol o).template .isabelle = .unsignedShift u.text := by
  simp [rhs, Library.Word.Template.read, Library.Word.Template.spine] at check
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp check
  exact (Option.some.inj eq).symm

theorem table_eqs {D : TypeModel} (view : Value D ≃ BitVec 32) (o : Library.Word.Shift) {text}
    (h : (symbol o).template .isabelle = .unsignedShift text) : Equations view o (table view) text := by
  cases o <;> cases h <;> constructor <;> simp [lookup, table, ground] <;> erw [cast_cast] <;> rfl

theorem Equations.supplied (eqs : Equations repr o K u.text) : Supplied K .isabelle Fin.elim0 u.needs := by
  intro z mem
  simp only [needs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> simp [eqs.empty, eqs.op, eqs.count] <;> rfl

theorem value (eqs : Equations repr o K u.text) (h : Supplied K .isabelle Fin.elim0 u.needs)
    (ρ : Fin 2 → Value w.types) :
    repr ((u.body p w ns slots).value (ps := []) K Fin.elim0 h ρ) =
      o.run (repr (ρ 0)) (repr (ρ 1)).toNat :=
  Proofs.Unsigned.value u slots eqs h ρ

/-- Compare in the actual word carrier, for every input and unsigned count. -/
theorem implements {E} {P : Library.Word.Profile} (hd : w.types = P.types E)
    (sym : (symbol o).Realized .isabelle P E w.frame) (eqs : Equations (bits hd) o K u.text) :
    ∃ c : w.frag.Const (symbol o).scheme, w.lookup (symbol o).key = some ⟨_, c⟩ ∧
      ∀ ρ : Fin 2 → Value w.types, bits hd ((u.body p w ns slots).value (ps := []) K Fin.elim0 (eqs.supplied u) ρ) =
        w.runtimeAt hd _ c Fin.elim0 (bits hd (ρ 0)) (bits hd (ρ 1)) := by
  obtain ⟨_, c, found, eq⟩ := sym
  exact ⟨c, found, fun ρ => (u.value slots eqs _ ρ).trans (congrFun (congrFun (eq Fin.elim0).symm _) _)⟩

end Unsigned

end Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
