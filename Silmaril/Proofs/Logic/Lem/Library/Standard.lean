module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Library.Adapter.Thms

public section
namespace Silmaril.Logic.Lem.Library.Adapter.Proofs
open Core Elaboration Standard
variable {t : Surface.Target} (plan : Prepared t)

private theorem noResolve {w ns ls l v} (h : Resolved w ns ls (.lit l) v)
    (scalar : reserved (.lit l) = true) : False := by cases h; cases scalar

-- The vector rule and the library rule for a bit have the same
-- equation. Use heterogeneous equality only while changing tables.
private theorem bitAt {n d} {Γ : Ctx n d} {w : Frame} {D E : TypeModel}
    (h : w.types = D) (k : w.types = E) {a} {u : Term w.frag Γ a} {b : Bool}
    (law : ∀ δ ρ, HEq (@Term.eval _ D _ (w.runtimeAt h) δ _ _ _ u ρ) b) :
    ∀ δ ρ, HEq (@Term.eval _ E _ (w.runtimeAt k) δ _ _ _ u ρ) b := by
  subst D; subst E; exact law

private theorem bitLiteral {n d} {Γ : Ctx n d} {w : Frame} {base : TypeModel}
    (h : w.types = Scalar.types base) {a} {u : Term w.frag Γ a} (b : Bool) (ha : a = Scalar.bit)
    (law : ∀ δ ρ, HEq (@Term.eval _ (Scalar.types base) _ (w.runtimeAt h) δ _ _ _ u ρ) b) :
    Literal (w.runtimeAt h) Γ (.lit (.bit b)) a u := by
  subst a
  exact .bit (fun δ ρ => eq_of_heq (law δ ρ))

variable {w : Frame} {ns : Namespace} {ps ls : List String}
  {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {b : Term w.frag Γ a}
  {l : Surface.Literal} {cs : List (Premise w.frag ps)}

private theorem noClass (lit : reserved (.lit l) = true)
    (cls : Classes.Adapter.ExpressionRule w ns ps ls Γ (.lit l) a b) : False := by
  cases cls with
  | numeral => cases lit
  | mk w hr m h =>
    obtain ⟨rs, u, _, resolved, _⟩ := h
    exact noResolve resolved lit

private theorem noPattern
    (pat : (Pattern.Linker.rulesWith plan.patterns t plan.types).step w ns ps ls Γ (.lit l) a b cs) :
    False := by
  obtain ⟨_, _, _, scope, rule⟩ := pat
  generalize scope.inward b = body at rule
  cases rule with
  | input _ _ _ bad => cases bad
  | function _ _ _ bad => cases bad

private theorem numericLiteral
    (h : (Numeric.Adapter.rules t plan.types).step w ns ps ls Γ (.lit l) a b cs) :
    (rules t plan.types).expression w ns ps ls Γ (.lit l) a b := by
  obtain ⟨hv, num⟩ := h
  cases num with
  | @bit value _ law =>
    have hd := (hv.trans plan.vectors).trans plan.scalars.eq_types.symm
    have eq : (Numeric.Vector.bit : Ty ps.length) = Scalar.bit :=
      congrArg (fun sizes => Ty.named Numeric.bitHead sizes (fun _ => .bool)) (funext fun i => i.elim0)
    exact ⟨hd, bitLiteral hd value eq (bitAt hv hd (fun δ ρ => heq_of_eq (law δ ρ)))⟩

private theorem literalCases
    (rule : plan.rules.expression w ns ps ls Γ (.lit l) a b ∨
      ∃ cs, plan.rules.step w ns ps ls Γ (.lit l) a b cs) :
    (rules t plan.types).expression w ns ps ls Γ (.lit l) a b ∨
      Classes.Adapter.ExpressionRule w ns ps ls Γ (.lit l) a b := by
  rcases rule with h | ⟨cs, h⟩
  -- Split direct and premise-based rules independently of their order in
  -- the union. The scalar equation passes through unchanged.
  repeat' first
    | exact .inl h
    | exact .inr h
    | exact False.elim h
    | change _ ∨ _ at h
      rcases h with h | h
  all_goals solve
    | cases h
    | exact .inl (numericLiteral plan h)
    | exact (noPattern plan h).elim
    | cases h with | split _ bad => cases bad
    | cases h.1

theorem standardLiteral {node} (lit : reserved node = true) :
    GovernedLiteral plan.rules plan.types node := by
  have form : ∃ l, node = .lit l := by
    cases node with
    | lit l => exact ⟨l, rfl⟩
    | _ => cases lit
  obtain ⟨l, rfl⟩ := form
  intro w ns ps ls Γ a b rule
  exact (literalCases plan rule).resolve_right (noClass lit)

private theorem numeralRule {raw k}
    (rule : plan.rules.expression w ns ps ls Γ (.lit (.num raw k)) a b ∨
      ∃ cs, plan.rules.step w ns ps ls Γ (.lit (.num raw k)) a b cs) :
    Classes.Adapter.ExpressionRule w ns ps ls Γ (.lit (.num raw k)) a b := by
  rcases literalCases plan rule with ⟨_, bad⟩ | h
  · cases bad
  · exact h

open Classes.Adapter in
theorem numeralOrigin {raw k}
    (h : ExpressionRule w ns ps ls Γ (.lit (.num raw k)) a b) :
    ∃ (v : World) (p : Rules) (hr : v.rules = some p) (m : NoteMap Note p.Note)
      (base : TypeModel) (hd : v.types = Scalar.types base) (lib : Imports base v hd)
      (same : w = v.frame),
      Converted (inventory ((v.notesFor hr).filterMap m.get?) ns).context ns lib
        (dictionaries ls Γ) k (cast (congrArg (fun f : Frame => Term f.frag Γ a) same) b) := by
  cases h with
  | numeral v hr m lib ok => exact ⟨v, _, hr, m, _, _, lib, rfl, ok⟩
  | mk _ _ _ law =>
    obtain ⟨_, _, _, resolved, _⟩ := law
    cases resolved

theorem checkedStandardNumeral {z : World} (hr : z.rules = some plan.rules) {raw k}
    (u : Checked z ns ps ls Γ (.lit (.num raw k)) a) :
    ∃ (v : World) (f : Extension v z) (b : Term v.frag Γ a), u.term = b.map f.hom ∧
      Classes.Adapter.ExpressionRule v.frame ns ps ls Γ (.lit (.num raw k)) a b := by
  obtain ⟨u, hu⟩ := u
  dsimp only
  generalize he : u.erase = code at hu
  cases hu with
  | adapter v f r b hr' proof =>
    cases Option.some.inj (hr'.symm.trans (f.rules_eq.symm.trans hr))
    exact ⟨v, f, b, Term.erase_injective he, numeralRule plan (.inl proof)⟩
  | step v f r b cs hr' proof _ =>
    cases Option.some.inj (hr'.symm.trans (f.rules_eq.symm.trans hr))
    exact ⟨v, f, b, Term.erase_injective he, numeralRule plan (.inr ⟨cs, proof⟩)⟩

-- Compare a saved symbol with the fresh one that would denote the
-- certified reference body on the same carriers.
private theorem extends_same {w : World} {D : TypeModel} (hd : w.types = D) (k : Key)
    {s : Scheme} {u : Body w.frag s} {x : w.frag.Const s}
    (eq : @Term.value _ w.types _ _ w.runtime u = w.runtime s x) :
    (w.extend k s u).runtimeAt hd s (.inr .fresh) = w.runtimeAt hd s x := by
  cases hd; exact eq

theorem realized_of_saved {w : World} {base : TypeModel} {e : Symbol}
    (u : Body w.frag e.scheme) (x : w.frag.Const e.scheme)
    (law : e.Realized base (w.extend e.key e.scheme u).frame)
    (found : w.lookup e.key = some ⟨e.scheme, x⟩)
    (eq : @Term.value _ w.types _ _ w.runtime u = w.runtime e.scheme x) :
    e.Realized base w.frame := by
  obtain ⟨hd, c, hc, value⟩ := law
  have fresh : c = Sum.inr Single.fresh :=
    eq_of_heq (Sigma.mk.inj (Option.some.inj (hc.symm.trans (ite_eq_left rfl)))).2
  subst c
  exact ⟨hd, x, found, fun δ => (congrFun (extends_same (w := w) hd e.key eq).symm δ).trans (value δ)⟩

end Silmaril.Logic.Lem.Library.Adapter.Proofs
