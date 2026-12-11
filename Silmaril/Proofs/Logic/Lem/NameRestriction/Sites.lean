module

public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.NameRestriction.Proofs
open Core Elaboration

variable {F G : Fragment} {n : Nat} {ls : List String} {ns : Namespace}
    {Γ : Ctx n ls.length} {t : Linked F n ls.length}
    {e : Surface.ExprNode} {xs ys : List (Site n)} {rs : Table}

theorem Sites_unique (a : Sites ns ls Γ e t xs) (b : Sites ns ls Γ e t ys) : xs = ys := by
  induction a generalizing ys <;> cases b <;> grind [variable_not_direct, matrix_not_direct]

private theorem strip_map (f : Hom F G) {d} (k : Nat) (t : Linked F n d) :
    stripArgs k (t.map f) = (stripArgs k t).map (Linked.map f) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => cases t <;> simp only [Linked.map, stripArgs, ih, Option.map_none]

private theorem direct_map (f : Hom F G) {d b} (t : Linked F n d) :
    direct ns b (t.map f) = direct ns b t := by
  rw [direct, direct, strip_map]
  cases stripArgs 3 t with
  | none => rfl
  | some u => cases u <;> rfl

theorem Sites_map (f : Hom F G) (h : Sites ns ls Γ e t xs) : Sites ns ls Γ e (t.map f) xs := by
  induction h <;> try simp only [Linked.map]
  case letDirect h inp feed _ ih =>
    exact .letDirect (by rw [direct_map]; exact h) inp (by rw [strip_map, feed]; rfl) ih
  case row h _ _ ih ik => exact .row (by rw [strip_map, h]; rfl) ih ik
  all_goals constructor <;> assumption

theorem Safe_every (ok : Safe rs ns ls Γ e t) (h : Sites ns ls Γ e t xs) :
    ∀ x ∈ xs, Allowed rs x.type x.name.val := by
  obtain ⟨ys, b, valid⟩ := ok
  rw [Sites_unique h b]
  exact valid

theorem Safe_map (f : Hom F G) (ok : Safe rs ns ls Γ e t) : Safe rs ns ls Γ e (t.map f) := by
  obtain ⟨xs, sites, accept⟩ := ok
  exact ⟨xs, Sites_map f sites, accept⟩

theorem Safe_local {p i} (h : Safe rs ns ls Γ (.ident p) (.var (F := F) i)) :
    p.rest = [] ∧ ls.finIdxOf? p.root.val = some i ∧ Allowed rs (Γ i) p.root.val := by
  obtain ⟨_, sites, ok⟩ := h
  cases sites with | var unqual index => exact ⟨unqual, index, ok _ (.head _)⟩

theorem Safe_lambda {p rest body a t' x ty} (spell : simple p = some (x, ty))
    (h : Safe rs ns ls Γ (.lambda (p :: rest) body) (.lam (F := F) a t')) :
    Allowed rs a x.val ∧ Safe rs ns (x.val :: ls) (Γ.push a) (curry rest body).val t' := by
  obtain ⟨_, sites, ok⟩ := h
  cases sites with
  | lam eq sub =>
    cases Option.some.inj (spell.symm.trans eq)
    exact ⟨ok _ (.head _), _, sub, fun site mem => ok site (.tail _ mem)⟩

theorem Safe_letIn {b body a t' rhs u x} (spell : bindingRhs b = some (x, rhs))
    (var : ns.constructorAt [x.val] = none)
    (h : Safe rs ns ls Γ (.letIn b body) (.app (.lam (F := F) a t') u)) :
    Allowed rs a x.val ∧ Safe rs ns ls Γ rhs.val u ∧ Safe rs ns (x.val :: ls) (Γ.push a) body.val t' := by
  obtain ⟨_, sites, ok⟩ := h
  cases sites with
  | letDirect mode _ _ _ => exact (variable_not_direct spell var _ mode).elim
  | letIn eq _ hr hb =>
    cases Option.some.inj (spell.symm.trans eq)
    exact ⟨ok _ (.head _), ⟨_, hr, fun site mem => ok site (.tail _ (List.mem_append_left _ mem))⟩,
      ⟨_, hb, fun site mem => ok site (.tail _ (List.mem_append_right _ mem))⟩⟩

theorem CodeOK_obligation {w jobs v} {code : Code w jobs v} (h : CodeOK rs code)
    (c : Obligation v) (mem : c ∈ code.obligations) : BodyOK rs c.body := by
  induction code with
  | done => cases mem
  | install _ _ _ ih | defn _ _ _ _ _ ih => exact ih h.2 _ mem
  | claim _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | hm
    · exact h.1
    · exact ih h.2 _ hm

theorem CodeOK_claim {w jobs v} {code : Code w jobs v} (h : CodeOK rs code)
    (c : Claim v) (mem : c ∈ code.claims) : Safe rs c.scope [] Fin.elim0 c.source.val c.term.erase := by
  obtain ⟨ob, ho, eq⟩ := List.mem_filterMap.mp mem
  have ok := CodeOK_obligation h ob ho
  cases ob with
  | mk key kind source scope origin body extension =>
    cases body with
    | schema => cases eq
    | concrete b =>
      cases eq
      change Safe rs scope [] Fin.elim0 source.val b.term.erase at ok
      simp only [Claim.term, Term.erase_map]
      exact Safe_map _ ok

variable {rs : Table} {w v z : World} {k : Key} {ns : Namespace}
  {spec : Option Signature} {e : Surface.Expr}

theorem CodeOK_definition {jobs} {code : Code w jobs v} (ok : CodeOK rs code)
    (tail : Extension v z) (job : Job.definition k ns spec e ∈ jobs) :
    DefinitionOK rs z k ns e := by
  induction code with
  | done => cases job
  | install _ _ _ ih | claim _ _ ih =>
    exact ih ok.2 tail ((List.mem_cons.mp job).resolve_left (by simp))
  | @defn w _ _ _ _ _ _ sig b _ fresh rest ih =>
    rcases List.mem_cons.mp job with eq | mem
    · cases eq
      let g := rest.extension.comp tail
      let f := (Extension.add w k sig.scheme b.term fresh.1 _).comp g
      let sym : (w.extend k sig.scheme b.term).frag.Const sig.scheme := .inr .fresh
      have key : (w.extend k sig.scheme b.term).lookup k = some ⟨sig.scheme, sym⟩ := by
        simp [World.extend, sym]
      refine ⟨sig, w, b, f, g.hom _ sym, ok.1, g.lookup key, ?_⟩
      intro δ
      exact congrFun (congrFun (congrFun (g.runtimeAt_reduct rfl) sig.scheme) sym) δ
    · exact ih ok.2 tail mem

end Silmaril.Logic.Lem.NameRestriction.Proofs
