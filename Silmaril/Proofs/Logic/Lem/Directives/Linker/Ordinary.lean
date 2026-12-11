module

public import Silmaril.Logic.Lem.Directives.Linker.Defs
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Transport

/-! # Eliminate directive steps from whole expression derivations -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Proofs
open Core Elaboration
variable {w : World} {n d : Nat} {Γ : Ctx n d} {a b : Ty n}

private theorem refl (x : Term w.frag Γ a) : Same w.frame x x := fun _ _ => rfl

private theorem app {x y : Term w.frag Γ (.arr a b)} {z u : Term w.frag Γ a}
    (h : Same w.frame x y) (g : Same w.frame z u) :
    Same w.frame (.app x z) (.app y u) := by
  intro δ ρ
  have eq := congr (h δ ρ) (g δ ρ)
  exact eq

private theorem lam {x y : Term w.frag (Γ.push a) b} (h : Same w.frame x y) :
    Same w.frame (.lam x) (.lam y) := by
  let _ := w.types
  exact fun δ ρ => funext fun v => h δ (ρ.push v)

variable {ns : Namespace} {ps ls : List String} {ctx : Ctx ps.length ls.length}
    {e : Surface.ExprNode} {ty : Ty ps.length} {t : Surface.Target}

/-- Keep the typed witness for the input erasure as well as the ordinary
derivation. This makes induction independent of term reconstruction. -/
private theorem remove (hr : w.rules = some (rules t)) {l}
    (h : Lowers w ns ps ls ctx e ty l) :
    ∃ x y : Term w.frag ctx ty, x.erase = l ∧
      Lowers (ordinaryWorld w) ns ps ls ctx e ty y.erase ∧ Same w.frame x y := by
  induction h with
  | adapter u f r b ok rule =>
    have eq := Option.some.inj (ok.symm.trans (f.rules_eq.symm.trans hr))
    subst r
    change Unfold t u.frame ns ps _ _ _ _ b at rule
    change Term u.frame.frag _ _ at b
    cases rule with
    | global ref _ hl hk _ found same =>
      exact ⟨_, .global (ref.map f.hom), rfl,
        Lowers.global (w := ordinaryWorld w) (ref.map f.hom) hl hk (f.lookup found), same_map f same⟩
  | step u f r b cs ok rule _ ih =>
    have eq := Option.some.inj (ok.symm.trans (f.rules_eq.symm.trans hr))
    subst r
    change Apply t u.frame ns ps _ _ _ _ b cs at rule
    change List (Premise u.frame.frag ps) at cs
    change Term u.frame.frag _ _ at b
    cases rule with
    | app fn arg _ _ same =>
      obtain ⟨x, y, hx, byFn, hf⟩ := ih _ (.head _)
      obtain ⟨z, v, hz, byArg, hg⟩ := ih _ (.tail _ (.head _))
      have ex := Term.erase_injective hx
      have ez := Term.erase_injective hz
      subst x
      subst z
      exact ⟨_, .app y v, rfl, .app byFn byArg,
        fun δ ρ => (same_map f same δ ρ).trans (app hf hg δ ρ)⟩
  | var h g => exact ⟨.var _, .var _, rfl, .var h g, refl _⟩
  | global r h g k => exact ⟨.global r, .global r, rfl, Lowers.global (w := ordinaryWorld w) r h g k, refl _⟩
  | @bool _ _ v => exact ⟨.bool v, .bool v, rfl, .bool, refl _⟩
  | nil => exact ⟨(Lists.nil _).map w.lists, (Lists.nil _).map w.lists, rfl, .nil, refl _⟩
  | paren _ ih | block _ ih | cons _ ih | binop _ ih | typed _ _ ih =>
    obtain ⟨x, y, hx, h, eq⟩ := ih
    refine ⟨x, y, hx, ?_, eq⟩
    first | exact .paren h | exact .block h | exact .cons h | exact .binop h | exact .typed ‹_› h
  | lam h g _ ih =>
    obtain ⟨x, y, rfl, hy, eq⟩ := ih
    exact ⟨.lam x, .lam y, rfl, .lam h g hy, lam eq⟩
  | app _ _ ih ij =>
    obtain ⟨x, y, rfl, hf, f⟩ := ih
    obtain ⟨z, u, rfl, ha, g⟩ := ij
    exact ⟨.app x z, .app y u, rfl, .app hf ha, app f g⟩
  | letIn hh _ _ ih ij =>
    obtain ⟨x, y, rfl, hf, f⟩ := ih
    obtain ⟨z, u, rfl, ha, g⟩ := ij
    exact ⟨.app (.lam z) x, .app (.lam u) y, rfl, .letIn hh hf ha, app (lam g) f⟩
  | pair _ _ ih ij | tuple _ _ ih ij | list _ _ ih ij =>
    obtain ⟨x, y, rfl, hf, f⟩ := ih
    obtain ⟨z, u, rfl, ha, g⟩ := ij
    first
    | exact ⟨.app (.app ((Data.pair _ _).map w.data) x) z, .app (.app ((Data.pair _ _).map w.data) y) u,
        rfl, by first | exact .pair hf ha | exact .tuple hf ha, app (app (refl _) f) g⟩
    | exact ⟨.app (.app ((Lists.cons _).map w.lists) x) z, .app (.app ((Lists.cons _).map w.lists) y) u,
        rfl, .list hf ha, app (app (refl _) f) g⟩
  | ite _ _ _ ih ij ik =>
    obtain ⟨c, d, rfl, hc, eq⟩ := ih
    obtain ⟨x, y, rfl, hf, f⟩ := ij
    obtain ⟨z, u, rfl, ha, g⟩ := ik
    exact ⟨.app (.app (.app ((Data.cond _).map w.data) c) x) z,
      .app (.app (.app ((Data.cond _).map w.data) d) y) u, rfl, .ite hc hf ha,
      app (app (app (refl _) eq) f) g⟩

theorem ordinary (hr : w.rules = some (rules t)) {x : Term w.frag ctx ty}
    (h : Lowers w ns ps ls ctx e ty x.erase) :
    ∃ y : Term w.frag ctx ty, Lowers (ordinaryWorld w) ns ps ls ctx e ty y.erase ∧ Same w.frame x y := by
  obtain ⟨v, y, eq, h, same⟩ := remove hr h
  exact ⟨y, h, Term.erase_injective eq ▸ same⟩

end Silmaril.Logic.Lem.Directives.Linker.Proofs
