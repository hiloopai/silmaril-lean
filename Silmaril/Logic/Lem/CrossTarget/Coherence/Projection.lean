module

public import Silmaril.Logic.Lem.CrossTarget.Compound.Thms
public import Silmaril.Logic.Lem.Core.Library.Thms

/-! # Removing unused fields after certified factory expansion -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Coherence
open Core Elaboration Directives.Linker

variable (w : World) {n d : Nat} {Γ : Ctx n d} {τ a b : Ty n}

abbrev Reduction (t : Term w.frag Γ τ) :=
  {u : Term w.frag Γ τ // Compound.Agree (l := w) (r := w) rfl t u}

variable (hw : w.rules.isSome)

/-- Rebuild the typed product and the projection with the actual data
basis. A symbol with the same scheme alone never licenses a reduction. -/
def project? (t : Term w.frag Γ τ) (x : Term w.frag Γ a) (y : Term w.frag Γ b) :
    Option (Reduction w t) :=
  let pair := Term.app (.app ((Data.pair a b).map w.data) x) y
  let left : Option (Reduction w t) :=
    if h : τ = a then by
      subst τ
      let f := Term.app ((Data.fst a b).map w.data) pair
      exact (sameSyntaxWith w.symbolEq t.erase f.erase).map fun eq => ⟨x, by
        let _ := w.types
        intro δ ρ; rw [Term.erase_injective eq.down]
        simp only [f, pair, Term.eval, Term.eval_map, w.dataLaw hw, Data.eval_pair, Data.eval_fst]; rfl⟩
    else none
  left <|> if h : τ = b then by
    subst τ
    let g := Term.app ((Data.snd a b).map w.data) pair
    exact (sameSyntaxWith w.symbolEq t.erase g.erase).map fun eq => ⟨y, by
      let _ := w.types
      intro δ ρ; rw [Term.erase_injective eq.down]
      simp only [g, pair, Term.eval, Term.eval_map, w.dataLaw hw, Data.eval_pair, Data.eval_snd]; rfl⟩
  else none

def atRoot (t : Term w.frag Γ τ) : Reduction w t :=
  match t with
  | .app h (.app (.app g x) y) =>
    let v := Term.app h (.app (.app g x) y)
    (project? w hw v x y).getD ⟨v, fun _ _ => rfl⟩
  | v => ⟨v, fun _ _ => rfl⟩

/-- Bottom-up so a field at the end of a nested dictionary can be
selected in one pass. Uniform in the types and all local arguments. -/
def project : {d : Nat} → {Γ : Ctx n d} → {τ : Ty n} → (t : Term w.frag Γ τ) → Reduction w t
  | _, _, _, .app f x =>
    let p := project f
    let q := project x
    let r := atRoot w hw (.app p.val q.val)
    ⟨r.val, fun δ ρ => (congr (p.property δ ρ) (q.property δ ρ)).trans (r.property δ ρ)⟩
  | _, _, _, .lam b =>
    letI := w.types
    let u := project b
    ⟨.lam u.val, fun δ ρ => funext fun x => u.property δ (ρ.push x)⟩
  | _, _, _, t => ⟨t, fun _ _ => rfl⟩

def simplify (t : Term w.frag Γ τ) : Nat → Reduction w t
  | 0 => ⟨t, fun _ _ => rfl⟩
  | k+1 =>
    letI := w.types
    let u := project w hw t
    let v := simplify (beta u.val) k
    ⟨v.val, fun δ ρ => (u.property δ ρ).trans ((eval_beta w.runtime δ ρ u.val).symm.trans (v.property δ ρ))⟩

end Silmaril.Logic.Lem.CrossTarget.Coherence
