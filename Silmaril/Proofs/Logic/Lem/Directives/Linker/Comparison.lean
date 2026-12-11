module

public import Silmaril.Logic.Lem.Directives.Linker.Agreement
public import Silmaril.Logic.Lem.ToHOL.Defs

public section

namespace Silmaril.Logic.Lem.Directives.Linker.Proofs
open Core Elaboration

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n} (cmp : SymbolEq F)

private theorem ref_self (r : Ref F n) :
    (sameRef cmp r r).isSome = (cmp r.scheme r.sym r.sym).isSome := by
  obtain ⟨s, x, args⟩ := r
  simp [sameRef, Option.isSome_bind]

private theorem syntax_self (t : Term F Γ a) :
    (sameSyntaxWith cmp t.erase t.erase).isSome ↔
      ∀ r ∈ ToHOL.refs t, (cmp r.scheme r.sym r.sym).isSome := by
  induction t with
  | var _ | bool _ => simp [sameSyntaxWith, Term.erase, ToHOL.refs]
  | global r => simp [sameSyntaxWith, Term.erase, ToHOL.refs, ref_self]
  | lam b ih => simpa [Option.isSome_bind, sameSyntaxWith, Term.erase, ToHOL.refs] using ih
  | app f x hf hx =>
    simp [sameSyntaxWith, Term.erase, ToHOL.refs, Option.isSome_bind, or_imp, forall_and, ← hf, ← hx]
    cases sameSyntaxWith cmp f.erase f.erase <;> simp

theorem syntax_iff (t u : Term F Γ a) :
    (sameSyntaxWith cmp t.erase u.erase).isSome ↔
      t = u ∧ ∀ r ∈ ToHOL.refs t, (cmp r.scheme r.sym r.sym).isSome := by
  constructor
  · intro h
    have eq : t = u := Term.erase_injective ((sameSyntaxWith cmp t.erase u.erase).get h).down
    subst u
    exact ⟨rfl, (syntax_self cmp t).mp h⟩
  · rintro ⟨rfl, hs⟩
    exact (syntax_self cmp t).mpr hs

theorem compare_iff {s : Scheme} (t u : Body F s) :
    (compareBodiesWith cmp t u).isSome ↔
      beta t = beta u ∧ ∀ r ∈ ToHOL.refs (beta t), (cmp r.scheme r.sym r.sym).isSome := by
  simpa [Option.isSome_bind, compareBodiesWith] using syntax_iff cmp (beta t) (beta u)

end Silmaril.Logic.Lem.Directives.Linker.Proofs
