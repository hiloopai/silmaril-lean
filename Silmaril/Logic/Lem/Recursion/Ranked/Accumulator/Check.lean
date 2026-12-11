module

public import Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Thms

/-! # Check both positions of the only recursive call after elaboration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Accumulator
open Core Indreln.Binders Directives
variable {F : Fragment} {a i : Ty 0} (w : Elaboration.World)

def part {d} {Γ : Ctx 0 d} (r : Ren Γ (Signed.inputs a i)) (b : Ty 0) (u : Linked F 0 3) :
    Option {v : Term F Γ b // (rename r v).erase = u} := do
  let ⟨t, ht⟩ ← recover (Γ := Signed.inputs a i) u b
  let ⟨v, hv⟩ ← narrow r t
  return ⟨v, hv ▸ ht⟩

def template (u : Signed.Body w.frag a i) : Option {q : Template w.frag a i // u = q.term w.data} :=
  match eq : u.erase with
  | .lam b (.lam j (.app (.app (.app cond test) (.app (.app fn update) key)) base)) => do
    if args : b = a ∧ j = i then
      let ⟨hc⟩ ← Linker.sameSyntaxWith w.symbolEq cond ((Data.cond (Γ := Signed.inputs a i) a).map w.data).erase
      let ⟨hf⟩ ← Linker.sameSyntax fn (.var 2)
      let ⟨p, hp⟩ ← part (index a i) .bool test
      let ⟨x, hx⟩ ← part (swap a i) a update
      let ⟨y, hy⟩ ← part (index a i) i key
      let ⟨z, hz⟩ ← part (swap a i) a base
      return ⟨⟨p, x, y, z⟩, Term.erase_injective (by
        simp only [Template.term, Term.erase, args.1, args.2, eq, hc, hf, hp, hx, hy, hz])⟩
    else none
  | _ => none

structure Checked (u : Signed.Body w.frag a i) where
  arms : Arms w.frag i a a
  checked : @Ranked.Checked _ _ _ w arms
  corresponds : @Corresponds _ _ _ w.types w.runtime arms u

def compile (on : w.rules.isSome) (u : Signed.Body w.frag a i) : Option (Checked w u) := do
  let _ := w.types
  let some ⟨q, eq⟩ := template w (Linker.beta u) | none
  let r ← Ranked.compile (q.arms w.data) on
  return ⟨_, r, q.corresponds w.runtime w.data (w.dataLaw on) u eq⟩

end Silmaril.Logic.Lem.Recursion.Ranked.Accumulator
