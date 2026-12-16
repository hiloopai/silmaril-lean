module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Printer
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.PrinterDomain
import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.CoreThms
import Silmaril.Wasm.Wax.Full.Render.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Printer

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits
open Render.Guarded Fragment.ParseProfile
open GuardedLoops.Source (assignment)

private theorem countEq (p : Tree) : bindings p.layout = count p.layout := by
  simpa [count, GuardedLoops.Slots.start] using (GuardedLoops.allocation GuardedLoops.Slots.start p.layout).1.symm

private theorem spelling (ws : List PTok) :
    spell ws = String.ofList ((ws.map PTok.text).flatMap fun s => s.toList ++ [' ']) := by
  simp [spell, spellChars, List.flatMap_map]

theorem onMember {w p m} (a : Member p m w) :
    module? m = if Limits p then some (render p w) else none := by
  obtain ⟨x, bs, post, l, body, rfl⟩ := a
  have hb := complete body .base
  change body? _ (fun i => 2 + 3 * i) _ = _ at hb
  cases w <;> simp only [Root.names] at hb
  all_goals
    by_cases fits : Limits p <;> simp only [GuardedLoops.Exits.Limits, largest, Nat.reducePow] at fits
  all_goals
    simp [-List.flatMap_cons, -List.flatMap_append, fits, module?, buildRoot_eq, located, sourceRoot, Source.funcSign,
      atom?, assignment, Source.rhs, Source.dest, Parse.mkI, Instr.ofDesc, readsHere, namedFrame, bareFrame, hb, expected, countEq,
      GuardedLoops.Exits.Limits, largest, Render.Guarded.enclose, delimiters, render, spelling, program, openWords, bodyWords,
      intro, Source.head, Source.closeWords, Source.piece, copyK, label, canonicalName, PTok.text]

private theorem tailOK {post b} (a : atom? [] (fun _ => 0) post = some b) (h : b.words = copyK) :
    ∃ z, post = assignment (.k, z) := by
  rcases atomOK a with ⟨_, _, _, vis, _⟩ | ⟨op, z, rfl, eq⟩
  · cases vis
  · rw [h] at eq
    cases op <;> simp [copyK, GuardedLoops.Slots.words, Source.piece, Source.dest, Source.introWords, PTok.text] at eq
    exact ⟨z, rfl⟩

theorem hasMember {m text} (h : module? m = some text) : ∃ w p, Member p m w := by
  unfold module? at h
  split at h <;> simp [-List.flatMap_cons, -List.flatMap_append, buildRoot_eq, Option.bind_eq_some_iff] at h
  rename_i f n nl k kl root post field
  rcases f with ⟨_, fl⟩; rcases n with ⟨_, nloc⟩; rcases k with ⟨_, kloc⟩
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, _, tail, copy, name, bs, hf, _, hb, _⟩ := h
  obtain ⟨z, rfl⟩ := tailOK tail copy
  obtain ⟨p, arm⟩ := bodyOK _ _ _ hb
  have fr := frameOK hf
  cases name with
  | none =>
    obtain ⟨l, rfl⟩ := fr
    exact ⟨.bare, p, "", bs, z, ⟨field, fl, nloc, nl, kloc, kl, .dummy, .dummy, .dummy, l⟩, arm, rfl⟩
  | some x =>
    obtain ⟨s, l, rfl⟩ := fr
    exact ⟨.wrapped, p, x, bs, z, ⟨field, fl, nloc, nl, kloc, kl, s.left, s.right, s.whole, l⟩, arm, rfl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Printer
