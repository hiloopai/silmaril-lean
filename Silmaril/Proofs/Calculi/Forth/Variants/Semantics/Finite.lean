module

public import Silmaril.Calculi.Forth.Variants.Semantics.Defs

public section

namespace Silmaril.Calculi.Forth.Variants.Semantics.Proofs

open Institution CategoryTheory Transport

universe v
variable {m : Type → Type v} [Monad m] [LawfulMonad m] (O : Effects.Support m)

theorem execIndexed {A N P W : Type} (dict : Indexed.Table A N P) (rules : Effects.Rules A N P)
    (h : Effects.HandlerM m A P W) (hd : ∀ n, (dict n).map Array.toList = rules.dict n)
    (c : Indexed.Config A N P W) (o : Effects.Reply A W) :
    Effects.Exec rules (O.spec h) c.view o ↔
      ∃ n, O.returns (Indexed.runM dict rules.test h n c) (.inl o) := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨r, hr, he⟩ := (Indexed.within_iff dict rules h hd O n c (.inl o)).mp ⟨n, le_rfl, hn⟩
    exact ⟨n, ((Indexed.view_eq_terminal r o).mp he) ▸ hr⟩
  · rintro ⟨n, hn⟩
    obtain ⟨k, _, hk⟩ := (Indexed.within_iff dict rules h hd O n c (.inl o)).mpr ⟨_, hn, rfl⟩
    exact ⟨k, hk⟩

theorem indexedEq (D : Dialect m) (ws : List D.sig.Word) :
    (Dialect.indexed O).behavior D ws = finite.behavior (D.system O) ws := by
  have hd : ∀ n, (D.table n).map Array.toList = D.rules.dict n := by
    intro n; unfold Dialect.table; cases D.rules.dict n <;> rfl
  exact Set.ext fun ⟨st, o⟩ =>
    (execIndexed O D.table D.rules D.handler hd ⟨⟨ws.toArray, 0⟩, st, []⟩ o).symm

variable {D E : Dialect m} (f : D ⟶ E)

theorem image (cover : Function.Surjective (store f.map.atom f.world)) (ws : List D.sig.Word) :
    (Dialect.indexed O).behavior E (Alphabet.mapCode f.map ws) =
      Dialect.observation f '' (Dialect.indexed O).behavior D ws := by
  rw [indexedEq, indexedEq]
  apply Set.ext
  rintro ⟨st, o⟩
  constructor
  · intro ho
    obtain ⟨s, rfl⟩ := cover st
    have h := Dialect.exec_map_iff f (.start ws s.stack s.world) O o
    obtain ⟨r, hr, rfl⟩ := h.mp ho
    exact ⟨(s, r), hr, rfl⟩
  · rintro ⟨⟨s, r⟩, hr, eq⟩
    cases eq
    exact (Dialect.exec_map_iff f (.start ws s.stack s.world) O _).mpr ⟨r, hr, rfl⟩

end Silmaril.Calculi.Forth.Variants.Semantics.Proofs
