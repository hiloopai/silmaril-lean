module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Syntax
public import Silmaril.Wasm.Wax.Full.Render.Guarded
import Silmaril.Wasm.Wax.Full.Render.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Targets

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Printer

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits
open Render.Guarded Fragment.ParseProfile
open GuardedLoops.Source (readLocal update)

private theorem readOK {x v} (h : reads x v) : ∃ l, v = readLocal x l := by
  unfold reads at h
  split at h <;> simp_all [readLocal, Parse.mkI, Instr.ofDesc]

private theorem updateOK {s} (h : updates s) : ∃ z o, s = update z o := by
  unfold updates at h
  split at h <;> simp_all
  rename_i x o v l _
  obtain ⟨b, rfl⟩ := readOK h.1.2
  refine ⟨⟨x.loc, b, l⟩, o, ?_⟩
  cases x; simp_all [update, Parse.mkI, Instr.ofDesc]

def Framed (name : Option String) (bs : List (Instr Loc)) (i : Instr Loc) :=
  match name with
  | none => ∃ l, i = loop bs l
  | some x => ∃ z l, i = namedBlock x z l bs

theorem frameOK {i name bs} (h : frame? i = some (name, bs)) : Framed name bs i := by
  unfold frame? at h
  split at h <;> simp_all
  all_goals
    rw [← h.2.1]
    obtain ⟨a, rfl⟩ := readOK h.1.1.1
    obtain ⟨b, o, rfl⟩ := updateOK h.1.1.2
  · exact ⟨⟨a, b, o, _, _⟩, rfl⟩
  · exact ⟨⟨_, _, _⟩, ⟨a, b, o, _, _⟩, rfl⟩

theorem atomOK {ns ds i b} (h : atom? ns ds i = some b) :
    (∃ x j z, Visible x ns j ∧ i = branchTo x z) ∨
    (∃ a z, i = GuardedLoops.Slots.stmt (a, z) ∧ b.words = (GuardedLoops.Slots.words a).map PTok.text) := by
  unfold atom? at h
  split at h <;> simp [Option.bind_eq_some_iff] at h
  · rename_i x v l _
    obtain ⟨⟨get, rfl⟩, j, idx, _⟩ := h
    obtain ⟨k, rfl⟩ := readOK get
    exact .inl ⟨x.desc, j, ⟨x.loc, k, l⟩, (firstBinding ..).mpr idx, rfl⟩
  · rename_i x v l _
    cases x with
    | mk name a =>
      split at h
      · rename_i ok
        obtain ⟨⟨rfl, get⟩, rfl⟩ := ok
        obtain ⟨k, rfl⟩ := readOK get
        cases h
        exact .inr ⟨.k, ⟨a, k, l⟩, rfl, rfl⟩
      · simp at h
        obtain ⟨⟨⟨rfl, get⟩, rfl⟩, rfl⟩ := h
        obtain ⟨k, rfl⟩ := readOK get
        exact .inr ⟨.n, ⟨a, k, l⟩, rfl, rfl⟩
  · rename_i x v l _
    cases x with
    | mk name a =>
      obtain ⟨⟨⟨rfl, get⟩, rfl⟩, rfl⟩ := h
      obtain ⟨k, rfl⟩ := readOK get
      exact .inr ⟨.bind, ⟨a, k, l⟩, rfl, rfl⟩

theorem bodyOK (ns : List String) (ds : Nat → Nat) (bs : List (Instr Loc)) {b}
    (h : body? ns ds bs = some b) : ∃ p, Arm ns p bs := by
  induction ns, ds, bs using body?.induct generalizing b
  · exact ⟨.step, .step⟩
  · rename_i ns ds i is e ih
    simp only [body_cons, e, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, atom, _, ok, _⟩ := h
    obtain ⟨p, hs⟩ := ih ok
    rcases atomOK atom with ⟨x, j, z, vis, rfl⟩ | ⟨a, z, rfl, _⟩
    · by_cases eq : p = .step
      · subst p; cases hs; exact ⟨_, .exit z vis⟩
      · exact ⟨_, .before z vis eq hs⟩
    · exact ⟨_, .op a z hs⟩
  · rename_i ns ds i is name bs e ih2 ih1
    simp only [body_cons, e, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨_, sub, _⟩, _, rest, _⟩ := h
    obtain ⟨p, hs⟩ := ih2 rest
    obtain ⟨q, hi⟩ := ih1 sub
    have frame := frameOK e
    cases name with
    | none =>
      obtain ⟨l, rfl⟩ := frame
      exact ⟨_, .bare l hi hs⟩
    | some x =>
      obtain ⟨z, l, rfl⟩ := frame
      exact ⟨_, .nest x z l hi hs⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Printer
