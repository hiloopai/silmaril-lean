module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Thms
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWatLayout
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWatLex
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWatModule
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWatKTree

@[expose] public section

/-! # Proofs: the multi-function WAT read-back, composed

* `renderModule_m`, `textCore_m`, `textCore_renderModule_m`: layout (`MultiFnWatLayout`), reader
  (`MultiFnWatLex`) and parse (`MultiFnWatModule`) composed through `CoreWat.textCore`, for any
  bodies with the interface `MBody`.
* `readBack_resolve_m`: the same text read-back next to #9867's `resolveToCore_multiLowered`. Both
  give `multiMod fs C`.
* The `KTree` family with declared locals:
  * `readC n m`, the code production `Source.expr?` reads from `m`'s body in the canonical
    context. Every `MBody n m C` has `readC n m = C` (`readC_of`).
  * `mBody_ktreesLocals`, `multiMod_ktreesLocals`, `textCore_renderModule_kl`.
  * `resolveToCore_kl`, the resolver side. `kR n m` is a resolved body chosen by the
    resolver's own invariant, and it is unique (`ResolvesBodyC.unique`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWat

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-! ## Any bodies with the interface -/

theorem renderModule_m (fs : List (String × MFn)) (C : MFn → List Instr)
    (hb : ∀ p ∈ fs, MBody fs.length p.2 (C p.2)) :
    Wat.renderModule .plain (multiLowered fs) = .ok (multiWatText fs) :=
  MultiFnWatLayout.renderModule_multi fs (fun p hp => (hb p hp).flat)
    (fun p hp => (hb p hp).fixed) (fun p hp => (hb p hp).ne)

theorem textCore_m (fs : List (String × MFn)) (C : MFn → List Instr)
    (hlen : fs.length < 2 ^ 32) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    (hb : ∀ p ∈ fs, MBody fs.length p.2 (C p.2)) :
    CoreWat.textCore (multiWatText fs) = some (multiMod fs C) := by
  rw [CoreWat.textCore, MultiFnWatLex.sexpWatFullExec_multiWatText fs hlen
    (fun p hp => (hb p hp).flat) (fun p hp => (hb p hp).ne) (fun p hp => (hb p hp).bounded) hn,
    Option.bind_some]
  exact MultiFnWatModule.parseSupported_multiDoc fs C hb

theorem textCore_renderModule_m (fs : List (String × MFn)) (C : MFn → List Instr)
    (hlen : fs.length < 2 ^ 32) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    (hb : ∀ p ∈ fs, MBody fs.length p.2 (C p.2)) :
    ∃ txt, Wat.renderModule .plain (multiLowered fs) = .ok txt ∧
      CoreWat.textCore txt = some (multiMod fs C) :=
  ⟨_, renderModule_m fs C hb, textCore_m fs C hlen hn hb⟩

theorem readBack_resolve_m (fs : List (String × MFn)) (R : MFn → List Target.BInstr)
    (C : MFn → List Instr) (hlen : fs.length < 2 ^ 32)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) (hb : ∀ p ∈ fs, MBody fs.length p.2 (C p.2))
    (hr : ∀ p ∈ fs, ResolvesBodyC fs.length (2 + p.2.nl) p.2.body (R p.2))
    (hc : ∀ p ∈ fs, Bridge.toCoreInstrs (R p.2) = .ok (C p.2)) :
    ∃ txt, Wat.renderModule .plain (multiLowered fs) = .ok txt ∧
      resolveToCore (multiLowered fs) = .ok (multiMod fs C) ∧
      CoreWat.textCore txt = some (multiMod fs C) :=
  ⟨_, renderModule_m fs C hb,
    resolveToCore_multiLowered fs R C (Nat.le_of_lt hlen) hr hc, textCore_m fs C hlen hn hb⟩

/-! ## The `KTree` family with declared locals -/

/-- The code production `Source.expr?` reads from `m`'s body, in the context with locals
`x_0, …, x_{nl+1}` and functions `f_0, …, f_{nf-1}` (`[]` if it does not read). -/
def readC (nf : Nat) (m : MFn) : List Instr :=
  ((Source.expr? ({ locals := localNames (2 + m.nl), funcs := kFuncNames nf } : IdCtx)
    (flatAtoms mWords m.body)).map Subtype.val).getD []

theorem readC_of {nf : Nat} {m : MFn} {C : List Instr} (h : MBody nf m C) : readC nf m = C := by
  unfold readC
  rw [h.read _ rfl rfl]
  rfl

theorem length_ktreesLocals (fs : List (String × Nat × KFn)) :
    (ktreesLocals fs).length = fs.length := by
  simp [ktreesLocals]

theorem mBody_ktreesLocals (fs : List (String × Nat × KFn)) (hlen : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.2.callsBelow fs.length = true) (hl : ∀ p ∈ fs, 2 + p.2.1 < 2 ^ 32) :
    ∀ p ∈ ktreesLocals fs,
      MBody (ktreesLocals fs).length p.2 (readC (ktreesLocals fs).length p.2) := by
  intro p hp
  simp only [ktreesLocals, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hm := MultiFnWatKTree.mBody_klmfn fs.length q.2.1 q.2.2 hlen (hc q hq) (hl q hq)
  rw [length_ktreesLocals, readC_of hm]
  exact hm

theorem multiMod_ktreesLocals (fs : List (String × Nat × KFn)) (C : MFn → List Instr)
    (hC : ∀ p ∈ fs, C (klmfn p.2.1 p.2.2) = p.2.2.2.code) :
    multiMod (ktreesLocals fs) C = ktreesLocalsMod fs := by
  simp only [multiMod, ktreesLocalsMod, ktreesLocals, List.map_map, List.zipIdx_map,
    Silmaril.Wasm.Module.mk.injEq, true_and]
  refine ⟨List.map_congr_left fun p hp => ?_, ?_⟩
  · dsimp only [Function.comp_apply]
    rw [hC p hp]
    rfl
  · rfl

theorem readC_ktreesLocals (fs : List (String × Nat × KFn)) (hlen : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.2.callsBelow fs.length = true) (hl : ∀ p ∈ fs, 2 + p.2.1 < 2 ^ 32) :
    ∀ p ∈ fs, readC (ktreesLocals fs).length (klmfn p.2.1 p.2.2) = p.2.2.2.code := by
  intro p hp
  rw [length_ktreesLocals]
  exact readC_of (MultiFnWatKTree.mBody_klmfn fs.length p.2.1 p.2.2 hlen (hc p hp) (hl p hp))

theorem textCore_renderModule_kl (fs : List (String × Nat × KFn)) (hlen : fs.length < 2 ^ 32)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.2.callsBelow fs.length = true) (hl : ∀ p ∈ fs, 2 + p.2.1 < 2 ^ 32) :
    ∃ txt, Wat.renderModule .plain (multiLowered (ktreesLocals fs)) = .ok txt ∧
      CoreWat.textCore txt = some (ktreesLocalsMod fs) := by
  have hn' : ∀ p ∈ ktreesLocals fs, p.1.toUTF8.size < 2 ^ 32 := by
    intro p hp
    simp only [ktreesLocals, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hn q hq
  obtain ⟨txt, h1, h2⟩ := textCore_renderModule_m (ktreesLocals fs) _
    (by rw [length_ktreesLocals]; exact hlen) hn'
    (mBody_ktreesLocals fs (Nat.le_of_lt hlen) hc hl)
  refine ⟨txt, h1, ?_⟩
  rw [h2, multiMod_ktreesLocals fs _ (readC_ktreesLocals fs (Nat.le_of_lt hlen) hc hl)]

open Classical in
/-- A resolved body of `m` in a module of `nf` functions, when one exists. -/
noncomputable def kR (nf : Nat) (m : MFn) : List Target.BInstr :=
  if h : ∃ bb, ResolvesBodyC nf (2 + m.nl) m.body bb then Classical.choose h else []

theorem kR_spec (nf nl : Nat) (f : KFn) (hnf : nf ≤ 2 ^ 32) (hc : f.2.callsBelow nf = true) :
    ResolvesBodyC nf (2 + nl) f.2.tcode (kR nf (klmfn nl f)) ∧
      Bridge.toCoreInstrs (kR nf (klmfn nl f)) = .ok f.2.code := by
  obtain ⟨bb, hbb, htc⟩ := ResolvesBodyC.ktree (n := 2 + nl) (by omega) hnf f.2 hc
  have h : ∃ bb, ResolvesBodyC nf (2 + (klmfn nl f).nl) (klmfn nl f).body bb := ⟨bb, hbb⟩
  have hs : ResolvesBodyC nf (2 + nl) f.2.tcode (kR nf (klmfn nl f)) := by
    unfold kR
    split
    · exact Classical.choose_spec ‹_›
    · exact absurd h ‹_›
  exact ⟨hs, by rw [ResolvesBodyC.unique hs hbb]; exact htc⟩

theorem resolveToCore_kl (fs : List (String × Nat × KFn)) (hlen : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.2.callsBelow fs.length = true) (hl : ∀ p ∈ fs, 2 + p.2.1 < 2 ^ 32) :
    resolveToCore (multiLowered (ktreesLocals fs)) = .ok (ktreesLocalsMod fs) := by
  have hr := resolveToCore_multiLowered (ktreesLocals fs) (kR fs.length)
    (readC (ktreesLocals fs).length) (by rw [length_ktreesLocals]; exact hlen)
    (by
      intro p hp
      simp only [ktreesLocals, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rw [length_ktreesLocals]
      exact (kR_spec fs.length q.2.1 q.2.2 hlen (hc q hq)).1)
    (by
      intro p hp
      simp only [ktreesLocals, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rw [(kR_spec fs.length q.2.1 q.2.2 hlen (hc q hq)).2,
        readC_ktreesLocals fs hlen hc hl q hq])
  rw [hr, multiMod_ktreesLocals fs _ (readC_ktreesLocals fs hlen hc hl)]

/-! ## No declared locals: the `KTree` profile -/

theorem ktreesLocals_zero (fs : List (String × KFn)) :
    ktreesLocals (fs.map fun p => (p.1, 0, p.2)) = fs.map fun p => (p.1, kmfn p.2) := by
  simp [ktreesLocals, klmfn, kmfn]

theorem ktreesLocalsMod_zero (fs : List (String × KFn)) :
    ktreesLocalsMod (fs.map fun p => (p.1, 0, p.2)) = ktreesMod fs := by
  simp only [ktreesLocalsMod, ktreesMod, List.map_map, List.zipIdx_map]
  congr 1

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWat
