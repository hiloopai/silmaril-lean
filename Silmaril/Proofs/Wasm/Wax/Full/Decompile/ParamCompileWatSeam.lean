module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.Reloc.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # Proofs: the shared `compileWat` seam

`compileWat_mode_of_parse_lower` unfolds production `Pipeline.compileWat {} mode` once:
* the front end (`parseBytes`, then `specialize` on a module with no open conditions);
* the condition-free branch (`toWat`);
* `moduleOptions {} = {}`.

`openConds_of_sameUpToLoc` transports condition-freeness along `SameUpToLoc` with the existing
`occModule_reloc_eq_nil`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CompileWatSeam

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

theorem compileWat_mode_of_parse_lower (mode : Wat.Mode) {s : String} {p : Module Loc}
    {L : Target.Text.Module}
    (hp : parseString s = .ok p) (hc : Pipeline.openConds p = [])
    (hl : Lower.lowerModule p = .ok L) :
    Pipeline.compileWat {} mode s.toUTF8 = (Wat.renderModule mode L).mapError .encode := by
  have hbytes : parseBytes s.toUTF8 = .ok p := hp
  unfold Pipeline.compileWat
  simp only [frontEnd, hbytes, specialize, Except.mapError, bind, Except.bind, hc,
    List.isEmpty_nil, ↓reduceIte]
  show Pipeline.toWat {} mode p = _
  unfold Pipeline.toWat
  have hopts : Pipeline.moduleOptions {} = ({} : Lower.ModuleOptions) := rfl
  rw [hopts, hl]
  rfl

theorem openConds_of_sameUpToLoc {p m : Module Loc} (hs : SameUpToLoc p m)
    (hm : occModule m = []) : Pipeline.openConds p = [] := by
  rw [Pipeline.openConds, collect_eq_occModule]
  refine (occModule_reloc_eq_nil Loc.dummy p).mp ?_
  rw [(sameUpToLoc_iff Loc.dummy).mp hs]
  exact (occModule_reloc_eq_nil Loc.dummy m).mpr hm

private theorem mapM_congr {α β ε : Type} (f g : α → Except ε β) :
    ∀ xs : List α, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons, List.mapM_cons, h x List.mem_cons_self,
      mapM_congr f g xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem renderModule_wax_of_plain {m : Target.Text.Module} {s : String}
    (hpre : (do Aliases.expand (Resolve.declareRefs (← SugarExpand.expandChecked m))) = .ok m)
    (hf : ∀ d f, f ∈ m.fields → Wat.fieldLines .wax d f = Wat.fieldLines .plain d f)
    (hp : Wat.renderModule .plain m = .ok s) : Wat.renderModule .wax m = .ok s := by
  have hi : m.fields.any Wat.hasIfAnnotation = false := by
    cases hb : m.fields.any Wat.hasIfAnnotation with
    | false => rfl
    | true =>
      unfold Wat.renderModule at hp
      simp only [hb, decide_true, Bool.and_self, ↓reduceIte] at hp
      cases hp
  have hc : SugarExpand.check m = .ok () := by
    cases h : SugarExpand.check m with
    | error e => unfold SugarExpand.expandChecked at hpre; rw [h] at hpre; cases hpre
    | ok u => rfl
  have hl (d : Nat) := mapM_congr _ _ m.fields (hf d)
  unfold Wat.renderModule at hp ⊢
  simp only [hi, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decide_true,
    reduceCtorEq, decide_false, hc] at hp ⊢
  cases he : SugarExpand.expandChecked m with
  | error e => rw [he] at hpre; cases hpre
  | ok m1 =>
    rw [he] at hpre hp
    simp only [bind, Except.bind] at hpre hp
    rw [hpre] at hp
    simp only [bind, Except.bind, pure, Except.pure, hl]
    exact hp

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CompileWatSeam
