module
public import Silmaril.Wasm.V1.SOS.ImportAddressInversion.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportAddressInversion.Proofs
open ImportFamily ImportAddresses Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution
variable {m n l : Nat}

/-- Reuse #10134's genuinely generic call inversion, not its canonical-frame controller. -/
theorem call_successor {a : Layout m n l} {host : NativeHost l} {hn : Bound n} {i : Fin m}
    {remaining : List (Fin m)} {p : Values} {s : NativeStore l} {d : V1.Execution.Config (Fin l)}
    (hs : Step host (body a hn (i :: remaining) p s) d) : d = pending a hn i remaining p s := by
  obtain ⟨hf, hi | ⟨after, hp, _, _⟩⟩ := hs.frame_inv (p := []) (q := []) rfl
  · obtain ⟨fr, code, hi, hc⟩ := hi
    rcases hi.label_inv (p := []) (q := []) rfl with ⟨body, hb, hcode⟩ | ⟨after, hp, _, _, _⟩
    · have he := ImportFamilyNativeFinite.call_inv hb (p := p) (tail := nativeCalls hn (physical a remaining)) rfl
        (a := target a i) (ImportAddresses.module_lookup a hn (a.slot i))
      cases d
      simp_all [ImportAddresses.body, ImportAddresses.wrap, pending, values]
    · exact (ImportFamilyNativeFinite.pure_label_call hp).elim
  · exact (CallerStart.pure_frame_label hp).elim

/-- Every ACTUAL pending Step, with actual address and token distinct. D is only a local self-case. -/
theorem pending_step_iff {m n l : Nat} (host : NativeHost l) (a : Layout m n l) (hn : Bound n) (i : Fin m)
    (remaining : List (Fin m)) (p : Values) (s : NativeStore l)
    (hf : s.funcs[(target a i).value]? = some (.host ⟨[], []⟩ (token a i))) (d : V1.Execution.Config (Fin l)) :
    Step host (pending a hn i remaining p s) d ↔
      (∃ t q, host (token a i) s [] (.returned t (.values q)) ∧ d = body a hn remaining (p ++ q) t) ∨
      (∃ t, host (token a i) s [] (.returned t .trap) ∧ d = trapped a p (nativeCalls hn (physical a remaining)) t) ∨
      (host (token a i) s [] .diverged ∧ d = pending a hn i remaining p s) :=
  ImportFamilyNativeFinite.generic_pending_step_iff host s (frame a) p (nativeCalls hn (physical a remaining)) (target a i) (token a i) hf d

theorem pending_control {a : Layout m n l} {host : NativeHost l} {R : Policy m l} {hn : Bound n} {schedule : List (Fin m)}
    (ha : Adequate host R a hn schedule) (hl : Lookup R a hn schedule)
    {i : Fin m} {remaining : List (Fin m)} {p : Values} {s : NativeStore l}
    (hh : History R a hn schedule (i :: remaining) p s) {d : V1.Execution.Config (Fin l)}
    (hs : Step host (pending a hn i remaining p s) d) :
    (∃ t q, History R a hn schedule remaining (p ++ q) t ∧ d = body a hn remaining (p ++ q) t) ∨
    (∃ t, ResultPolicy R a hn schedule t .trap ∧ d = trapped a p (nativeCalls hn (physical a remaining)) t) ∨
    (host (token a i) s [] .diverged ∧ d = pending a hn i remaining p s) := by
  rcases (pending_step_iff host a hn i remaining p s (hl _ _ _ _ hh) d).mp hs with
    ⟨t, q, hr, rfl⟩ | ⟨t, hr, rfl⟩ | ⟨hd, rfl⟩
  · exact .inl ⟨t, q, .values hh ((ha _ _ _ _ hh _ _).mp hr), rfl⟩
  · exact .inr (.inl ⟨t, .trap hh ((ha _ _ _ _ hh _ _).mp hr), rfl⟩)
  · exact .inr (.inr ⟨hd, rfl⟩)
end Silmaril.Wasm.V1.SOS.ImportAddressInversion.Proofs
