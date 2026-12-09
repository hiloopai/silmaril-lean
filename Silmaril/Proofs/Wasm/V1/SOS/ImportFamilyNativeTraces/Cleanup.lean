module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution

/-- Every actual native step at a trap strictly removes residue, including either partial cleanup direction. -/
theorem trap_strict_inv {H : Type} {host : HostSemantics H} {c d : V1.Execution.Config H}
    (h : Step host c d) {p : List Value} {tail : List Admin}
    (hc : c.code = values p ++ .trap :: tail) :
    d.store = c.store ∧ d.frame = c.frame ∧ ∃ q rest,
      d.code = values q ++ .trap :: rest ∧ q.length + rest.length < p.length + tail.length := by
  induction h generalizing p tail with
  | pure s f hp =>
    rename_i before after
    simp only at hc
    have he := pure_trap_after hp (by rw [hc]; simp [firstRedex_cons, asValue?])
    have hpos : 0 < p.length + tail.length := by
      cases p with
      | nil =>
        cases tail with
        | nil =>
          have hh : Step host ⟨s, f, [.trap]⟩ ⟨s, f, after⟩ := by
            simpa [hc, values] using (Step.pure (host := host) s f hp)
          exact (result_no_step (r := .trap) hh).elim
        | cons x rest => simp
      | cons v p => simp
    exact ⟨rfl, rfl, [], [], by simpa [values] using he, hpos⟩
  | context h ws tl ih =>
    rename_i s s' f f' before after
    replace hc : values ws ++ before ++ tl = values p ++ .trap :: tail := hc
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp h.firstRedex_ne_none
    have hxt : x = AdminInstr.trap := by
      have h1 : firstRedex (values ws ++ before ++ tl) = some x := by simp [hx]
      rw [hc] at h1
      simpa [firstRedex_cons, asValue?] using h1.symm
    subst hxt
    obtain ⟨pre, tail₁, hb⟩ := firstRedex_eq_some hx
    change before = values pre ++ .trap :: tail₁ at hb
    have heq : values (ws ++ pre) ++ .trap :: (tail₁ ++ tl) = values p ++ .trap :: tail := by
      rw [← hc, hb, values_append]
      simp [List.append_assoc]
    obtain ⟨h1, -, h3⟩ := values_cons_inj (x := .trap) (y := .trap) rfl rfl heq
    subst h1
    subst h3
    obtain ⟨hs, hf, q, rest, he, hn⟩ := ih hb
    refine ⟨hs, hf, ws ++ q, rest ++ tl, ?_, ?_⟩
    · change after = values q ++ .trap :: rest at he
      simp only [he, values_append, List.append_assoc, List.cons_append]
    · simp only [List.length_append]
      omega
  | _ =>
    have hr := congrArg firstRedex hc
    simp only [firstRedex_append, firstRedex_values, Option.none_or, firstRedex_value_cons] at hr
    simp [firstRedex_cons, asValue?] at hr

theorem trapped_strict_successor {k : Nat} {host : NativeHost k} {p : Values} {tail : List Admin}
    {s : NativeStore k} {d : V1.Execution.Config (Fin k)} (h : Step host (trapped p tail s) d) :
    (∃ q rest, d = trapped q rest s ∧ q.length + rest.length < p.length + tail.length) ∨
      d = nativeResultFrame s .trap := by
  obtain ⟨hf, hi | ⟨after, hp, _, _⟩⟩ := h.frame_inv (p := []) (q := []) rfl
  · obtain ⟨fr, code, hi, hc⟩ := hi
    rcases hi.label_inv (p := []) (q := []) rfl with ⟨body, hb, hcode⟩ | ⟨after, hp, hs, hfr, hcode⟩
    · obtain ⟨hs, hfr, q, rest, he, hn⟩ := trap_strict_inv hb (p := p) (tail := tail) rfl
      refine .inl ⟨q, rest, ?_, hn⟩
      cases d
      simp_all [trapped, nativeWrap, values]
    · have he := pure_label_trapped hp
      right
      cases d
      simp_all [trapped, nativeWrap, nativeResultFrame, result, values]
  · exact (CallerStart.pure_frame_label hp).elim
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
