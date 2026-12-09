module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution

theorem pure_ne_call {before after : List Admin} (hp : PureStep before after) (i : FuncIdx) :
    firstRedex before ≠ some (.source (.call i)) := by
  cases hp <;> (try simp only [firstRedex_append, firstRedex_values, firstRedex_value_cons, Option.none_or]) <;>
    simp [firstRedex_cons, asValue?]

theorem call_inv {H : Type} {host : HostSemantics H} {c d : V1.Execution.Config H}
    (h : Step host c d) {i : FuncIdx} {a : FuncAddr} {p : List Value} {tail : List Admin}
    (hc : c.code = values p ++ .source (.call i) :: tail)
    (hf : c.frame.module.funcs[i.toNat]? = some a) :
    d = ⟨c.store, c.frame, values p ++ .invoke a :: tail⟩ := by
  induction h generalizing p tail with
  | pure s f hp =>
    simp only at hc
    exact (pure_ne_call hp i (by rw [hc]; simp [firstRedex_cons, asValue?])).elim
  | context h ws tl ih =>
    rename_i s s' f f' before after
    replace hc : values ws ++ before ++ tl = values p ++ .source (.call i) :: tail := hc
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp h.firstRedex_ne_none
    have hxi : x = AdminInstr.source (.call i) := by
      have h1 : firstRedex (values ws ++ before ++ tl) = some x := by simp [hx]
      rw [hc] at h1
      simpa [firstRedex_cons, asValue?] using h1.symm
    subst hxi
    obtain ⟨rest, tail₁, hb⟩ := firstRedex_eq_some hx
    change before = values rest ++ .source (.call i) :: tail₁ at hb
    have heq : values (ws ++ rest) ++ .source (.call i) :: (tail₁ ++ tl) =
        values p ++ .source (.call i) :: tail := by
      rw [← hc, hb, values_append]
      simp [List.append_assoc]
    obtain ⟨h1, -, h3⟩ := values_cons_inj (x := .source (.call i)) (y := .source (.call i)) rfl rfl heq
    subst h1
    subst h3
    have hh := ih hb hf
    have hs := congrArg (fun z : V1.Execution.Config H => z.store) hh
    have hfr := congrArg (fun z : V1.Execution.Config H => z.frame) hh
    have hafter := congrArg (fun z : V1.Execution.Config H => z.code) hh
    simp only at hs hfr hafter
    simp only [hs, hfr, hafter, values_append, List.append_assoc, List.cons_append]
  | call s f j b found =>
    obtain ⟨hp, hi, ht⟩ := values_cons_inj (ws := []) (x := .source (.call j)) (y := .source (.call i)) rfl rfl hc
    subst p
    simp only [AdminInstr.source.injEq, Instr.call.injEq] at hi
    subst j
    rw [hf] at found
    cases found
    subst tail
    rfl
  | _ =>
    have hr := congrArg firstRedex hc
    simp only [firstRedex_append, firstRedex_values, Option.none_or, firstRedex_value_cons] at hr
    simp [firstRedex_cons, asValue?] at hr

theorem map_values (vs : List Value) : List.map value vs = values vs := rfl

theorem pure_label_call {n : Nat} {cont : Expr} {after : List Admin} {i : FuncIdx}
    {p : List Value} {tail : List Admin}
    (h : PureStep [.label n cont (values p ++ .source (.call i) :: tail)] after) : False := by
  generalize he : ([.label n cont (values p ++ .source (.call i) :: tail)] : List Admin) = before at h
  cases h <;> simp_all [values, value]
  all_goals obtain ⟨_, _, he⟩ := he
  all_goals have hx := congrArg firstRedex he
  all_goals simp only [map_values, firstRedex_append, firstRedex_values, Option.none_or] at hx
  all_goals simp [firstRedex, asValue?] at hx

theorem body_call_step {k : Nat} (host : NativeHost k) (hk : Bound k) (i : Fin k)
    (remaining : List (Fin k)) (p : Values) (s : NativeStore k) :
    Step host (nativeBody hk (i :: remaining) p s) (parked hk i remaining p s) := by
  have h := Step.frame (Step.label (Step.context (Step.call (host := host) s (nativeFrame k)
    (index hk i) (address i) (module_lookup hk i)) p (nativeCalls hk remaining)) 0 []) 0 (nativeFrame k)
  simpa [nativeBody, nativeCalls, parked, nativeWrap, List.append_assoc] using h

theorem body_call_successor {k : Nat} {host : NativeHost k} {hk : Bound k} {i : Fin k}
    {remaining : List (Fin k)} {p : Values} {s : NativeStore k} {d : V1.Execution.Config (Fin k)}
    (hs : Step host (nativeBody hk (i :: remaining) p s) d) : d = parked hk i remaining p s := by
  obtain ⟨hf, hi | ⟨after, hp, _, _⟩⟩ := hs.frame_inv (p := []) (q := []) rfl
  · obtain ⟨fr, code, hi, hc⟩ := hi
    rcases hi.label_inv (p := []) (q := []) rfl with ⟨body, hb, hcode⟩ | ⟨after, hp, _, _, _⟩
    · have he := call_inv hb (p := p) (tail := nativeCalls hk remaining) rfl (a := address i) (module_lookup hk i)
      cases d
      simp_all [nativeBody, nativeWrap, parked, values]
    · exact (pure_label_call hp).elim
  · exact (CallerStart.pure_frame_label hp).elim
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
