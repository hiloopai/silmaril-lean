module

public import Silmaril.Wasm.Wax.Full.Correspondence.Interfaces.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Sections.Thms
import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Examples.Thms
import Silmaril.Wasm.Wax.Full.Compile.Preservation.Thms
import Silmaril.Wasm.Verify.Kernel.Defs
import Silmaril.Wasm.Wax.Full.Correspondence.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Correspondence

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Correspondence

open PlainReadback.TypeOrder

/-- The two allocation schedules disagree and conversion rejects the tag. -/
theorem tagObstruction :
    let src := "tag e(i32);\nfn f() {}\n".toUTF8
    ∃ a c wat d, frontEnd {} src = .ok a ∧ Projects {} a c ∧
      Pipeline.compileWat {} .plain src = .ok wat ∧ CoreWat.textCore wat = some d ∧
      d ≠ c ∧ Silmaril.Wasm.Validation.ModuleValid c ∧ ¬ ∃ ast, Decompile.Convert.decompile c = .ok ast := by
  obtain ⟨hb, _, ne, a, t, out, s, d, c, ha, ht, ho, hw, hr, _, hc, _, hd, htypes, hm, _⟩ :=
    Examples.simple_readback
  have n : c.tags.length = 1 := by rw [← hm, hd]; rfl
  have diff : d ≠ c := by
    intro eq
    apply ne
    rw [← htypes, eq, ← hm]
    rfl
  have emits : ∃ b, Pipeline.compile {} Examples.simple = .ok b := by
    cases e : Pipeline.compile {} Examples.simple with
    | error err => simp [e, Except.toOption] at hb
    | ok b => exact ⟨b, rfl⟩
  obtain ⟨b, h⟩ := emits
  obtain ⟨p, u, o, hp, _, hu, _, _, ho', _, hv, _⟩ := Preservation.compile_commutes h
  have ea := Except.ok.inj (hp.symm.trans ha)
  subst p
  have et := Except.ok.inj (hu.symm.trans ht)
  subst u
  have eo := Except.ok.inj (ho'.symm.trans ho)
  subst o
  have output : Pipeline.toOutput {} a = .ok out := by
    simp [Pipeline.toOutput, ht, ho, Pipeline.validate, hv, Except.mapError, bind, Except.bind]
    rfl
  refine ⟨a, c, s, d, ha, ⟨out, {}, output, hc⟩, hw, hr, diff, ?_, ?_⟩
  · apply Silmaril.Wasm.Validation.validate?_isSome_iff.mp
    rw [← hm, hd]
    kernel_rfl
  intro ok
  have empty := (Decompile.Sections.admissible_iff.mp ok).1.2.2.2.2.2.2
  simp [empty] at n

/-- Any sound envelope containing the example defeats the current
production inverse, even without demanding meaning or metadata equality. -/
theorem noFullReverse {p : Profile} (f : Forward {} p)
    (inc : ∀ a, frontEnd {} "tag e(i32);\nfn f() {}\n".toUTF8 = .ok a → p.scope a) :
    ¬ Reverse p production := by
  obtain ⟨a, c, _, _, ha, pr, _, _, _, _, no⟩ := tagObstruction
  intro r
  obtain ⟨d, hd⟩ := r.complete ((image_iff f).mpr ⟨a, inc _ ha, pr⟩)
  apply no
  refine ⟨d, ?_⟩
  unfold production at hd
  cases eq : Decompile.Convert.decompile c <;> simp [eq, Except.toOption] at hd ⊢
  exact hd

end Silmaril.Proofs.Wasm.Wax.Full.Correspondence
