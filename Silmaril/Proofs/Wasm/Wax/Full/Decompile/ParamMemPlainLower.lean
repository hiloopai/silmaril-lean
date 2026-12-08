module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Validation.Types
public import Silmaril.Wasm.Wax.Full.Relocate.Defs

@[expose] public section

/-! # Proofs: production lowering, resolve and Core projection of one plain memory

The limits enter only two branching steps:
* `Check.checkMemory`, the page-count and order check, which holds under `MemoryType.Valid`;
* the Core projection's `toCoreFin` range check, which holds because the limits are `UInt64`.

Everything else (splices, features, the environment, both field passes, the post-pass, resolve)
is closed by kernel evaluation with the name, address type, limits and locations symbolic. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

variable (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) (l0 l1 : Loc)

theorem expand : Lower.expandSplices (memAstAt x a lo hi l0 l1) = .ok (memAstAt x a lo hi l0 l1) := by
  with_unfolding_all rfl
theorem flatten : Lower.flattenConditionals (memAstAt x a lo hi l0 l1) = memAstAt x a lo hi l0 l1 := by
  with_unfolding_all rfl
theorem declares : Lower.declaresCustomDescriptors (memAstAt x a lo hi l0 l1) = false := by
  with_unfolding_all rfl
theorem uses : Lower.Check.usesCustomDescriptors (memAstAt x a lo hi l0 l1) = false := by
  with_unfolding_all rfl

/-- The environment `collectEnv` returns: the memory and the synthesized `<string>` type. -/
def env : Elab.ModuleEnv :=
  { types := [("<string>", Lower.stringType)], recGroups := [["<string>"]]
    memories := [(x, a, none, false)] }

theorem collect :
    Lower.collectEnv (memAstAt x a lo hi l0 l1) = .ok ([("<string>", Lower.stringType)], env x a) := by
  with_unfolding_all rfl

theorem checkModule_eq (h : Lower.Check.checkMemory a (some (lo, hi)) none false = .ok ()) :
    Lower.Check.checkModule (memAstAt x a lo hi l0 l1) = .ok () := by
  unfold Lower.Check.checkModule
  simp [memAstAt, h, Lower.Check.checkTypeNames, Lower.Check.reservedTypeNames]
  with_unfolding_all rfl

theorem checkCompact (features : List (Silmaril.Wasm.Wax.Full.Feature × Bool)) :
    Lower.DeclaredFeatures.checkCompactImports (memAstAt x a lo hi l0 l1) features = .ok () := by
  with_unfolding_all rfl
theorem compactOn (c : Bool) :
    Lower.DeclaredFeatures.compactImportsOn (memAstAt x a lo hi l0 l1) c = c := by
  with_unfolding_all cases c <;> rfl
theorem checkFeatures (cliOff enabled : Bool) :
    Lower.Check.checkFeatures (memAstAt x a lo hi l0 l1) false cliOff enabled = .ok () := by
  simp [Lower.Check.checkFeatures, uses]; rfl
theorem customOn (opts : Lower.ModuleOptions) :
    Lower.customDescriptorsOn (memAstAt x a lo hi l0 l1) opts =
      ((opts.features.reverse.find? (·.1 == .customDescriptors)).map (·.2)).getD false := by
  simp [Lower.customDescriptorsOn, declares]

/-- Either field pass, in any context: the memory step emits the one lowered field. -/
theorem pass (C : Lower.FieldCtx) (E : Elab.ModuleEnv) :
    Lower.lowerFields C (memAstAt x a lo hi l0 l1) { env := E } =
      .ok { env := E, out := [memOut x a lo hi], prov := [.leaf C.run] } := by
  with_unfolding_all rfl

theorem sentinel :
    ([memOut x a lo hi].flatMap fun f =>
        Lower.fieldTypeRefs f ++ (Lower.fieldInstrs f).flatMap Lower.typeRefs).find?
      (·.startsWith "<rec-reuse:") = none := by
  with_unfolding_all rfl
theorem feats : Lower.featureAnnotations (memAstAt x a lo hi l0 l1) = .ok [] := by
  with_unfolding_all rfl
theorem sigs : Lower.Reuse.sigsOf (memAstAt x a lo hi l0 l1) = [] := by
  with_unfolding_all rfl
theorem synth (r : String → String) (c : Bool) :
    Lower.synthesizedFields r [] [memOut x a lo hi] c = [] := by
  with_unfolding_all rfl
theorem reorder : Lower.reorderGuarded [memOut x a lo hi] = [memOut x a lo hi] := by
  with_unfolding_all rfl
theorem reorderNeeded : Lower.reorderGuardedNeeded [memOut x a lo hi] = false := by
  with_unfolding_all rfl

theorem lowerModule_eq (h : Lower.Check.checkMemory a (some (lo, hi)) none false = .ok ()) :
    Lower.lowerModule (memAstAt x a lo hi l0 l1) = .ok (memLowered x a lo hi) := by
  unfold Lower.lowerModule Lower.lowerModuleProv Lower.lowerModuleAll
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  simp only [expand, hb, checkModule_eq x a lo hi l0 l1 h, flatten, collect, declares,
    checkCompact, compactOn, customOn, checkFeatures, pure_bind, pass]
  simp only [sentinel, feats, sigs, synth, List.append_nil, reorder, reorderNeeded, hb]
  rfl

theorem resolve :
    (Resolve.module_ {} (memLowered x a lo hi)).map (·.payload) =
      .ok { memories := [Lower.limitsOf a (some (lo, hi)) none false] } := by
  with_unfolding_all rfl

theorem toCoreLimits_eq :
    Bridge.toCoreLimits (Lower.limitsOf a (some (lo, hi)) none false) =
      .ok ((memCore a lo hi).address, (memCore a lo hi).limits) := by
  have h1 : lo.toNat < 18446744073709551616 := lo.toNat_lt
  cases hi with
  | none =>
    simp [Bridge.toCoreLimits, Lower.limitsOf, Bridge.toCoreFin, Bridge.optRes, memCore, h1,
      bind, Except.bind]
  | some h =>
    have h2 : h.toNat < 18446744073709551616 := h.toNat_lt
    simp [Bridge.toCoreLimits, Lower.limitsOf, Bridge.toCoreFin, Bridge.optRes, memCore, h1, h2,
      bind, Except.bind]

theorem bridge :
    Bridge.toCoreModule { memories := [Lower.limitsOf a (some (lo, hi)) none false] } =
      .ok ({ memories := [memCore a lo hi] }, { tableInit := [] }) := by
  simp only [Bridge.toCoreModule, Bridge.mapRes, Bridge.toCoreMem, toCoreLimits_eq]
  with_unfolding_all rfl

theorem compileCore_eq (h : Lower.Check.checkMemory a (some (lo, hi)) none false = .ok ()) :
    Decompile.RoundTrip.compileCore (memAstAt x a lo hi l0 l1) =
      .ok { memories := [memCore a lo hi] } := by
  have hr := resolve x a lo hi
  unfold Decompile.RoundTrip.compileCore
  rw [lowerModule_eq x a lo hi l0 l1 h]
  cases hm : Resolve.module_ {} (memLowered x a lo hi) with
  | error e => rw [hm] at hr; cases hr
  | ok o =>
    rw [hm] at hr
    have hp : o.payload = { memories := [Lower.limitsOf a (some (lo, hi)) none false] } := by
      simpa [Except.map] using hr
    simp only [bind, Except.bind, hm, hp, bridge]; rfl

theorem memAstAt_of_reloc {l : Loc} {p : Module Loc} {x a lo hi}
    (h : relocModule l p = [memTarget x a lo hi]) : ∃ l0 l1, p = memAstAt x a lo hi l0 l1 := by
  rcases p with _ | ⟨⟨d, l0⟩, _ | ⟨f2, ps⟩⟩ <;>
    simp [relocModule, relocLocatedFields, relocLocatedField, memTarget] at h
  cases d <;> simp [relocField] at h
  rename_i name _ _ _ _ _ _
  obtain ⟨⟨hn, rfl, rfl, rfl, rfl, rfl, rfl⟩, -⟩ := h
  cases name
  cases hn
  exact ⟨l0, _, rfl⟩

theorem checkMemory_of_valid (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) :
    Lower.Check.checkMemory (waxAddr mt.address) (some (UInt64.ofNat mt.limits.min.val,
      mt.limits.max.map fun x => UInt64.ofNat x.val)) none false = .ok () := by
  obtain ⟨ad, ⟨mi, ma⟩⟩ := mt
  cases ad <;> cases ma <;>
    simp_all [Silmaril.Wasm.MemoryType.Valid, Silmaril.Wasm.Limits.Valid, Lower.Check.checkMemory,
      waxAddr, Silmaril.Wasm.AddrType.width, Silmaril.Wasm.AddrType.intType,
      Silmaril.Wasm.IntType.width, UInt64.lt_iff_toNat_lt] <;>
    split_ifs <;> first | rfl | omega

theorem memCore_memPlain (mt : Silmaril.Wasm.MemoryType) :
    memCore (waxAddr mt.address) (UInt64.ofNat mt.limits.min.val)
      (mt.limits.max.map fun x => UInt64.ofNat x.val) = mt := by
  obtain ⟨ad, ⟨mi, ma⟩⟩ := mt
  cases ad <;> cases ma <;> simp [memCore, waxAddr, Lower.addrType, Bridge.toCoreAddr]

theorem compileCore_memPlain (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) {p : Module Loc}
    (hp : relocModule Loc.dummy p = [memPlainTarget mt]) :
    Decompile.RoundTrip.compileCore p = .ok (memPlainMod mt) := by
  obtain ⟨l0, l1, rfl⟩ := memAstAt_of_reloc hp
  rw [compileCore_eq _ _ _ _ l0 l1 (checkMemory_of_valid mt hv), memCore_memPlain]
  rfl

theorem render_parse_compile_memPlain (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) :
    ∃ s p, Render.render [memPlainTarget mt] = .ok s ∧ parseString s = .ok p ∧
      Decompile.RoundTrip.compileCore p = .ok (memPlainMod mt) :=
  let ⟨s, p, hr, hs, hp⟩ := parseString_render_memPlain mt
  ⟨s, p, hr, hs, compileCore_memPlain mt hv hp⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainLower
