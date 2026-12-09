module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportBindings
open ImportFamily Silmaril.Wasm.Execution.Runtime

/-- Logical selected bindings inject into a larger contiguous table. The full-table
host-token map is a PERMUTATION, not an address map. Supplied addresses stay identity. -/
structure Bindings (m n : Nat) where
  slot : Fin m → Fin n
  slot_injective : Function.Injective slot
  binding : Equiv.Perm (Fin n)

def physical {m n : Nat} (b : Bindings m n) (schedule : List (Fin m)) : List (Fin n) := schedule.map b.slot
def token {m n : Nat} (b : Bindings m n) (i : Fin m) : Fin n := b.binding (b.slot i)
def Filler {m n : Nat} (b : Bindings m n) (j : Fin n) : Prop := ∀ i, b.slot i ≠ j

/-- Only the host tokens in the actual input store change. Module declarations,
module slots and supplied function addresses retain the full contiguous table. -/
def input {m n : Nat} (b : Bindings m n) : NativeStore n :=
  {funcs := List.ofFn (fun j : Fin n => .host ⟨[], []⟩ (b.binding j))}
def sourceModule {m n : Nat} (b : Bindings m n) (hn : Bound n) (schedule : List (Fin m)) : V1.Module :=
  ImportFamily.sourceModule hn (physical b schedule)
def prepared {m n : Nat} (b : Bindings m n) (hn : Bound n) (schedule : List (Fin m)) : V1.Execution.Prepared (Fin n) :=
  ⟨{input b with funcs := (input b).funcs ++ [.wasm ⟨[], []⟩ (moduleInstance n) (function hn (physical b schedule))]},
    moduleInstance n, [.invoke ⟨n⟩]⟩

/-- Returned native outcomes at the ACTUAL bound host token, not the module slot. -/
def replies {m n : Nat} (b : Bindings m n) (host : NativeHost n) : Replies m (NativeStore n) :=
  fun i s r t => host (token b i) s [] (.returned t r)
abbrev History {m n : Nat} (b : Bindings m n) (host : NativeHost n) (hn : Bound n) (schedule : List (Fin m)) :=
  Segment (replies b host) schedule [] (prepared b hn schedule).store
def Lookup {m n : Nat} (b : Bindings m n) (host : NativeHost n) (hn : Bound n) (schedule : List (Fin m)) : Prop :=
  ∀ i remaining p s, History b host hn schedule (i :: remaining) p s →
    s.funcs[(b.slot i).val]? = some (.host ⟨[], []⟩ (token b i))
def LookupAfter {m n : Nat} (b : Bindings m n) (host : NativeHost n) (hn : Bound n) (schedule : List (Fin m)) : Prop :=
  ∀ i next remaining p s q t, History b host hn schedule (i :: next :: remaining) p s →
    host (token b i) s [] (.returned t (.values q)) →
    t.funcs[(b.slot next).val]? = some (.host ⟨[], []⟩ (token b next))
def body {m n : Nat} (b : Bindings m n) (hn : Bound n) (remaining : List (Fin m)) (p : Values) (s : NativeStore n) :=
  nativeBody hn (physical b remaining) p s
def pending {m n : Nat} (b : Bindings m n) (hn : Bound n) (i : Fin m) (remaining : List (Fin m)) (p : Values) (s : NativeStore n) :=
  ImportFamilyNativeFinite.parked hn (b.slot i) (physical b remaining) p s
end Silmaril.Wasm.V1.SOS.ImportBindings
