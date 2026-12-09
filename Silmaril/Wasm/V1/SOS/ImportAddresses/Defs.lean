module
public import Silmaril.Wasm.V1.SOS.ImportBindings.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportAddresses
open ImportFamily Silmaril.Wasm.Execution.Runtime

/-- One mapping interface: selected logical indices, module slots, preexisting
function addresses, and actual host tokens. Both embeddings are injective;
token binding is a permutation. No function-address aliasing. -/
structure Layout (m n l : Nat) where
  slot : Fin m → Fin n
  slot_injective : Function.Injective slot
  location : Fin n → Fin l
  location_injective : Function.Injective location
  binding : Equiv.Perm (Fin l)

def ofBindings {m n : Nat} (b : ImportBindings.Bindings m n) : Layout m n n :=
  ⟨b.slot, b.slot_injective, id, Function.injective_id, b.binding⟩
def physical {m n l : Nat} (a : Layout m n l) (schedule : List (Fin m)) := schedule.map a.slot
def target {m n l : Nat} (a : Layout m n l) (i : Fin m) : FuncAddr := address (a.location (a.slot i))
def token {m n l : Nat} (a : Layout m n l) (i : Fin m) : Fin l := a.binding (a.location (a.slot i))
def Unused {m n l : Nat} (a : Layout m n l) (j : Fin l) : Prop := ∀ slot, a.location slot ≠ j

def input {m n l : Nat} (a : Layout m n l) : NativeStore l :=
  {funcs := List.ofFn (fun j : Fin l => .host ⟨[], []⟩ (a.binding j))}
def supplied {m n l : Nat} (a : Layout m n l) : List ExternVal :=
  List.ofFn (fun j : Fin n => .func (address (a.location j)))
def inst {m n l : Nat} (a : Layout m n l) : ModuleInst := {
  types := [⟨[], []⟩], funcs := List.ofFn (fun j : Fin n => address (a.location j)) ++ [⟨l⟩] }
def sourceModule {m n l : Nat} (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) : V1.Module :=
  ImportFamily.sourceModule hn (physical a schedule)
/-- Start INDEX is n in sourceModule. Its actual allocated ADDRESS is l. -/
def prepared {m n l : Nat} (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) : V1.Execution.Prepared (Fin l) :=
  ⟨{input a with funcs := (input a).funcs ++ [.wasm ⟨[], []⟩ (inst a) (function hn (physical a schedule))]},
    inst a, [.invoke ⟨l⟩]⟩
def frame {m n l : Nat} (a : Layout m n l) : Frame := ⟨[], inst a⟩
def wrap {m n l : Nat} (a : Layout m n l) (s : NativeStore l) (code : List V1.Execution.Admin) : V1.Execution.Config (Fin l) :=
  ⟨s, frame a, [.frame 0 (frame a) [.label 0 [] code]]⟩
def body {m n l : Nat} (a : Layout m n l) (hn : Bound n) (remaining : List (Fin m)) (p : Values) (s : NativeStore l) :=
  wrap a s (V1.Execution.values p ++ nativeCalls hn (physical a remaining))
def pending {m n l : Nat} (a : Layout m n l) (hn : Bound n) (i : Fin m) (remaining : List (Fin m)) (p : Values) (s : NativeStore l) :=
  wrap a s (V1.Execution.values p ++ .invoke (target a i) :: nativeCalls hn (physical a remaining))
def resultFrame {m n l : Nat} (a : Layout m n l) (s : NativeStore l) (p : Values) : V1.Execution.Config (Fin l) :=
  ⟨s, frame a, [.frame 0 (frame a) (V1.Execution.values p)]⟩
def replies {m n l : Nat} (a : Layout m n l) (host : NativeHost l) : Replies m (NativeStore l) :=
  fun i s r t => host (token a i) s [] (.returned t r)
abbrev History {m n l : Nat} (a : Layout m n l) (host : NativeHost l) (hn : Bound n) (schedule : List (Fin m)) :=
  Segment (replies a host) schedule [] (prepared a hn schedule).store
def Lookup {m n l : Nat} (a : Layout m n l) (host : NativeHost l) (hn : Bound n) (schedule : List (Fin m)) : Prop :=
  ∀ i remaining p s, History a host hn schedule (i :: remaining) p s →
    s.funcs[(target a i).value]? = some (.host ⟨[], []⟩ (token a i))

/-- Four imports live at 4,1,5,2 in an existing extent6 store; 0 and3 are NOT supplied. -/
def exampleLayout : Layout 2 4 6 where
  slot := ImportBindings.sparse.slot
  slot_injective := ImportBindings.sparse.slot_injective
  location j := if j.val = 0 then 4 else if j.val = 1 then 1 else if j.val = 2 then 5 else 2
  location_injective := by decide
  binding := ⟨(fun j => j + 2), (fun j => j + 4), by decide, by decide⟩
def schedule : List (Fin 2) := [0, 1, 0]
def seed (a : Layout 2 4 6) : NativeStore 6 := (prepared a ImportBindings.fourBound schedule).store
def first (a : Layout 2 4 6) : NativeStore 6 := nativeBump (token a 0) (seed a)
def second (a : Layout 2 4 6) : NativeStore 6 := nativeBump (token a 1) (first a)
def third (a : Layout 2 4 6) : NativeStore 6 := nativeBump (token a 0) (second a)
def word (a : Layout 2 4 6) (i : Fin 2) (count : Nat) : Value :=
  .int .i32 (BitVec.ofNat 32 (100 * (token a i).val + count))
def raw (a : Layout 2 4 6) : Values := [word a 0 0, word a 1 1, word a 0 2]
end Silmaril.Wasm.V1.SOS.ImportAddresses
