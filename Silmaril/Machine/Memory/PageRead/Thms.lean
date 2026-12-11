module

public import Silmaril.Machine.Memory.PageRead.Defs
public import Silmaril.Machine.Memory.Agrees.Thms
public import Silmaril.Prelude.Pages.Read.Thms

public section
namespace Silmaril.Machine.Memory

theorem readExact?_eq_readBytes? (m : Memory) (off n : Nat) :
    PageRead.readExact? m off n = m.readBytes? off n :=
  Option.ext fun bs => (PageRead.readExact?_eq_some_iff m off n bs).trans
    (readBytes?_eq_some_iff m off n bs).symm

theorem equivalent_ofReader {α : Type} [PageRead.ByteSource α] (src : α) (size : Nat) :
    PageRead.Equivalent size (ofReader (PageRead.ByteSource.byte? src)) src :=
  PageRead.equivalent_of_byte_eq fun _ => rfl

end Silmaril.Machine.Memory
