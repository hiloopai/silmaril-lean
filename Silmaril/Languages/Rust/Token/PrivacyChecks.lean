module

import Silmaril.Languages.Rust.Token.Group
import Silmaril.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust

/-- error: Unknown constant `Silmaril.Languages.Rust.RawStream.mk` -/
#guard_msgs in
#check RawStream.mk

/-- error: Unknown constant `Silmaril.Languages.Rust.TokenStream.mk` -/
#guard_msgs in
#check TokenStream.mk

end Silmaril.Languages.Rust
