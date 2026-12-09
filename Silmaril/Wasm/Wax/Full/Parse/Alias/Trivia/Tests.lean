module

import Silmaril.Wasm.Wax.Full.Parse.Alias.Trivia.Thms

namespace Silmaril.Wasm.Wax.Full.Parse.Alias.Trivia

example : parseString "" = .ok [] := parseString_empty (by simp)

example : parseString "  ;; ;  " = .ok [] := parseString_empty (by simp)

example : parseBytes ⟨#[32, 59, 59]⟩ = .ok [] := parseBytes_empty (by simp)

-- Peel a separator without claiming that the declaration's rules win.
example (ts : List LToken) :
    Winners "; type A=i32;".toList.toArray 0 (⟨.semi, ⟨0,1⟩⟩ :: ts) ↔
      Winners "; type A=i32;".toList.toArray 1 ts :=
  winners_semi (w := 0) (cs := " type A=i32;".toList) (by simp) (by decide)

end Silmaril.Wasm.Wax.Full.Parse.Alias.Trivia
