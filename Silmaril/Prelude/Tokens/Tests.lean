module

import Silmaril.Prelude.Tokens.Thms

namespace Silmaril.KTokens.Tests

private def tokens : KTokens Char := KTokens.ofList ['a', 'b', 'c']
private def more : KTokens Char := tokens ++ KTokens.ofList ['d', 'e']

example : more.size = 5 := by decide +kernel
example : more.get? 3 = some 'd' := by decide +kernel
example : more.get? 5 = none := by decide +kernel
example : (more.slice 2 2).toList = ['c', 'd'] := by decide +kernel
example : (more.slice 4 10).toList = ['e'] := by decide +kernel
example : (more.slice 6 10).toList = [] := by decide +kernel

end Silmaril.KTokens.Tests
