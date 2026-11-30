module

import Silmaril.Servers.Redis.Data.Lcs.Thms

namespace Silmaril.Servers.Redis.Data.Lcs

private def store : Store :=
  let strings := (Store.empty.setString [1] [0, 255, 97, 13, 10]).setString [2] [0, 255, 98, 13, 10]
  strings.write [3] (some (.list [] [[255]]))

example : reply Config.default store (.base [1] [2]) = .ok (.bulk [0, 255, 13, 10]) := by
  rfl

example : reply Config.default store (.len [1] [2]) = .ok (.integer 4) := rfl

example : reply Config.default store (.idx [1] [2] (some (-1)) true) =
    .ok (.index [⟨⟨3, 4⟩, ⟨3, 4⟩, some 2⟩, ⟨⟨0, 1⟩, ⟨0, 1⟩, some 2⟩] 4) := by
  rfl

example : reply Config.default store (.idx [1] [2] (some 3) false) = .ok (.index [] 4) := by
  rfl

example : reply Config.default store (.idx [1] [1] none false) =
    .ok (.index [⟨⟨0, 4⟩, ⟨0, 4⟩, none⟩] 5) := rfl

example : reply Config.default store (.base [4] [2]) = .ok (.bulk []) := rfl

example : reply Config.default store (.idx [4] [3] (some (2 ^ 63)) true) =
    .error .nonStringKey := rfl

example : reply Config.default store (.idx [4] [2] (some (2 ^ 63)) true) =
    .error .invalidMinMatchLen := rfl

example : witness [97, 98] [98, 97] = [98] ∧ witness [98, 97] [97, 98] = [97] := by decide

example : index (align [97, 255, 98] [97, 98]) 0 true =
    [⟨⟨2, 2⟩, ⟨1, 1⟩, some 1⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, some 1⟩] := rfl

private def oneMiB : Config := ⟨⟨1024 * 1024⟩, by unfold Silmaril.Servers.Redis.Data.Limits.Valid; decide⟩

example : checkWorkspace oneMiB 511 511 = .ok () := rfl

example : checkWorkspace oneMiB 511 512 = .error .workspaceExceedsLimit := rfl

example : checkWorkspace oneMiB (2 ^ 32 - 2) 0 = .error .stringTooLong := rfl

example : checkWorkspace oneMiB (2 ^ 32 - 3) (2 ^ 32 - 3) =
    .error .workspaceSizeOverflow := rfl

end Silmaril.Servers.Redis.Data.Lcs
