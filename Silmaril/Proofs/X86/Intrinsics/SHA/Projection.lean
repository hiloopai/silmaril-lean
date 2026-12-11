module

public import Silmaril.X86.Intrinsics.SHA.Defs

public section

namespace Silmaril.Proofs.X86.Intrinsics.SHA

open Silmaril.X86.Intrinsics.SHA Silmaril.Crypto

theorem schedule1_spec (a b c d : Xmm) :
    let rev := lowFirst d ++ lowFirst c ++ lowFirst b ++ lowFirst a
    lowFirst (schedule1 a b c d) ++ rev = SHA1.expand 4 rev := by
  simp [schedule1, sha1msg1, sha1msg2, lowFirst, lanes, SHA1.expand, SHA1.nextWord,
    UInt32.xor_assoc]

theorem schedule256_spec (a b c d : Xmm) :
    let rev := highFirst d ++ highFirst c ++ highFirst b ++ highFirst a
    highFirst (schedule256 a b c d) ++ rev = SHA256.expandSchedule 4 rev := by
  simp [schedule256, alignAdd, sha256msg1, sha256msg2, msg1, msg2, highFirst, lanes,
    SHA256.expandSchedule, SHA256.nextScheduleWord, UInt32.add_assoc]

theorem schedule512_spec (a b c d : Ymm) :
    let rev := highFirst d ++ highFirst c ++ highFirst b ++ highFirst a
    highFirst (schedule512 a b c d) ++ rev = extend512 rev := by
  simp [schedule512, alignAdd, vsha512msg1, vsha512msg2, msg1, msg2, highFirst, lanes,
    extend512, next512, UInt64.add_assoc]

private theorem first (t : Nat) (a b c d e w : UInt32) :
    SHA1.round (a,b,c,d,0) (t,w+e) = SHA1.round (a,b,c,d,e) (t,w) := by
  simp only [SHA1.round, UInt32.add_zero, UInt32.add_assoc]
  ac_rfl

theorem sha1_projection (s : SHA1.State) (w : Xmm) (imm : UInt8) :
    sha1rnds4 (abcd s) (withE w s.2.2.2.2) imm =
      abcd (fourRounds (20 * (imm.toNat % 4)) s w) := by
  rcases s with ⟨a,b,c,d,e⟩
  simp [sha1rnds4, abcd, fourRounds, withE, lanes, first]

private theorem fuse256 (s : SHA256.State) (k w : UInt32) :
    SHA256.roundStep s (k+w,0) = SHA256.roundStep s (k,w) := by
  rcases s with ⟨a,b,c,d,e,f,g,h⟩
  simp only [SHA256.roundStep, SHA256.compressRound, UInt32.add_zero, UInt32.add_assoc]

private theorem fuse512 (s : Working UInt64) (k w : UInt64) :
    round512 s (k+w) 0 = round512 s k w := by
  rcases s with ⟨a,b,c,d,e,f,g,h⟩
  simp only [round512, UInt64.add_zero, UInt64.add_assoc]

private theorem sameGroup (s : SHA1.State) (w : UInt32) (t u : Nat)
    (h : t / 20 = u / 20) : SHA1.round s (t,w) = SHA1.round s (u,w) := by
  have h20 : (t < 20) = (u < 20) := propext (by omega)
  have h40 : (t < 40) = (u < 40) := propext (by omega)
  have h60 : (t < 60) = (u < 60) := propext (by omega)
  rcases s with ⟨a,b,c,d,e⟩
  simp only [SHA1.round, SHA1.f, SHA1.K, h20, h40, h60]

theorem sha1_projection_at (s : SHA1.State) (w : Xmm) (imm : UInt8) (t : Nat)
    (group : t / 20 = imm.toNat % 4) (fits : t % 20 ≤ 16) :
    sha1rnds4 (abcd s) (withE w s.2.2.2.2) imm = abcd (fourRounds t s w) := by
  rw [sha1_projection]
  let u := 20 * (imm.toNat % 4)
  change abcd (fourRounds u s w) = _
  simp only [fourRounds]
  rw [sameGroup _ _ u t (by unfold u; omega),
      sameGroup _ _ (u+1) (t+1) (by unfold u; omega),
      sameGroup _ _ (u+2) (t+2) (by unfold u; omega),
      sameGroup _ _ (u+3) (t+3) (by unfold u; omega)]

theorem join_split {α : Type} (s : Working α) : joinState (cdgh s) (abef s) = s := by
  rcases s with ⟨a,b,c,d,e,f,g,h⟩
  rfl

theorem sha256_projection (s : SHA256.State) (wk : Xmm) (k l w v : UInt32)
    (h0 : wk 0 = k+w) (h1 : wk 1 = l+v) :
    let out := SHA256.roundStep (SHA256.roundStep s (k,w)) (l,v)
    sha256rnds2 (cdgh s) (abef s) wk = abef out ∧ abef s = cdgh out := by
  constructor
  · simp only [sha256rnds2, join_split, h0, h1, fuse256]
  · rcases s with ⟨a,b,c,d,e,f,g,h⟩; rfl

theorem sha512_projection (s : Working UInt64) (wk : QPair) (k l w v : UInt64)
    (h0 : wk 0 = k+w) (h1 : wk 1 = l+v) :
    let out := round512 (round512 s k w) l v
    vsha512rnds2 (cdgh s) (abef s) wk = abef out ∧ abef s = cdgh out := by
  constructor
  · simp only [vsha512rnds2, join_split, h0, h1, fuse512]
  · rcases s with ⟨a,b,c,d,e,f,g,h⟩; rfl

end Silmaril.Proofs.X86.Intrinsics.SHA
