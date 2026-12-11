module

public import Silmaril.X86.Intrinsics.SHA.Defs
import Silmaril.X86.Datatype.Packed.Thms
import Silmaril.Proofs.X86.Intrinsics.SHA.Projection

public section

namespace Silmaril.X86.Intrinsics.SHA

open Silmaril.Crypto

@[simp] theorem read_write32 (x : Xmm) : read32 (write32 x) = x := by
  funext i
  simp [read32, write32]

@[simp] theorem read_write64 (x : Ymm) : read64 (write64 x) = x := by
  funext i
  simp [read64, write64]

@[simp] theorem write_read32 (x : BitVec 128) : write32 (read32 x) = x :=
  dwords.pack_get x

@[simp] theorem write_read64 (x : BitVec 256) : write64 (read64 x) = x :=
  qwords.pack_get x

/-- The missing E after four rounds depends only on the original A. -/
theorem nexte_projection (t : Nat) (s : SHA1.State) (w next : Xmm) :
    sha1nexte (abcd s) next = withE next (fourRounds t s w).2.2.2.2 := by
  rcases s with ⟨a,b,c,d,e⟩; rfl

theorem imm_frame (x we : Xmm) (i j : UInt8) (h : i.toNat % 4 = j.toNat % 4) :
    sha1rnds4 x we i = sha1rnds4 x we j := by simp only [sha1rnds4, h]

theorem wk_frame (dst src x y : Xmm) (h : x 0 = y 0) (g : x 1 = y 1) :
    sha256rnds2 dst src x = sha256rnds2 dst src y := by simp only [sha256rnds2, h, g]

theorem sha1msg1_frame (a x y : Xmm) (h : x 2 = y 2) (g : x 3 = y 3) :
    sha1msg1 a x = sha1msg1 a y := by simp only [sha1msg1, h, g]

theorem sha1msg2_frame (a x y : Xmm) (h : x 0 = y 0) (g : x 1 = y 1) (k : x 2 = y 2) :
    sha1msg2 a x = sha1msg2 a y := by simp only [sha1msg2, h, g, k]

theorem sha256msg1_frame (a x y : Xmm) (h : x 0 = y 0) :
    sha256msg1 a x = sha256msg1 a y := by simp only [sha256msg1, h]

theorem vsha512msg1_frame (a : Ymm) (x y : QPair) (h : x 0 = y 0) :
    vsha512msg1 a x = vsha512msg1 a y := by simp only [vsha512msg1, h]

/-- Applies to both SHA-2 widths. -/
theorem msg2_frame {α : Type} [Add α] (s1 : α → α) (a x y : Fin 4 → α)
    (h : x 2 = y 2) (g : x 3 = y 3) : msg2 s1 a x = msg2 s1 a y := by
  simp only [msg2, h, g]

theorem schedule1_spec (a b c d : Xmm) :
    let rev := lowFirst d ++ lowFirst c ++ lowFirst b ++ lowFirst a
    lowFirst (schedule1 a b c d) ++ rev = SHA1.expand 4 rev :=
  Proofs.X86.Intrinsics.SHA.schedule1_spec a b c d

theorem schedule256_spec (a b c d : Xmm) :
    let rev := highFirst d ++ highFirst c ++ highFirst b ++ highFirst a
    highFirst (schedule256 a b c d) ++ rev = SHA256.expandSchedule 4 rev :=
  Proofs.X86.Intrinsics.SHA.schedule256_spec a b c d

theorem schedule512_spec (a b c d : Ymm) :
    let rev := highFirst d ++ highFirst c ++ highFirst b ++ highFirst a
    highFirst (schedule512 a b c d) ++ rev = extend512 rev :=
  Proofs.X86.Intrinsics.SHA.schedule512_spec a b c d

theorem sha1_projection (s : SHA1.State) (w : Xmm) (imm : UInt8) :
    sha1rnds4 (abcd s) (withE w s.2.2.2.2) imm =
      abcd (fourRounds (20 * (imm.toNat % 4)) s w) :=
  Proofs.X86.Intrinsics.SHA.sha1_projection s w imm

/-- Any four consecutive FIPS rounds wholly inside the selected group. -/
theorem sha1_projection_at (s : SHA1.State) (w : Xmm) (imm : UInt8) (t : Nat)
    (group : t / 20 = imm.toNat % 4) (fits : t % 20 ≤ 16) :
    sha1rnds4 (abcd s) (withE w s.2.2.2.2) imm = abcd (fourRounds t s w) :=
  Proofs.X86.Intrinsics.SHA.sha1_projection_at s w imm t group fits

theorem join_split {α : Type} (s : Working α) : joinState (cdgh s) (abef s) = s :=
  Proofs.X86.Intrinsics.SHA.join_split s

theorem sha256_projection (s : SHA256.State) (wk : Xmm) (k l w v : UInt32)
    (h0 : wk 0 = k+w) (h1 : wk 1 = l+v) :
    let out := SHA256.roundStep (SHA256.roundStep s (k,w)) (l,v)
    sha256rnds2 (cdgh s) (abef s) wk = abef out ∧ abef s = cdgh out :=
  Proofs.X86.Intrinsics.SHA.sha256_projection s wk k l w v h0 h1

theorem sha512_projection (s : Working UInt64) (wk : QPair) (k l w v : UInt64)
    (h0 : wk 0 = k+w) (h1 : wk 1 = l+v) :
    let out := round512 (round512 s k w) l v
    vsha512rnds2 (cdgh s) (abef s) wk = abef out ∧ abef s = cdgh out :=
  Proofs.X86.Intrinsics.SHA.sha512_projection s wk k l w v h0 h1

end Silmaril.X86.Intrinsics.SHA
