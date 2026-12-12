// Litmus subs-carry-polarity: after a subtraction the carry flag is 1 when there was no
// borrow. The test starts with W1 = 5 and W2 = 3 (Silmaril.Machine.AArch64.Litmus.Defs):
// 5 - 3 = 2 does not borrow, so C = 1, where x86 would clear its carry flag. The flags are
// those of AddWithCarry(W1, NOT W2, 1). One instruction, SUBS (shifted register), Arm ARM
// DDI 0487 M.d, C6.2.465.
	subs	w0, w1, w2
