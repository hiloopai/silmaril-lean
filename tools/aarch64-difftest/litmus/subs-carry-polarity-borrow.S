// Litmus subs-carry-polarity-borrow: after a subtraction the carry flag is 0 when there was
// a borrow. The test starts with W1 = 3 and W2 = 5 (Silmaril.Machine.AArch64.Litmus.Defs):
// 3 - 5 borrows, so C = 0, where x86 would set its carry flag. The same instruction as in
// subs-carry-polarity, on the operands exchanged. One instruction, SUBS (shifted register),
// Arm ARM DDI 0487 M.d, C6.2.465.
	subs	w0, w1, w2
