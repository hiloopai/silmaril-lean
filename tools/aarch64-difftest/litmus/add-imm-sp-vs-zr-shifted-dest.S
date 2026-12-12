// Litmus add-imm-sp-vs-zr-shifted-dest: in the destination of ADD (shifted register) register
// 31 is the zero register, and the write is discarded. The test starts with
// SP = 0x0000FFFFFFFFFFF0, X0 = 0x7FF0 and X1 = 0x10 (Silmaril.Machine.AArch64.Litmus.Defs):
// only the PC changes, where a write to the stack pointer would give SP = 0x8000. One
// instruction, ADD (shifted register), Arm ARM DDI 0487 M.d, C6.2.6; register 31, C1.2.6.1.
	add	xzr, x0, x1
