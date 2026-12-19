// Litmus add-imm-sp-vs-zr-shifted: in the first source operand of ADD (shifted register)
// register 31 is the zero register. The test starts with SP = 0x0000FFFFFFFFFFF0 and X1 = 5
// (Silmaril.Machine.AArch64.Litmus.Defs): X0 becomes 0 + 5 = 5, where the stack pointer would
// give 0x0000FFFFFFFFFFF5. One instruction, ADD (shifted register), Arm ARM DDI 0487 M.d,
// C6.2.6; register 31, C1.2.6.1.
	add	x0, xzr, x1
