// Litmus add-imm-sp-vs-zr: in the first source operand of ADD (immediate) register 31 is the
// stack pointer. The test starts with SP = 0x0000FFFFFFFFFFF0 and X0 = 0x123456789ABCDEF0
// (Silmaril.Machine.AArch64.Litmus.Defs): X0 becomes SP + 16 = 0x0001000000000000, where the
// zero register would give 0x10. One instruction, ADD (immediate), Arm ARM DDI 0487 M.d,
// C6.2.5; register 31, C1.2.6.1.
	add	x0, sp, #16
