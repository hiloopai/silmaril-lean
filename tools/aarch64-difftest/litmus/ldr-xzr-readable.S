// Litmus ldr-xzr-readable: the control of ldr-xzr-fault. The same instruction with X0 = 0x2000
// and the eight bytes there readable (Silmaril.Machine.AArch64.Litmus.Defs): it retires, and
// only the PC changes; the loaded value goes nowhere. One instruction, LDR (immediate), Arm ARM
// DDI 0487 M.d, C6.2.216.
	ldr	xzr, [x0]
