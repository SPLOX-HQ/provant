//go:build cgo

// void env_stack_call(void* arg, void (*fn)(void*), void* top)
//
// Calls fn(arg) with the stack pointer at top, the end of a slot's stack (slot.c), and returns on
// the caller's stack. top is 16-byte aligned, as AAPCS64 wants sp to be at every instruction. x29
// keeps pointing at this function's frame record (x29, x30) on the caller's stack while fn runs:
// the frame record fn stores on the slot's stack links back to it, so the frame-pointer chain (and
// the CFA below, for unwinders and profilers) runs from the slot's stack back into the thread's
// own. No system call, no other state: arg goes to fn in x0 as it came.
	.file	"trampoline_arm64.S"
	.text
	.globl	env_stack_call
	.type	env_stack_call, %function
	.p2align 2
env_stack_call:
	.cfi_startproc
	stp	x29, x30, [sp, #-16]!
	.cfi_def_cfa_offset 16
	.cfi_offset x29, -16
	.cfi_offset x30, -8
	mov	x29, sp
	.cfi_def_cfa x29, 16
	mov	sp, x2
	blr	x1
	mov	sp, x29
	.cfi_def_cfa sp, 16
	ldp	x29, x30, [sp], #16
	.cfi_def_cfa_offset 0
	.cfi_restore x29
	.cfi_restore x30
	ret
	.cfi_endproc
	.globl	env_stack_call_end
env_stack_call_end:
	.size	env_stack_call, env_stack_call_end - env_stack_call

	.section .note.GNU-stack,"",%progbits
