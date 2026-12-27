//go:build cgo

// void env_stack_call(void* arg, void (*fn)(void*), void* top)
//
// Calls fn(arg) with the stack pointer at top, the end of a slot's stack (slot.c), and returns on
// the caller's stack. top is 16-byte aligned, so at the call into fn the stack is aligned as the
// System V ABI wants (rsp + 8 a multiple of 16 at fn's first instruction). %rbp keeps pointing at
// this function's frame on the caller's stack while fn runs: the frame record fn pushes on the
// slot's stack links back to it, so the frame-pointer chain (and the CFA below, for unwinders and
// profilers) runs from the slot's stack back into the thread's own. No system call, no other
// state: arg goes to fn in %rdi as it came.
	.file	"trampoline_amd64.S"
	.text
	.globl	env_stack_call
	.type	env_stack_call, @function
	.p2align 4
env_stack_call:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	movq	%rdx, %rsp
	call	*%rsi
	movq	%rbp, %rsp
	popq	%rbp
	.cfi_def_cfa %rsp, 8
	ret
	.cfi_endproc
	.globl	env_stack_call_end
env_stack_call_end:
	.size	env_stack_call, env_stack_call_end - env_stack_call

	.section .note.GNU-stack,"",@progbits
