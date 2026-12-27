package core

// Test hooks of the exec session.

// SessionHook sets a function every line written to an exec core's `app session` process is
// passed to, with the process's generation and the line it answered ("" when it ended).
func (c *Core) SessionHook(f func(gen int64, line []byte, answer string)) {
	b := c.b.(*execBackend)
	b.sess.mu.Lock()
	b.sess.hook = f
	b.sess.mu.Unlock()
}

// SessionPID is the pid of an exec core's `app session` process (0 when none runs) and its
// generation.
func (c *Core) SessionPID() (int, int64) {
	b := c.b.(*execBackend)
	b.sess.mu.Lock()
	defer b.sess.mu.Unlock()
	if b.sess.cmd == nil {
		return 0, b.sess.gen
	}
	return b.sess.cmd.Process.Pid, b.sess.gen
}
