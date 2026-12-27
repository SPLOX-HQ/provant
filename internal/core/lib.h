#include <stddef.h>
#include <stdint.h>

typedef struct {
  char* out;
  size_t out_len;
  char* err;
  size_t err_len;
  int code;
  void* state;
} env_result;

int env_init(void);
void env_thread_init(void);
void env_result_free(env_result* r);
void env_call(const char* cmd, size_t cmd_len, const char* in, size_t in_len, long in_chars, env_result* r);
void env_session_line(const char* line, size_t len, env_result* r);
void env_json_check(const char* text, size_t len, env_result* r);
void env_stream_open(const char* line, size_t len, env_result* r);
void env_stream_step(void* state, const char* line, size_t len, env_result* r);
void env_stream_close(void* state);

// One call into the core: its inputs (C memory) and its answer in r. Run on a slot's stack on the
// calling thread (slot.c, env_slot_run); env_job_run runs it on the thread's own stack, which only
// the cost benchmark and the tests do.
enum {
  ENV_JOB_CALL = 1,
  ENV_JOB_SESSION_LINE,
  ENV_JOB_JSON_CHECK,
  ENV_JOB_STREAM_OPEN,
  ENV_JOB_STREAM_STEP,
  ENV_JOB_STREAM_CLOSE,
  ENV_JOB_SLEEP,  // tests: hold the slot for `chars` microseconds
  ENV_JOB_TOUCH,  // tests: use `chars` bytes of stack, holding the deepest frame `hold` microseconds
  ENV_JOB_PROBE,  // tests: the stack's alignment and frame-pointer chain on a slot (r.out)
};

typedef struct {
  int kind;
  const char* a;  // the command, or the line, or the text
  size_t an;
  const char* b;  // the input of a call
  size_t bn;
  long chars;     // the input's characters (-1: not checked UTF-8), or a test job's amount
  long hold;      // ENV_JOB_TOUCH: microseconds the deepest frame waits
  void* state;    // a stream step's state
  int slot;       // set by env_slot_run: the slot it runs on
  const void* thread_sp;  // set by env_slot_run: an address on the thread's own stack before the switch
  env_result r;
} env_job;

int env_slots_start(int n, long stack_mb, char* err, size_t errlen);
void env_slot_run(int slot, env_job* j);
void env_job_run(env_job* j);
int env_slots(void);
unsigned long long env_slot_released_bytes(void);
unsigned long long env_slot_releases(void);
uintptr_t env_slot_stack_lo(int slot);
uintptr_t env_slot_stack_hi(int slot);
size_t env_slot_stack_resident(int slot);
