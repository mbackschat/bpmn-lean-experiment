/*
 * A stand-in for the disk under the log of PostgreSQL, loaded before the C library (LD_PRELOAD): each fdatasync ends at a time that a file says, in
 * microseconds from its beginning. The log lies in memory, where nothing has to be flushed, so that time is all that the program waits. It waits without a
 * processor, as for a disk. PostgreSQL flushes its log by this call and its tables by another one (fsync), which goes to the real disk.
 * It uses no function newer than the C library of the image, which would not load it.
 */
#include <fcntl.h>
#include <time.h>
#include <unistd.h>

int fdatasync(int fd) {
  struct timespec until;
  char text[16];
  long micros = 0;
  int i, n, file;
  (void)fd;
  clock_gettime(CLOCK_MONOTONIC, &until);
  file = open("/pace/flush", O_RDONLY);
  n = file < 0 ? 0 : (int)read(file, text, sizeof text);
  if (file >= 0) close(file);
  for (i = 0; i < n && text[i] >= '0' && text[i] <= '9'; i++) micros = micros * 10 + (text[i] - '0');
  until.tv_nsec += micros * 1000;
  until.tv_sec += until.tv_nsec / 1000000000L;
  until.tv_nsec %= 1000000000L;
  while (clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, &until, 0) == 4) {}
  return 0;
}
