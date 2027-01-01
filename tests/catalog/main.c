#include <ogg/ogg.h>
#include <xxhash.h>
#include <libdeflate.h>
#ifndef XXH_EXPORT
#error Missing xxHash interface definitions
#endif
int main(void) {
    ogg_sync_state state;
    struct libdeflate_compressor *c = libdeflate_alloc_compressor(6);
    if (!c) return 1;
    libdeflate_free_compressor(c);
    return XXH_versionNumber() != XXH_VERSION_NUMBER || ogg_sync_init(&state) || ogg_sync_clear(&state);
}
