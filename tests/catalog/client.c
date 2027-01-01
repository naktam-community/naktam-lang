#include <png.h>
#include <zlib.h>
#include <vorbis/vorbisenc.h>
#include <vorbis/vorbisfile.h>
int main(void) {
    if (PNG_ZLIB_VERNUM != ZLIB_VERNUM || png_access_version_number() != PNG_LIBPNG_VER) return 1;
    vorbis_info info;
    vorbis_info_init(&info);
    if (vorbis_encode_init_vbr(&info, 2, 44100, 0.4f)) return 2;
    vorbis_info_clear(&info);
    OggVorbis_File file;
    return ov_fopen("nonexistent.ogg", &file) == 0;
}
