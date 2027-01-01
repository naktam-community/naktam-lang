#!/usr/bin/env bash
# Run only in the temporary consumer directory created by cargo xtask.
set -euo pipefail
fixtures=$(dirname "$0")
for binary in "$patchelf/bin/patchelf" "$hello/bin/hello" "$ed/bin/ed" "$gnused/bin/sed" \
    "$gnum4/bin/m4" "$tree/bin/tree" "$which/bin/which" "$lzip/bin/lzip" "$xxhash/bin/xxhsum"; do
    "$binary" --version >/dev/null
done
"$libdeflate/bin/libdeflate-gzip" -V
[[ $(LC_ALL=C "$hello/bin/hello") == 'Hello, world!' ]]
manual() { gzip -dc "$1" | grep -F '.SH SYNOPSIS' >/dev/null; }
translations() {
    local root=$1 domain=$2 count=$3 catalog
    local catalogs=("$root"/share/locale/*/LC_MESSAGES/"$domain.mo")
    [[ ${#catalogs[@]} == "$count" ]]
    for catalog in "${catalogs[@]}"; do msgunfmt "$catalog" >/dev/null; done
    grep -aFq "$root/share/locale" "$root/bin/$domain"
    [[ -s $root/share/info/$domain.info ]]
    manual "$root/share/man/man1/$domain.1.gz"
}
translations "$hello" hello 46
translations "$gnused" sed 42
translations "$gnum4" m4 27
[[ -s $gnum4/share/info/m4.info-1 && -s $gnum4/share/info/m4.info-2 ]]
LC_ALL=C.UTF-8 "$gnused/bin/sed" -E 's/(.)/\U\1/g' <<<'éà' | cmp - <(echo 'ÉÀ')
"$gnum4/bin/m4" <<<'esyscmd(printf hello) eval(6*7)' | cmp - <(echo 'hello 42')
for binary in "$bzip2/bin/bzip2" "$patchelf/bin/patchelf" "$hello/bin/hello" "$gnused/bin/sed" \
    "$gnum4/bin/m4" "$tree/bin/tree" "$which/bin/which" "$lzip/bin/lzip" "$ed/bin/ed" \
    "$zlib/lib/libz.so" "$libogg/lib/libogg.so" "$libpng/lib/libpng16.so" "$libpng"/bin/{pngfix,png-fix-itxt} \
    "$libvorbis"/lib/libvorbis{,enc,file}.so "$xxhash/bin/xxhsum" "$libdeflate/bin/libdeflate-gzip"; do
    elf=$(readelf -l -d "$binary")
    [[ $elf == *GNU_RELRO* && $elf == *BIND_NOW* ]]
done
# Check both directions with independent compression tools.
for ((i=0; i<8192; ++i)); do printf 'naktam\0bzip2 test\n'; done >payload
"$bzip2/bin/bzip2" -c <payload | bzip2 -dc | cmp - payload
bzip2 -c <payload | "$bzip2/bin/bzip2" -dc | cmp - payload
elf=$patchelf/bin/patchelf
"$elf" --set-rpath /unused --output hello "$hello/bin/hello"
[[ $("$elf" --print-rpath hello) == /unused ]]
"$elf" --shrink-rpath hello
[[ -z $("$elf" --print-rpath hello) ]]
printf 'naktam\0lzip test\n' >payload
"$lzip/bin/lzip" -c <payload | "$lzip/bin/lzip" -dc | cmp - payload
printf 'a\nhello\n.\n1p\nQ\n' | "$ed/bin/ed" -s | cmp - <(echo hello)
[[ $(readlink "$ed/share/man/man1/red.1.gz") == ed.1.gz ]]
"$ed/bin/red" --version
mkdir 'first match' not-executable last
touch 'first match/probe' not-executable/probe last/probe
chmod 755 'first match/probe' last/probe
PATH="$PWD/first match:$PWD/not-executable:$PWD/last" "$which/bin/which" --all probe | \
    cmp - <(printf '%s\n' "$PWD/first match/probe" "$PWD/last/probe")
for name in which lzip ed; do
    [[ -f ${!name}/share/info/$name.info && -f ${!name}/share/man/man1/$name.1.gz ]]
done
manual "$tree/share/man/man1/tree.1.gz"
[[ ! -e $libogg/lib/libogg.a && $libogg/lib/libogg.so.0 -ef $libogg/lib/libogg.so ]]
grep -Fxq "prefix=$libogg" "$libogg/lib/pkgconfig/ogg.pc"
for file in index.html libogg/index.html rfc3533.txt; do [[ -f $libogg/share/doc/ogg/html/$file ]]; done
check_library() {
    local root=$1 stem=$2 soname=$3 dep=$4 pc=$5
    local metadata=$root/lib/pkgconfig/$pc.pc archive=$root/lib/lib$stem.la
    local elf
    elf=$(readelf -d "$root/lib/lib$stem.so")
    [[ $elf == *"[lib$stem.so.$soname]"* && $elf == *"$dep/lib"* ]]
    grep -Fq "prefix=$root" "$metadata"
    grep -Fq -- "-l$stem" "$metadata"
    [[ $(<"$metadata") != *@* ]]
    grep -Fq "dlname='lib$stem.so.$soname'" "$archive"
    grep -Fq "dependency_libs=''" "$archive"
}
check_library "$libpng" png16 16 "$zlib" libpng16
check_library "$libvorbis" vorbis 0 "$libogg" vorbis
check_library "$libvorbis" vorbisenc 2 "$libvorbis" vorbisenc
check_library "$libvorbis" vorbisfile 3 "$libvorbis" vorbisfile
[[ $("$libpng/bin/libpng-config" --prefix) == "$libpng" ]]
readelf -V "$libpng/lib/libpng.so" | grep PNG16_0 >/dev/null
flags=()
for root in "$libpng" "$libvorbis" "$zlib" "$libogg"; do
    flags+=("-I$root/include" "-L$root/lib" "-Wl,-rpath,$root/lib")
done
cc "$fixtures/client.c" -o client "${flags[@]}" -lpng -lvorbisenc -lvorbisfile -lvorbis -lz -logg
./client
if [[ -n ${CMAKE:-} ]]; then
    "$CMAKE" -S "$fixtures" -B build -G Ninja -DPREFIX="$libogg" -DEXPECTED="${libogg##*-libogg-}" \
        -DXXHASH="$xxhash" -DDEFLATE="$libdeflate"
    "$CMAKE" --build build
    build/consumer_static
    build/consumer_shared
fi
[[ $libdeflate/bin/libdeflate-gzip -ef $libdeflate/bin/libdeflate-gunzip ]]
for ((i=0; i<256; ++i)); do printf -v byte "\\%03o" "$i"; printf "%b" "$byte"; done >bytes
for ((i=0; i<32; ++i)); do cat bytes; done >payload
cp payload sample
"$libdeflate/bin/libdeflate-gzip" sample
[[ ! -e sample ]]
gzip -dc sample.gz | cmp - payload
"$libdeflate/bin/libdeflate-gunzip" sample.gz
cmp sample payload
refs=$(nix-store -q --references "$libdeflate")
[[ $refs != *"$zlib"* ]]
version=${zlib##*-zlib-}
for alias in libz.so libz.so.1; do [[ $(readlink "$zlib/lib/$alias") == "libz.so.$version" ]]; done
for file in lib/libz.a include/zlib.h include/zconf.h share/man/man3/zlib.3.gz; do [[ -f $zlib/$file ]]; done
for line in "prefix=$zlib" "Version: $version" 'Libs: -lz'; do grep -Fxq "$line" "$zlib/share/pkgconfig/zlib.pc"; done
for file in "$libpng/lib/libpng.so" "$libogg/lib/libogg.so" "$libvorbis/lib/libvorbis.so" "$zlib/lib/libz.so"; do [[ -f $file ]]; done
grep -Fwq "$zlib" "$libpng/nix-support/propagated-build-inputs"
grep -Fwq "$libogg" "$libvorbis/nix-support/propagated-build-inputs"
