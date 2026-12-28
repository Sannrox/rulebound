# shellcheck shell=sh
# Sourced by scripts that need a tool of one exact version.
#
# pinned_tool NAME URL SHA256, with the project root in $root
#   Prints the directory the archive at URL is unpacked in. It is downloaded once, into
#   target/tools, and refused when its checksum differs. The directory appears only when it is
#   whole, so two runs at once do not disturb each other.
pinned_tool() {
  name=$1 url=$2 sum=$3
  # shellcheck disable=SC2154 # Set by the script that sources this.
  # The checksum is in the path, so a new pin is a new directory.
  tool="$root/target/tools/$name-$(printf %.12s "$sum")"
  if [ ! -d "$tool" ]; then
    mkdir -p "$root/target/tools" || return 1
    part=$(mktemp -d "$root/target/tools/part.XXXXXX") || return 1
    archive="$part/${url##*/}"
    curl -fsSL --proto '=https' --retry 3 -o "$archive" "$url" || { rm -rf "$part"; return 1; }
    if command -v sha256sum >/dev/null; then
      got=$(sha256sum "$archive")
    else
      got=$(shasum -a 256 "$archive")
    fi
    if [ "${got%% *}" != "$sum" ]; then
      echo "$name: checksum of $url is ${got%% *}, expected $sum" >&2
      rm -rf "$part"
      return 1
    fi
    mkdir "$part/tool" || return 1
    case $archive in
      *.zip) unzip -q "$archive" -d "$part/tool" ;;
      *) tar -xzf "$archive" -C "$part/tool" ;;
    esac || { rm -rf "$part"; return 1; }
    # Another run may have finished first. Its copy has the same checksum.
    [ -d "$tool" ] || mv "$part/tool" "$tool" || return 1
    rm -rf "$part"
  fi
  echo "$tool"
}
