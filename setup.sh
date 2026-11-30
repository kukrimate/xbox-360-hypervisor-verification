#!/bin/sh
# Install the pinned Dafny toolchain into $PCV_TOOLS (default /llm/pcv-tools), outside the repository:
# Dafny 4.11.0, a self-contained .NET build that bundles Z3 4.12.1 (the default, used here) and 4.14.1.
set -e
T=${PCV_TOOLS:-/llm/pcv-tools}
mkdir -p $T/dl $T/dafny-x $T/tmp $T/dotnet-home
cd $T/dl
[ -f dafny.zip ] || curl -sL -o dafny.zip \
  https://github.com/dafny-lang/dafny/releases/download/v4.11.0/dafny-4.11.0-x64-ubuntu-22.04.zip
echo "a46a9ff7cdd720f7955854c78e95df13f4cfe6b80691b05f8654fe19e8267179  dafny.zip" | sha256sum -c
[ -x $T/dafny-x/dafny/dafny ] || (cd $T/dafny-x && unzip -q $T/dl/dafny.zip)
echo ok
