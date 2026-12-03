# Install the warpspec command and its generator, tla-gpu-gen, from GitHub Releases on
# Windows x64.
#
# One-liner (PowerShell):
#   irm https://github.com/praveenperera/warpspec/releases/latest/download/install.ps1 | iex
#
# With options:
#   & ([scriptblock]::Create((irm https://github.com/praveenperera/warpspec/releases/latest/download/install.ps1))) -Tag v0.2.0
#
# Asset names match .github/workflows/release.yml:
#   warpspec-<tag>-x86_64-pc-windows-msvc.zip
#   warpspec-<tag>-x86_64-pc-windows-msvc.sha256
#
# npm ships the same binaries: npx warpspec check Spec.tla, or npm install -g warpspec.
# Linux and macOS use install.sh.

[CmdletBinding()]
param(
    # GitHub repository
    [string]$Git = "praveenperera/warpspec",
    # Release tag (default latest)
    [string]$Tag = "",
    # Install directory (default ~\.local\bin)
    [string]$To = "",
    # Also install the agent skill as <SkillDir>\warpspec, such as ~\.claude\skills
    [string]$SkillDir = "",
    # Where the release assets are, as <ReleaseUrl>/<tag>/<asset>; for testing
    [string]$ReleaseUrl = "",
    [switch]$Help
)

$ErrorActionPreference = "Stop"
# Windows PowerShell's progress bar slows downloads down many times over
$ProgressPreference = "SilentlyContinue"
# Windows PowerShell 5.1 may not offer TLS 1.2, which GitHub requires
if ($PSVersionTable.PSVersion.Major -lt 6) {
    [Net.ServicePointManager]::SecurityProtocol = [Net.ServicePointManager]::SecurityProtocol -bor [Net.SecurityProtocolType]::Tls12
}

$Bin = "warpspec.exe"
$Gen = "tla-gpu-gen.exe"
$Target = "x86_64-pc-windows-msvc"
$FromSource = "cargo install --locked --git https://github.com/$Git warpspec tla-gpu-gen"

function Say([string]$Message) {
    [Console]::Error.WriteLine("install.ps1: $Message")
}

function Fail([string]$Message) {
    throw "install.ps1: ERROR $Message"
}

# copies $From beside $Dest and moves it over $Dest, so a failed copy keeps the old command
function Install-Binary([string]$From, [string]$Dest) {
    $staged = Join-Path (Split-Path -Parent $Dest) (".{0}.{1}" -f (Split-Path -Leaf $Dest), [guid]::NewGuid().ToString("N"))
    try {
        Copy-Item -LiteralPath $From -Destination $staged
        Move-Item -LiteralPath $staged -Destination $Dest -Force
    } catch {
        Remove-Item -LiteralPath $staged -Force -ErrorAction SilentlyContinue
        Fail "failed to install $(Split-Path -Leaf $Dest) to ${Dest}: $($_.Exception.Message) (is warpspec running?)"
    }
}

function Expand-Home([string]$Path) {
    if ($Path -eq "~") { return $HOME }
    if ($Path -match '^~[\\/]') { return Join-Path $HOME $Path.Substring(2) }
    return $Path
}

if ($Help) {
    @"
Install a binary release of the warpspec command and tla-gpu-gen from GitHub on Windows x64.

Usage:
    irm https://github.com/$Git/releases/latest/download/install.ps1 | iex

    install.ps1 [-Git SLUG] [-Tag TAG] [-To DIR] [-SkillDir DIR]

Options:
    -Git SLUG       GitHub repository (default $Git)
    -Tag TAG        Release tag (default latest)
    -To DIR         Install directory (default ~\.local\bin)
    -SkillDir DIR   Also install the agent skill as DIR\warpspec, such as ~\.claude\skills
"@
    return
}

# a 32-bit PowerShell on 64-bit Windows reports x86 and keeps the real architecture here
$arch = if ($env:PROCESSOR_ARCHITEW6432) { $env:PROCESSOR_ARCHITEW6432 } else { $env:PROCESSOR_ARCHITECTURE }
if ($arch -ne "AMD64") {
    Fail "no release binary for Windows on $arch; the Windows release covers x64. Build with: $FromSource"
}

if (-not $To) { $To = Join-Path $HOME ".local\bin" }
$To = [IO.Path]::GetFullPath((Expand-Home $To))

$url = "https://github.com/$Git"
Say "GitHub repository: $url"
if (-not $Tag) {
    try {
        $Tag = (Invoke-RestMethod -UseBasicParsing -Uri "https://api.github.com/repos/$Git/releases/latest").tag_name
    } catch {
        Fail "failed to resolve the latest release of ${Git}: $($_.Exception.Message)"
    }
    if (-not $Tag) { Fail "no GitHub release found for $Git" }
    Say "Tag: latest ($Tag)"
} else {
    Say "Tag: $Tag"
}
Say "Target: $Target"

if (-not $ReleaseUrl) { $ReleaseUrl = "$url/releases/download" }
$base = "warpspec-$Tag-$Target"
$archive = "$base.zip"
$download = "$ReleaseUrl/$Tag/$archive"
Say "Downloading: $download"

$td = Join-Path ([IO.Path]::GetTempPath()) ("warpspec-install-" + [guid]::NewGuid().ToString("N"))
New-Item -ItemType Directory -Path $td | Out-Null
try {
    try {
        Invoke-WebRequest -UseBasicParsing -Uri $download -OutFile (Join-Path $td $archive)
    } catch {
        Fail "failed to download ${download}: $($_.Exception.Message)"
    }
    try {
        Invoke-WebRequest -UseBasicParsing -Uri "$ReleaseUrl/$Tag/$base.sha256" -OutFile (Join-Path $td "$base.sha256")
    } catch {
        Fail "failed to download $base.sha256: $($_.Exception.Message)"
    }

    # sha256sum output, one "<hash>  <file>" line per uploaded asset, "*<file>" in binary mode
    $expected = Get-Content -LiteralPath (Join-Path $td "$base.sha256") |
        ForEach-Object { $f = -split $_; if ($f.Count -ge 2 -and ($f[1] -eq $archive -or $f[1] -eq "*$archive")) { $f[0] } } |
        Select-Object -First 1
    $actual = (Get-FileHash -Algorithm SHA256 -LiteralPath (Join-Path $td $archive)).Hash.ToLowerInvariant()
    if (-not $expected -or $expected.ToLowerInvariant() -ne $actual) {
        Fail "checksum mismatch for ${archive}: expected $(if ($expected) { $expected } else { 'nothing' }), got $actual"
    }

    $extracted = Join-Path $td "archive"
    try {
        Expand-Archive -LiteralPath (Join-Path $td $archive) -DestinationPath $extracted
    } catch {
        Fail "failed to extract ${archive}: $($_.Exception.Message)"
    }
    foreach ($b in @($Bin, $Gen)) {
        if (-not (Test-Path -LiteralPath (Join-Path $extracted $b) -PathType Leaf)) {
            Fail "$archive does not contain $b"
        }
    }

    Say "Installing to: $To"
    New-Item -ItemType Directory -Force -Path $To | Out-Null
    # warpspec finds tla-gpu-gen beside itself, so the generator goes first: a warpspec never
    # sits in $To without one
    Install-Binary (Join-Path $extracted $Gen) (Join-Path $To $Gen)
    Install-Binary (Join-Path $extracted $Bin) (Join-Path $To $Bin)
    Say "installed $Bin and $Gen $Tag to $To"

    if ($SkillDir) {
        $SkillDir = [IO.Path]::GetFullPath((Expand-Home $SkillDir))
        $raw = "https://raw.githubusercontent.com/$Git/$Tag/skills/warpspec"
        $skill = Join-Path $td "skill"
        New-Item -ItemType Directory -Force -Path (Join-Path $skill "examples") | Out-Null
        foreach ($f in @("SKILL.md", "examples/Lock.tla", "examples/Lock.cfg")) {
            try {
                Invoke-WebRequest -UseBasicParsing -Uri "$raw/$f" -OutFile (Join-Path $skill $f)
            } catch {
                Fail "failed to download $raw/${f}: $($_.Exception.Message)"
            }
        }
        New-Item -ItemType Directory -Force -Path $SkillDir | Out-Null
        $installed = Join-Path $SkillDir "warpspec"
        if (Test-Path -LiteralPath $installed) { Remove-Item -LiteralPath $installed -Recurse -Force }
        Copy-Item -LiteralPath $skill -Destination $installed -Recurse
        Say "installed the agent skill to $installed"
    }
} finally {
    Remove-Item -LiteralPath $td -Recurse -Force -ErrorAction SilentlyContinue
}

$run = "warpspec"
$onPath = ($env:PATH -split ";") | Where-Object { $_ -and ($_.TrimEnd("\") -eq $To.TrimEnd("\")) }
if (-not $onPath) {
    Say "warning: $To is not on PATH; add it for new terminals with:"
    Say "  [Environment]::SetEnvironmentVariable('Path', [Environment]::GetEnvironmentVariable('Path', 'User') + ';$To', 'User')"
    $run = Join-Path $To $Bin
}

# every check compiles the spec to native code with cargo and the MSVC linker
if (-not (Get-Command cargo -ErrorAction SilentlyContinue)) {
    Say "warning: cargo not found; warpspec compiles each spec with Rust 1.88 or newer (https://rustup.rs) and the Visual Studio C++ build tools"
}

Say "run: $run check Spec.tla"
