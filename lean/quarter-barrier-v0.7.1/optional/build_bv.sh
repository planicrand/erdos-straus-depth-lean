#!/usr/bin/env bash
# Port only the dependency closure of ErdosStraus.MaximalBV.
# Uses the checked-out QB mathlib; never runs upstream build scripts.
# Upstream: https://github.com/sushaan-k/erdos-straus-lean (Apache-2.0).
# The accompanying patch changes only the Lean compatibility and proof layout.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
revision=f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660
upstream="$(cd "${1:?pass the pinned sushaan-k/erdos-straus-lean checkout path}" && pwd)"
cd "$root"
[[ "$(git -C "$upstream" rev-parse HEAD)" == "$revision" ]] || {
  echo "Expected sushaan-k/erdos-straus-lean at $revision" >&2; exit 1; }
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
git -C "$upstream" archive "$revision" ErdosStraus LICENSE | tar -xf - -C "$tmp"
(cd "$tmp" && git apply "$root/optional/bv-lean-4.36.patch")
out="$root/.lake/bv-4.36"
mkdir -p "$out"
base_path="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$out:$base_path"
export LEAN_NUM_THREADS=1
python3 - "$tmp" "$out" <<'PY'
import concurrent.futures as cf
import os, re, subprocess, sys
from pathlib import Path
src, out = map(Path,sys.argv[1:])
def lean(m): return src/(m.replace('.','/')+'.lean')
def olean(m): return out/(m.replace('.','/')+'.olean')
graph={}
def visit(m):
    if m in graph: return
    graph[m]=re.findall(r'^(?:public )?import (ErdosStraus[.A-Za-z_0-9]+)', lean(m).read_text(), re.M)
    for dep in graph[m]: visit(dep)
visit('ErdosStraus.MaximalBV')
if len(graph) != 43: raise SystemExit('Unexpected dependency closure')
def check(m):
    dst=olean(m)
    dst.parent.mkdir(parents=True,exist_ok=True)
    print('Checking '+m, flush=True)
    subprocess.run(['lean','-j1','-T','300000','--root='+str(src),'-o',dst,lean(m)], check=True)
done, busy = set(), {}
with cf.ThreadPoolExecutor(max_workers=int(os.environ.get('BV_JOBS','2'))) as pool:
    while len(done)<len(graph):
        for m, deps in graph.items():
            if m not in done and m not in busy.values() and all(d in done for d in deps):
                busy[pool.submit(check,m)] = m
        if not busy: raise SystemExit('Cyclic BV graph')
        for f in cf.wait(busy,return_when=cf.FIRST_COMPLETED)[0]:
            f.result()
            done.add(busy.pop(f))
PY
cat >"$tmp/BVAudit.lean" <<'LEAN'
import ErdosStraus.MaximalBV
import Lean.Util.CollectAxioms
open ErdosStraus.Estimates
example : BombieriVinogradovMaximalForm := standard_bombieri_vinogradov_maximal_form
#print axioms standard_bombieri_vinogradov_maximal_form
open Lean in
run_cmd do
  let n := ``standard_bombieri_vinogradov_maximal_form
  for ax in (← Lean.collectAxioms n) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unapproved axiom {ax} in {n}"
LEAN
lean -j1 "$tmp/BVAudit.lean"
