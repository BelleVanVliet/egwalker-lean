#!/usr/bin/env python3
"""Fetch the official C2 trace and reference repository when network is available.

Never substitute a third-party or synthetic dataset for the published trace.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from urllib.request import urlopen

C2_URL = 'https://raw.githubusercontent.com/josephg/egwalker-paper/master/datasets/C2.json'
REF_URL = 'https://github.com/josephg/eg-walker-reference.git'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project-root', type=Path, default=Path('.'))
    args = parser.parse_args()
    root = args.project_root.resolve()
    target = root / 'validation' / 'data' / 'C2.json'
    repo = root / 'validation' / 'third_party' / 'eg-walker-reference'
    target.parent.mkdir(parents=True, exist_ok=True)
    repo.parent.mkdir(parents=True, exist_ok=True)
    try:
        if not target.exists():
            with urlopen(C2_URL, timeout=45) as response:
                raw = response.read()
            obj = json.loads(raw)
            if not isinstance(obj, dict) or 'txns' not in obj:
                raise ValueError('C2 download did not contain an editing trace')
            target.write_bytes(raw)
        if not (repo / '.git').exists():
            subprocess.run(['git', 'clone', '--depth', '1', REF_URL, str(repo)], check=True)
        result = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=repo, check=True, capture_output=True, text=True)
        info = {'C2_url': C2_URL,
                'C2_sha256': hashlib.sha256(target.read_bytes()).hexdigest(),
                'reference_url': REF_URL,
                'reference_commit': result.stdout.strip()}
        report = root / 'validation' / 'data' / 'source_provenance.json'
        report.write_text(json.dumps(info, indent=2) + '\n')
        print(json.dumps(info, indent=2))
        return 0
    except (OSError, ValueError, subprocess.CalledProcessError, Exception) as exc:
        print(f'Could not fetch official source: {exc}', file=sys.stderr)
        print('No substitute data was used. Place the official files at the paths in this script or retry with network access.', file=sys.stderr)
        return 1

if __name__ == '__main__':
    sys.exit(main())
