"""Thin, unverified I/O adapter to the existing Lean CLI; no simulator fallback."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

PROJECT = Path(os.environ.get('EGWALKER_DIR', Path(__file__).resolve().parent.parent / 'EgWalker')).expanduser().resolve()
BINARY = Path(os.environ.get('EGWALKER_BINARY', PROJECT / '.lake/build/bin/egwalker-validate')).expanduser().resolve()


def merge(events):
    if not BINARY.is_file():
        raise RuntimeError('Lean executable missing. Run lake build egwalker-validate in EgWalker.')
    with tempfile.TemporaryDirectory(prefix='egwalker-live-') as folder:
        source = Path(folder) / 'events.json'
        output = Path(folder) / 'document.txt'
        source.write_text(json.dumps({'format': 'egwalker-lean-v1', 'events': list(events)}, ensure_ascii=False), encoding='utf-8')
        try:
            proc = subprocess.run([str(BINARY), 'fast', str(source), str(output)], capture_output=True, timeout=15, check=False)
        except subprocess.TimeoutExpired as exc:
            raise RuntimeError('Lean merge timed out. Your unsent edits remain in your editor.') from exc
        if proc.returncode or not output.exists():
            raise RuntimeError('Lean rejected the event graph. No edit was committed.')
        # read_bytes avoids Python translating CR/LF in a document.
        return output.read_bytes().decode('utf-8')
