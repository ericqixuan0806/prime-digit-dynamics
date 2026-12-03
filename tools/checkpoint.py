"""Create an immutable local research ZIP from a public commit and the private paper tree."""
import argparse
from hashlib import sha256
import io
import json
from pathlib import Path, PurePosixPath
import subprocess
import tempfile
import zipfile


def digest(blob):
    return sha256(blob).hexdigest()


def verify(path):
    with zipfile.ZipFile(path) as archive:
        names = archive.namelist()
        if len(names) != len(set(names)) or archive.testzip() is not None:
            raise ValueError('damaged archive or duplicate names')
        hashes = json.loads(archive.read('CHECKSUMS.json'))
        if set(hashes) != set(names)-{'CHECKSUMS.json'}:
            raise ValueError('checksum manifest differs from archive')
        for name, expected in hashes.items():
            p = PurePosixPath(name)
            if p.is_absolute() or '..' in p.parts or digest(archive.read(name)) != expected:
                raise ValueError(f'invalid member {name}')
        metadata = json.loads(archive.read('CHECKPOINT.json'))
        if not archive.read('paper/main.pdf').startswith(b'%PDF-'):
            raise ValueError('paper PDF is missing or unreadable')
        for name in ('paper/main.tex', 'STATUS.md', 'OBLIGATIONS.md', 'PrimeDynamics.lean'):
            if name not in hashes:
                raise ValueError(f'missing required member {name}')
    return metadata, len(hashes)


def create(repo, target, originals):
    repo = repo.resolve()
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=repo, text=True).strip()
    tracked = subprocess.check_output(['git', 'archive', '--format=zip', commit], cwd=repo)
    with zipfile.ZipFile(io.BytesIO(tracked)) as public:
        files = {n: public.read(n) for n in public.namelist() if not n.endswith('/')}
    if any(n.startswith('paper/') or n == 'RESEARCH_MISSION.md' for n in files):
        raise ValueError('private paper or charter is tracked in the public source')
    private = repo/'paper'
    for p in sorted(private.rglob('*')):
        if p.is_file() and p.suffix.lower() in {'.tex', '.pdf', '.bib', '.md', '.json', '.sty', '.cls'}:
            if p.is_symlink() or not p.resolve().is_relative_to(private.resolve()):
                raise ValueError(f'paper symlink {p}')
            files[p.relative_to(repo).as_posix()] = p.read_bytes()
    mission = repo/'RESEARCH_MISSION.md'
    if mission.is_file():
        files[mission.name] = mission.read_bytes()
    for f in originals:
        name = 'original/'+f.name
        if name in files:
            raise ValueError(f'duplicate original name {f.name}')
        files[name] = f.read_bytes()
    if 'paper/main.tex' not in files or 'paper/main.pdf' not in files:
        raise ValueError('compile the paper before checkpointing')
    metadata = {'public_commit': commit, 'mission_text_present': mission.is_file(),
                'original_files': sorted(n for n in files if n.startswith('original/'))}
    files['CHECKPOINT.json'] = (json.dumps(metadata, ensure_ascii=False, indent=2)+'\n').encode()
    files['CHECKSUMS.json'] = (json.dumps({n: digest(data) for n, data in sorted(files.items())},
                                         ensure_ascii=False, indent=2)+'\n').encode()
    target = target.resolve()
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent) as temp:
        stage = Path(temp)/'checkpoint.zip'
        with zipfile.ZipFile(stage, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=6) as out:
            for name, data in sorted(files.items()):
                info = zipfile.ZipInfo(name, (2000, 1, 1, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                out.writestr(info, data)
        verify(stage)
        try:
            target.hardlink_to(stage)
        except FileExistsError:
            if digest(target.read_bytes()) != digest(stage.read_bytes()):
                raise FileExistsError(f'preserving earlier checkpoint {target}') from None
    return verify(target)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--create', type=Path, metavar='PUBLIC_REPO')
    parser.add_argument('--original', type=Path, action='append', default=[])
    args = parser.parse_args()
    if args.original and not args.create:
        parser.error('--original is only used when creating a checkpoint')
    metadata, count = create(args.create, args.archive, args.original) if args.create else verify(args.archive)
    print(json.dumps({'public_commit': metadata['public_commit'], 'verified_members': count,
                      'archive_sha256': digest(args.archive.read_bytes())}, indent=2))
