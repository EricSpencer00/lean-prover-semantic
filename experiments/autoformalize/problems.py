"""problems.txt -> list of dicts. Fields: variable names | informal text | reference."""
from pathlib import Path


def load():
    out = []
    for i, line in enumerate(Path(__file__).with_name("problems.txt").read_text().splitlines()):
        names, rest = line.split("|", 1)
        informal, ref = rest.rsplit("|", 1)
        out.append({"id": f"p{i:02d}", "names": names.split(), "informal": informal, "ref": ref})
    return out
