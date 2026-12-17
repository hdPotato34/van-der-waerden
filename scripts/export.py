"""Export each edition as a deterministic, self-contained TeX archive."""
from argparse import ArgumentParser
from gzip import GzipFile
from io import BytesIO
from pathlib import Path
import re
import tarfile

PROJECT = Path(__file__).resolve().parents[1]
PAPERS = PROJECT / "papers"
EDITIONS = {
    "bounds": PAPERS,
    "upper": PAPERS / "upper",
    "lower": PAPERS / "lower",
}


def manuscript(edition):
    folder = EDITIONS[edition]
    raw = (folder / "main.tex").read_text(encoding="utf-8")
    # All inputs are local to the directory of the entry point and one level deep.
    def expand(match):
        path = folder / (match[1] + ".tex")
        return path.read_text(encoding="utf-8").rstrip()

    raw = re.sub(r"(?m)^\\input\{([a-z/]+)\}$", expand, raw)
    if r"\input{" in raw:
        raise ValueError("Unexpected nested input")

    def select(match):
        yes, _, no = match[1].partition(r"\else")
        return (yes if edition == "bounds" else no).strip()

    # These short editorial conditionals have no nested TeX tests.
    raw = re.sub(r"\\ifdefined\\Combined(.*?)\\fi\b", select, raw, flags=re.S)
    raw = raw.replace("\\newcommand{\\Combined}{}\n", "")
    if r"\Combined" in raw:
        raise ValueError("Unresolved edition marker")
    labels = re.findall(r"\\label\{([^}]+)\}", raw)
    refs = set(re.findall(r"\\(?:eqref|pageref|ref)\{([^}]+)\}", raw))
    cites = {key for group in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", raw)
             for key in group.split(",")}
    items = re.findall(r"\\bibitem\{([^}]+)\}", raw)
    if len(set(labels)) != len(labels) or refs - set(labels):
        raise ValueError(f"Repeated or missing labels. Missing: {refs - set(labels)}")
    if len(set(items)) != len(items) or cites != set(items):
        raise ValueError(f"Bibliography mismatch: {cites ^ set(items)}")
    return (re.sub(r"\n{3,}", "\n\n", raw).strip() + "\n").encode("utf-8")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("destination", nargs="?", type=Path, default=PROJECT / "dist")
    destination = parser.parse_args().destination
    destination.mkdir(exist_ok=True, parents=True)
    for edition in EDITIONS:
        data = manuscript(edition)
        target = destination / f"van-der-waerden-{edition}.tar.gz"
        with target.open("wb") as f, GzipFile(filename="", fileobj=f, mode="wb", compresslevel=9, mtime=0) as z:
            with tarfile.open(fileobj=z, mode="w", format=tarfile.USTAR_FORMAT) as tar:
                info = tarfile.TarInfo("main.tex")
                info.mtime = 1797465600  # 2026-12-17 UTC, representable on FAT volumes
                info.size = len(data)
                tar.addfile(info, BytesIO(data))
        print(target)


if __name__ == "__main__":
    main()
