"""Measure the abstract and main-text prose of one or more LaTeX manuscripts."""

import argparse
import json
import re
import statistics
from collections import Counter
from pathlib import Path


WORDS = re.compile(r"[^\W\d_]+(?:[-’'][^\W\d_]+)*")
HEADINGS = re.compile(
    r"\\(?:sub)*section\*?(?:\[[^\]]*\])?\s*\{(?:[^{}]|\{[^{}]*\})*\}"
)
REFERENCES = re.compile(
    r"\\(?:label|(?:eq|auto|[cC])?ref|cite\w*)\s*(?:\[[^\]]*\]\s*){0,2}\{[^{}]*\}"
)
DISPLAYS = re.compile(
    r"\\begin\{(?P<env>equation\*?|align\*?|gather\*?|multline\*?|eqnarray\*?)\}"
    r"(?P<body>.*?)\\end\{(?P=env)\}|\\\[(?P<bracket>.*?)\\\]|\$\$(?P<dollar>.*?)\$\$",
    re.DOTALL,
)
CONNECTIVES = ("we", "since", "by", "then", "thus", "hence", "therefore", "because")


def display_punctuation(match):
    """A display can finish the sentence that introduced it."""
    body = next(match[name] for name in ("body", "bracket", "dollar") if match[name] is not None)
    body = re.sub(r"\\end\{[^{}]*\}", "", body).rstrip()
    return f" {body[-1]} " if body and body[-1] in ".?!,;" else " "


def count_prose(tex):
    tex = re.sub(
        r"\\begin\{(keywords|figure\*?|table\*?)\}.*?\\end\{\1\}", " ", tex, flags=re.DOTALL
    )
    tex = REFERENCES.sub(" ", tex)
    tex = DISPLAYS.sub(display_punctuation, tex)
    tex = re.sub(r"(?<!\\)\$(?!\$)(?:\\.|[^$])*?\$|\\\(.*?\\\)", " ", tex, flags=re.DOTALL)
    tex = HEADINGS.sub(" ", tex)
    tex = re.sub(r"\\(?:begin|end)\s*\{[^{}]*\}(?:\[[^\]]*\])?", " ", tex)
    tex = re.sub(r"\\(?:href|url)\{[^{}]*\}", " ", tex)
    tex = re.sub(r"\\['\x60\^\"~=]\{?([A-Za-z])\}?", r"\1", tex)
    tex = re.sub(r"\\[A-Za-z@]+\*?", " ", tex)
    tex = re.sub(r"\bet al\.", "et al", tex, flags=re.IGNORECASE)
    tex = re.sub(r"\b(?:e\.g|i\.e)\.", lambda m: m[0].replace(".", ""), tex, flags=re.IGNORECASE)
    tex = re.sub(r"(?<=\d)\.(?=\d)", " ", tex)
    sentences = []
    for part in re.split(r"[.!?]+", tex):
        words = WORDS.findall(part.lower())
        if words:
            sentences.append(words)
    lengths = [len(sentence) for sentence in sentences]
    frequencies = Counter(word for sentence in sentences for word in sentence)
    return {
        "words": sum(lengths),
        "sentences": len(lengths),
        "mean_words": round(statistics.mean(lengths), 2),
        "median_words": statistics.median(lengths),
        "occurrences": {word: frequencies[word] for word in CONNECTIVES},
    }


def manuscript_counts(source):
    tex = re.sub(r"(?<!\\)%[^\n]*", "", source.read_text())
    _, tex = tex.split(r"\begin{abstract}", 1)
    abstract, body = tex.split(r"\end{abstract}", 1)
    body = re.split(
        r"\\appendix\b|\\section\*\{Acknowledg(?:e)?ments\}|\\bibliograph(?:ystyle|y)\b",
        body, maxsplit=1, flags=re.IGNORECASE,
    )[0]
    body = re.sub(
        r"\\(?:sub)*section\*?\{AI disclosure\}.*?(?=\\(?:sub)*section\*?\{|\Z)",
        "", body, flags=re.DOTALL | re.IGNORECASE,
    )
    return {"abstract": count_prose(abstract), "main_text": count_prose(body)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="+", type=Path, help="LaTeX manuscript, starting with a preamble")
    paths = parser.parse_args().source
    print(json.dumps({str(path): manuscript_counts(path) for path in paths}, indent=2))
