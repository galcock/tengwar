#!/usr/bin/env python3
"""
TENGWAR CLI

Usage:
    tengwar                    Start the REPL
    tengwar <file.tw>          Execute a file
    tengwar --trace <file.tw>  Execute with trace
    tengwar --lex <file.tw>    Show token stream
    tengwar --ast <file.tw>    Show AST
    tengwar --version          Show version
"""
import sys
import os
import json

# Add parent directory to path
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from tengwar import __version__, tokenize, parse, Interpreter, repl, run_file
from tengwar.errors import TengwarError


def print_tokens(source: str):
    """Print the token stream for debugging"""
    tokens = tokenize(source)
    for tok in tokens:
        print(f"  {tok}")


def print_ast(source: str, indent: int = 0):
    """Print the AST for debugging"""
    tokens = tokenize(source)
    ast = parse(tokens)
    _print_node(ast, indent)


def _print_node(node, indent=0):
    prefix = "  " * indent
    name = type(node).__name__
    attrs = {}
    for key, val in node.__dict__.items():
        if key in ('type', 'line', 'col'):
            continue
        if isinstance(val, list):
            attrs[key] = f"[{len(val)} items]"
        elif hasattr(val, '__dict__') and hasattr(val, 'type'):
            attrs[key] = f"<{type(val).__name__}>"
        else:
            attrs[key] = repr(val)

    simple_attrs = {k: v for k, v in attrs.items()
                    if not v.startswith('<') and not v.startswith('[')}
    print(f"{prefix}{name} {simple_attrs if simple_attrs else ''}")

    for key, val in node.__dict__.items():
        if key in ('type', 'line', 'col'):
            continue
        if isinstance(val, list):
            for item in val:
                if hasattr(item, '__dict__') and hasattr(item, 'type'):
                    _print_node(item, indent + 1)
                elif isinstance(item, tuple):
                    for sub in item:
                        if hasattr(sub, '__dict__'):
                            _print_node(sub, indent + 1)
        elif hasattr(val, '__dict__') and hasattr(val, 'type'):
            _print_node(val, indent + 1)


def main():
    args = sys.argv[1:]

    if not args:
        repl()
        return

    if args[0] == '--version':
        print(f"TENGWAR v{__version__}")
        return

    if args[0] == '--help' or args[0] == '-h':
        print(__doc__)
        return

    trace = False
    if '--trace' in args:
        trace = True
        args.remove('--trace')

    if args[0] == '--lex':
        if len(args) < 2:
            print("Usage: tengwar --lex <file.tw>")
            sys.exit(1)
        with open(args[1], 'r', encoding='utf-8') as f:
            print_tokens(f.read())
        return

    if args[0] == '--ast':
        if len(args) < 2:
            print("Usage: tengwar --ast <file.tw>")
            sys.exit(1)
        with open(args[1], 'r', encoding='utf-8') as f:
            print_ast(f.read())
        return

    # Execute file
    path = args[0]
    if not os.path.exists(path):
        print(f"Error: File not found: {path}", file=sys.stderr)
        sys.exit(1)

    result = run_file(path, trace=trace)


if __name__ == '__main__':
    main()
