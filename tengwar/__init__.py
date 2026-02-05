"""
TENGWAR - The AI-Native Programming Language

Built from first principles for machine intelligence.
Zero ambiguity. Maximum semantic density. Proof-carrying types.
"""

__version__ = "0.1.0"
__author__ = "TENGWAR Project"

from .lexer import tokenize
from .parser import parse
from .interpreter import Interpreter
from .repl import repl, run_file
from .errors import TengwarError, LexError, ParseError, RuntimeError_, ProofError
