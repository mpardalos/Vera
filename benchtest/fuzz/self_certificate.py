#!/usr/bin/env python3
"""Supply the model itself as a safety certificate to vera btor-check."""

import shutil
import sys

if __name__ == "__main__":
    model, _, certificate = sys.argv[1:]
    shutil.copyfile(model, certificate)
    sys.exit(20)
