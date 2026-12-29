#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

lake --no-cache build GradientFlowBlowup5D RegistryChallenge RegistrySolution
lake --no-cache comparator --config=comparator.json
echo 'PASS Comparator and kernel replay.'
