#!/bin/sh
set -eu

mkdir -p logs

echo "Running primary verification (verify_all.py)..."
python3 verify_all.py > logs/verify_all.log 2>&1
cat logs/verify_all.log

echo ""
echo "Running independent verification (verify_independent.py)..."
python3 verify_independent.py > logs/verify_independent.log 2>&1
cat logs/verify_independent.log

echo ""
echo "All checks finished cleanly."
