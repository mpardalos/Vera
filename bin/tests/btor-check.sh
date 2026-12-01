#!/usr/bin/env bash
# Run from the repository root after dune build. Requires rIC3 and z3.
set -eu
vera=${VERA:-_build/default/bin/main.exe}
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT

expect_exit() {
    local expected=$1 actual=0
    shift
    "$@" || actual=$?
    if [[ $actual != "$expected" ]]; then
        echo "expected exit $expected, got $actual: $*" >&2
        exit 1
    fi
}

cat > "$dir/unsafe.btor2" <<'MODEL'
1 sort bitvec 1
2 one 1
3 bad 2
MODEL
expect_exit 10 "$vera" btor-check "$dir/unsafe.btor2" --model-checker rIC3 \
    --solver z3 --output-dir "$dir/unsafe"
test -s "$dir/unsafe/counterexample.btorw"

# Replay the original as the certificate. A sort alone is vacuously safe.
# The cerbtora example is safe initially, but its property is not inductive.
cat > "$dir/replay" <<'CHECKER'
#!/bin/sh
cp "$1" "$3" || exit 2
exit 20
CHECKER
chmod +x "$dir/replay"
echo '1 sort bitvec 1' > "$dir/empty.btor2"
expect_exit 0 "$vera" btor-check "$dir/empty.btor2" --model-checker "$dir/replay" \
    --solver z3 --output-dir "$dir/verified"
for name in certificate-basecase certificate-induction refinement-properties refinement-reset refinement-transition; do
    test "$(cat "$dir/verified/$name.stdout")" = unsat
done

expect_exit 1 "$vera" btor-check samples/btor/cerbtora_example/model.btor2 \
    --model-checker "$dir/replay" --solver z3 --output-dir "$dir/rejected"
test "$(cat "$dir/rejected/certificate-basecase.stdout")" = unsat
test -s "$dir/rejected/certificate-induction.model"
