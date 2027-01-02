#!/usr/bin/env bash
# For one trial alone, on a throwaway runner: puts the guide's text for nginx, with a certificate, people and a secret of its own, where nginx looks for them.
set -euo pipefail
command -v nginx >/dev/null || { echo "READING the runner has no nginx, so its text stays untried"; exit 1; }
echo "READING $(nginx -v 2>&1)"
cd "$GITHUB_WORKSPACE"
node --input-type=module -e '
import { printedBlocks } from "./scripts/backup-guide-commands.ts";
import { guide } from "./scripts/sign-in-guide-check.ts";
process.stdout.write((await printedBlocks(guide, "An example for nginx", "nginx")).join("\n"));' > "$RUNNER_TEMP/process.conf"
openssl rand -hex 32 > "$RUNNER_TEMP/gateway-secret"
openssl req -x509 -newkey rsa:2048 -nodes -days 1 -subj /CN=process.example -addext subjectAltName=DNS:process.example -keyout "$RUNNER_TEMP/process.example.key" -out "$RUNNER_TEMP/process.example.crt" 2>/dev/null
for person in anna olga nora; do printf '%s:%s\n' "$person" "$(openssl passwd -apr1 password-of-the-trial)"; done > "$RUNNER_TEMP/process.users"
printf 'proxy_set_header Bpmn-Gateway-Secret "%s";\n' "$(cat "$RUNNER_TEMP/gateway-secret")" > "$RUNNER_TEMP/process-secret.conf"
sudo cp "$RUNNER_TEMP/process.example.key" "$RUNNER_TEMP/process.example.crt" "$RUNNER_TEMP/process.users" "$RUNNER_TEMP/process-secret.conf" /etc/nginx/
sudo cp "$RUNNER_TEMP/process.conf" /etc/nginx/conf.d/process.conf
# The same server once more, for larger uploads; the map stands in the first file.
sed -n '/^server {/,$p' "$RUNNER_TEMP/process.conf" | sed 's/listen 443 ssl;/listen 8443 ssl;/; s/client_max_body_size 1146880;/client_max_body_size 9000000;/' > "$RUNNER_TEMP/process-larger.conf"
grep -q 'listen 8443' "$RUNNER_TEMP/process-larger.conf" && grep -q 9000000 "$RUNNER_TEMP/process-larger.conf"
sudo cp "$RUNNER_TEMP/process-larger.conf" /etc/nginx/conf.d/process-larger.conf
sudo chmod 644 /etc/nginx/process.users
echo "127.0.0.1 process.example" | sudo tee -a /etc/hosts >/dev/null
sudo nginx -t 2>&1 | sed 's/^/READING /'
sudo systemctl restart nginx
