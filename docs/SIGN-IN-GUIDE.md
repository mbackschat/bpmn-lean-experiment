# Sign-in

This guide is for whoever operates Product 2 and wants people to work under their own names. It says what to set, in which order, how to see that it works, and what goes wrong where one line is missing.

Product 2 has no accounts and no passwords. People sign in at a web server of yours, which stands in front of the platform and is called the **gateway** here. With each request the gateway tells the platform who sends it and to which groups that person belongs, in three headers that only it may set:

| Header | What it says |
|---|---|
| `Bpmn-Gateway-Person` | who the person is |
| `Bpmn-Gateway-Groups` | the groups of the person, and nothing behind the colon for somebody without a group |
| `Bpmn-Gateway-Secret` | a secret that only the gateway and the platform know, by which the platform knows that the gateway speaks |

The platform believes these headers as soon as the secret is right. So everything depends on two things: nobody else learns the secret, and **the gateway removes these three headers from whatever a visitor sends**. Otherwise somebody who signed in could name another person, or give themselves another group. [The check](#3-check-it) below shows whether it does.

This works in [shared mode](../platform/apps/server/README.md#running-the-server) alone. Local mode is for one person at one computer and has no sign-in.

## Before you begin

- **Choose the name by which the platform knows a person,** and take one that never changes and is never given to somebody else, such as the login name. The claims of tasks and the action history keep it for good, and a model that [names a person](BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-task-whose-model-names-a-person) has to write it in the same way. It has 1 to 255 bytes in UTF-8 and no control character. Letter case counts: `Anna` and `anna` are two people, so the gateway has to send a name always in the same spelling, whatever somebody typed when they signed in. `demo-user` and `*` are refused.
- **Send the groups as your models write them** in `camunda:candidateGroups`, letter case included. Send only those that the models and the platform need: the server refuses a request whose headers have more than 16 KB together.
- **Choose the group of the operators.** [They alone](BPM-PLATFORM-HUMAN-WORK-SPEC.md#current-actor-and-authorization) deploy models, plan starts for a date, send Messages to waiting instances and Signals to everybody, deal with incidents, and free a task whose holder is ill or has left.
- **Know what everybody else may do.** Whoever can sign in reads all deployed models, sees the list of all process instances, without their business keys and without who started them, and starts every process. The platform has no finer rights yet, so let the gateway admit only people who may do that.

## 1. Set the platform up

Make the secret first, as a file that only the server's user can read:

```sh
(umask 077; openssl rand -hex 32 > gateway-secret)
```

Then give the server these settings. It reads them at its start, so a change needs a new start. Every server of the installation gets the same ones, and the recovery Workers need none of them.

| Setting | Value | If it is missing or wrong |
|---|---|---|
| `PLATFORM_IDENTITY` | `gateway` | Missing: the server ends at its start and says so. `singleUser`: everybody is the same person, whatever the gateway says |
| `PLATFORM_PUBLIC_ORIGIN` | the address that people type, without a path, such as `https://process.example` | Missing: the server ends at its start. Another one: every page opens, and every change is refused with "the request comes from another address" |
| `PLATFORM_OPERATIONS_GROUP_ID` | the group of the operators, as the gateway sends it | Missing: the server ends at its start. Another spelling: nobody can deploy or free a task, and no line in the log says so |
| `PLATFORM_GATEWAY_SECRET_FILE` | the path of the file with the secret | Missing: the server ends at its start. Another secret than the gateway's: nobody gets in |
| `PLATFORM_GATEWAY_GROUPS_FORMAT` | how the gateway writes the groups: `json` for a list such as `["clerks","operators"]`, or the one character between them, `,` or `;` or `\|` | Missing: the server ends at its start. `json` for a list with separators: whoever has a group gets "does not say in a form that can be read which groups you belong to". A separator for a JSON list, or the wrong separator: people get in, and their groups count as other ones that nobody knows |
| `PLATFORM_GATEWAY_SIGN_OUT_URL` | optional: where your sign-in is ended, such as `/sign-out` or `https://login.example/logout` | The page has no **Sign out** |
| `PLATFORM_GATEWAY_PERSON_HEADER`, `PLATFORM_GATEWAY_GROUPS_HEADER` | optional: other names for the first two headers, if your gateway cannot choose them | The server looks for the usual names, finds none and lets nobody in |

Remove `PLATFORM_FAKE_ACTOR_ID` and `PLATFORM_FAKE_ACTOR_GROUPS_JSON`, with which the server does not start. If a group's name can have a comma, as those of a directory do, take `json`.

**Keep the way between the gateway and the server closed.** The secret goes over it with every request. On one computer leave `PLATFORM_HOST` away, and the server listens there alone. If the gateway runs elsewhere, set `PLATFORM_HOST` to the server's address, let a firewall admit only the gateway, and use a private network or an encrypted tunnel between them, since the server itself speaks plain HTTP.

**To change the secret** without locking anybody out, write the new one into a second line of the file and start the servers anew, give the new one to the gateway, then remove the old line and start the servers anew once more. The server takes either line, and at most two. With several servers, started anew one after the other, nobody notices. With a single one, each of its two starts is a short interruption.

## 2. Set the gateway up

The gateway has to do all of this. The names in the last column are for whoever searches by what people report.

| The gateway | Otherwise |
|---|---|
| asks for a sign-in at every address, `/` and the files of the page included, and not only under `/api` | After a sign-in has ended, "Sign in in a new tab" opens the page and nobody is asked to sign in |
| answers a request under `/api` without a sign-in with 401 or a redirect, and never with its sign-in page and 200 | The page takes the sign-in page for a damaged answer, and nobody is told to sign in again |
| removes the three headers from what visitors send and sets **each** of them with **every** request, the groups too when there are none | A person can name themselves somebody else or an operator. Where a header is missing, the person gets "does not say who you are" or "which groups you belong to" |
| sends the name of a person always in the same spelling, whatever was typed at the sign-in | The same person has two names here: the tasks that they claimed seem gone, and the history knows them twice |
| names only people who signed in. One that also lets visitors through without a sign-in sends no name for them | "The web server in front of this platform does not say who you are" |
| takes bodies of `PLATFORM_MAX_SOURCE_BYTES` and 98,304 bytes more, which makes 1,146,880 without that setting | A large model with its decision files cannot be deployed, and the page speaks of an unexpected media type |
| passes the address of a request on as it came, with codes such as `%2F` and `%3A` and their letter case | "Invalid request" or "not found" on the pages of an instance with a `/`, `:` or another special character in its name. **Every called instance and every one begun by a Message has a `:` there** |
| passes `Origin` and `Bpmn-Page-Person` of a request on | Without the second, every change is refused with "the page does not say that it was opened for the person who is signed in now". Without the first, a change is refused with "does not pass the header Origin on" |
| passes every answer header that begins with `Bpmn-` on | The page does not notice that somebody else signed in or that the platform was updated, and a list does not say how old it is |
| waits more than 30 seconds for an answer, and begins to pass a long one on within 45 seconds | The page cannot say what became of a slow request, and a long history cannot be downloaded |
| stores nothing under `/api`, and leaves `Cache-Control`, `Content-Type` and `Content-Disposition` as they are | Somebody sees the lists of another person, or the old page after an update. Downloads are refused |
| replaces no error answer of the platform with a page of its own | The page cannot say why something was refused |
| adds no `Content-Type` and no `Transfer-Encoding` to a `GET` | Lists answer "invalid request" |

It may compress answers. Its own log should [leave out the query of an address](../platform/apps/server/README.md#what-a-proxy-may-log). If something watches the server, let it ask [`/readyz`](../platform/apps/server/README.md#who-watches-the-server) at the server itself and not through the gateway.

**A program signs in at the gateway too,** under a name of its own. It then needs the operations group if it deploys, plans or sends Messages to waiting instances or Signals to everybody. With that group it can also do everything else that operators may, cancel instances and repair incidents included, so give it only to programs that need it. Without `Origin` and `Bpmn-Page-Person`, which only browsers and the page send, its requests are taken as they are.

### An example for nginx

**No regular test of ours runs this text.** They use a small gateway of their own instead. We tried a first version of it once, with nginx 1.28.3 on 2 January 2027, and [the check](#3-check-it) found nothing wrong. So take it as a beginning, and let the check decide. The people sign in with the passwords of a file, which is enough to try everything out:

```nginx
# Within http { … }. With "~" nginx compares letter case too, as the platform does. Without it, Olga would get the groups of olga.
map $remote_user $process_groups {
    default     ",";
    "~^anna$"   "clerks";
    "~^olga$"   "clerks,operators";
}

server {
    listen 443 ssl;
    server_name process.example;
    ssl_certificate     /etc/nginx/process.example.crt;
    ssl_certificate_key /etc/nginx/process.example.key;

    auth_basic           "Process platform";
    auth_basic_user_file /etc/nginx/process.users;

    client_max_body_size 1146880;

    location / {
        proxy_pass http://127.0.0.1:3000;
        proxy_http_version 1.1;
        # One line: proxy_set_header Bpmn-Gateway-Secret "…"; in a file that only nginx can read.
        include /etc/nginx/process-secret.conf;
        proxy_set_header Bpmn-Gateway-Person $remote_user;
        proxy_set_header Bpmn-Gateway-Groups $process_groups;
        proxy_set_header Authorization "";
    }
}
```

With it belongs `PLATFORM_GATEWAY_GROUPS_FORMAT=,`. Four things in it are easy to lose:

- **The lone comma** for somebody without a group. nginx [sends no header whose value is empty](https://nginx.org/en/docs/http/ngx_http_proxy_module.html#proxy_set_header), and without the header the platform refuses the person. With `json` write `"[]"`.
- **No path behind the port in `proxy_pass`,** not even a `/`. Only then does nginx [pass the address on as it came](https://nginx.org/en/docs/http/ngx_http_proxy_module.html#proxy_pass).
- **All `proxy_set_header` lines stand together.** A `location` with one of its own [takes none from outside](https://nginx.org/en/docs/http/ngx_http_proxy_module.html#proxy_set_header), so a second `location` needs all of them again.
- **`Authorization ""`** keeps the passwords from the platform, which needs none.

If your sign-in is a service of its own that nginx asks with [`auth_request`](https://nginx.org/en/docs/http/ngx_http_auth_request_module.html), take the person and the groups from its answer with `auth_request_set` instead of `$remote_user` and the list, turn an empty list of groups into `,` with a `map`, and lead to the sign-in page only outside `/api`.

With Apache, `AllowEncodedSlashes NoDecode` and `nocanon` at `ProxyPass` keep the address as it came.

### With Compose

The [`compose.yaml`](../compose.yaml) of this project starts the platform for everybody as one person. **We have not started this either,** only seen that Docker Compose joins both files as meant. This file beside it, `compose.sign-in.yaml`, turns the sign-in on, where the secret stands in `gateway-secret` in the same directory. The server runs in its container as the user `node` with the number 1000, who has to be able to read that file, or the server does not start and says so. On Linux, where the file is for its owner alone, `sudo chown 1000 gateway-secret` gives it to that user.

```yaml
services:
  platform-api:
    environment:
      PLATFORM_IDENTITY: gateway
      PLATFORM_FAKE_ACTOR_GROUPS_JSON: !reset null
      PLATFORM_OPERATIONS_GROUP_ID: operators
      PLATFORM_GATEWAY_GROUPS_FORMAT: ","
      PLATFORM_GATEWAY_SECRET_FILE: /run/gateway-secret
    volumes:
      - ./gateway-secret:/run/gateway-secret:ro
```

Start it with `BPMN_EVALUATION_ORIGIN=https://process.example docker compose -f compose.yaml -f compose.sign-in.yaml up --no-build --wait`, and name both files at every further `docker compose up`. One without the second file makes everybody the same person again. Where the gateway may run, and how it reaches the port, is in [Open the page to other computers](../README.md#open-the-page-to-other-computers).

## 3. Check it

Do this once after setting up, before you let people in, and again after each change of the gateway.

### From a terminal, without a sign-in

Write your two addresses into the first two lines, the one that people use and the one at which the gateway reaches the server, and run this on the computer of the gateway:

```sh
PAGE=https://process.example
SERVER=http://127.0.0.1:3000
answer() { curl --silent --output /dev/null --write-out '%{http_code}' "$@"; }
echo "1. The page: $(answer "$PAGE/")"
echo "2. The data: $(answer "$PAGE/api/v1/me")"
echo "3. The data with an invented person: $(answer --header 'Bpmn-Gateway-Person: invented' --header 'Bpmn-Gateway-Groups: invented' "$PAGE/api/v1/me")"
echo "4. Past the gateway: $(answer "$SERVER/api/v1/me")"
```

| Line | Right | Wrong |
|---|---|---|
| 1, 2 and 3 | 401, or 302 or another number from 300 to 399 | 200: the gateway lets people through without a sign-in, or answers with its sign-in page where it must not. In line 1 alone, such a page is no fault: open the address and look |
| 4 | 401 | 200: the server still runs with `PLATFORM_IDENTITY=singleUser`. |

Anything else says nothing about the sign-in: 000 means that nothing answered, and 502 that the gateway did not reach the server. Run the same on another computer as well. There line 4 should say 000, or else people can reach the server without the gateway.

### From a browser, signed in

The rest needs a person who is signed in, and every gateway signs people in differently. So it runs in the browser, where you are signed in already.

**This is for you alone, who set the gateway up, at your own installation.** Browsers warn against pasting text into their console, and Chrome wants `allow pasting` typed first. They are right: text that you paste there can do everything that you may do. Read it before, line by line with the table below it. Never ask anybody else to paste something there, and never do it yourself when somebody asks you to.

What it does: it sends eight requests to the address of the page that is open, and nowhere else. They read, or go to an address that the platform does not have, so nothing is changed and nothing is stored. It prints neither a secret nor a cookie, nor whoever you are.

1. Sign in **as a person without any group**. Only for such a person does it show whether the gateway sets the groups when there are none.
2. Open the platform's page, then the developer tools of the browser, and there the console.
3. Paste this text. If you set other names for the headers or another `PLATFORM_MAX_SOURCE_BYTES`, change its second line first.

```js
(async () => {
  const [person, groups, secret, largest] = ["Bpmn-Gateway-Person", "Bpmn-Gateway-Groups", "Bpmn-Gateway-Secret", 1146880];
  const say = (verdict, text) => console.log(`${verdict}: ${text}`);
  const ask = async (path, options) => {
    const answer = await fetch(path, { ...options, redirect: "manual", cache: "no-store" }).catch(() => null);
    const body = await answer?.json().catch(() => null);
    return { status: answer?.status ?? 0, headers: answer?.headers, body, code: body?.error?.code, words: body?.error?.message };
  };
  const change = (size, headers) => ask("/api/v1/check-of-the-gateway", { method: "POST", headers, body: new Uint8Array(size) });
  const open = (what, { status, code }) => say("NOT CHECKED", `${what}. The answer was ${status} ${code ?? "and not one of the platform"}.`);

  const me = await ask("/api/v1/me");
  if (me.code === "notSignedIn") return say("WRONG", `The gateway sends no ${secret}, a wrong one or two. Nothing else was checked.`);
  if (me.code === "personNotNamed") return say("WRONG", `${me.words} Nothing else was checked.`);
  if (me.status !== 200 || !me.body?.signIn) return open("Nothing was checked. Are you signed in", me);
  if (me.body.signIn.kind !== "gateway") return say("WRONG", "The platform does not listen to a gateway: PLATFORM_IDENTITY is singleUser. Nothing else was checked.");

  for (const name of [secret, person, groups]) {
    const answer = await ask("/api/v1/me", { headers: { [name]: "invented" } });
    if (JSON.stringify(answer.body) === JSON.stringify(me.body)) say("GOOD", `The gateway does not let a visitor's own ${name} through.${name === secret ? "" : " This counts only if your server reads that name."}`);
    else if (answer.body?.signIn) say("WRONG", `The gateway lets a visitor's own ${name} through, and the platform believed it.`);
    else if (["notSignedIn", "personNotNamed"].includes(answer.code)) say("WRONG", `The gateway lets a visitor's own ${name} through. The platform refused this one and may believe another.`);
    else open(`Whether the gateway lets a visitor's own ${name} through`, answer);
  }
  if (me.body.groups.length > 0) say("NOT CHECKED", `Whether the gateway sets ${groups} for a person without a group. You have one: do this again as somebody who has none.`);

  const lost = ["Bpmn-Person", "Bpmn-Web-Build"].filter((name) => !me.headers.has(name));
  if (lost.length > 0) say("WRONG", `The gateway takes ${lost.join(" and ")} out of answers.`);
  else say("GOOD", "The gateway passes Bpmn-Person and Bpmn-Web-Build of an answer on.");
  if (me.headers.get("Cache-Control") === "no-store") say("GOOD", "The gateway leaves Cache-Control as it is.");
  else say("WRONG", "The gateway changes Cache-Control.");

  const small = await change(1, {});
  if (small.code === "personChanged") say("GOOD", "The gateway passes Origin on, and the platform knows this address.");
  else if (small.code === "notFound") say("WRONG", "The gateway takes Origin out of requests, and the platform cannot tell a browser from a program.");
  else if (small.code === "forbidden") say("WRONG", small.words);
  else if (small.status === 409) say("WRONG", "The gateway puts a page of its own in the place of the platform's words.");
  else open("Whether the gateway passes Origin on", small);

  const large = await change(largest, { "Bpmn-Page-Person": encodeURIComponent(me.body.person) });
  if (large.code === "notFound") say("GOOD", `The gateway passes Bpmn-Page-Person and ${largest} bytes on.`);
  else if (large.code === "personChanged") say("WRONG", "The gateway takes Bpmn-Page-Person out of requests.");
  else if (large.status === 413) say("WRONG", `The gateway does not take ${largest} bytes.`);
  else open(`Whether the gateway passes Bpmn-Page-Person and ${largest} bytes on`, large);

  const instance = (name) => ask(`/api/v1/process-instances/${name}/waiting-steps`);
  const isTaken = ({ code, words }) => code === "forbidden" || words === "The Process instance is not known.";
  const [special, noText] = [await instance("check%2Fof%3Athe%26gateway"), await instance("check%FF")];
  if (!isTaken(special) && ["notFound", "invalidRequest"].includes(special.code)) say("WRONG", "The gateway changes special characters in an address.");
  else if (isTaken(special) && isTaken(noText)) say("WRONG", "The gateway writes the sign % in an address as %25.");
  else if (isTaken(special) && noText.code === "invalidRequest") say("GOOD", "The gateway passes an address with special characters on as it came.");
  else open("Whether the gateway passes an address with special characters on as it came", isTaken(special) ? noText : special);
})();
```

It prints one line for each thing. **GOOD** was seen to work. **WRONG** has to be mended, and [the table of the gateway](#2-set-the-gateway-up) says what people would see. **NOT CHECKED** says nothing about the gateway, neither good nor bad: clear up why, then do it again. There is no line for the whole, and only GOOD in every line, with no other among them, means that this part is right.

| Lines of the text | What they do |
|---|---|
| `const [person, …]` | the names and the number that fit your settings. Nothing on the page tells which names your server reads, so **with other names than in your settings, the lines on a visitor's own name and groups mean nothing** |
| `say`, `ask`, `change`, `open` | four helpers: print a line; send a request to this address and read its answer, without following a redirect; send bytes of zeros to an address that the platform does not have; print that something could not be checked |
| `const me = …` and the four lines behind it | ask the platform who you are, and end if the gateway did not name you |
| `for (const name of …)` | ask the same three times more, each time with one invented header. The answer has to stay the same |
| `if (me.body.groups.length …)` | tells that the third of them was asked as somebody with a group |
| `const lost = …` to `Cache-Control` | look at the headers of the first answer |
| `const small = …` | sends a change without saying for whom the page was opened. The platform refuses it in different words, depending on whether `Origin` arrived |
| `const large = …` | sends as many bytes as the largest deployment has, for your page, to the address that does not exist |
| `const instance = …` to the end | asks for two instances that do not exist. The name of the first has a `/`, a `:` and a `&`. Only an operator is told that it is not known, and everybody else that they may not ask, which shows just as well that the address arrived. The name of the second has the code `%FF`, which stands for no character: the platform refuses it, unless the gateway wrote `%25FF` |

Two things in the table of the gateway are not part of it: how long the gateway waits, and whether it stores answers. Look for them in its settings.

Last, sign in once as an operator. The side of the page says **Signed in as** with your name, and **Operations → Claimed tasks** opens. If it does not, `PLATFORM_OPERATIONS_GROUP_ID` and the groups that the gateway sends do not fit.

## From one person to real sign-in

An installation that ran with `PLATFORM_IDENTITY=singleUser` changes in this order:

1. Stop **every** server. One that still runs with the old setting would take everybody who reaches it for `demo-user` and an operator.
2. Set the gateway and the servers up as above, and start the servers.
3. [Check it](#3-check-it).
4. Free the tasks that `demo-user` holds, as an operator under **Operations → Claimed tasks**. Nobody can sign in under that name, so nobody else can finish them.

The action history keeps what was done before under `demo-user`, which stands for anybody who used the page then. Who of them it was, nobody can tell any more.

**If you had set a `PLATFORM_FAKE_ACTOR_ID` of your own,** read that name for `demo-user` in all of this, with one difference: the platform refuses only `demo-user`. Whoever signed in under the other name would hold its tasks, and everything that anybody did before would seem to be theirs. So see to it that the gateway never sends that name.

## When people cannot work

What people see, and what the log of the server says as a line with `"event":"serviceFailure"` and `"family":"signIn"`, at most once in five minutes for each kind:

| People see | The log says | Cause |
|---|---|---|
| "Your sign-in has ended", again right after signing in | "does not carry the secret of the gateway" | The gateway sends no secret or another one than the file has. Without that line it was the gateway itself that refused them |
| "does not say who you are in a form that can be read" | "named no person that can be read" | The gateway sends no name, an empty one, or one that the platform [does not take](#before-you-begin) |
| "does not say in a form that can be read which groups you belong to" | "named no groups that can be read" | The header is missing, often only for people without a group, or has another form than `PLATFORM_GATEWAY_GROUPS_FORMAT` says |
| "says twice who you are or which groups you belong to" | "came twice" | The gateway adds its header beside the visitor's own. **Mend that first:** it does not remove them |
| "the request comes from another address" at every change | nothing | `PLATFORM_PUBLIC_ORIGIN` is not the address in the browser, `https` and port included |
| a person lacks a task or a page that their group should see | nothing | The gateway learned of the group only later, or spells it in another way than the model. `GET /api/v1/me` in the same browser shows the groups that arrived |

A change of a person's groups counts as soon as the gateway sends it, with the next request. Whoever must not get in any more has to be stopped at the gateway: the platform keeps no list of people. Their claimed tasks stay theirs until an operator frees them.
