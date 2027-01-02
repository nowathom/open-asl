# Squad Leader on Open ASL (unofficial fork)

This is an unofficial fork of **[Open ASL](https://github.com/Open-ASL/open-asl)**. It adds the rules of the classic
**Squad Leader** (1977) as a third ruleset, beside the ASL Starter Kit and full ASL. Everything else is the work of the
Open ASL contributors: see [their README](https://github.com/Open-ASL/open-asl#readme) for the features, the code layout
and how to support the project.

**State:** in development, modified from Open ASL since 1 January 2027.

- **Playable:** scenario 1, The Guards Counterattack, in hotseat, on your own computer. Online matches have not been
  tested with this ruleset, and it is not available on openasl.app.
- **Different from ASL:** no fire during the enemy's movement (Defensive Fire comes after it), the 1977 Infantry Fire and
  Close Combat tables, penetrating machine-gun fire, berserk Russians, and no pins, ELR, rate of fire or Assault Movement.
- **Own look:** counters drawn from the values in play, and hints, log and charts worded for this game (in English).
- **Not in yet:** vehicles, Guns and the later Game Sets.
  [What is in, and what is not](packages/rules/docs/squad-leader.md) lists it rule by rule.

[Lean verification](verification/README.md) checks parts of this ruleset against an independent referee. The
[report](verification/OPENASL-REFINEMENT.md) documents known differences in legality and game outcomes.

## Try it

You need Git, Node.js 22+, pnpm 10 and Java 21+ (for the Firebase emulators). The
[getting started guide](docs/getting-started.md) explains how to install them; clone this fork instead of Open ASL:

```bash
git clone --branch squad-leader https://github.com/nowathom/open-asl.git
cd open-asl
pnpm install
pnpm dev
```

In a second terminal run `pnpm seed you@example.com`, open <http://localhost:5173>, sign in with that address and the
password `password`, and choose **Squad Leader**.

## Branches and problems

`squad-leader` is the branch with this work; `main` is a copy of Open ASL. Please report problems with the Squad Leader
rules here, not to Open ASL.

## Credits and licence

[CREDITS.md](CREDITS.md) names the people behind Open ASL, its boards, counter art and scenarios. The licence is Open
ASL's, the [GNU AGPL 3.0 with the Commons Clause](LICENSE); some files keep their own, listed in [NOTICE.md](NOTICE.md).

This fork is not affiliated with or endorsed by Open ASL, Multi-Man Publishing or Hasbro.
