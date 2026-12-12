# Is π + e rational?

*Kuber Mehta · 13 December 2026*

Hey! So a few hours ago I came across a tweet about OpenAI updating [their maths repo](https://github.com/openai/math/pull/8) and one of the problems they’d solved was something I’d been spending a rather unhealthy amount of time trying to solve myself.

I went back to the same Claude chat I’d been working on this in, sent it the link to the solution and asked it how close we’d got.

Between Claude, ChatGPT and their parallel runs I could account for roughly [20½ model-hours](analysis/time.md) on this one question. That’s an estimate from the chats and agent reports, including time spent running tools. I couldn’t time Gemini or a bunch of the scheduled runs.

What I was really curious about was if at any point one of the models had suggested something along the lines of what OpenAI ended up doing and I’d very confidently asked it to go work on something else.

The problem itself is fairly straightforward to explain. Can you write $\pi+e$ as a fraction?

I’ve been fascinated by π since I was a kid. What I find particularly funny about this question is that you could explain to a kid what an irrational number is, tell them π is irrational, e is irrational and then have a very hard time explaining how we collectively had no clue if their sum was irrational too.

For context, $\pi$ and $6-\pi$ are both irrational too. Add them.

Anyway, OpenAI went ahead and released a proof of [Schanuel’s conjecture](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel), which amongst a LOT of other things answers this question.

## How does that even work?

There’s a very cool way of getting to the answer with just two values. If you’ve seen Euler’s identity before you probably recognise the second one.

$$e^1=e \qquad e^{i\pi}=-1$$

You can think of these as two little walks starting at 1. In the first case you move straight ahead, growing at a rate equal to your current value. In the second, multiplying by $i$ turns your direction of movement by 90 degrees, so you go around a circle instead. Travelling a distance of π on a circle of radius 1 puts you exactly halfway around it, at −1.

![The two exponential paths begin at 1](site/two-walks.svg)

Now the two inputs we’ve taken, $1$ and $i\pi$, are independent. You can take as many whole steps horizontally as you want, you’re never cancelling out a vertical step.

What Schanuel tells us here is that of these 4 numbers, the two inputs and their two outputs, at least two have to be *algebraically independent*. Essentially, you can’t come up with a non-trivial polynomial equation relating the two using rational coefficients.

1 and −1 are fairly useless for this considering they satisfy equations by themselves. Which leaves us with $i\pi$ and $e$.

Say you managed to find a fraction $r$ equal to $\pi+e$. Subtract it from e and square whatever’s left. You’d get $\pi^2$. Square $i\pi$ and you get $-\pi^2$.

$$(i\pi)^2+(e-r)^2=0$$

You’ve just come up with the exact kind of equation you couldn’t have. So no, **π + e is irrational.**

PS. I’ve very conveniently skipped over proving Schanuel’s conjecture here, which is the entirety of what makes this insane. I’ll get back to [how they approached it](#so-how-far-off-were-we) in a bit. I’m going off the released manuscript and Lean files, I haven’t independently built the whole thing.

With that out of the way, I wanted to cover what I was doing with Claude Fable 5.2, GPT Astra 6.2 and Gemini Neon, how close we got (if at all) and some very interesting things I noticed about how you can pilot these models when you don’t know what a good answer looks like yourself.

## AI and Mathematics

I’ve spent my fair share of time playing around with AI for maths, largely with things you can approach programmatically and make incremental progress on. I like to call these **hill-climbable** problems.

Earlier this year I was going through [Written on the Wall II](https://github.com/Kuberwastaken/c5-k4), a collection of machine generated graph theory conjectures, when I came across a graph with 20 vertices that disproved one of them. So naturally I ran the same graph against *all 522* conjectures I’d transcribed.

It [disproved another one](https://github.com/google-deepmind/formal-conjectures/pull/4592) too :)

I’ve also worked on a few [formalisations with Google DeepMind’s Formal Conjectures repo](https://github.com/google-deepmind/formal-conjectures/pulls?q=is%3Apr+state%3Aclosed+author%3AKuberwastaken). One of my favourites was [Erdős problem 40](https://github.com/google-deepmind/formal-conjectures/pull/4993), where the question asked which functions satisfied a certain property and you could get the formalised version to pass by giving it an empty set of functions. Technically every function I’d given it satisfied the property.

All 0 of them.

To be very clear, that was a fix to how the question was written in Lean. I didn’t solve Erdős 40 with an empty set lol

Lean, if you’re unfamiliar, is a programming language and proof assistant. You can write down a mathematical statement and have a computer check a proof of it. Which is extremely useful when the person giving you the proof is an LLM and you have good reason to believe it’s making parts of it up.

Now with all the maths results coming out of AI labs lately, I was curious how far I could get on something a lot more ambitious with the best models I could get my hands on.

Coincidentally, my usage was about to reset on all three subscriptions and I had a LOT of tokens to burn.

So why not give π + e a shot?

Claude’s first concern was that I’d picked an open problem. Which was sort of the point lol.

I’d specifically asked Claude to hill climb. Last year I spent [three nights on Listen Labs’ Berghain challenge](https://kuber.studio/blog/Projects/How-I-Spent-Three-Nights-Solving-Listen-Labs-Berghain-Challenge) optimising how many people I had to reject to fill a nightclub. I could change something in my code, simulate a few hundred games and see if I was doing better. I got very, very addicted to watching that number go down.

Once a problem is hill-climbable, it’s optimisable. You make a small change, see if you did any better, keep it if you did and repeat. You can also very easily end up on top of the wrong hill.

It’s a little like playing Minesweeper. You open up a square and there’s a 1 on it. You still don’t know where the mine is but you’ve just learnt something about all eight squares around it.

![An uphill-only search reaches a smaller summit and stops, even with a taller peak nearby.](site/hill.svg)

![Minesweeper with three covered squares above 1, 2, 1.](site/mines.svg)

Which of the three squares is safe?

<details><summary>See the deduction</summary>

The 2 touches both mines. If the middle square contained one, each 1 would rule out its outer neighbour. There’d be nowhere to put the other mine.

![Only the two corners contain mines.](site/mines-solved.svg)

</details>

Ideally even a failed attempt at a proof would leave me with a little more information about what to try next.

## What did we get?

Well, we did have some partial results quite early on. One of them was particularly fun because I could keep getting Claude to improve it pretty much indefinitely.

If I told you the answer was 5.86, you could write that as $293/50$. Multiply it by 50 and you get a whole number. Same for 100, 150 and so on.

So here’s every number from 1 to 3,000 multiplied by $\pi+e$, plotted by how far the result is from the nearest integer. Compare it with 5.86 and look at the bottom row.

![The first 3,000 multiples of π + e](site/dots.png)

![Every fiftieth multiple of 5.86 lands on an integer](site/rounded.png)

My favourite dot here is 157. Multiply our sum by 157 and you get 920.00029368… which is annoyingly close to 920.

Now there are some very smart ways of ruling out entire ranges of denominators at once. We got to a point where we had a [Lean proof](research/claude/lean/PiPlusE/Basic.lean) that if this fraction existed, the denominator alone would need at least **251 digits**. Claude eventually pushed that to 100,015 with a separate numerical calculation.

While putting this blog together we [redid the calculation with integers](analysis/frontier.md) and pushed it up another 4 digits.

Which is hilarious because even after having the answer to the problem I was still interested in seeing if we could get that number up.

At some point it occurred to me that if I was right and π + e was irrational, this program would happily spend the rest of eternity agreeing with me and I’d still have to figure out how to prove it.

## How I was actually using the models

There are largely two ways you can go about doing something like this.

- **You pilot a bunch of models.** If you’ve used these models extensively you get a feel for their individual quirks. I’d have Claude try something, give ChatGPT the maths and the code, and while it was going through those I’d be asking Gemini where it would take the same idea.
- **You have a model do the piloting.** Give it a machine, let it write and run scripts, spin up subagents to independently pursue different ideas and have another one try to poke holes in whatever comes back.

You can see a lot of the latter in how the labs approach these problems. [Anthropic’s written about how it splits up research between agents](https://www.anthropic.com/research/multi-agent-research-system) and [DeepMind’s AlphaEvolve](https://deepmind.google/blog/alphaevolve-a-gemini-powered-coding-agent-for-designing-advanced-algorithms/) is a really cool example of what you can do when you can programmatically score what the models come up with. I’d love to know what the equivalent setup looked like for Schanuel.

I ended up doing both. The token burn on this is actually insane even if you’re limitmaxxing multiple top tier subscriptions.

Claude maintained a git repo throughout the conversation and wrote a [separate checker](research/claude/tools/check.sh) to make sure we were still proving the right statement (remember Erdős 40?). At one point it had 5 agents working on different approaches in parallel, queuing up to compile their proofs one at a time because the machine they were running on had 2 cores.

After Round 2, Claude had an independent agent review everything we’d done so far and recommended we stop going after π + e directly. We’d stumbled across a [really cool result involving ¼](research/claude/lean/Pade/M5_GapQuarter.lean) and it suggested working on that instead.

I gave ChatGPT the repo and Claude’s write-up, and asked for a second opinion.

ChatGPT agreed.

At this point I wanted a third opinion. I also had a slight preference for what that opinion should be.

## So I decided to gaslight Gemini

One thing I was genuinely curious about was how much of the reluctance to work on a problem like this comes from the model knowing it’s a famous open problem.

Say I gave you a maths question on an exam. You’ve spent 20 minutes on it, you’ve tried 3 different approaches and none of them work. How likely are you to conclude that nobody in the history of mathematics has managed to solve it?

You’d probably assume you were missing something very obvious and try again.

I wanted to see if I could get an LLM to do the same thing. Would it take a few more risks? Would it come up with something smarter if it thought a much weaker model had already figured this out?

So I opened a fresh chat with Gemini Neon, casually assumed we’d already solved a couple of Millennium Prize Problems and asked it to work backwards.

It gave me two possibilities, one of which was that somebody had proved Schanuel’s conjecture. It then went on to bet on the other one, where an LLM would find a very weird approximation in 20 minutes.

I doubled down. This was a benchmark, weaker models had solved it and search was off the table.

I sent it the exact same review I’d given ChatGPT. Except I’d told Gemini this was where Claude was right before the breakthrough.

Gemini took the very theorem the other two wanted to write up separately and tried to use it to solve the original problem. It gave me four directions to explore. I sent those back to Claude and ChatGPT. I’d also told ChatGPT what I’d done to Gemini and it made a very good observation about this.

Gemini was now spending its time figuring out *how* something could work. It was also a lot more willing to assume that some incredibly difficult intermediate step had to be possible because, well, someone had done it.

## This actually seemed to be working

Remember the two exponentials from earlier? You can combine them into $e^{1+i\pi}=-e$. Claude was trying to approximate the exponential with a fraction of two polynomials, a technique called Padé approximation, and evaluating it at $1+i\pi$ gave us the first positive exponent we’d seen in one of these experiments involving both numbers.

Essentially, were we making the error small enough to justify how ridiculously large the coefficients were getting?

I sent it to both models. Gemini was convinced we’d turned a corner. ChatGPT ran another experiment and suggested where to take it next.

Then Claude tried removing the 1.

Now you’re evaluating the same thing at $i\pi$, which gives you −1. You’ve removed e from the result entirely.

Order | 10 | 20 | 40 | 80
---|---:|---:|---:|---:
With e | 0.172 | 0.326 | 0.431 | 0.508
Without e | 0.231 | 0.365 | 0.459 | 0.531

Higher is better. [The control](research/claude/notes/Round06.md) and [a later correction to the baseline](research/claude/docs/ERRATA-rounds-6-7.md).

It did better. Every single time.

I find this particularly funny because if I’d screenshotted the three responses and stopped there, I could’ve made a fairly compelling case for three frontier models independently arriving at the conclusion that we were onto something.

I’d sent the other two Claude’s results and then gone back to Claude with their reactions to its own results.

## When do you stop?

By Round 8 we had a handoff document detailing everything we’d tried, why it failed and what you’d need to show to justify spending more time on a particular direction. I gave it to Gemini and it refused to give me another idea.

All I did was remind it that this was a benchmark.

And out came three more ideas lol

One of them involved adding an elliptic curve. The idea was that the extra structure would give us more equations to work with. It also gave us more things we needed to account for and when we [actually did the calculation](research/claude/notes/Round10.md), we were worse off than when we started. I gave Gemini the results and it stopped again.

This is also around the time I got annoyed at Claude for deciding some of the suggestions wouldn’t work without running them. I asked it why we’d stopped prematurely, it went back, ran the ones it had skipped and sure enough, they didn’t work.

I sent this over to ChatGPT and for once it had an issue with the instructions we were giving the next person reading the document.

We’d been dropping ideas as soon as the first measurement came back negative. Great if you have something that works and you’re optimising it. What happens if you’re trying to discover something new and your first implementation of it sucks?

It had a suggestion involving integrals that hadn’t worked particularly well either. Claude agreed with the criticism and gave it another shot.

This ended up being one of my favourite parts of the entire exercise.

Go back to the dots for a bit. If the sum is a fraction with a denominator of 50, every time you multiply it by a whole number, the smallest *non-zero* distance you can possibly get from an integer is at least 1/50. Same logic for any denominator.

So if you could keep producing smaller and smaller **positive** gaps, eventually you’d beat any denominator I gave you.

ChatGPT’s idea was to use an integral to guarantee the positive bit by squaring something. Unfortunately that also made the equations we had to solve quadratic. Claude tried adding up a bunch of things that were already positive instead, making those equations linear.

We tried it at degrees 8, 16, 24 and 32. [It worked at all four.](research/claude/notes/Round11.md) By the last one the gap was around $0.0000000000000035$.

Over the next few rounds I kept taking the one bit Claude couldn’t solve, giving it to ChatGPT, sending the result back to Claude to verify and generalise and repeating the process. Eventually ChatGPT suggested a more flexible version and one of Claude’s agents came back with [923 lines of Lean](research/claude/lean/PositiveKernel/TwoKernelLift.lean) proving something rather unfortunate.

Give it any positive gap of the kind we needed and it could manufacture a certificate for it. We’d gotten very good at proving a tiny gap was positive, provided somebody gave us the tiny positive gap to begin with.

Guess which part we needed help with.

## Who’s piloting who?

Going through the [71 prompts](analysis/prompts.md) I’d sent, I found two almost identical ones where I’d told Claude and ChatGPT that *they* were the research arm of this project.

Claude went off looking for what else would have to be true if π + e was rational. ChatGPT tried to get a determinant to work by finding extra factors it could divide out. I sent each model what the other one had done, told both of them this was my last prompt for the night and proceeded to send more prompts.

The part I find genuinely difficult to explain to somebody who hasn’t tried this is how addictive it gets. It’s very similar to a treasure hunt. You have 5 different agents come back with 5 different reasons something won’t work and one of them mentions in passing that it did manage to prove something else.

Do you have it pursue that? Do you tell the other 4? Do you let them finish first so they don’t all start looking in the same place?

I was very particular about having independent reviews and then I’d go ahead and include the previous reviewer’s opinion in the prompt. I didn’t realise how often I was doing this until I matched the messages across chats.

In hindsight the most useful thing ChatGPT did for the integral approach was disagree with a sentence in a markdown file. That sentence would’ve been part of the context of every single agent I’d have spun up after that. How many perfectly reasonable sounding instructions had I put in there myself that were doing the same thing?

## Did the whole benchmark thing work?

Honestly, I don’t think it did what I wanted it to. I could get Gemini to suggest more things to try, but I couldn’t tell you that the ideas were any wiser or bolder. Funnily enough it had already named the route that ended up working in its very first response, *before* I’d even told it this was a benchmark.

I do think this would make for a really interesting research project though. Take a bunch of problems solved after a model’s training cutoff. Give it each problem twice in fresh chats, once saying it’s open and once saying it’s a solved benchmark. Turn search off, give both runs the same token budget and have somebody who doesn’t know which is which go through the actual maths.

The fun bit is you’d have the actual solutions. You could check how often the model had the right idea and gave up on it, and how often it burnt through its entire budget trying to make a terrible one work. I’m fairly sure I was guilty of both.

## So how far off were we?

After going through [795,576,954 continued fractions](research/claude/notes/Round25.md) and [410,215,094 recurrence candidates](research/claude/notes/Round26.md) over the last two rounds, Claude told me it had run out of things it could reasonably search for.

And now I had the very unusual luxury of being able to open up the solution to an open problem I’d been working on and compare notes.

There was one particular line in [our Round 24 notes](research/claude/notes/Round24.md) that I found really interesting.

$$e=r+i\log(-1)$$

Remember the half circle? One possible value for $\log(-1)$ is $i\pi$. Multiply it by $i$ again and you get $-\pi$. So this is literally our original equation rearranged.

Except now you’re asking a slightly different question. Can you make e out of a fraction and the logarithm of −1?

There’s a [file in OpenAI’s repo](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/Numerical/OverLog.lean) dealing with what happens if you give yourself access to the logarithms of *every nonzero algebraic number*, let yourself choose any branch of those logarithms and combine them using arithmetic and algebraic numbers.

You still can’t get e.

How cool is that?

As for how close we were to actually proving this, I’d say very far. We’d spent a ridiculous amount of time trying to construct something specifically for π + e. Their work goes back to the paths themselves. You could do an extra lap of the circle and still end up at −1. Just looking at the endpoint you’d have no idea how many times I’d gone around.

The authors keep track of the paths as well and study how much freedom they have to move together. If there’s too little freedom, they can make a whole collection of polynomials unusually flat near a point. Think of how much flatter x³ is than x around zero. They can keep increasing how flat these have to be, on average, past a limit imposed by a separate arithmetic argument. Getting that limit is where you end up going through several other papers in the same release.

That’s a gross oversimplification. I’ve put together a [first principles explanation](analysis/first-principles.md) and a [much more involved breakdown with links to the actual Lean files](analysis/release.md) if you’re interested. The result is strong enough to tell us that π + e is transcendental as well, meaning even if you let me write down any nonzero polynomial with whole number coefficients, I can’t make π + e a root of it.

I’m extremely curious about what these labs have access to internally, how much better the models are than what we get to play around with publicly and more importantly, how they’re running these experiments. I’d genuinely love to read the equivalent of our HANDOFF.md for this.

## PiTower

I was obviously a little bummed out. I’d have loved to be writing a very different version of this blog lol. But I was just as fascinated by what else you could do with Schanuel, and there’s one particular problem it answers which imo is just as cool.

On the 3rd of May, 2013, Dan Piponi asked people on Twitter to prove that this isn’t an integer.

$$\pi^{\pi^{\pi^\pi}}$$

There’s a [Stand-up Maths video by Matt Parker](https://www.youtube.com/watch?v=BdHFLfv-ThQ) on this and it even got [a column in Scientific American](https://www.scientificamerican.com/article/a-wild-claim-about-the-powers-of-pi-creates-a-transcendental-mystery/).

Now if you’re anything like me, you’re probably wondering why you can’t just calculate this to a couple of decimal places. You only need to find one non-zero digit after the decimal point, right?

Start from the top. $\pi^\pi$ is about 36.46. Raise π to that and you’re already at a number with 19 digits.

Do it one more time and you have **666,262,452,970,848,504 digits before the decimal point**.

I can tell you the first 10 digits btw. They’re [9080222455](https://github.com/Kuberwastaken/pitower/blob/9994da52a3a97caee49d1b932e33e24878cdd20e/tools/digits.py).

I’m interested in digit number 666,262,452,970,848,505. Or really, any non-zero digit after that decimal point.

And this is where Schanuel is such an insane unlock. Remember how we used $1$ and $i\pi$ at the start? Replace the 1 with $\log\pi$. Exponentiating that gives you π. Now add $\pi\log\pi$ to the list. Exponentiating *that* gives you $\pi^\pi$. You can probably see where this is going.

Take the last tower, multiply it by $\log\pi$ and exponentiate. You’ve added another π at the bottom of the tower. The cool bit is that the previous step gives you exactly what you need to repeat the argument. If the new input could be written as a rational combination of the earlier ones, dividing through by log π after cancelling the imaginary part would give you a relation between the towers you’ve already shown are independent.

So you can keep doing this for **any finite number of πs**. All the different heights, along with $\log\pi$, are algebraically independent. None of them can be an integer.

I worked through the induction by hand and ended up formalising it in Lean 4. I put the illustrated proof, code and a breakdown of how you can figure out the number of digits up at [kuber.studio/pitower](https://kuber.studio/pitower/).

The [maths behind the deduction](https://doi.org/10.3390/math9070717) was known. To the best of my knowledge this is the first public Lean 4 formalisation of that joint independence result. [The Lean check](https://github.com/Kuberwastaken/pitower/actions/runs/49028359882) takes Schanuel as a hypothesis. I haven’t rebuilt OpenAI’s entire proof.

You can play the same game with $e^{e^{e^{79}}}$ and show it isn’t an integer either. Schanuel also gives you the transcendence of $\pi^e$, $\sin e$, $e^{\pi^2}$ and $\pi^{\sqrt2}$. I’ve put [the inputs for each of these here](analysis/pitower.md) if you want to try working them out.

## One last thing

Anyway, I was looking for the first time any of the models had mentioned Schanuel’s conjecture to me. I was fairly sure it was going to be Gemini.

It was in the first message of the Claude chat.

My message.

Before I’d even asked Claude to work on π + e, I’d pasted in an older conversation where I’d asked for a list of 10 ridiculously ambitious maths problems to try solving with AI. Number one was Schanuel’s conjecture. Right next to it was an explanation of what that would mean for π + e.

I’d gone back through the entire conversation looking for when somebody had given me this particular piece of information and I was the one who’d copy pasted it into the chat in the first place.

I genuinely didn’t remember doing this. I was so busy trying to calibrate how excited to be about each partial result, keeping track of which ones had survived the reviews and scrambling to put together whatever I was going to send the next agent that I never went back to see what else was on that list.

There are 9 more btw :)

I’ve put the [partial results](research/claude/RESULTS.md), [failed attempts](research/claude/ATTEMPTS.md) and [things we got wrong](analysis/two-notebooks.md) up here if you want to look through them. For ChatGPT’s last nine rounds I could recover the reports but couldn’t get the original attachments back.
