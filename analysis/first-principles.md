# Two walks and a fraction

Ask me for π + e to two decimal places and I can give you 5.86. Ask me if there’s a fraction exactly equal to π + e and I’m spending two weeks on it with three AI models. We didn’t get there. On 12 December, OpenAI released a proof that would answer my question in passing. The bit I love is that you can follow the last step with two walks. Both start at one. One goes straight ahead. The other turns left and traces half a circle. Let me show you what they have to do with fractions.

## Can’t we just keep going?

A number is rational if you can write it as one integer divided by another. The bottom one can’t be zero. My rounded answer is rational. It’s $586/100$, or $293/50$. The actual sum begins $5.85987448\ldots$ so that particular fraction is out.

Write down a million more digits and stop. You’ve got another fraction, with a power of ten on the bottom. Even a decimal that goes on forever might be a fraction. Think of $0.333\ldots=1/3$.

Neither π nor e is a fraction. So what? Try π and $6-\pi$. If the second number were a fraction, subtracting it from six would make π a fraction too. So both are irrational. Add them and you get six.

**What matters is whether the two numbers can cancel each other so perfectly.**

## Take the walks

Draw a number line, then add a vertical axis through zero. Call one step up $i$. On this plane, multiplying by $i$ turns an arrow a quarter turn. Two such turns point you backwards, so $i^2=-1$.

Here’s a way to calculate the exponential of a number. Start at 1. At every instant, multiply your position by that number to get your velocity. Read off your position after one unit of time.

- **Give it 1.** Your velocity points straight out, and its size equals your distance from zero. After one unit of time you reach $e$, about 2.71828. That’s one way to define $e$.
- **Give it $i\pi$.** The quarter turn keeps your velocity perpendicular to the radius, so your distance from zero stays at 1. The factor π gives you speed π. In one unit of time you cover a distance of π. The whole circumference is $2\pi$, so you land halfway round, at $-1$.

Our two inputs point in independent directions. No amount of walking horizontally can take you one step up.

## Count what’s left

Here’s the remarkable claim of [Schanuel’s conjecture](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/README.md) in our case. Start with two inputs that can’t cancel in any nontrivial combination of whole-number multiples. Among the two inputs and their two outputs, you must have at least two **algebraically independent** numbers.

That means no equation built out of fractions, addition, subtraction and multiplication can tie those numbers together, apart from identities like $X-X=0$. Equations like $X+Y=6$ or $Y=X^2$ would break the rule.

Look at our four numbers.

$$
1,\qquad i\pi,\qquad e,\qquad -1
$$

Cross out 1 and −1. Each already satisfies an equation by itself, like $X-1=0$. That leaves $i\pi$ and $e$ as the only possible pair.

Suppose I’ve found my fraction $r=\pi+e$. Subtract $r$ from $e$ and I get $-\pi$. Square it and I get $\pi^2$. Meanwhile, squaring $i\pi$ gives $-\pi^2$. They cancel.

$$
(i\pi)^2+(e-r)^2=0.
$$

There’s the forbidden equation. Its coefficients are rational because $r$ is a fraction. **If Schanuel holds, my fraction can’t exist.**

## So where did the hard part go?

I handed it to you in one sentence. Why should two independent inputs guarantee two algebraically independent numbers?

[OpenAI’s manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex#L165-L212) keeps track of the walks themselves. Take another lap. You land at the same point, but the amount you’ve turned has changed by a full circle. The paper tracks how paths can change together as their endpoints move, subject to all the algebraic equations those numbers satisfy.

Here’s one key test. At $x=0.1$, the value of $x^3$ is already down to $0.001$. Its graph is flatter near zero than the graph of $x$. The first power that appears tells you how flat. The authors measure flatness this way for a whole collection of polynomials. If the paths had too little freedom to move, they could force the average flatness past a limit imposed by a [separate arithmetic estimate](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex#L538-L560). That contradiction helps them prove the paths have the freedom they need.

I’ve [traced the argument and the Lean files](release.md). I haven’t rebuilt OpenAI’s proof. If it holds, it rules out every fraction in one go. Our [denominator bound in Lean](../research/claude/lean/PiPlusE/Basic.lean) still left us with infinitely many to check.
