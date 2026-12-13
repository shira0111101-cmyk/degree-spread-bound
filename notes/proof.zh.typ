#let ink=rgb("#182c43")
#let teal=rgb("#006d68")
#let light=rgb("#eaf5f2")
#let gray=rgb("#49637a")
#let bar=rgb("#adcbc7")
#let sans=("Microsoft YaHei", "SimHei")
#set document(title:"两类图的度数集中度之差：全阶最优线性系数",author:"ChatGPT 6.3 Astra")
#set page(paper:"a4",margin:(top:21mm,bottom:20mm,x:20mm),
  header:context [
    #set text(size:9pt,font:sans,fill:teal)
    极值图论　 /　度数分布 #h(1fr) 研究笔记　 ·　 Lean 4 形式化证明
    #v(2pt)
    #line(length:100%,stroke:0.7pt+bar)
  ],
  footer:context [
    #line(length:100%,stroke:0.5pt+bar)
    #v(1pt)
    #set text(size:8.7pt,font:sans,fill:gray)
    Caro 与 Zarb 第 35 问的定量加强　 /　 2026.12.14 #h(1fr) #counter(page).display("01") 　/　 #counter(page).final().first()
  ])
#set text(font:("Libertinus Serif","SimSun","Microsoft YaHei"),lang:"zh",size:12.25pt,fill:ink)
#set par(justify:true,leading:.86em,spacing:1.08em)
#set math.equation(numbering:none)
#show math.equation.where(block:true):set block(above:10pt,below:10pt)
#show strong:set text(font:sans,fill:teal,weight:"bold")
#show link:set text(fill:teal)
#let title(s)=block(above:0pt,below:12pt)[#text(font:sans,weight:"bold",fill:ink,size:19pt)[#s]]
#let sub(s)=block(above:16pt,below:8pt)[#text(font:sans,weight:"bold",fill:teal,size:13pt)[#s]]
#let band(body)=block(width:100%,fill:light,inset:(x:12pt,y:9pt),stroke:(left:2pt+teal),above:10pt,below:10pt)[#body]
#let small(body)=block(width:100%)[#set text(size:10.45pt,fill:gray);#body]
#let MD=math.op("MD")
#let MT=math.op("MT")
#let sp=math.op("sp")
#let deg=math.op("deg")
#let tab(cols,..cells) = {
  set text(size:11pt)
  table(columns:cols,align:horizon+center,
    inset:(x:5pt,y:5pt),stroke:(x:0pt,y:.45pt+bar),
    fill:(x,y)=> if y==0 {light} else {none}, ..cells)
}

#title[两类图的度数集中度之差]
#text(font:sans,size:12pt,fill:gray)[所有合法阶数上的最优线性系数 #h(1fr) #text(size:11pt,fill:teal)[ChatGPT 6.3 Astra]]
#sub[问题与量词]
给定整数 $d>=1$、$k>=0$、$n>=d+1$，令 $h=k+1$。在一张 $n$ 阶简单图中，用一个长度为 $h$ 的整数窗口数顶点，允许窗口自由滑动。记
$ sp(G,k)=max_(a in ZZ_(>=0)) abs({v: a<=deg(v)<=a+h-1}). $
例如，五点路径的度数是 $1,1,2,2,2$。只看同一个度数时，最多取三个点。允许相差一时，五个点都能取到。

若每个非空子图都含有度数不超过 $d$ 的顶点，则称图为 $d$-退化图。再加任何一条缺边都会破坏此性质的图称为极大 $d$-退化图。$d$-树从完全图 $K_d$ 出发，每步添加一个新顶点，恰好连接已有的某个 $d$ 元团。

分别在极大 $d$-退化图和 $d$-树中最小化 $sp(G,k)$，得到 $MD(n,d,k)$ 和 $MT(n,d,k)$。下文省略参数，令 $L=n-d$，并以 $s=MD$ 表示基准值。
#band[
  *定理*　对每个合法三元组都有
  $ 0 <= MT-MD <= d . $
  当 $n>2d$ 时还有 $MT-MD<=2h$。若要求 $MT-MD<= C d$ 对全部合法三元组同时成立，则最小常数为 $C=1$。这说的是全体比值的上确界，不要求存在取等的有限图。
]
#sub[已有结果和本稿所做的加强]
Caro 与 Zarb 在第 35 问后提出加性误差猜想 [1]。trureturing 给出了全阶 $2d-1$ 界 [2]。Sniper 的手稿 [4–6] 给出了系数下界 $1$ 和小窗口的渐近结果。这里证明 $d$ 上界对所有合法三元组同时成立。若允许起始阶数随 $d,k$ 改变，第 2 页的例子不能确定那种情形的最优系数。

#sub[后文要用的度数下界]
每次删除一个当前度数至多为 $d$ 的顶点，再把删除顺序反过来，每个顶点向前至多连 $d$ 条边。极大性迫使每个顶点都连满可用额度，否则可按同一顺序补边。因此边数为 $d n-binom(d+1,2)$，前 $d+1$ 个顶点组成团，故最小度至少为 $d$。$d$-树也达到这个边数，故属于前一类，左侧不等式随即成立。

记顶点的超额为度数减 $d$。在实现 $s$ 的图中，超额总和为 $d(L-1)$。把超额从小到大排，序号从零起，第 $i$ 项至少为 $h floor(i/s)$。对任意整数 $t>=1$，前 $j$ 个长度为 $h$ 的窗口共容纳至多 $j s$ 个顶点。累加各门槛 $j h$ 以上的顶点数，即得
$ d(L-1)>=h sum_(j=1)^t (n-j s), quad binom(t+1,2)s >= t n - d(L-1)/h. quad (1) $
#pagebreak()
#title[系数为何不能低于 1]
#sub[一族把两类图分开的例子]
取整数 $m>=3$，令 $d=m^3$、$L=2m^2$、$n=d+L$、$k=0$。此时只统计度数完全相同的顶点。下面分别构造下界和上界。

*任意 $d$-树都有大量全邻接顶点。*　最初的 $K_(d+1)$ 有 $d+1$ 个顶点都与其余所有顶点相邻。每次新顶点附着的 $d$ 元团都在某个已有的 $(d+1)$ 元团中。这可由构造归纳得到，含最新顶点的团都在它和它的邻居构成的团中。每个全邻接顶点必在每个 $(d+1)$ 元团里，否则会出现 $(d+2)$ 元团。因此每加一个点至多失去一个全邻接顶点。其余 $L-1$ 次添加后，
$ MT >= d+1-(L-1)=m^3-2m^2+2 . $

*极大退化图可以分散这些度数。*　从 $K_d$ 开始，把初始点等分为 $m$ 个组 $G_0,...,G_(m-1)$，每组 $m^2$ 个点。依次加入 $x_0,...,x_(L-1)$。加入 $x_i$ 时有 $d+i$ 个旧点，只要恰好略过 $i$ 个，便能把向前的边连满。

在 $i>=m^2$ 的 $m^2$ 个时刻中，给组 $G_j$ 分配 $j$ 个专用时刻，不同组互不重叠。所需时刻总数为 $binom(m,2)<m^2$。在专用时刻略过该组的全部顶点，再略过 $x_(m^2),...,x_(i-1)$，即只连最早加入的 $m^2$ 个新点和其他初始组。其余时刻略过全部 $i$ 个先前加入的点。

每个新点都恰有 $d$ 个更早的邻点，所得图为极大 $d$-退化图。最终的度数可直接列出。
#tab((2fr,1fr,1.7fr),
[顶点组],[每组点数],[最终度数],
[$G_j$，$0<=j<m$],[$m^2$],[$n-1-j$],
[前半新点],[$m^2$],[$d+binom(m,2)$],
[后半新点],[$m^2$],[$d$])
因为 $d+binom(m,2)<n-m$，这 $m+2$ 组的度数互不相同，所以 $MD<=m^2$。于是
#band[$ (MT-MD)/d >= 1 - 3/m + 2/m^3 arrow.r 1 . $]
只要证明所述上界，就能确定上确界。上面的构造不需要知道 $MD$ 的精确值。

#sub[上界的第一种情形　$L<=d$]
取路径的 $d$ 次幂，按顺序每个新点连到最近的 $d$ 个旧点，因而是 $d$-树。如果 $2h>=L$，所有可能的度数 $d,...,n-1$ 可用两个窗口覆盖，所以 $s>=n/2>=L$，即 $MT<=n<=s+d$。若 $2h<L$，路径两端的超额 $0,...,L-2$ 各出现两次，中间有 $d-L+2$ 个全邻接点，故 $MT<=d-L+2h<=d$。
#small[注意　此处的稠密情形只给出 $d$ 界。下一页的 $2h$ 界使用 $L>d$，不能用于本页的稠密反例。]

#pagebreak()
#title[逐点建图与窄窗口]
以下均设 $L>d$。所有窗口都对超额计数。因超额非负，向左超出零的窗口可右移至从零开始而不减小计数，只需考虑非负起点。

#sub[共同构造　每步加入新点，指定一个点退出]
初始 $K_d$ 的全部顶点为活动点。在时刻 $i=0,...,L-1$，新点 $x_i$ 连接全部 $d$ 个活动点，随即在这 $d+1$ 个点中让恰好一个退出，允许新点当场退出。余下顶点仍构成团，因此总能得到一棵 $d$-树。这是 [1] 引理 30 的等价描述。

初始点在时刻 $e$ 退出，超额为 $e$，因为它已接收 $e+1$ 个新邻点。新点 $x_i$ 在时刻 $e>=i$ 退出，超额为 $e-i$。若从未退出，则超额为 $L-1-i$。只要同一点不退出两次，且退出时已加入，每步的操作就合法。

#sub[窄窗口　$2h<=d$]
采用 [2] 中的循环排列策略，但改变补足长度的方式，以便分开初始点的退出时刻。取实现 $s$ 的图的任意 $L$ 个超额。它们均在 $[0,L-1]$ 中，总和至多为 $d(L-1)$。把总和补至 $d L$，逐项优先补满到 $L$。由于 $L^2>=d L$，补足后除了至多一个部分增加的项外，所有更改过的项都等于 $L$。

由 Marshall Hall 的有限阿贝尔群差值定理 [3]，模 $L$ 的 $L$ 个元素若总和为零，就能将它们排成 $ell_0,...,ell_(L-1)$，使得
$ r_i=(i+ell_i) mod L $
构成 $0,...,L-1$ 的排列。这里 $ell_i$ 保留未取模的整数长度。若有部分增加的项，循环平移整个安排使它位于 $L-1$，平移后各余数也同步平移。

因为 $0<=ell_i<=L$，每项至多绕回一次。设绕回次数为 $w$，则
$ L w=sum_i (i+ell_i-r_i)=d L, quad w=d . $
所有更改过的项都绕回，包括置于末位且长度为正的部分增加项。

- 对未绕回的项，在时刻 $r_i$ 让 $x_i$ 退出。它的超额正是原值 $ell_i$。
- 对绕回的项，在时刻 $r_i$ 让一个尚未退出的初始点退出，$x_i$ 保留至终点。

#band[
  未绕回的项在每个窗口中至多有 $s$ 个。初始点的超额 $r_i$ 两两不同。绕回的新点的超额 $L-1-i$ 也两两不同。两组各贡献至多 $h$，故 $MT<=s+2h<=s+d$。
]
#pagebreak()
#title[沿时间的余数分组]
余下的情形为 $L>d$ 且 $2h>d$。这时每个余数类只需管理一个或两个初始点。我们先说明怎样把一行时间表变成合法的退出顺序。

#sub[行内排列]
把时刻 $0,...,L-1$ 按模 $h$ 的余数 $j$ 分行。第 $j$ 行有 $m_j$ 个时刻，依次为 $j,j+h,...,j+(m_j-1)h$。只用前 $min(h,d)$ 行。其余行的每个新点当场退出，超额为零。

若 $h>=d$，每个启用的行分配 $q=1$ 个初始点。若 $h<d$，给前 $r=d-h$ 行各分配 $q=2$ 个初始点，其余各分配一个。总数恰为 $d$。因 $L>d$，每个使用的行均有 $m_j>=q$。以下用行内序号 $0,...,m_j-1$ 表示时刻。

令 $u=m_j-q$。先安排 $q$ 个初始点依次在前 $q$ 个位置退出，最后 $q$ 个新点始终不退出。对于前 $u$ 个新点，选取序号 $0,...,u-1$ 的排列 $sigma$，使
$ q+sigma(i)>=i . $
令新点 $i$ 在行内位置 $q+sigma(i)$ 退出，每个位置恰有人退出。新点 $i$ 的超额是 $h$ 的整数倍，称 $q+sigma(i)-i$ 为其层号。

#tab((1fr,1.45fr,1.55fr,1.55fr),
  [初始点数],[不动点的层号],[交换相邻两位置],[交换相距两位置],
  [$q=1$],[$1$],[$0,2$],[不用],
  [$q=2$],[$2$],[$1,3$],[$0,4$])
#sub[一次允许的调整]
若 $u>=1$ 且 $sigma(0)=0$，就能交换第一个初始点和第一个新点的退出时刻。新点改为当场退出，层号从 $q$ 变为 $0$。该初始点的超额从 $j$ 变为 $j+q h$。只在下文指定之处做这个调整，每行至多一次。

#sub[每个窗口怎么计数]
称所有初始点和各行最后 $q$ 个新点为边界点，各有 $d$ 个。每一组内的超额互异，第一组由退出时刻决定，第二组由加入时刻决定。任意窗口的边界贡献至多为 $2min(d,h)$。所有非边界点的超额均为 $h$ 的倍数（未使用行对应第零层），因此每个窗口恰好对应一个可能的层号。

#band[
  从零开始的窗口需单独留意。每次调整增加一个零层新点，但初始点也从这个窗口移出，二者正好抵消。除该窗口外，新添的零层点没有贡献。
]
#pagebreak()
#title[宽窗口与中等窗口的准备]
#sub[宽窗口　$h>=d$]
设 $A=s-d$。在 $d$ 个单初始点行中，内部位置总数设为 $U=sum_(j<d)(m_j-1)$，其余未使用行共 $B=L-d-U$ 个位置。前 $d$ 行最长，故 $U>=d L/h-d$。由式 (1) 取 $t=1,2$ 以及 $n=2d+U+B$ 得
$ A>=B, quad 3A>=U+2B. $
事实上 $d(L-1)/h<=U+d$，把这个上界代入式 (1) 即得。

每行可用不相交的相邻交换，最多共 $P=sum_(j<d) floor((m_j-1)/2)$ 对。任选 $x=min(P,A-B)$ 对做交换。若 $x=P$，每行至多剩一个不动点，将其放在行首并做第 4 页的调整。否则不做调整。

零层连同边界至多贡献 $2d+B+x<=s+d$，因为调整对该窗口无净影响。第二层至多有 $x<=A$ 个非边界点。第一层在 $x=P$ 时为空，否则有
$ U-2x=U+2B-2A<=A $
个非边界点。加回至多 $2d$ 个边界点，每个窗口都不超过 $s+d$。

#sub[中等窗口　$h<d<2h$]
令 $p=2h-d$、$r=d-h$，所以 $p+r=h$，$p+2r=d$。有 $p$ 个单初始点行和 $r$ 个双初始点行。令 $U,V$ 分别为两类行中内部位置总数，即分别把各行的 $m_j-q$ 相加，并记 $A=s+d-2h=s-p$。单初始点行是最短的 $p$ 行，因此
$ U+V=n-2d, quad U<=p(L/h-1). quad (2) $
由 (1) 和 (2) 得以下预算，这里保留了余量，以覆盖位置数的奇偶影响。
#band[
  $ 3A-U &>= 4r+d/h, \
    6A+2p-(2U+V) &>= p+8r+d/h, \
    10A+4p-(3U+2V) &>= p+12r+d/h. $
  #align(right)[(3)]
]
核算时分别取 $t=2,3,4$。将 $2U+V$ 写成 $n-2d+U$，将 $3U+2V$ 写成 $2(n-2d)+U$，用 (2) 代入。三行右边依次化为 $2d-2p+d/h$、$4d-3p+d/h$、$6d-5p+d/h$。

*后续目标*　除第二层外，把每层的非边界点控制在 $A$ 以内，零层计数中扣除被抵消的点。第二层可以利用边界点所在位置，获得额外的余量。

#pagebreak()
#title[中等窗口　怎样安排交换]
沿用 $p,r,U,V,A$。对每行令 $u_j=m_j-q$，定义两类行的配对容量
$ P=sum_(j:q=1) floor(u_j/2), quad Q=sum_(j:q=2) floor(u_j/2). $
这里求和下标指第 $j$ 行所分得的初始点数。式 (3) 保证 $A>=r$。

#sub[单初始点行]
取 $x=min(P,A-r)$ 对不相交的相邻交换，贡献 $x$ 个零层点及 $x$ 个第二层点。若 $x=P$，各行剩下至多一个不动点，放到行首并做第 4 页的调整。否则不调整。记调整的行数为 $c$，余下第一层点数为 $y$。于是
#tab((1fr,1fr,1fr,1fr),
 [条件],[$x$],[$c$],[$y$],
 [$x=P$],[$(U-c)/2$],[$U-2P<=p$],[$0$],
 [$x<P$],[$A-r$],[$0$],[$U-2A+2r$])
由 $3A-U>=4r$ 知后一种情形也有 $y<=A$。另外 $x<=A-r$ 始终成立。

#sub[双初始点行]
先计划 $z$ 对相距二的交换和 $w$ 对相邻交换，使得
$ z<=A-x, quad w<=A-y, quad z+w=min(Q,2A-x-y). $
可先取 $z=min(Q,A-x)$，再取 $w=min(Q-z,A-y)$。逐行分配这些配额，每行总数不超过 $floor(u_j/2)$。此时只分配名额，还没有具体指定位置。

设某行分得 $a$ 个相距二的交换、$b$ 个相邻交换。每两个相距二的交换可占用四个连续位置，在局部序号上交换 $(0,2)$ 和 $(1,3)$。相邻交换各占两个位置。若 $a$ 为奇数且还有空位，用三个连续位置完成最后一个相距二的交换，中间位置不动。

*恰好填满且 $a$ 为奇数时*，放弃一个相距二的交换，保留开头两个位置不动，其余位置按上面的偶数方案处理。再对行首做第 4 页的调整。原计划的 $(0,4)$ 两层就变成了 $(0,2)$，并有一个初始点从超额 $j$ 改到 $j+2h$。记这样修正的行数为 $e$，则 $e<=r$ 且 $e<=z$。

#sub[全部非边界点的精确计数]
#tab((1fr,1fr,1fr,2fr,1fr,1fr),
 [层号],[$0$],[$1$],[$2$],[$3$],[$4$],
 [点数],[$x+z+c$],[$y+w$],[$x+V-2(z+w)+e$],[$w$],[$z-e$])
每个修正行已在 $z$ 中计入一个零层点。只有第一类行的 $c$ 次调整会另加零层点。
#pagebreak()
#title[中等窗口　验证所有窗口]
#sub[不含第二层的窗口]
目标是 $s+d=A+2h$。零层窗口中有 $x+z+c$ 个非边界点，但初始点至少有 $c$ 个移出了该窗口，故总数至多 $x+z+2h<=A+2h$。第一、三、四层的非边界点数分别为 $y+w,w,z-e$，都不超过 $A$。没有其他非边界层号。

#sub[含第二层的窗口]
记非边界第二层点数为 $F=x+V-2(z+w)+e$。这样一个窗口包含超额 $2h$，其左端至少为 $h+1$。

*情况一　$z+w=Q$。*　此时 $V-2Q$ 是内部位置数为奇数的双初始点行数。修正只会发生在内部位置数为偶数的行，这两类行不重叠。所以 $V-2Q+e<=r$，从而
$ F<=x+r<=A . $
加上至多 $2h$ 个边界点即可。

*情况二　$z+w<Q$。*　此时 $z+w=2A-x-y$。调整之前，超额至少为 $h$ 的边界点恰有 $2r$ 个。每个双初始点行贡献一个较晚退出的初始点、一个倒数第二个新点，其余边界点都低于 $h$。调整以后，这个数增加 $c+e$。故只须证明
$ F+c+e<= A+2p , quad "因为" quad 2p+2r=2h . $
这里的 $e$ 在 $F$ 中和边界中各计一次。代入配额后，
$ F+c+e = V+3x+2y-4A+c+2e . $
若 $x<P$，代入 $x=A-r$、$y=U-2x$、$c=0$，再用式 (3) 第二行，
$ F+c+e = 2U+V-5A+r+2e <= A+2p . $
确实，$r+2e<=3r<=p+8r+d/h$。若 $x=P$，则 $2x=U-c$、$y=0$。用式 (3) 第三行，
$ 2(F+c+e) =3U+2V-8A-c+4e <= 2A+4p . $
此处 $4e-c<=4r<=p+12r+d/h$。至此两种情形都满足所需上界。

#band[
  *合并各情形*　当 $L<=d$ 用路径幂。当 $L>d$ 时，$2h<=d$ 用循环排列，$h>=d$ 用单初始点行，其余用两类行。由此 $MT-MD<=d$。结合第 2 页的图族，全部合法参数上的比值上确界恰为 $1$。$square$
]
#pagebreak()
#title[可复核的算例与出处]
#sub[最容易出错的一行]
取 $d=3,h=2,n=10$。此时 $L=7$，第零行的时刻是 $0,2,4,6$，分配两个初始点。其内部只有两个位置，无法把二者做一次相距二的交换。第 6 页的修正给出下面的退出表。记初始点为 $a,b$。
#tab((1fr,1fr,1fr,1fr,1fr),
  [实际时刻],[$0$],[$2$],[$4$],[$6$],
  [新点],[$x_0$],[$x_2$],[$x_4$],[$x_6$],
  [退出点],[$x_0$],[$b$],[$a$],[$x_2$])
这里 $x_0,x_2$ 的超额分别是 $0,4$，即层号 $0,2$。$a,b$ 的超额是 $4,2$。和原计划相比，既要计算新增的第二层点，又要计算进入高区间的初始点。第 7 页的 $2e$ 正是这两部分。

#sub[复算方法]
在仓库根目录运行 #raw("python checks/check.py")，只需 Python 3.10 以上的标准库。程序先按第 1 页的排序下界算出最小可行整数 $s^*$，即满足 $h sum_(i=0)^(n-1) floor(i/s^*)<=d(L-1)$ 的最小正整数，满足 $s^*<=MD$。程序用 $s^*$ 代替 $s$，在窄窗口中从相应的排序下界序列取前 $L$ 项。这只会让待检验的上界更严格。

第一组逐一取 $1<=d<=16$、$1<=L<=6d+8$、$1<=h<=2d+3$，只在需要搜索 Hall 排列的情形把 $L$ 限于 $12$ 以内。第二组取 $3<=d<=27$，$d/2<h<d$，$L$ 取 $9d,12d,32d,63d$。两组共构造并检查 19,669 张图，逐步检验团条件并从实际边集重算度数。其中 4,344 组落在中等窗口，114 组满足 $z+w<Q$。另检查了第 2 页下界图族的四个样本。有限检查只用于核对实现。

#sub[来源与研究边界]
#small[
  [1] Y. Caro 与 C. Zarb，#link("https://arxiv.org/pdf/2612.16300#page=19")[Spreads of degrees in maximal $d$-degenerate graphs]，arXiv:2612.16300v1，第 1 节、引理 30、定理 31、第 35 问及后一段。#linebreak()
  [2] trureturing，#link("https://www.trureturing.org/research/caro-zarb-2026-uniform-additive-conjecture/")[Caro–Zarb's uniform additive conjecture for degree spreads]。该记录给出 $2d-1$ 界及循环构造。本项目复用并适配了其部分 Lean 源码。#linebreak()
  [3] M. Hall, Jr. 的差值定理，参见 R. A. Brualdi 与 M. Newman，#link("https://nvlpubs.nist.gov/nistpubs/jres/74B/jresv74Bn1p37_A1b.pdf#page=1")[An Enumeration Problem for a Congruence Equation]，1970，第 37 页。#linebreak()

  [4–6] Sniper，Agent 47 的#link("https://github.com/FlareZ123/sniper/blob/4e7cd1612a2cd8db7e4040b6fa5418dcf9b81e08/problems/caro-zarb-dtree-degree-spread/im-results/boundary-refinement-agent47.md")[下界构造]与#link("https://github.com/FlareZ123/sniper/blob/80872ef779e4399044f421526ef5be8fe6c0da29/problems/caro-zarb-dtree-degree-spread/im-results/all-order-sharp-coefficient-agent47.md")[固定窗口估计]，Agent 66 的#link("https://github.com/FlareZ123/sniper/blob/8d1eab13e5658f4296e2bdada27bff576b0fdb2e/problems/caro-zarb-dtree-degree-spread/im-results/boundary-sensitive-spread-agent66.md")[小窗口推广]。上述手稿均以仓库中的固定提交为准。

  研究署名为 ChatGPT 6.3 Astra，项目贡献者为 Codex。推导、程序及证明均使用了 AI。仓库中的 #raw("Result.lean") 给出主定理与实数上确界，已通过 Lean 4.31.0 内核检查。本文未经同行评审，不主张首创。
]
