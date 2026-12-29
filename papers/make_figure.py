import numpy as np
import matplotlib.pyplot as plt
from matplotlib.ticker import MultipleLocator
plt.rcParams.update({"font.size":10,"font.family":"DejaVu Sans","axes.spines.top":False,"axes.spines.right":False,"pdf.fonttype":42})
x=np.linspace(0,12,3000); t=np.pi*x
fig,axs=plt.subplots(1,3,figsize=(9,2.75),sharex=True)
for ax,q,c in zip(axs,[5,8,16],["#23789A","#B97A28","#7B629C"]):
    f=(q-4+2*np.cos(t)+2*np.cos(np.sqrt(2)*t))/q
    ax.plot(x,f,color=c,lw=1.25)
    ax.axhline(0,color="#444444",lw=.8)
    ax.axhline((q-8)/q,color=c,ls="--",lw=.9,alpha=.8)
    ax.set_title(f"$q={q}$, $N={q*q}$",pad=7)
    ax.set_xlabel(r"$t/\pi$")
    ax.set_ylim(-.7,1.08)
    ax.set_xlim(0,12); ax.xaxis.set_major_locator(MultipleLocator(4))
    ax.grid(axis="y",alpha=.16)
axs[0].set_ylabel(r"$F(t)/q$")
for ax,lab in zip(axs,["Exact","Approximate only","Separated"]):
    ax.text(.03,.94,lab,transform=ax.transAxes,ha="left",va="top",fontsize=8.5,
            bbox={"facecolor":"white","edgecolor":"none","alpha":.82,"pad":2})
fig.tight_layout(pad=1.1,w_pad=.9)
fig.savefig("threshold.pdf",bbox_inches="tight")
