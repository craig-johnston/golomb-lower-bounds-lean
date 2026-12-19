import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209878 : CertTree := (.conflictDup 0 3 8 11)
theorem t209878_ok : checkTreeNode 12 85 16 [1,8,11,14,12,4,6,7,15,3,2] [] [] t209878 = true := by
  decide +kernel
def t209877 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209877_ok : checkTreeNode 12 85 16 [1,8,11,14,12,4,6,7,0,3,2] [15] [] t209877 = true := by
  decide +kernel
def t209876 : CertTree := (.conflictDup 0 4 7 10)
theorem t209876_ok : checkTreeNode 12 85 16 [1,7,12,9,13,4,6,15,11,3,2] [] [] t209876 = true := by
  decide +kernel
def t209875 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t209875_ok : checkTreeNode 12 85 16 [1,7,12,9,13,4,6,0,11,3,2] [15] [] t209875 = true := by
  decide +kernel
def t206796 : CertTree := (.conflictDup 5 8 8 10)
theorem t206796_ok : checkTreeNode 12 85 15 [1,8,0,12,11,4,6,7,14,3,2] [] [] t206796 = true := by
  decide +kernel
def t206795 : CertTree := (.conflictDup 0 3 3 5)
theorem t206795_ok : checkTreeNode 12 85 15 [1,8,14,12,11,4,6,7,0,3,2] [] [] t206795 = true := by
  decide +kernel
def t206794 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206794_ok : checkTreeNode 12 85 15 [1,8,0,12,11,4,6,7,0,3,2] [14] [] t206794 = true := by
  decide +kernel
def t206793 : CertTree := (.conflictDup 5 8 8 10)
theorem t206793_ok : checkTreeNode 12 85 15 [1,8,0,11,12,4,6,7,14,3,2] [] [] t206793 = true := by
  decide +kernel
def t206792 : CertTree := (.conflictDup 1 3 4 7)
theorem t206792_ok : checkTreeNode 12 85 15 [1,8,14,11,12,4,6,7,0,3,2] [] [] t206792 = true := by
  decide +kernel
def t206791 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206791_ok : checkTreeNode 12 85 15 [1,8,0,11,12,4,6,7,0,3,2] [14] [] t206791 = true := by
  decide +kernel
def t206790 : CertTree := (.conflictDup 5 8 8 10)
theorem t206790_ok : checkTreeNode 12 85 15 [1,8,12,11,0,4,6,7,14,3,2] [] [] t206790 = true := by
  decide +kernel
def t206789 : CertTree := (.conflictDup 1 4 4 8)
theorem t206789_ok : checkTreeNode 12 85 15 [1,8,12,11,14,4,6,7,0,3,2] [] [] t206789 = true := by
  decide +kernel
def t206788 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t206788_ok : checkTreeNode 12 85 15 [1,8,12,11,0,4,6,7,0,3,2] [14] [] t206788 = true := by
  decide +kernel
def t206787 : CertTree := (.conflictDup 1 3 8 11)
theorem t206787_ok : checkTreeNode 12 85 15 [1,8,11,0,12,4,6,7,14,3,2] [] [] t206787 = true := by
  decide +kernel
def t206786 : CertTree := (.branch false t209877 [(8,t209878)])
theorem t206786_ok : checkTreeNode 12 85 15 [1,8,11,14,12,4,6,7,0,3,2] [] [] t206786 = true := by
  dsimp only [t206786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209877_ok,t209878_ok]
  decide +kernel
def t206785 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206785_ok : checkTreeNode 12 85 15 [1,8,11,0,12,4,6,7,0,3,2] [14] [] t206785 = true := by
  decide +kernel
def t206784 : CertTree := (.conflictDup 1 3 8 11)
theorem t206784_ok : checkTreeNode 12 85 15 [1,8,11,12,0,4,6,7,14,3,2] [] [] t206784 = true := by
  decide +kernel
def t206783 : CertTree := (.conflictDup 1 4 4 8)
theorem t206783_ok : checkTreeNode 12 85 15 [1,8,11,12,14,4,6,7,0,3,2] [] [] t206783 = true := by
  decide +kernel
def t206782 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t206782_ok : checkTreeNode 12 85 15 [1,8,11,12,0,4,6,7,0,3,2] [14] [] t206782 = true := by
  decide +kernel
def t206781 : CertTree := (.conflictDup 4 7 8 11)
theorem t206781_ok : checkTreeNode 12 85 15 [1,7,0,11,9,4,6,12,14,3,2] [] [] t206781 = true := by
  decide +kernel
def t206780 : CertTree := (.conflictDup 0 3 5 8)
theorem t206780_ok : checkTreeNode 12 85 15 [1,7,14,11,9,4,6,12,0,3,2] [] [] t206780 = true := by
  decide +kernel
def t206779 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206779_ok : checkTreeNode 12 85 15 [1,7,0,11,9,4,6,12,0,3,2] [14] [] t206779 = true := by
  decide +kernel
def t206778 : CertTree := (.branch false t209875 [(7,t209876)])
theorem t206778_ok : checkTreeNode 12 85 15 [1,7,12,9,13,4,6,0,11,3,2] [] [] t206778 = true := by
  dsimp only [t206778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209875_ok,t209876_ok]
  decide +kernel
def t197858 : CertTree := (.branch false t206794 [(2,t206795),(8,t206796)])
theorem t197858_ok : checkTreeNode 12 85 14 [1,8,0,12,11,4,6,7,0,3,2] [] [] t197858 = true := by
  dsimp only [t197858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206794_ok,t206795_ok,t206796_ok]
  decide +kernel
def t197857 : CertTree := (.branch false t206791 [(2,t206792),(8,t206793)])
theorem t197857_ok : checkTreeNode 12 85 14 [1,8,0,11,12,4,6,7,0,3,2] [] [] t197857 = true := by
  dsimp only [t197857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206791_ok,t206792_ok,t206793_ok]
  decide +kernel
def t197856 : CertTree := (.branch false t206788 [(4,t206789),(8,t206790)])
theorem t197856_ok : checkTreeNode 12 85 14 [1,8,12,11,0,4,6,7,0,3,2] [] [] t197856 = true := by
  dsimp only [t197856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206788_ok,t206789_ok,t206790_ok]
  decide +kernel
def t197855 : CertTree := (.branch false t206785 [(3,t206786),(8,t206787)])
theorem t197855_ok : checkTreeNode 12 85 14 [1,8,11,0,12,4,6,7,0,3,2] [] [] t197855 = true := by
  dsimp only [t197855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206785_ok,t206786_ok,t206787_ok]
  decide +kernel
def t197854 : CertTree := (.branch false t206782 [(4,t206783),(8,t206784)])
theorem t197854_ok : checkTreeNode 12 85 14 [1,8,11,12,0,4,6,7,0,3,2] [] [] t197854 = true := by
  dsimp only [t197854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206782_ok,t206783_ok,t206784_ok]
  decide +kernel
def t197853 : CertTree := (.conflictDup 5 8 8 11)
theorem t197853_ok : checkTreeNode 12 85 14 [1,11,9,7,0,4,6,8,13,3,2] [] [] t197853 = true := by
  decide +kernel
def t197852 : CertTree := (.conflictDup 1 3 3 5)
theorem t197852_ok : checkTreeNode 12 85 14 [1,11,9,7,13,4,6,8,0,3,2] [] [] t197852 = true := by
  decide +kernel
def t197851 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197851_ok : checkTreeNode 12 85 14 [1,11,9,7,0,4,6,8,0,3,2] [13] [] t197851 = true := by
  decide +kernel
def t197850 : CertTree := (.conflictDup 4 7 7 9)
theorem t197850_ok : checkTreeNode 12 85 14 [1,8,0,7,13,4,6,12,11,3,2] [] [] t197850 = true := by
  decide +kernel
def t197849 : CertTree := (.conflictDup 1 4 7 11)
theorem t197849_ok : checkTreeNode 12 85 14 [1,8,13,7,0,4,6,12,11,3,2] [] [] t197849 = true := by
  decide +kernel
def t197848 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197848_ok : checkTreeNode 12 85 14 [1,8,0,7,0,4,6,12,11,3,2] [13] [] t197848 = true := by
  decide +kernel
def t197847 : CertTree := (.conflictDup 1 4 7 10)
theorem t197847_ok : checkTreeNode 12 85 14 [1,8,12,7,0,4,6,13,11,3,2] [] [] t197847 = true := by
  decide +kernel
def t197846 : CertTree := (.conflictDup 1 3 3 5)
theorem t197846_ok : checkTreeNode 12 85 14 [1,8,12,7,13,4,6,0,11,3,2] [] [] t197846 = true := by
  decide +kernel
def t197845 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t197845_ok : checkTreeNode 12 85 14 [1,8,12,7,0,4,6,0,11,3,2] [13] [] t197845 = true := by
  decide +kernel
def t197844 : CertTree := (.conflictDup 4 6 8 10)
theorem t197844_ok : checkTreeNode 12 85 14 [1,8,0,7,12,4,6,11,13,3,2] [] [] t197844 = true := by
  decide +kernel
def t197843 : CertTree := (.conflictDup 1 3 5 8)
theorem t197843_ok : checkTreeNode 12 85 14 [1,8,13,7,12,4,6,11,0,3,2] [] [] t197843 = true := by
  decide +kernel
def t197842 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197842_ok : checkTreeNode 12 85 14 [1,8,0,7,12,4,6,11,0,3,2] [13] [] t197842 = true := by
  decide +kernel
def t197841 : CertTree := (.conflictDup 1 3 6 8)
theorem t197841_ok : checkTreeNode 12 85 14 [1,8,11,7,0,4,6,13,12,3,2] [] [] t197841 = true := by
  decide +kernel
def t197840 : CertTree := (.conflictDup 4 6 8 11)
theorem t197840_ok : checkTreeNode 12 85 14 [1,8,11,7,13,4,6,0,12,3,2] [] [] t197840 = true := by
  decide +kernel
def t197839 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t197839_ok : checkTreeNode 12 85 14 [1,8,11,7,0,4,6,0,12,3,2] [13] [] t197839 = true := by
  decide +kernel
def t197838 : CertTree := (.conflictDup 0 3 8 10)
theorem t197838_ok : checkTreeNode 12 85 14 [1,8,7,12,0,4,6,11,13,3,2] [] [] t197838 = true := by
  decide +kernel
def t197837 : CertTree := (.conflictDup 4 6 6 8)
theorem t197837_ok : checkTreeNode 12 85 14 [1,8,7,12,13,4,6,11,0,3,2] [] [] t197837 = true := by
  decide +kernel
def t197836 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197836_ok : checkTreeNode 12 85 14 [1,8,7,12,0,4,6,11,0,3,2] [13] [] t197836 = true := by
  decide +kernel
def t197835 : CertTree := (.conflictDup 4 6 8 10)
theorem t197835_ok : checkTreeNode 12 85 14 [1,7,0,11,12,4,6,9,13,3,2] [] [] t197835 = true := by
  decide +kernel
def t197834 : CertTree := (.conflictDup 1 4 4 8)
theorem t197834_ok : checkTreeNode 12 85 14 [1,7,13,11,12,4,6,9,0,3,2] [] [] t197834 = true := by
  decide +kernel
def t197833 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197833_ok : checkTreeNode 12 85 14 [1,7,0,11,12,4,6,9,0,3,2] [13] [] t197833 = true := by
  decide +kernel
def t197832 : CertTree := (.branch false t206779 [(2,t206780),(8,t206781)])
theorem t197832_ok : checkTreeNode 12 85 14 [1,7,0,11,9,4,6,12,0,3,2] [] [] t197832 = true := by
  dsimp only [t197832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206779_ok,t206780_ok,t206781_ok]
  decide +kernel
def t197831 : CertTree := (.conflictDup 3 6 7 10)
theorem t197831_ok : checkTreeNode 12 85 14 [1,7,0,9,13,4,6,12,11,3,2] [] [] t197831 = true := by
  decide +kernel
def t197830 : CertTree := (.conflictDup 1 4 6 9)
theorem t197830_ok : checkTreeNode 12 85 14 [1,7,13,9,0,4,6,12,11,3,2] [] [] t197830 = true := by
  decide +kernel
def t197829 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197829_ok : checkTreeNode 12 85 14 [1,7,0,9,0,4,6,12,11,3,2] [13] [] t197829 = true := by
  decide +kernel
def t197828 : CertTree := (.conflictDup 0 4 7 11)
theorem t197828_ok : checkTreeNode 12 85 14 [1,7,12,9,0,4,6,13,11,3,2] [] [] t197828 = true := by
  decide +kernel
def t197827 : CertTree := (.advance 8 10 t206778)
theorem t197827_ok : checkTreeNode 12 85 14 [1,7,12,9,13,4,6,0,11,3,2] [] [] t197827 = true := by
  dsimp only [t197827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206778_ok]
  decide +kernel
def t197826 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t197826_ok : checkTreeNode 12 85 14 [1,7,12,9,0,4,6,0,11,3,2] [13] [] t197826 = true := by
  decide +kernel
def t197825 : CertTree := (.conflictDup 6 8 8 11)
theorem t197825_ok : checkTreeNode 12 85 14 [1,7,0,9,11,4,6,12,13,3,2] [] [] t197825 = true := by
  decide +kernel
def t197824 : CertTree := (.conflictDup 2 4 5 8)
theorem t197824_ok : checkTreeNode 12 85 14 [1,7,13,9,11,4,6,12,0,3,2] [] [] t197824 = true := by
  decide +kernel
def t197823 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197823_ok : checkTreeNode 12 85 14 [1,7,0,9,11,4,6,12,0,3,2] [13] [] t197823 = true := by
  decide +kernel
def t197822 : CertTree := (.conflictDup 0 4 7 10)
theorem t197822_ok : checkTreeNode 12 85 14 [1,7,11,9,0,4,6,13,12,3,2] [] [] t197822 = true := by
  decide +kernel
def t197821 : CertTree := (.conflictDup 4 6 8 11)
theorem t197821_ok : checkTreeNode 12 85 14 [1,7,11,9,13,4,6,0,12,3,2] [] [] t197821 = true := by
  decide +kernel
def t197820 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t197820_ok : checkTreeNode 12 85 14 [1,7,11,9,0,4,6,0,12,3,2] [13] [] t197820 = true := by
  decide +kernel
def t197819 : CertTree := (.conflictDup 1 3 8 11)
theorem t197819_ok : checkTreeNode 12 85 14 [1,7,11,9,12,4,6,0,13,3,2] [] [] t197819 = true := by
  decide +kernel
def t197818 : CertTree := (.conflictDup 0 3 6 8)
theorem t197818_ok : checkTreeNode 12 85 14 [1,7,11,9,12,4,6,13,0,3,2] [] [] t197818 = true := by
  decide +kernel
def t197817 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t197817_ok : checkTreeNode 12 85 14 [1,7,11,9,12,4,6,0,0,3,2] [13] [] t197817 = true := by
  decide +kernel
def t197816 : CertTree := (.conflictDup 6 8 8 11)
theorem t197816_ok : checkTreeNode 12 85 14 [1,7,9,0,11,4,6,12,13,3,2] [] [] t197816 = true := by
  decide +kernel
def t197815 : CertTree := (.conflictDup 2 4 5 8)
theorem t197815_ok : checkTreeNode 12 85 14 [1,7,9,13,11,4,6,12,0,3,2] [] [] t197815 = true := by
  decide +kernel
def t197814 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197814_ok : checkTreeNode 12 85 14 [1,7,9,0,11,4,6,12,0,3,2] [13] [] t197814 = true := by
  decide +kernel
def t197813 : CertTree := (.conflictDup 6 8 8 11)
theorem t197813_ok : checkTreeNode 12 85 14 [1,7,9,11,0,4,6,12,13,3,2] [] [] t197813 = true := by
  decide +kernel
def t197812 : CertTree := (.conflictDup 0 3 4 6)
theorem t197812_ok : checkTreeNode 12 85 14 [1,7,9,11,13,4,6,12,0,3,2] [] [] t197812 = true := by
  decide +kernel
def t197811 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197811_ok : checkTreeNode 12 85 14 [1,7,9,11,0,4,6,12,0,3,2] [13] [] t197811 = true := by
  decide +kernel
def t178385 : CertTree := (.conflictDup 5 8 8 11)
theorem t178385_ok : checkTreeNode 12 85 13 [1,8,0,0,11,4,6,7,12,3,2] [] [] t178385 = true := by
  decide +kernel
def t178384 : CertTree := (.advance 6 8 t197858)
theorem t178384_ok : checkTreeNode 12 85 13 [1,8,0,12,11,4,6,7,0,3,2] [] [] t178384 = true := by
  dsimp only [t178384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197858_ok]
  decide +kernel
def t178383 : CertTree := (.conflictDup 0 3 4 7)
theorem t178383_ok : checkTreeNode 12 85 13 [1,8,12,0,11,4,6,7,0,3,2] [] [] t178383 = true := by
  decide +kernel
def t178382 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t178382_ok : checkTreeNode 12 85 13 [1,8,0,0,11,4,6,7,0,3,2] [12] [] t178382 = true := by
  decide +kernel
def t178381 : CertTree := (.conflictDup 5 8 8 11)
theorem t178381_ok : checkTreeNode 12 85 13 [1,8,0,11,0,4,6,7,12,3,2] [] [] t178381 = true := by
  decide +kernel
def t178380 : CertTree := (.advance 6 8 t197857)
theorem t178380_ok : checkTreeNode 12 85 13 [1,8,0,11,12,4,6,7,0,3,2] [] [] t178380 = true := by
  dsimp only [t178380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197857_ok]
  decide +kernel
def t178379 : CertTree := (.advance 6 8 t197856)
theorem t178379_ok : checkTreeNode 12 85 13 [1,8,12,11,0,4,6,7,0,3,2] [] [] t178379 = true := by
  dsimp only [t178379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197856_ok]
  decide +kernel
def t178378 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t178378_ok : checkTreeNode 12 85 13 [1,8,0,11,0,4,6,7,0,3,2] [12] [] t178378 = true := by
  decide +kernel
def t178377 : CertTree := (.conflictDup 5 8 8 11)
theorem t178377_ok : checkTreeNode 12 85 13 [1,8,11,0,0,4,6,7,12,3,2] [] [] t178377 = true := by
  decide +kernel
def t178376 : CertTree := (.advance 6 8 t197855)
theorem t178376_ok : checkTreeNode 12 85 13 [1,8,11,0,12,4,6,7,0,3,2] [] [] t178376 = true := by
  dsimp only [t178376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197855_ok]
  decide +kernel
def t178375 : CertTree := (.advance 6 8 t197854)
theorem t178375_ok : checkTreeNode 12 85 13 [1,8,11,12,0,4,6,7,0,3,2] [] [] t178375 = true := by
  dsimp only [t178375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197854_ok]
  decide +kernel
def t178374 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t178374_ok : checkTreeNode 12 85 13 [1,8,11,0,0,4,6,7,0,3,2] [12] [] t178374 = true := by
  decide +kernel
def t178373 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t178373_ok : checkTreeNode 12 85 13 [1,0,9,7,0,4,6,12,8,3,2] [] [] t178373 = true := by
  decide +kernel
def t178372 : CertTree := (.conflictDup 2 4 4 6)
theorem t178372_ok : checkTreeNode 12 85 13 [1,0,9,7,12,4,6,0,8,3,2] [] [] t178372 = true := by
  decide +kernel
def t178371 : CertTree := (.conflictDup 0 2 8 11)
theorem t178371_ok : checkTreeNode 12 85 13 [1,12,9,7,0,4,6,0,8,3,2] [] [] t178371 = true := by
  decide +kernel
def t178370 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t178370_ok : checkTreeNode 12 85 13 [1,0,9,7,0,4,6,0,8,3,2] [12] [] t178370 = true := by
  decide +kernel
def t178369 : CertTree := (.branch false t197851 [(4,t197852),(8,t197853)])
theorem t178369_ok : checkTreeNode 12 85 13 [1,11,9,7,0,4,6,8,0,3,2] [] [] t178369 = true := by
  dsimp only [t178369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197851_ok,t197852_ok,t197853_ok]
  decide +kernel
def t178368 : CertTree := (.branch false t197848 [(2,t197849),(4,t197850)])
theorem t178368_ok : checkTreeNode 12 85 13 [1,8,0,7,0,4,6,12,11,3,2] [] [] t178368 = true := by
  dsimp only [t178368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197848_ok,t197849_ok,t197850_ok]
  decide +kernel
def t178367 : CertTree := (.conflictDup 4 6 8 11)
theorem t178367_ok : checkTreeNode 12 85 13 [1,8,0,7,12,4,6,0,11,3,2] [] [] t178367 = true := by
  decide +kernel
def t178366 : CertTree := (.branch false t197845 [(4,t197846),(7,t197847)])
theorem t178366_ok : checkTreeNode 12 85 13 [1,8,12,7,0,4,6,0,11,3,2] [] [] t178366 = true := by
  dsimp only [t178366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197845_ok,t197846_ok,t197847_ok]
  decide +kernel
def t178365 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t178365_ok : checkTreeNode 12 85 13 [1,8,0,7,0,4,6,0,11,3,2] [12] [] t178365 = true := by
  decide +kernel
def t178364 : CertTree := (.conflictDup 6 8 8 11)
theorem t178364_ok : checkTreeNode 12 85 13 [1,8,0,7,0,4,6,11,12,3,2] [] [] t178364 = true := by
  decide +kernel
def t178363 : CertTree := (.branch false t197842 [(2,t197843),(8,t197844)])
theorem t178363_ok : checkTreeNode 12 85 13 [1,8,0,7,12,4,6,11,0,3,2] [] [] t178363 = true := by
  dsimp only [t178363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197842_ok,t197843_ok,t197844_ok]
  decide +kernel
def t178362 : CertTree := (.conflictDup 0 3 5 8)
theorem t178362_ok : checkTreeNode 12 85 13 [1,8,12,7,0,4,6,11,0,3,2] [] [] t178362 = true := by
  decide +kernel
def t178361 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t178361_ok : checkTreeNode 12 85 13 [1,8,0,7,0,4,6,11,0,3,2] [12] [] t178361 = true := by
  decide +kernel
def t178360 : CertTree := (.conflictDup 4 6 8 10)
theorem t178360_ok : checkTreeNode 12 85 13 [1,8,0,7,11,4,6,0,12,3,2] [] [] t178360 = true := by
  decide +kernel
def t178359 : CertTree := (.conflictDup 3 5 6 8)
theorem t178359_ok : checkTreeNode 12 85 13 [1,8,0,7,11,4,6,12,0,3,2] [] [] t178359 = true := by
  decide +kernel
def t178358 : CertTree := (.conflictDup 0 3 4 7)
theorem t178358_ok : checkTreeNode 12 85 13 [1,8,12,7,11,4,6,0,0,3,2] [] [] t178358 = true := by
  decide +kernel
def t178357 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t178357_ok : checkTreeNode 12 85 13 [1,8,0,7,11,4,6,0,0,3,2] [12] [] t178357 = true := by
  decide +kernel
def t178356 : CertTree := (.branch false t197839 [(4,t197840),(7,t197841)])
theorem t178356_ok : checkTreeNode 12 85 13 [1,8,11,7,0,4,6,0,12,3,2] [] [] t178356 = true := by
  dsimp only [t178356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197839_ok,t197840_ok,t197841_ok]
  decide +kernel
def t178355 : CertTree := (.conflictDup 2 4 6 8)
theorem t178355_ok : checkTreeNode 12 85 13 [1,8,11,7,0,4,6,12,0,3,2] [] [] t178355 = true := by
  decide +kernel
def t178354 : CertTree := (.conflictDup 1 3 3 5)
theorem t178354_ok : checkTreeNode 12 85 13 [1,8,11,7,12,4,6,0,0,3,2] [] [] t178354 = true := by
  decide +kernel
def t178353 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t178353_ok : checkTreeNode 12 85 13 [1,8,11,7,0,4,6,0,0,3,2] [12] [] t178353 = true := by
  decide +kernel
def t178352 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t178352_ok : checkTreeNode 12 85 13 [1,0,7,9,0,4,6,12,8,3,2] [] [] t178352 = true := by
  decide +kernel
def t178351 : CertTree := (.conflictDup 2 4 4 6)
theorem t178351_ok : checkTreeNode 12 85 13 [1,0,7,9,12,4,6,0,8,3,2] [] [] t178351 = true := by
  decide +kernel
def t178350 : CertTree := (.conflictDup 0 2 8 11)
theorem t178350_ok : checkTreeNode 12 85 13 [1,12,7,9,0,4,6,0,8,3,2] [] [] t178350 = true := by
  decide +kernel
def t178349 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t178349_ok : checkTreeNode 12 85 13 [1,0,7,9,0,4,6,0,8,3,2] [12] [] t178349 = true := by
  decide +kernel
def t178348 : CertTree := (.conflictDup 6 8 8 11)
theorem t178348_ok : checkTreeNode 12 85 13 [1,8,7,0,0,4,6,11,12,3,2] [] [] t178348 = true := by
  decide +kernel
def t178347 : CertTree := (.conflictDup 0 3 4 6)
theorem t178347_ok : checkTreeNode 12 85 13 [1,8,7,0,12,4,6,11,0,3,2] [] [] t178347 = true := by
  decide +kernel
def t178346 : CertTree := (.branch false t197836 [(4,t197837),(8,t197838)])
theorem t178346_ok : checkTreeNode 12 85 13 [1,8,7,12,0,4,6,11,0,3,2] [] [] t178346 = true := by
  dsimp only [t178346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197836_ok,t197837_ok,t197838_ok]
  decide +kernel
def t178345 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t178345_ok : checkTreeNode 12 85 13 [1,8,7,0,0,4,6,11,0,3,2] [12] [] t178345 = true := by
  decide +kernel
def t178344 : CertTree := (.conflictDup 1 3 8 10)
theorem t178344_ok : checkTreeNode 12 85 13 [1,8,7,11,0,4,6,0,12,3,2] [] [] t178344 = true := by
  decide +kernel
def t178343 : CertTree := (.conflictDup 2 4 6 8)
theorem t178343_ok : checkTreeNode 12 85 13 [1,8,7,11,0,4,6,12,0,3,2] [] [] t178343 = true := by
  decide +kernel
def t178342 : CertTree := (.conflictDup 0 3 4 6)
theorem t178342_ok : checkTreeNode 12 85 13 [1,8,7,11,12,4,6,0,0,3,2] [] [] t178342 = true := by
  decide +kernel
def t178341 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t178341_ok : checkTreeNode 12 85 13 [1,8,7,11,0,4,6,0,0,3,2] [12] [] t178341 = true := by
  decide +kernel
def t178340 : CertTree := (.conflictDup 6 8 8 10)
theorem t178340_ok : checkTreeNode 12 85 13 [1,7,0,11,0,4,6,9,12,3,2] [] [] t178340 = true := by
  decide +kernel
def t178339 : CertTree := (.branch false t197833 [(2,t197834),(8,t197835)])
theorem t178339_ok : checkTreeNode 12 85 13 [1,7,0,11,12,4,6,9,0,3,2] [] [] t178339 = true := by
  dsimp only [t178339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197833_ok,t197834_ok,t197835_ok]
  decide +kernel
def t178338 : CertTree := (.conflictDup 1 3 5 8)
theorem t178338_ok : checkTreeNode 12 85 13 [1,7,12,11,0,4,6,9,0,3,2] [] [] t178338 = true := by
  decide +kernel
def t178337 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t178337_ok : checkTreeNode 12 85 13 [1,7,0,11,0,4,6,9,0,3,2] [12] [] t178337 = true := by
  decide +kernel
def t178336 : CertTree := (.conflictDup 6 8 8 11)
theorem t178336_ok : checkTreeNode 12 85 13 [1,7,0,0,9,4,6,11,12,3,2] [] [] t178336 = true := by
  decide +kernel
def t178335 : CertTree := (.conflictDup 3 5 5 8)
theorem t178335_ok : checkTreeNode 12 85 13 [1,7,0,12,9,4,6,11,0,3,2] [] [] t178335 = true := by
  decide +kernel
def t178334 : CertTree := (.conflictDup 1 3 4 7)
theorem t178334_ok : checkTreeNode 12 85 13 [1,7,12,0,9,4,6,11,0,3,2] [] [] t178334 = true := by
  decide +kernel
def t178333 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t178333_ok : checkTreeNode 12 85 13 [1,7,0,0,9,4,6,11,0,3,2] [12] [] t178333 = true := by
  decide +kernel
def t178332 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t178332_ok : checkTreeNode 12 85 13 [1,7,0,11,9,4,6,0,12,3,2] [] [] t178332 = true := by
  decide +kernel
def t178331 : CertTree := (.advance 4 6 t197832)
theorem t178331_ok : checkTreeNode 12 85 13 [1,7,0,11,9,4,6,12,0,3,2] [] [] t178331 = true := by
  dsimp only [t178331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197832_ok]
  decide +kernel
def t178330 : CertTree := (.conflictDup 1 3 4 7)
theorem t178330_ok : checkTreeNode 12 85 13 [1,7,12,11,9,4,6,0,0,3,2] [] [] t178330 = true := by
  decide +kernel
def t178329 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t178329_ok : checkTreeNode 12 85 13 [1,7,0,11,9,4,6,0,0,3,2] [12] [] t178329 = true := by
  decide +kernel
def t178328 : CertTree := (.branch false t197829 [(2,t197830),(4,t197831)])
theorem t178328_ok : checkTreeNode 12 85 13 [1,7,0,9,0,4,6,12,11,3,2] [] [] t178328 = true := by
  dsimp only [t178328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197829_ok,t197830_ok,t197831_ok]
  decide +kernel
def t178327 : CertTree := (.conflictDup 4 6 8 11)
theorem t178327_ok : checkTreeNode 12 85 13 [1,7,0,9,12,4,6,0,11,3,2] [] [] t178327 = true := by
  decide +kernel
def t178326 : CertTree := (.branch false t197826 [(4,t197827),(7,t197828)])
theorem t178326_ok : checkTreeNode 12 85 13 [1,7,12,9,0,4,6,0,11,3,2] [] [] t178326 = true := by
  dsimp only [t178326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197826_ok,t197827_ok,t197828_ok]
  decide +kernel
def t178325 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t178325_ok : checkTreeNode 12 85 13 [1,7,0,9,0,4,6,0,11,3,2] [12] [] t178325 = true := by
  decide +kernel
def t178324 : CertTree := (.conflictDup 6 8 8 11)
theorem t178324_ok : checkTreeNode 12 85 13 [1,7,0,9,0,4,6,11,12,3,2] [] [] t178324 = true := by
  decide +kernel
def t178323 : CertTree := (.conflictDup 3 5 5 8)
theorem t178323_ok : checkTreeNode 12 85 13 [1,7,0,9,12,4,6,11,0,3,2] [] [] t178323 = true := by
  decide +kernel
def t178322 : CertTree := (.conflictDup 2 4 5 8)
theorem t178322_ok : checkTreeNode 12 85 13 [1,7,12,9,0,4,6,11,0,3,2] [] [] t178322 = true := by
  decide +kernel
def t178321 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t178321_ok : checkTreeNode 12 85 13 [1,7,0,9,0,4,6,11,0,3,2] [12] [] t178321 = true := by
  decide +kernel
def t178320 : CertTree := (.conflictDup 4 6 8 10)
theorem t178320_ok : checkTreeNode 12 85 13 [1,7,0,9,11,4,6,0,12,3,2] [] [] t178320 = true := by
  decide +kernel
def t178319 : CertTree := (.branch false t197823 [(2,t197824),(8,t197825)])
theorem t178319_ok : checkTreeNode 12 85 13 [1,7,0,9,11,4,6,12,0,3,2] [] [] t178319 = true := by
  dsimp only [t178319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197823_ok,t197824_ok,t197825_ok]
  decide +kernel
def t178318 : CertTree := (.conflictDup 2 4 4 7)
theorem t178318_ok : checkTreeNode 12 85 13 [1,7,12,9,11,4,6,0,0,3,2] [] [] t178318 = true := by
  decide +kernel
def t178317 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t178317_ok : checkTreeNode 12 85 13 [1,7,0,9,11,4,6,0,0,3,2] [12] [] t178317 = true := by
  decide +kernel
def t178316 : CertTree := (.branch false t197820 [(4,t197821),(7,t197822)])
theorem t178316_ok : checkTreeNode 12 85 13 [1,7,11,9,0,4,6,0,12,3,2] [] [] t178316 = true := by
  dsimp only [t178316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197820_ok,t197821_ok,t197822_ok]
  decide +kernel
def t178315 : CertTree := (.conflictDup 1 3 6 8)
theorem t178315_ok : checkTreeNode 12 85 13 [1,7,11,9,0,4,6,12,0,3,2] [] [] t178315 = true := by
  decide +kernel
def t178314 : CertTree := (.branch false t197817 [(7,t197818),(8,t197819)])
theorem t178314_ok : checkTreeNode 12 85 13 [1,7,11,9,12,4,6,0,0,3,2] [] [] t178314 = true := by
  dsimp only [t178314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197817_ok,t197818_ok,t197819_ok]
  decide +kernel
def t178313 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t178313_ok : checkTreeNode 12 85 13 [1,7,11,9,0,4,6,0,0,3,2] [12] [] t178313 = true := by
  decide +kernel
def t178312 : CertTree := (.conflictDup 0 3 8 11)
theorem t178312_ok : checkTreeNode 12 85 13 [1,7,9,0,11,4,6,0,12,3,2] [] [] t178312 = true := by
  decide +kernel
def t178311 : CertTree := (.branch false t197814 [(3,t197815),(8,t197816)])
theorem t178311_ok : checkTreeNode 12 85 13 [1,7,9,0,11,4,6,12,0,3,2] [] [] t178311 = true := by
  dsimp only [t178311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197814_ok,t197815_ok,t197816_ok]
  decide +kernel
def t178310 : CertTree := (.conflictDup 2 4 4 7)
theorem t178310_ok : checkTreeNode 12 85 13 [1,7,9,12,11,4,6,0,0,3,2] [] [] t178310 = true := by
  decide +kernel
def t178309 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t178309_ok : checkTreeNode 12 85 13 [1,7,9,0,11,4,6,0,0,3,2] [12] [] t178309 = true := by
  decide +kernel
def t178308 : CertTree := (.conflictDup 0 3 8 11)
theorem t178308_ok : checkTreeNode 12 85 13 [1,7,9,11,0,4,6,0,12,3,2] [] [] t178308 = true := by
  decide +kernel
def t178307 : CertTree := (.branch false t197811 [(4,t197812),(8,t197813)])
theorem t178307_ok : checkTreeNode 12 85 13 [1,7,9,11,0,4,6,12,0,3,2] [] [] t178307 = true := by
  dsimp only [t178307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197811_ok,t197812_ok,t197813_ok]
  decide +kernel
def t178306 : CertTree := (.conflictDup 1 3 4 6)
theorem t178306_ok : checkTreeNode 12 85 13 [1,7,9,11,12,4,6,0,0,3,2] [] [] t178306 = true := by
  decide +kernel
def t178305 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t178305_ok : checkTreeNode 12 85 13 [1,7,9,11,0,4,6,0,0,3,2] [12] [] t178305 = true := by
  decide +kernel
def t145665 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t145665_ok : checkTreeNode 12 85 12 [1,8,0,0,0,4,6,7,11,3,2] [] [] t145665 = true := by
  decide +kernel
def t145664 : CertTree := (.branch false t178382 [(2,t178383),(3,t178384),(8,t178385)])
theorem t145664_ok : checkTreeNode 12 85 12 [1,8,0,0,11,4,6,7,0,3,2] [] [] t145664 = true := by
  dsimp only [t145664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178382_ok,t178383_ok,t178384_ok,t178385_ok]
  decide +kernel
def t145663 : CertTree := (.branch false t178378 [(2,t178379),(4,t178380),(8,t178381)])
theorem t145663_ok : checkTreeNode 12 85 12 [1,8,0,11,0,4,6,7,0,3,2] [] [] t145663 = true := by
  dsimp only [t145663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178378_ok,t178379_ok,t178380_ok,t178381_ok]
  decide +kernel
def t145662 : CertTree := (.branch false t178374 [(3,t178375),(4,t178376),(8,t178377)])
theorem t145662_ok : checkTreeNode 12 85 12 [1,8,11,0,0,4,6,7,0,3,2] [] [] t145662 = true := by
  dsimp only [t145662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178374_ok,t178375_ok,t178376_ok,t178377_ok]
  decide +kernel
def t145661 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t145661_ok : checkTreeNode 12 85 12 [1,8,0,0,0,4,6,7,0,3,2] [11] [] t145661 = true := by
  decide +kernel
def t145660 : CertTree := (.branch false t178370 [(1,t178371),(4,t178372),(7,t178373)])
theorem t145660_ok : checkTreeNode 12 85 12 [1,0,9,7,0,4,6,0,8,3,2] [] [] t145660 = true := by
  dsimp only [t145660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178370_ok,t178371_ok,t178372_ok,t178373_ok]
  decide +kernel
def t145659 : CertTree := (.conflictDup 2 4 8 11)
theorem t145659_ok : checkTreeNode 12 85 12 [1,0,9,7,0,4,6,8,11,3,2] [] [] t145659 = true := by
  decide +kernel
def t145658 : CertTree := (.conflictDup 3 5 5 8)
theorem t145658_ok : checkTreeNode 12 85 12 [1,0,9,7,11,4,6,8,0,3,2] [] [] t145658 = true := by
  decide +kernel
def t145657 : CertTree := (.advance 0 2 t178369)
theorem t145657_ok : checkTreeNode 12 85 12 [1,11,9,7,0,4,6,8,0,3,2] [] [] t145657 = true := by
  dsimp only [t145657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178369_ok]
  decide +kernel
def t145656 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145656_ok : checkTreeNode 12 85 12 [1,0,9,7,0,4,6,8,0,3,2] [11] [] t145656 = true := by
  decide +kernel
def t145655 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145655_ok : checkTreeNode 12 85 12 [1,0,8,7,0,4,6,11,9,3,2] [] [] t145655 = true := by
  decide +kernel
def t145654 : CertTree := (.conflictDup 2 4 4 6)
theorem t145654_ok : checkTreeNode 12 85 12 [1,0,8,7,11,4,6,0,9,3,2] [] [] t145654 = true := by
  decide +kernel
def t145653 : CertTree := (.conflictDup 0 2 8 10)
theorem t145653_ok : checkTreeNode 12 85 12 [1,11,8,7,0,4,6,0,9,3,2] [] [] t145653 = true := by
  decide +kernel
def t145652 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t145652_ok : checkTreeNode 12 85 12 [1,0,8,7,0,4,6,0,9,3,2] [11] [] t145652 = true := by
  decide +kernel
def t145651 : CertTree := (.branch false t178365 [(2,t178366),(4,t178367),(7,t178368)])
theorem t145651_ok : checkTreeNode 12 85 12 [1,8,0,7,0,4,6,0,11,3,2] [] [] t145651 = true := by
  dsimp only [t145651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178365_ok,t178366_ok,t178367_ok,t178368_ok]
  decide +kernel
def t145650 : CertTree := (.branch false t178361 [(2,t178362),(4,t178363),(8,t178364)])
theorem t145650_ok : checkTreeNode 12 85 12 [1,8,0,7,0,4,6,11,0,3,2] [] [] t145650 = true := by
  dsimp only [t145650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178361_ok,t178362_ok,t178363_ok,t178364_ok]
  decide +kernel
def t145649 : CertTree := (.branch false t178357 [(2,t178358),(7,t178359),(8,t178360)])
theorem t145649_ok : checkTreeNode 12 85 12 [1,8,0,7,11,4,6,0,0,3,2] [] [] t145649 = true := by
  dsimp only [t145649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178357_ok,t178358_ok,t178359_ok,t178360_ok]
  decide +kernel
def t145648 : CertTree := (.branch false t178353 [(4,t178354),(7,t178355),(8,t178356)])
theorem t145648_ok : checkTreeNode 12 85 12 [1,8,11,7,0,4,6,0,0,3,2] [] [] t145648 = true := by
  dsimp only [t145648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178353_ok,t178354_ok,t178355_ok,t178356_ok]
  decide +kernel
def t145647 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t145647_ok : checkTreeNode 12 85 12 [1,8,0,7,0,4,6,0,0,3,2] [11] [] t145647 = true := by
  decide +kernel
def t145646 : CertTree := (.branch false t178349 [(1,t178350),(4,t178351),(7,t178352)])
theorem t145646_ok : checkTreeNode 12 85 12 [1,0,7,9,0,4,6,0,8,3,2] [] [] t145646 = true := by
  dsimp only [t145646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178349_ok,t178350_ok,t178351_ok,t178352_ok]
  decide +kernel
def t145645 : CertTree := (.conflictDup 6 8 8 10)
theorem t145645_ok : checkTreeNode 12 85 12 [1,0,7,0,9,4,6,8,11,3,2] [] [] t145645 = true := by
  decide +kernel
def t145644 : CertTree := (.conflictDup 2 4 5 8)
theorem t145644_ok : checkTreeNode 12 85 12 [1,0,7,11,9,4,6,8,0,3,2] [] [] t145644 = true := by
  decide +kernel
def t145643 : CertTree := (.conflictDup 1 3 5 8)
theorem t145643_ok : checkTreeNode 12 85 12 [1,11,7,0,9,4,6,8,0,3,2] [] [] t145643 = true := by
  decide +kernel
def t145642 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t145642_ok : checkTreeNode 12 85 12 [1,0,7,0,9,4,6,8,0,3,2] [11] [] t145642 = true := by
  decide +kernel
def t145641 : CertTree := (.conflictDup 2 4 8 11)
theorem t145641_ok : checkTreeNode 12 85 12 [1,0,7,9,0,4,6,8,11,3,2] [] [] t145641 = true := by
  decide +kernel
def t145640 : CertTree := (.dual 12 [(1,p 0x5cb4a05a4e2d261a3082)] [])
theorem t145640_ok : checkTreeNode 12 85 12 [1,0,7,9,11,4,6,8,0,3,2] [] [] t145640 = true := by
  decide +kernel
def t145639 : CertTree := (.conflictDup 1 3 5 8)
theorem t145639_ok : checkTreeNode 12 85 12 [1,11,7,9,0,4,6,8,0,3,2] [] [] t145639 = true := by
  decide +kernel
def t145638 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145638_ok : checkTreeNode 12 85 12 [1,0,7,9,0,4,6,8,0,3,2] [11] [] t145638 = true := by
  decide +kernel
def t145637 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t145637_ok : checkTreeNode 12 85 12 [1,0,7,0,8,4,6,9,11,3,2] [] [] t145637 = true := by
  decide +kernel
def t145636 : CertTree := (.conflictDup 3 5 5 8)
theorem t145636_ok : checkTreeNode 12 85 12 [1,0,7,11,8,4,6,9,0,3,2] [] [] t145636 = true := by
  decide +kernel
def t145635 : CertTree := (.conflictDup 0 3 5 8)
theorem t145635_ok : checkTreeNode 12 85 12 [1,11,7,0,8,4,6,9,0,3,2] [] [] t145635 = true := by
  decide +kernel
def t145634 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t145634_ok : checkTreeNode 12 85 12 [1,0,7,0,8,4,6,9,0,3,2] [11] [] t145634 = true := by
  decide +kernel
def t145633 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145633_ok : checkTreeNode 12 85 12 [1,0,7,8,0,4,6,11,9,3,2] [] [] t145633 = true := by
  decide +kernel
def t145632 : CertTree := (.conflictDup 2 4 4 6)
theorem t145632_ok : checkTreeNode 12 85 12 [1,0,7,8,11,4,6,0,9,3,2] [] [] t145632 = true := by
  decide +kernel
def t145631 : CertTree := (.conflictDup 0 2 8 10)
theorem t145631_ok : checkTreeNode 12 85 12 [1,11,7,8,0,4,6,0,9,3,2] [] [] t145631 = true := by
  decide +kernel
def t145630 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t145630_ok : checkTreeNode 12 85 12 [1,0,7,8,0,4,6,0,9,3,2] [11] [] t145630 = true := by
  decide +kernel
def t145629 : CertTree := (.conflictDup 0 3 8 11)
theorem t145629_ok : checkTreeNode 12 85 12 [1,8,7,0,0,4,6,0,11,3,2] [] [] t145629 = true := by
  decide +kernel
def t145628 : CertTree := (.branch false t178345 [(3,t178346),(4,t178347),(8,t178348)])
theorem t145628_ok : checkTreeNode 12 85 12 [1,8,7,0,0,4,6,11,0,3,2] [] [] t145628 = true := by
  dsimp only [t145628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178345_ok,t178346_ok,t178347_ok,t178348_ok]
  decide +kernel
def t145627 : CertTree := (.conflictDup 1 3 4 6)
theorem t145627_ok : checkTreeNode 12 85 12 [1,8,7,0,11,4,6,0,0,3,2] [] [] t145627 = true := by
  decide +kernel
def t145626 : CertTree := (.branch false t178341 [(4,t178342),(7,t178343),(8,t178344)])
theorem t145626_ok : checkTreeNode 12 85 12 [1,8,7,11,0,4,6,0,0,3,2] [] [] t145626 = true := by
  dsimp only [t145626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178341_ok,t178342_ok,t178343_ok,t178344_ok]
  decide +kernel
def t145625 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t145625_ok : checkTreeNode 12 85 12 [1,8,7,0,0,4,6,0,0,3,2] [11] [] t145625 = true := by
  decide +kernel
def t145624 : CertTree := (.dual 7 [(1,p 0x44f24418820c2)] [])
theorem t145624_ok : checkTreeNode 12 85 12 [1,7,0,0,0,4,6,9,11,3,2] [] [] t145624 = true := by
  decide +kernel
def t145623 : CertTree := (.conflictDup 4 6 6 8)
theorem t145623_ok : checkTreeNode 12 85 12 [1,7,0,0,11,4,6,9,0,3,2] [] [] t145623 = true := by
  decide +kernel
def t145622 : CertTree := (.branch false t178337 [(2,t178338),(4,t178339),(8,t178340)])
theorem t145622_ok : checkTreeNode 12 85 12 [1,7,0,11,0,4,6,9,0,3,2] [] [] t145622 = true := by
  dsimp only [t145622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178337_ok,t178338_ok,t178339_ok,t178340_ok]
  decide +kernel
def t145621 : CertTree := (.conflictDup 0 3 5 8)
theorem t145621_ok : checkTreeNode 12 85 12 [1,7,11,0,0,4,6,9,0,3,2] [] [] t145621 = true := by
  decide +kernel
def t145620 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t145620_ok : checkTreeNode 12 85 12 [1,7,0,0,0,4,6,9,0,3,2] [11] [] t145620 = true := by
  decide +kernel
def t145619 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t145619_ok : checkTreeNode 12 85 12 [1,7,0,0,9,4,6,0,11,3,2] [] [] t145619 = true := by
  decide +kernel
def t145618 : CertTree := (.branch false t178333 [(2,t178334),(3,t178335),(8,t178336)])
theorem t145618_ok : checkTreeNode 12 85 12 [1,7,0,0,9,4,6,11,0,3,2] [] [] t145618 = true := by
  dsimp only [t145618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178333_ok,t178334_ok,t178335_ok,t178336_ok]
  decide +kernel
def t145617 : CertTree := (.branch false t178329 [(2,t178330),(7,t178331),(8,t178332)])
theorem t145617_ok : checkTreeNode 12 85 12 [1,7,0,11,9,4,6,0,0,3,2] [] [] t145617 = true := by
  dsimp only [t145617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178329_ok,t178330_ok,t178331_ok,t178332_ok]
  decide +kernel
def t145616 : CertTree := (.conflictDup 0 3 4 7)
theorem t145616_ok : checkTreeNode 12 85 12 [1,7,11,0,9,4,6,0,0,3,2] [] [] t145616 = true := by
  decide +kernel
def t145615 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t145615_ok : checkTreeNode 12 85 12 [1,7,0,0,9,4,6,0,0,3,2] [11] [] t145615 = true := by
  decide +kernel
def t145614 : CertTree := (.branch false t178325 [(2,t178326),(4,t178327),(7,t178328)])
theorem t145614_ok : checkTreeNode 12 85 12 [1,7,0,9,0,4,6,0,11,3,2] [] [] t145614 = true := by
  dsimp only [t145614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178325_ok,t178326_ok,t178327_ok,t178328_ok]
  decide +kernel
def t145613 : CertTree := (.branch false t178321 [(2,t178322),(4,t178323),(8,t178324)])
theorem t145613_ok : checkTreeNode 12 85 12 [1,7,0,9,0,4,6,11,0,3,2] [] [] t145613 = true := by
  dsimp only [t145613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178321_ok,t178322_ok,t178323_ok,t178324_ok]
  decide +kernel
def t145612 : CertTree := (.branch false t178317 [(2,t178318),(7,t178319),(8,t178320)])
theorem t145612_ok : checkTreeNode 12 85 12 [1,7,0,9,11,4,6,0,0,3,2] [] [] t145612 = true := by
  dsimp only [t145612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178317_ok,t178318_ok,t178319_ok,t178320_ok]
  decide +kernel
def t145611 : CertTree := (.branch false t178313 [(4,t178314),(7,t178315),(8,t178316)])
theorem t145611_ok : checkTreeNode 12 85 12 [1,7,11,9,0,4,6,0,0,3,2] [] [] t145611 = true := by
  dsimp only [t145611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178313_ok,t178314_ok,t178315_ok,t178316_ok]
  decide +kernel
def t145610 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t145610_ok : checkTreeNode 12 85 12 [1,7,0,9,0,4,6,0,0,3,2] [11] [] t145610 = true := by
  decide +kernel
def t145609 : CertTree := (.conflictDup 1 3 8 11)
theorem t145609_ok : checkTreeNode 12 85 12 [1,7,9,0,0,4,6,0,11,3,2] [] [] t145609 = true := by
  decide +kernel
def t145608 : CertTree := (.conflictDup 0 3 6 8)
theorem t145608_ok : checkTreeNode 12 85 12 [1,7,9,0,0,4,6,11,0,3,2] [] [] t145608 = true := by
  decide +kernel
def t145607 : CertTree := (.branch false t178309 [(3,t178310),(7,t178311),(8,t178312)])
theorem t145607_ok : checkTreeNode 12 85 12 [1,7,9,0,11,4,6,0,0,3,2] [] [] t145607 = true := by
  dsimp only [t145607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178309_ok,t178310_ok,t178311_ok,t178312_ok]
  decide +kernel
def t145606 : CertTree := (.branch false t178305 [(4,t178306),(7,t178307),(8,t178308)])
theorem t145606_ok : checkTreeNode 12 85 12 [1,7,9,11,0,4,6,0,0,3,2] [] [] t145606 = true := by
  dsimp only [t145606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178305_ok,t178306_ok,t178307_ok,t178308_ok]
  decide +kernel
def t145605 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t145605_ok : checkTreeNode 12 85 12 [1,7,9,0,0,4,6,0,0,3,2] [11] [] t145605 = true := by
  decide +kernel
def t106124 : CertTree := (.branch false t145661 [(2,t145662),(3,t145663),(4,t145664),(8,t145665)])
theorem t106124_ok : checkTreeNode 12 85 11 [1,8,0,0,0,4,6,7,0,3,2] [] [] t106124 = true := by
  dsimp only [t106124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145661_ok,t145662_ok,t145663_ok,t145664_ok,t145665_ok]
  decide +kernel
def t106123 : CertTree := (.advance 8 10 t145660)
theorem t106123_ok : checkTreeNode 12 85 11 [1,0,9,7,0,4,6,0,8,3,2] [] [] t106123 = true := by
  dsimp only [t106123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145660_ok]
  decide +kernel
def t106122 : CertTree := (.branch false t145656 [(1,t145657),(4,t145658),(8,t145659)])
theorem t106122_ok : checkTreeNode 12 85 11 [1,0,9,7,0,4,6,8,0,3,2] [] [] t106122 = true := by
  dsimp only [t106122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145656_ok,t145657_ok,t145658_ok,t145659_ok]
  decide +kernel
def t106121 : CertTree := (.branch false t145652 [(1,t145653),(4,t145654),(7,t145655)])
theorem t106121_ok : checkTreeNode 12 85 11 [1,0,8,7,0,4,6,0,9,3,2] [] [] t106121 = true := by
  dsimp only [t106121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145652_ok,t145653_ok,t145654_ok,t145655_ok]
  decide +kernel
def t106120 : CertTree := (.branch false t145647 [(2,t145648),(4,t145649),(7,t145650),(8,t145651)])
theorem t106120_ok : checkTreeNode 12 85 11 [1,8,0,7,0,4,6,0,0,3,2] [] [] t106120 = true := by
  dsimp only [t106120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145647_ok,t145648_ok,t145649_ok,t145650_ok,t145651_ok]
  decide +kernel
def t106119 : CertTree := (.advance 8 10 t145646)
theorem t106119_ok : checkTreeNode 12 85 11 [1,0,7,9,0,4,6,0,8,3,2] [] [] t106119 = true := by
  dsimp only [t106119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145646_ok]
  decide +kernel
def t106118 : CertTree := (.branch false t145642 [(1,t145643),(3,t145644),(8,t145645)])
theorem t106118_ok : checkTreeNode 12 85 11 [1,0,7,0,9,4,6,8,0,3,2] [] [] t106118 = true := by
  dsimp only [t106118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145642_ok,t145643_ok,t145644_ok,t145645_ok]
  decide +kernel
def t106117 : CertTree := (.branch false t145638 [(1,t145639),(4,t145640),(8,t145641)])
theorem t106117_ok : checkTreeNode 12 85 11 [1,0,7,9,0,4,6,8,0,3,2] [] [] t106117 = true := by
  dsimp only [t106117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145638_ok,t145639_ok,t145640_ok,t145641_ok]
  decide +kernel
def t106116 : CertTree := (.branch false t145634 [(1,t145635),(3,t145636),(8,t145637)])
theorem t106116_ok : checkTreeNode 12 85 11 [1,0,7,0,8,4,6,9,0,3,2] [] [] t106116 = true := by
  dsimp only [t106116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145634_ok,t145635_ok,t145636_ok,t145637_ok]
  decide +kernel
def t106115 : CertTree := (.branch false t145630 [(1,t145631),(4,t145632),(7,t145633)])
theorem t106115_ok : checkTreeNode 12 85 11 [1,0,7,8,0,4,6,0,9,3,2] [] [] t106115 = true := by
  dsimp only [t106115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145630_ok,t145631_ok,t145632_ok,t145633_ok]
  decide +kernel
def t106114 : CertTree := (.branch false t145625 [(3,t145626),(4,t145627),(7,t145628),(8,t145629)])
theorem t106114_ok : checkTreeNode 12 85 11 [1,8,7,0,0,4,6,0,0,3,2] [] [] t106114 = true := by
  dsimp only [t106114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145625_ok,t145626_ok,t145627_ok,t145628_ok,t145629_ok]
  decide +kernel
def t106113 : CertTree := (.branch false t145620 [(2,t145621),(3,t145622),(4,t145623),(8,t145624)])
theorem t106113_ok : checkTreeNode 12 85 11 [1,7,0,0,0,4,6,9,0,3,2] [] [] t106113 = true := by
  dsimp only [t106113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145620_ok,t145621_ok,t145622_ok,t145623_ok,t145624_ok]
  decide +kernel
def t106112 : CertTree := (.branch false t145615 [(2,t145616),(3,t145617),(7,t145618),(8,t145619)])
theorem t106112_ok : checkTreeNode 12 85 11 [1,7,0,0,9,4,6,0,0,3,2] [] [] t106112 = true := by
  dsimp only [t106112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145615_ok,t145616_ok,t145617_ok,t145618_ok,t145619_ok]
  decide +kernel
def t106111 : CertTree := (.branch false t145610 [(2,t145611),(4,t145612),(7,t145613),(8,t145614)])
theorem t106111_ok : checkTreeNode 12 85 11 [1,7,0,9,0,4,6,0,0,3,2] [] [] t106111 = true := by
  dsimp only [t106111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145610_ok,t145611_ok,t145612_ok,t145613_ok,t145614_ok]
  decide +kernel
def t106110 : CertTree := (.branch false t145605 [(3,t145606),(4,t145607),(7,t145608),(8,t145609)])
theorem t106110_ok : checkTreeNode 12 85 11 [1,7,9,0,0,4,6,0,0,3,2] [] [] t106110 = true := by
  dsimp only [t106110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145605_ok,t145606_ok,t145607_ok,t145608_ok,t145609_ok]
  decide +kernel
def t68254 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t68254_ok : checkTreeNode 12 85 10 [1,0,0,8,0,4,6,7,9,3,2] [] [] t68254 = true := by
  decide +kernel
def t68253 : CertTree := (.conflictDup 4 6 6 8)
theorem t68253_ok : checkTreeNode 12 85 10 [1,0,0,8,9,4,6,7,0,3,2] [] [] t68253 = true := by
  decide +kernel
def t68252 : CertTree := (.conflictDup 2 4 5 8)
theorem t68252_ok : checkTreeNode 12 85 10 [1,0,9,8,0,4,6,7,0,3,2] [] [] t68252 = true := by
  decide +kernel
def t68251 : CertTree := (.conflictDup 0 2 5 7)
theorem t68251_ok : checkTreeNode 12 85 10 [1,9,0,8,0,4,6,7,0,3,2] [] [] t68251 = true := by
  decide +kernel
def t68250 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t68250_ok : checkTreeNode 12 85 10 [1,0,0,8,0,4,6,7,0,3,2] [9] [] t68250 = true := by
  decide +kernel
def t68249 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t68249_ok : checkTreeNode 12 85 10 [1,0,8,0,0,4,6,7,9,3,2] [] [] t68249 = true := by
  decide +kernel
def t68248 : CertTree := (.conflictDup 4 6 6 8)
theorem t68248_ok : checkTreeNode 12 85 10 [1,0,8,0,9,4,6,7,0,3,2] [] [] t68248 = true := by
  decide +kernel
def t68247 : CertTree := (.conflictDup 2 4 5 8)
theorem t68247_ok : checkTreeNode 12 85 10 [1,0,8,9,0,4,6,7,0,3,2] [] [] t68247 = true := by
  decide +kernel
def t68246 : CertTree := (.conflictDup 1 3 5 8)
theorem t68246_ok : checkTreeNode 12 85 10 [1,9,8,0,0,4,6,7,0,3,2] [] [] t68246 = true := by
  decide +kernel
def t68245 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t68245_ok : checkTreeNode 12 85 10 [1,0,8,0,0,4,6,7,0,3,2] [9] [] t68245 = true := by
  decide +kernel
def t68244 : CertTree := (.advance 5 7 t106124)
theorem t68244_ok : checkTreeNode 12 85 10 [1,8,0,0,0,4,6,7,0,3,2] [] [] t68244 = true := by
  dsimp only [t68244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106124_ok]
  decide +kernel
def t68243 : CertTree := (.dual 10006 [(556,p 0x2e5a0e2d0612828f1c83162882),(555,p 0x421014840a1082),(1667,p 0x421010840a1082),(555,p 0x10840a1082)] [])
theorem t68243_ok : checkTreeNode 12 85 10 [1,0,8,0,7,4,6,0,9,3,2] [] [] t68243 = true := by
  decide +kernel
def t68242 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938d10830e1882),(1731,p 0xa1082)] [])
theorem t68242_ok : checkTreeNode 12 85 10 [1,0,8,0,7,4,6,9,0,3,2] [] [] t68242 = true := by
  decide +kernel
def t68241 : CertTree := (.conflictDup 2 4 4 7)
theorem t68241_ok : checkTreeNode 12 85 10 [1,0,8,9,7,4,6,0,0,3,2] [] [] t68241 = true := by
  decide +kernel
def t68240 : CertTree := (.conflictDup 0 2 5 7)
theorem t68240_ok : checkTreeNode 12 85 10 [1,9,8,0,7,4,6,0,0,3,2] [] [] t68240 = true := by
  decide +kernel
def t68239 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t68239_ok : checkTreeNode 12 85 10 [1,0,8,0,7,4,6,0,0,3,2] [9] [] t68239 = true := by
  decide +kernel
def t68238 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t68238_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,6,9,8,3,2] [] [] t68238 = true := by
  decide +kernel
def t68237 : CertTree := (.conflictDup 4 6 8 11)
theorem t68237_ok : checkTreeNode 12 85 10 [1,0,0,7,9,4,6,0,8,3,2] [] [] t68237 = true := by
  decide +kernel
def t68236 : CertTree := (.advance 5 7 t106123)
theorem t68236_ok : checkTreeNode 12 85 10 [1,0,9,7,0,4,6,0,8,3,2] [] [] t68236 = true := by
  dsimp only [t68236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106123_ok]
  decide +kernel
def t68235 : CertTree := (.conflictDup 0 2 5 7)
theorem t68235_ok : checkTreeNode 12 85 10 [1,9,0,7,0,4,6,0,8,3,2] [] [] t68235 = true := by
  decide +kernel
def t68234 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t68234_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,6,0,8,3,2] [9] [] t68234 = true := by
  decide +kernel
def t68233 : CertTree := (.conflictDup 6 8 8 11)
theorem t68233_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,6,8,9,3,2] [] [] t68233 = true := by
  decide +kernel
def t68232 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t68232_ok : checkTreeNode 12 85 10 [1,0,0,7,9,4,6,8,0,3,2] [] [] t68232 = true := by
  decide +kernel
def t68231 : CertTree := (.advance 5 7 t106122)
theorem t68231_ok : checkTreeNode 12 85 10 [1,0,9,7,0,4,6,8,0,3,2] [] [] t68231 = true := by
  dsimp only [t68231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106122_ok]
  decide +kernel
def t68230 : CertTree := (.conflictDup 0 2 5 7)
theorem t68230_ok : checkTreeNode 12 85 10 [1,9,0,7,0,4,6,8,0,3,2] [] [] t68230 = true := by
  decide +kernel
def t68229 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t68229_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,6,8,0,3,2] [9] [] t68229 = true := by
  decide +kernel
def t68228 : CertTree := (.conflictDup 4 6 8 10)
theorem t68228_ok : checkTreeNode 12 85 10 [1,0,0,7,8,4,6,0,9,3,2] [] [] t68228 = true := by
  decide +kernel
def t68227 : CertTree := (.conflictDup 3 5 6 8)
theorem t68227_ok : checkTreeNode 12 85 10 [1,0,0,7,8,4,6,9,0,3,2] [] [] t68227 = true := by
  decide +kernel
def t68226 : CertTree := (.dual 10006 [(556,p 0x2eb96838b418420a21041a3082),(1111,p 0x5d121070e1882)] [])
theorem t68226_ok : checkTreeNode 12 85 10 [1,0,9,7,8,4,6,0,0,3,2] [] [] t68226 = true := by
  decide +kernel
def t68225 : CertTree := (.conflictDup 0 2 5 7)
theorem t68225_ok : checkTreeNode 12 85 10 [1,9,0,7,8,4,6,0,0,3,2] [] [] t68225 = true := by
  decide +kernel
def t68224 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t68224_ok : checkTreeNode 12 85 10 [1,0,0,7,8,4,6,0,0,3,2] [9] [] t68224 = true := by
  decide +kernel
def t68223 : CertTree := (.advance 5 7 t106121)
theorem t68223_ok : checkTreeNode 12 85 10 [1,0,8,7,0,4,6,0,9,3,2] [] [] t68223 = true := by
  dsimp only [t68223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106121_ok]
  decide +kernel
def t68222 : CertTree := (.conflictDup 2 4 6 8)
theorem t68222_ok : checkTreeNode 12 85 10 [1,0,8,7,0,4,6,9,0,3,2] [] [] t68222 = true := by
  decide +kernel
def t68221 : CertTree := (.dual 10006 [(556,p 0x2eb96838b418420a21041a3082),(1111,p 0x5d121070e1882)] [])
theorem t68221_ok : checkTreeNode 12 85 10 [1,0,8,7,9,4,6,0,0,3,2] [] [] t68221 = true := by
  decide +kernel
def t68220 : CertTree := (.conflictDup 0 2 5 7)
theorem t68220_ok : checkTreeNode 12 85 10 [1,9,8,7,0,4,6,0,0,3,2] [] [] t68220 = true := by
  decide +kernel
def t68219 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t68219_ok : checkTreeNode 12 85 10 [1,0,8,7,0,4,6,0,0,3,2] [9] [] t68219 = true := by
  decide +kernel
def t68218 : CertTree := (.advance 5 7 t106120)
theorem t68218_ok : checkTreeNode 12 85 10 [1,8,0,7,0,4,6,0,0,3,2] [] [] t68218 = true := by
  dsimp only [t68218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106120_ok]
  decide +kernel
def t68217 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t68217_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,6,9,8,3,2] [] [] t68217 = true := by
  decide +kernel
def t68216 : CertTree := (.conflictDup 4 6 8 11)
theorem t68216_ok : checkTreeNode 12 85 10 [1,0,7,0,9,4,6,0,8,3,2] [] [] t68216 = true := by
  decide +kernel
def t68215 : CertTree := (.advance 5 7 t106119)
theorem t68215_ok : checkTreeNode 12 85 10 [1,0,7,9,0,4,6,0,8,3,2] [] [] t68215 = true := by
  dsimp only [t68215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106119_ok]
  decide +kernel
def t68214 : CertTree := (.conflictDup 0 2 5 7)
theorem t68214_ok : checkTreeNode 12 85 10 [1,9,7,0,0,4,6,0,8,3,2] [] [] t68214 = true := by
  decide +kernel
def t68213 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t68213_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,6,0,8,3,2] [9] [] t68213 = true := by
  decide +kernel
def t68212 : CertTree := (.conflictDup 6 8 8 11)
theorem t68212_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,6,8,9,3,2] [] [] t68212 = true := by
  decide +kernel
def t68211 : CertTree := (.advance 5 7 t106118)
theorem t68211_ok : checkTreeNode 12 85 10 [1,0,7,0,9,4,6,8,0,3,2] [] [] t68211 = true := by
  dsimp only [t68211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106118_ok]
  decide +kernel
def t68210 : CertTree := (.advance 5 7 t106117)
theorem t68210_ok : checkTreeNode 12 85 10 [1,0,7,9,0,4,6,8,0,3,2] [] [] t68210 = true := by
  dsimp only [t68210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106117_ok]
  decide +kernel
def t68209 : CertTree := (.conflictDup 0 2 5 7)
theorem t68209_ok : checkTreeNode 12 85 10 [1,9,7,0,0,4,6,8,0,3,2] [] [] t68209 = true := by
  decide +kernel
def t68208 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t68208_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,6,8,0,3,2] [9] [] t68208 = true := by
  decide +kernel
def t68207 : CertTree := (.conflictDup 4 6 8 10)
theorem t68207_ok : checkTreeNode 12 85 10 [1,0,7,0,8,4,6,0,9,3,2] [] [] t68207 = true := by
  decide +kernel
def t68206 : CertTree := (.advance 5 7 t106116)
theorem t68206_ok : checkTreeNode 12 85 10 [1,0,7,0,8,4,6,9,0,3,2] [] [] t68206 = true := by
  dsimp only [t68206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106116_ok]
  decide +kernel
def t68205 : CertTree := (.dual 10006 [(556,p 0x2eb96838b418420a21041a3082),(1111,p 0x5d121070e1882)] [])
theorem t68205_ok : checkTreeNode 12 85 10 [1,0,7,9,8,4,6,0,0,3,2] [] [] t68205 = true := by
  decide +kernel
def t68204 : CertTree := (.conflictDup 0 2 5 7)
theorem t68204_ok : checkTreeNode 12 85 10 [1,9,7,0,8,4,6,0,0,3,2] [] [] t68204 = true := by
  decide +kernel
def t68203 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t68203_ok : checkTreeNode 12 85 10 [1,0,7,0,8,4,6,0,0,3,2] [9] [] t68203 = true := by
  decide +kernel
def t68202 : CertTree := (.advance 5 7 t106115)
theorem t68202_ok : checkTreeNode 12 85 10 [1,0,7,8,0,4,6,0,9,3,2] [] [] t68202 = true := by
  dsimp only [t68202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106115_ok]
  decide +kernel
def t68201 : CertTree := (.conflictDup 2 4 6 8)
theorem t68201_ok : checkTreeNode 12 85 10 [1,0,7,8,0,4,6,9,0,3,2] [] [] t68201 = true := by
  decide +kernel
def t68200 : CertTree := (.dual 10006 [(556,p 0x2eb96838b418420a21041a3082),(1111,p 0x5d121070e1882)] [])
theorem t68200_ok : checkTreeNode 12 85 10 [1,0,7,8,9,4,6,0,0,3,2] [] [] t68200 = true := by
  decide +kernel
def t68199 : CertTree := (.conflictDup 0 2 5 7)
theorem t68199_ok : checkTreeNode 12 85 10 [1,9,7,8,0,4,6,0,0,3,2] [] [] t68199 = true := by
  decide +kernel
def t68198 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t68198_ok : checkTreeNode 12 85 10 [1,0,7,8,0,4,6,0,0,3,2] [9] [] t68198 = true := by
  decide +kernel
def t68197 : CertTree := (.advance 5 7 t106114)
theorem t68197_ok : checkTreeNode 12 85 10 [1,8,7,0,0,4,6,0,0,3,2] [] [] t68197 = true := by
  dsimp only [t68197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106114_ok]
  decide +kernel
def t68196 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t68196_ok : checkTreeNode 12 85 10 [1,7,0,0,0,4,6,0,9,3,2] [] [] t68196 = true := by
  decide +kernel
def t68195 : CertTree := (.advance 5 7 t106113)
theorem t68195_ok : checkTreeNode 12 85 10 [1,7,0,0,0,4,6,9,0,3,2] [] [] t68195 = true := by
  dsimp only [t68195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106113_ok]
  decide +kernel
def t68194 : CertTree := (.advance 5 7 t106112)
theorem t68194_ok : checkTreeNode 12 85 10 [1,7,0,0,9,4,6,0,0,3,2] [] [] t68194 = true := by
  dsimp only [t68194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106112_ok]
  decide +kernel
def t68193 : CertTree := (.advance 5 7 t106111)
theorem t68193_ok : checkTreeNode 12 85 10 [1,7,0,9,0,4,6,0,0,3,2] [] [] t68193 = true := by
  dsimp only [t68193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106111_ok]
  decide +kernel
def t68192 : CertTree := (.advance 5 7 t106110)
theorem t68192_ok : checkTreeNode 12 85 10 [1,7,9,0,0,4,6,0,0,3,2] [] [] t68192 = true := by
  dsimp only [t68192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106110_ok]
  decide +kernel
def t68191 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t68191_ok : checkTreeNode 12 85 10 [1,7,0,0,0,4,6,0,0,3,2] [9] [] t68191 = true := by
  decide +kernel
def t36650 : CertTree := (.conflictDup 6 8 8 11)
theorem t36650_ok : checkTreeNode 12 85 9 [1,0,0,0,0,4,6,7,8,3,2] [] [] t36650 = true := by
  decide +kernel
def t36649 : CertTree := (.dual 10004 [(556,p 0xb96940b49c5a4c2d252279a3082),(277,p 0x172d281a48e1882),(556,p 0x1238a1082),(1111,p 0x38a1082)] [])
theorem t36649_ok : checkTreeNode 12 85 9 [1,0,0,0,8,4,6,7,0,3,2] [] [] t36649 = true := by
  decide +kernel
def t36648 : CertTree := (.branch false t68250 [(1,t68251),(2,t68252),(4,t68253),(8,t68254)])
theorem t36648_ok : checkTreeNode 12 85 9 [1,0,0,8,0,4,6,7,0,3,2] [] [] t36648 = true := by
  dsimp only [t36648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68250_ok,t68251_ok,t68252_ok,t68253_ok,t68254_ok]
  decide +kernel
def t36647 : CertTree := (.branch false t68245 [(1,t68246),(3,t68247),(4,t68248),(8,t68249)])
theorem t36647_ok : checkTreeNode 12 85 9 [1,0,8,0,0,4,6,7,0,3,2] [] [] t36647 = true := by
  dsimp only [t36647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68245_ok,t68246_ok,t68247_ok,t68248_ok,t68249_ok]
  decide +kernel
def t36646 : CertTree := (.advance 0 2 t68244)
theorem t36646_ok : checkTreeNode 12 85 9 [1,8,0,0,0,4,6,7,0,3,2] [] [] t36646 = true := by
  dsimp only [t36646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68244_ok]
  decide +kernel
def t36645 : CertTree := (.dual 48 [(2,p 0x172d2816938949889e6962882),(1,p 0xb96940949c79a5922082),(2,p 0x5cb4a079a4922082),(3,p 0xb4a469638e1882),(1,p 0xb10840a1082)] [])
theorem t36645_ok : checkTreeNode 12 85 9 [1,0,0,0,0,4,6,7,0,3,2] [8] [] t36645 = true := by
  decide +kernel
def t36644 : CertTree := (.conflictDup 4 6 8 10)
theorem t36644_ok : checkTreeNode 12 85 9 [1,0,0,0,7,4,6,0,8,3,2] [] [] t36644 = true := by
  decide +kernel
def t36643 : CertTree := (.dual 10004 [(556,p 0xb96940b49c5a4c2d252279a3082),(277,p 0x172d281a48e1882),(556,p 0x1238a1082),(1111,p 0x38a1082)] [])
theorem t36643_ok : checkTreeNode 12 85 9 [1,0,0,0,7,4,6,8,0,3,2] [] [] t36643 = true := by
  decide +kernel
def t36642 : CertTree := (.dual 9999 [(238,p 0xbae5a0e2d0616828841089e3882),(1349,p 0x2e890838841848e1882),(794,p 0x1744841c38a1082),(79,p 0x21080a1082)] [])
theorem t36642_ok : checkTreeNode 12 85 9 [1,0,0,8,7,4,6,0,0,3,2] [] [] t36642 = true := by
  decide +kernel
def t36641 : CertTree := (.branch false t68239 [(1,t68240),(3,t68241),(7,t68242),(8,t68243)])
theorem t36641_ok : checkTreeNode 12 85 9 [1,0,8,0,7,4,6,0,0,3,2] [] [] t36641 = true := by
  dsimp only [t36641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68239_ok,t68240_ok,t68241_ok,t68242_ok,t68243_ok]
  decide +kernel
def t36640 : CertTree := (.dual 1 [(1,p 0x1321081218c6)] [])
theorem t36640_ok : checkTreeNode 12 85 9 [1,8,0,0,7,4,6,0,0,3,2] [] [] t36640 = true := by
  decide +kernel
def t36639 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c21051e6962882),(1,p 0xbae4a0e21061a5922082),(2,p 0xbae420e21061a4922082),(3,p 0x5d121071638e1882),(1,p 0x421010840a1082)] [])
theorem t36639_ok : checkTreeNode 12 85 9 [1,0,0,0,7,4,6,0,0,3,2] [8] [] t36639 = true := by
  decide +kernel
def t36638 : CertTree := (.branch false t68234 [(1,t68235),(2,t68236),(4,t68237),(7,t68238)])
theorem t36638_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,6,0,8,3,2] [] [] t36638 = true := by
  dsimp only [t36638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68234_ok,t68235_ok,t68236_ok,t68237_ok,t68238_ok]
  decide +kernel
def t36637 : CertTree := (.branch false t68229 [(1,t68230),(2,t68231),(4,t68232),(8,t68233)])
theorem t36637_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,6,8,0,3,2] [] [] t36637 = true := by
  dsimp only [t36637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68229_ok,t68230_ok,t68231_ok,t68232_ok,t68233_ok]
  decide +kernel
def t36636 : CertTree := (.branch false t68224 [(1,t68225),(2,t68226),(7,t68227),(8,t68228)])
theorem t36636_ok : checkTreeNode 12 85 9 [1,0,0,7,8,4,6,0,0,3,2] [] [] t36636 = true := by
  dsimp only [t36636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68224_ok,t68225_ok,t68226_ok,t68227_ok,t68228_ok]
  decide +kernel
def t36635 : CertTree := (.branch false t68219 [(1,t68220),(4,t68221),(7,t68222),(8,t68223)])
theorem t36635_ok : checkTreeNode 12 85 9 [1,0,8,7,0,4,6,0,0,3,2] [] [] t36635 = true := by
  dsimp only [t36635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68219_ok,t68220_ok,t68221_ok,t68222_ok,t68223_ok]
  decide +kernel
def t36634 : CertTree := (.advance 0 2 t68218)
theorem t36634_ok : checkTreeNode 12 85 9 [1,8,0,7,0,4,6,0,0,3,2] [] [] t36634 = true := by
  dsimp only [t36634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68218_ok]
  decide +kernel
def t36633 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t36633_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,6,0,0,3,2] [8] [] t36633 = true := by
  decide +kernel
def t36632 : CertTree := (.branch false t68213 [(1,t68214),(3,t68215),(4,t68216),(7,t68217)])
theorem t36632_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,6,0,8,3,2] [] [] t36632 = true := by
  dsimp only [t36632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68213_ok,t68214_ok,t68215_ok,t68216_ok,t68217_ok]
  decide +kernel
def t36631 : CertTree := (.branch false t68208 [(1,t68209),(3,t68210),(4,t68211),(8,t68212)])
theorem t36631_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,6,8,0,3,2] [] [] t36631 = true := by
  dsimp only [t36631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68208_ok,t68209_ok,t68210_ok,t68211_ok,t68212_ok]
  decide +kernel
def t36630 : CertTree := (.branch false t68203 [(1,t68204),(3,t68205),(7,t68206),(8,t68207)])
theorem t36630_ok : checkTreeNode 12 85 9 [1,0,7,0,8,4,6,0,0,3,2] [] [] t36630 = true := by
  dsimp only [t36630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68203_ok,t68204_ok,t68205_ok,t68206_ok,t68207_ok]
  decide +kernel
def t36629 : CertTree := (.branch false t68198 [(1,t68199),(4,t68200),(7,t68201),(8,t68202)])
theorem t36629_ok : checkTreeNode 12 85 9 [1,0,7,8,0,4,6,0,0,3,2] [] [] t36629 = true := by
  dsimp only [t36629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68198_ok,t68199_ok,t68200_ok,t68201_ok,t68202_ok]
  decide +kernel
def t36628 : CertTree := (.advance 0 2 t68197)
theorem t36628_ok : checkTreeNode 12 85 9 [1,8,7,0,0,4,6,0,0,3,2] [] [] t36628 = true := by
  dsimp only [t36628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68197_ok]
  decide +kernel
def t36627 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t36627_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,6,0,0,3,2] [8] [] t36627 = true := by
  decide +kernel
def t36626 : CertTree := (.branch false t68191 [(2,t68192),(3,t68193),(4,t68194),(7,t68195),(8,t68196)])
theorem t36626_ok : checkTreeNode 12 85 9 [1,7,0,0,0,4,6,0,0,3,2] [] [] t36626 = true := by
  dsimp only [t36626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68191_ok,t68192_ok,t68193_ok,t68194_ok,t68195_ok,t68196_ok]
  decide +kernel
def t18522 : CertTree := (.conflictDup 5 7 8 10)
theorem t18522_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,6,0,7,3,2] [] [] t18522 = true := by
  decide +kernel
def t18521 : CertTree := (.branch false t36645 [(1,t36646),(2,t36647),(3,t36648),(4,t36649),(8,t36650)])
theorem t18521_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,6,7,0,3,2] [] [] t18521 = true := by
  dsimp only [t18521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36645_ok,t36646_ok,t36647_ok,t36648_ok,t36649_ok,t36650_ok]
  decide +kernel
def t18520 : CertTree := (.branch false t36639 [(1,t36640),(2,t36641),(3,t36642),(7,t36643),(8,t36644)])
theorem t18520_ok : checkTreeNode 12 85 8 [1,0,0,0,7,4,6,0,0,3,2] [] [] t18520 = true := by
  dsimp only [t18520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36639_ok,t36640_ok,t36641_ok,t36642_ok,t36643_ok,t36644_ok]
  decide +kernel
def t18519 : CertTree := (.branch false t36633 [(1,t36634),(2,t36635),(4,t36636),(7,t36637),(8,t36638)])
theorem t18519_ok : checkTreeNode 12 85 8 [1,0,0,7,0,4,6,0,0,3,2] [] [] t18519 = true := by
  dsimp only [t18519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36633_ok,t36634_ok,t36635_ok,t36636_ok,t36637_ok,t36638_ok]
  decide +kernel
def t18518 : CertTree := (.branch false t36627 [(1,t36628),(3,t36629),(4,t36630),(7,t36631),(8,t36632)])
theorem t18518_ok : checkTreeNode 12 85 8 [1,0,7,0,0,4,6,0,0,3,2] [] [] t18518 = true := by
  dsimp only [t18518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36627_ok,t36628_ok,t36629_ok,t36630_ok,t36631_ok,t36632_ok]
  decide +kernel
def t18517 : CertTree := (.advance 0 2 t36626)
theorem t18517_ok : checkTreeNode 12 85 8 [1,7,0,0,0,4,6,0,0,3,2] [] [] t18517 = true := by
  dsimp only [t18517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36626_ok]
  decide +kernel
def t18516 : CertTree := (.dual 48 [(2,p 0x2eb96838941889e6962882),(1,p 0x2eb92838841879a5922082),(2,p 0x2eb90838841879a4922082),(3,p 0x1744841c69638e1882),(1,p 0x10840b10840a1082)] [])
theorem t18516_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,6,0,0,3,2] [7] [] t18516 = true := by
  decide +kernel
def t8633 : CertTree := (.branch false t18516 [(1,t18517),(2,t18518),(3,t18519),(4,t18520),(7,t18521),(8,t18522)])
theorem t8633_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,6,0,0,3,2] [] [] t8633 = true := by
  dsimp only [t8633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18516_ok,t18517_ok,t18518_ok,t18519_ok,t18520_ok,t18521_ok,t18522_ok]
  decide +kernel
end Pure12L85
