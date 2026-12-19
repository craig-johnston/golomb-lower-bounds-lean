import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210019 : CertTree := (.conflictDup 3 7 7 11)
theorem t210019_ok : checkTreeNode 12 85 16 [3,1,0,12,9,5,6,7,15,8,2] [] [] t210019 = true := by
  decide +kernel
def t210018 : CertTree := (.conflictDup 2 4 4 8)
theorem t210018_ok : checkTreeNode 12 85 16 [3,1,15,12,9,5,6,7,0,8,2] [] [] t210018 = true := by
  decide +kernel
def t210017 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t210017_ok : checkTreeNode 12 85 16 [3,1,0,12,9,5,6,7,0,8,2] [15] [] t210017 = true := by
  decide +kernel
def t207321 : CertTree := (.conflictDup 5 8 8 10)
theorem t207321_ok : checkTreeNode 12 85 15 [3,1,0,12,8,5,6,10,14,7,2] [] [] t207321 = true := by
  decide +kernel
def t207320 : CertTree := (.dual 10000 [(10000,p 0x4a52)] [])
theorem t207320_ok : checkTreeNode 12 85 15 [3,1,14,12,8,5,6,10,0,7,2] [] [] t207320 = true := by
  decide +kernel
def t207319 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207319_ok : checkTreeNode 12 85 15 [3,1,0,12,8,5,6,10,0,7,2] [14] [] t207319 = true := by
  decide +kernel
def t207318 : CertTree := (.conflictDup 0 4 7 9)
theorem t207318_ok : checkTreeNode 12 85 15 [3,1,12,8,0,5,6,14,10,7,2] [] [] t207318 = true := by
  decide +kernel
def t207317 : CertTree := (.conflictDup 4 6 8 11)
theorem t207317_ok : checkTreeNode 12 85 15 [3,1,12,8,14,5,6,0,10,7,2] [] [] t207317 = true := by
  decide +kernel
def t207316 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t207316_ok : checkTreeNode 12 85 15 [3,1,12,8,0,5,6,0,10,7,2] [14] [] t207316 = true := by
  decide +kernel
def t207315 : CertTree := (.branch false t210017 [(2,t210018),(8,t210019)])
theorem t207315_ok : checkTreeNode 12 85 15 [3,1,0,12,9,5,6,7,0,8,2] [] [] t207315 = true := by
  dsimp only [t207315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210017_ok,t210018_ok,t210019_ok]
  decide +kernel
def t207314 : CertTree := (.conflictDup 3 5 7 9)
theorem t207314_ok : checkTreeNode 12 85 15 [3,1,0,9,12,5,6,7,14,8,2] [] [] t207314 = true := by
  decide +kernel
def t207313 : CertTree := (.conflictDup 0 3 5 8)
theorem t207313_ok : checkTreeNode 12 85 15 [3,1,14,9,12,5,6,7,0,8,2] [] [] t207313 = true := by
  decide +kernel
def t207312 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207312_ok : checkTreeNode 12 85 15 [3,1,0,9,12,5,6,7,0,8,2] [14] [] t207312 = true := by
  decide +kernel
def t199855 : CertTree := (.conflictDup 4 6 6 8)
theorem t199855_ok : checkTreeNode 12 85 14 [3,1,0,10,13,5,6,12,8,7,2] [] [] t199855 = true := by
  decide +kernel
def t199854 : CertTree := (.conflictDup 0 3 8 11)
theorem t199854_ok : checkTreeNode 12 85 14 [3,1,13,10,0,5,6,12,8,7,2] [] [] t199854 = true := by
  decide +kernel
def t199853 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199853_ok : checkTreeNode 12 85 14 [3,1,0,10,0,5,6,12,8,7,2] [13] [] t199853 = true := by
  decide +kernel
def t199852 : CertTree := (.conflictDup 3 5 8 11)
theorem t199852_ok : checkTreeNode 12 85 14 [3,1,0,12,10,5,6,8,13,7,2] [] [] t199852 = true := by
  decide +kernel
def t199851 : CertTree := (.conflictDup 1 3 6 8)
theorem t199851_ok : checkTreeNode 12 85 14 [3,1,13,12,10,5,6,8,0,7,2] [] [] t199851 = true := by
  decide +kernel
def t199850 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199850_ok : checkTreeNode 12 85 14 [3,1,0,12,10,5,6,8,0,7,2] [13] [] t199850 = true := by
  decide +kernel
def t199849 : CertTree := (.conflictDup 3 5 8 11)
theorem t199849_ok : checkTreeNode 12 85 14 [3,1,0,10,12,5,6,8,13,7,2] [] [] t199849 = true := by
  decide +kernel
def t199848 : CertTree := (.conflictDup 1 3 6 8)
theorem t199848_ok : checkTreeNode 12 85 14 [3,1,13,10,12,5,6,8,0,7,2] [] [] t199848 = true := by
  decide +kernel
def t199847 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199847_ok : checkTreeNode 12 85 14 [3,1,0,10,12,5,6,8,0,7,2] [13] [] t199847 = true := by
  decide +kernel
def t199846 : CertTree := (.branch false t207319 [(2,t207320),(8,t207321)])
theorem t199846_ok : checkTreeNode 12 85 14 [3,1,0,12,8,5,6,10,0,7,2] [] [] t199846 = true := by
  dsimp only [t199846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207319_ok,t207320_ok,t207321_ok]
  decide +kernel
def t199845 : CertTree := (.conflictDup 4 6 6 8)
theorem t199845_ok : checkTreeNode 12 85 14 [3,1,0,8,13,5,6,12,10,7,2] [] [] t199845 = true := by
  decide +kernel
def t199844 : CertTree := (.conflictDup 0 3 8 10)
theorem t199844_ok : checkTreeNode 12 85 14 [3,1,13,8,0,5,6,12,10,7,2] [] [] t199844 = true := by
  decide +kernel
def t199843 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199843_ok : checkTreeNode 12 85 14 [3,1,0,8,0,5,6,12,10,7,2] [13] [] t199843 = true := by
  decide +kernel
def t199842 : CertTree := (.branch false t207316 [(4,t207317),(7,t207318)])
theorem t199842_ok : checkTreeNode 12 85 14 [3,1,12,8,0,5,6,0,10,7,2] [] [] t199842 = true := by
  dsimp only [t199842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207316_ok,t207317_ok,t207318_ok]
  decide +kernel
def t199841 : CertTree := (.conflictDup 3 5 8 10)
theorem t199841_ok : checkTreeNode 12 85 14 [3,1,0,8,12,5,6,10,13,7,2] [] [] t199841 = true := by
  decide +kernel
def t199840 : CertTree := (.conflictDup 2 4 5 8)
theorem t199840_ok : checkTreeNode 12 85 14 [3,1,13,8,12,5,6,10,0,7,2] [] [] t199840 = true := by
  decide +kernel
def t199839 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199839_ok : checkTreeNode 12 85 14 [3,1,0,8,12,5,6,10,0,7,2] [13] [] t199839 = true := by
  decide +kernel
def t199838 : CertTree := (.conflictDup 4 7 7 9)
theorem t199838_ok : checkTreeNode 12 85 14 [3,1,0,12,9,5,6,13,7,8,2] [] [] t199838 = true := by
  decide +kernel
def t199837 : CertTree := (.conflictDup 0 3 8 11)
theorem t199837_ok : checkTreeNode 12 85 14 [3,1,13,12,9,5,6,0,7,8,2] [] [] t199837 = true := by
  decide +kernel
def t199836 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199836_ok : checkTreeNode 12 85 14 [3,1,0,12,9,5,6,0,7,8,2] [13] [] t199836 = true := by
  decide +kernel
def t199835 : CertTree := (.conflictDup 3 6 7 10)
theorem t199835_ok : checkTreeNode 12 85 14 [3,1,0,9,13,5,6,12,7,8,2] [] [] t199835 = true := by
  decide +kernel
def t199834 : CertTree := (.conflictDup 0 3 8 11)
theorem t199834_ok : checkTreeNode 12 85 14 [3,1,13,9,0,5,6,12,7,8,2] [] [] t199834 = true := by
  decide +kernel
def t199833 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199833_ok : checkTreeNode 12 85 14 [3,1,0,9,0,5,6,12,7,8,2] [13] [] t199833 = true := by
  decide +kernel
def t199832 : CertTree := (.advance 4 6 t207315)
theorem t199832_ok : checkTreeNode 12 85 14 [3,1,0,12,9,5,6,7,0,8,2] [] [] t199832 = true := by
  dsimp only [t199832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207315_ok]
  decide +kernel
def t199831 : CertTree := (.branch false t207312 [(2,t207313),(8,t207314)])
theorem t199831_ok : checkTreeNode 12 85 14 [3,1,0,9,12,5,6,7,0,8,2] [] [] t199831 = true := by
  dsimp only [t199831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207312_ok,t207313_ok,t207314_ok]
  decide +kernel
def t199830 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t199830_ok : checkTreeNode 12 85 14 [3,1,0,0,7,5,6,9,13,8,2] [] [] t199830 = true := by
  decide +kernel
def t199829 : CertTree := (.conflictDup 3 5 5 8)
theorem t199829_ok : checkTreeNode 12 85 14 [3,1,0,13,7,5,6,9,0,8,2] [] [] t199829 = true := by
  decide +kernel
def t199828 : CertTree := (.dual 10000 [(3333,p 0x5494a02108),(6667,p 0x2108)] [])
theorem t199828_ok : checkTreeNode 12 85 14 [3,1,13,0,7,5,6,9,0,8,2] [] [] t199828 = true := by
  decide +kernel
def t199827 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t199827_ok : checkTreeNode 12 85 14 [3,1,0,0,7,5,6,9,0,8,2] [13] [] t199827 = true := by
  decide +kernel
def t199826 : CertTree := (.conflictDup 3 6 8 10)
theorem t199826_ok : checkTreeNode 12 85 14 [3,1,0,9,7,5,6,0,13,8,2] [] [] t199826 = true := by
  decide +kernel
def t199825 : CertTree := (.dual 15 [(1,p 0x172d2816938b4984a4a3c718838c2)] [])
theorem t199825_ok : checkTreeNode 12 85 14 [3,1,0,9,7,5,6,13,0,8,2] [] [] t199825 = true := by
  decide +kernel
def t199824 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t199824_ok : checkTreeNode 12 85 14 [3,1,13,9,7,5,6,0,0,8,2] [] [] t199824 = true := by
  decide +kernel
def t199823 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t199823_ok : checkTreeNode 12 85 14 [3,1,0,9,7,5,6,0,0,8,2] [13] [] t199823 = true := by
  decide +kernel
def t199822 : CertTree := (.conflictDup 3 7 7 11)
theorem t199822_ok : checkTreeNode 12 85 14 [3,1,0,7,13,5,6,12,9,8,2] [] [] t199822 = true := by
  decide +kernel
def t199821 : CertTree := (.conflictDup 0 3 8 10)
theorem t199821_ok : checkTreeNode 12 85 14 [3,1,13,7,0,5,6,12,9,8,2] [] [] t199821 = true := by
  decide +kernel
def t199820 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199820_ok : checkTreeNode 12 85 14 [3,1,0,7,0,5,6,12,9,8,2] [13] [] t199820 = true := by
  decide +kernel
def t199819 : CertTree := (.conflictDup 4 7 8 11)
theorem t199819_ok : checkTreeNode 12 85 14 [3,1,0,7,12,5,6,9,13,8,2] [] [] t199819 = true := by
  decide +kernel
def t199818 : CertTree := (.conflictDup 2 4 5 8)
theorem t199818_ok : checkTreeNode 12 85 14 [3,1,13,7,12,5,6,9,0,8,2] [] [] t199818 = true := by
  decide +kernel
def t199817 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199817_ok : checkTreeNode 12 85 14 [3,1,0,7,12,5,6,9,0,8,2] [13] [] t199817 = true := by
  decide +kernel
def t199816 : CertTree := (.conflictDup 5 8 8 11)
theorem t199816_ok : checkTreeNode 12 85 14 [3,1,0,7,9,5,6,12,13,8,2] [] [] t199816 = true := by
  decide +kernel
def t199815 : CertTree := (.conflictDup 2 4 4 7)
theorem t199815_ok : checkTreeNode 12 85 14 [3,1,13,7,9,5,6,12,0,8,2] [] [] t199815 = true := by
  decide +kernel
def t199814 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199814_ok : checkTreeNode 12 85 14 [3,1,0,7,9,5,6,12,0,8,2] [13] [] t199814 = true := by
  decide +kernel
def t182646 : CertTree := (.branch false t199853 [(2,t199854),(4,t199855)])
theorem t182646_ok : checkTreeNode 12 85 13 [3,1,0,10,0,5,6,12,8,7,2] [] [] t182646 = true := by
  dsimp only [t182646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199853_ok,t199854_ok,t199855_ok]
  decide +kernel
def t182645 : CertTree := (.conflictDup 4 6 8 11)
theorem t182645_ok : checkTreeNode 12 85 13 [3,1,0,10,12,5,6,0,8,7,2] [] [] t182645 = true := by
  decide +kernel
def t182644 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t182644_ok : checkTreeNode 12 85 13 [3,1,12,10,0,5,6,0,8,7,2] [] [] t182644 = true := by
  decide +kernel
def t182643 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t182643_ok : checkTreeNode 12 85 13 [3,1,0,10,0,5,6,0,8,7,2] [12] [] t182643 = true := by
  decide +kernel
def t182642 : CertTree := (.conflictDup 4 7 8 11)
theorem t182642_ok : checkTreeNode 12 85 13 [3,1,0,0,10,5,6,8,12,7,2] [] [] t182642 = true := by
  decide +kernel
def t182641 : CertTree := (.branch false t199850 [(2,t199851),(8,t199852)])
theorem t182641_ok : checkTreeNode 12 85 13 [3,1,0,12,10,5,6,8,0,7,2] [] [] t182641 = true := by
  dsimp only [t182641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199850_ok,t199851_ok,t199852_ok]
  decide +kernel
def t182640 : CertTree := (.dual 2 [(1,p 0x94a42908),(1,p 0x4a52)] [])
theorem t182640_ok : checkTreeNode 12 85 13 [3,1,12,0,10,5,6,8,0,7,2] [] [] t182640 = true := by
  decide +kernel
def t182639 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t182639_ok : checkTreeNode 12 85 13 [3,1,0,0,10,5,6,8,0,7,2] [12] [] t182639 = true := by
  decide +kernel
def t182638 : CertTree := (.conflictDup 5 8 8 10)
theorem t182638_ok : checkTreeNode 12 85 13 [3,1,0,10,0,5,6,8,12,7,2] [] [] t182638 = true := by
  decide +kernel
def t182637 : CertTree := (.branch false t199847 [(2,t199848),(8,t199849)])
theorem t182637_ok : checkTreeNode 12 85 13 [3,1,0,10,12,5,6,8,0,7,2] [] [] t182637 = true := by
  dsimp only [t182637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199847_ok,t199848_ok,t199849_ok]
  decide +kernel
def t182636 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t182636_ok : checkTreeNode 12 85 13 [3,1,12,10,0,5,6,8,0,7,2] [] [] t182636 = true := by
  decide +kernel
def t182635 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t182635_ok : checkTreeNode 12 85 13 [3,1,0,10,0,5,6,8,0,7,2] [12] [] t182635 = true := by
  decide +kernel
def t182634 : CertTree := (.conflictDup 5 8 8 11)
theorem t182634_ok : checkTreeNode 12 85 13 [3,1,0,0,8,5,6,10,12,7,2] [] [] t182634 = true := by
  decide +kernel
def t182633 : CertTree := (.advance 4 6 t199846)
theorem t182633_ok : checkTreeNode 12 85 13 [3,1,0,12,8,5,6,10,0,7,2] [] [] t182633 = true := by
  dsimp only [t182633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199846_ok]
  decide +kernel
def t182632 : CertTree := (.conflictDup 0 3 6 8)
theorem t182632_ok : checkTreeNode 12 85 13 [3,1,12,0,8,5,6,10,0,7,2] [] [] t182632 = true := by
  decide +kernel
def t182631 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t182631_ok : checkTreeNode 12 85 13 [3,1,0,0,8,5,6,10,0,7,2] [12] [] t182631 = true := by
  decide +kernel
def t182630 : CertTree := (.conflictDup 4 7 8 10)
theorem t182630_ok : checkTreeNode 12 85 13 [3,1,0,10,8,5,6,0,12,7,2] [] [] t182630 = true := by
  decide +kernel
def t182629 : CertTree := (.conflictDup 3 5 6 8)
theorem t182629_ok : checkTreeNode 12 85 13 [3,1,0,10,8,5,6,12,0,7,2] [] [] t182629 = true := by
  decide +kernel
def t182628 : CertTree := (.conflictDup 1 3 4 6)
theorem t182628_ok : checkTreeNode 12 85 13 [3,1,12,10,8,5,6,0,0,7,2] [] [] t182628 = true := by
  decide +kernel
def t182627 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t182627_ok : checkTreeNode 12 85 13 [3,1,0,10,8,5,6,0,0,7,2] [12] [] t182627 = true := by
  decide +kernel
def t182626 : CertTree := (.branch false t199843 [(2,t199844),(4,t199845)])
theorem t182626_ok : checkTreeNode 12 85 13 [3,1,0,8,0,5,6,12,10,7,2] [] [] t182626 = true := by
  dsimp only [t182626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199843_ok,t199844_ok,t199845_ok]
  decide +kernel
def t182625 : CertTree := (.conflictDup 4 6 8 10)
theorem t182625_ok : checkTreeNode 12 85 13 [3,1,0,8,12,5,6,0,10,7,2] [] [] t182625 = true := by
  decide +kernel
def t182624 : CertTree := (.advance 1 3 t199842)
theorem t182624_ok : checkTreeNode 12 85 13 [3,1,12,8,0,5,6,0,10,7,2] [] [] t182624 = true := by
  dsimp only [t182624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199842_ok]
  decide +kernel
def t182623 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t182623_ok : checkTreeNode 12 85 13 [3,1,0,8,0,5,6,0,10,7,2] [12] [] t182623 = true := by
  decide +kernel
def t182622 : CertTree := (.conflictDup 5 8 8 11)
theorem t182622_ok : checkTreeNode 12 85 13 [3,1,0,8,0,5,6,10,12,7,2] [] [] t182622 = true := by
  decide +kernel
def t182621 : CertTree := (.branch false t199839 [(2,t199840),(8,t199841)])
theorem t182621_ok : checkTreeNode 12 85 13 [3,1,0,8,12,5,6,10,0,7,2] [] [] t182621 = true := by
  dsimp only [t182621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199839_ok,t199840_ok,t199841_ok]
  decide +kernel
def t182620 : CertTree := (.conflictDup 0 3 6 8)
theorem t182620_ok : checkTreeNode 12 85 13 [3,1,12,8,0,5,6,10,0,7,2] [] [] t182620 = true := by
  decide +kernel
def t182619 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t182619_ok : checkTreeNode 12 85 13 [3,1,0,8,0,5,6,10,0,7,2] [12] [] t182619 = true := by
  decide +kernel
def t182618 : CertTree := (.conflictDup 4 7 8 11)
theorem t182618_ok : checkTreeNode 12 85 13 [3,1,0,8,10,5,6,0,12,7,2] [] [] t182618 = true := by
  decide +kernel
def t182617 : CertTree := (.conflictDup 3 5 6 8)
theorem t182617_ok : checkTreeNode 12 85 13 [3,1,0,8,10,5,6,12,0,7,2] [] [] t182617 = true := by
  decide +kernel
def t182616 : CertTree := (.conflictDup 1 4 4 7)
theorem t182616_ok : checkTreeNode 12 85 13 [3,1,12,8,10,5,6,0,0,7,2] [] [] t182616 = true := by
  decide +kernel
def t182615 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t182615_ok : checkTreeNode 12 85 13 [3,1,0,8,10,5,6,0,0,7,2] [12] [] t182615 = true := by
  decide +kernel
def t182614 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t182614_ok : checkTreeNode 12 85 13 [3,1,0,0,9,5,6,12,7,8,2] [] [] t182614 = true := by
  decide +kernel
def t182613 : CertTree := (.branch false t199836 [(2,t199837),(7,t199838)])
theorem t182613_ok : checkTreeNode 12 85 13 [3,1,0,12,9,5,6,0,7,8,2] [] [] t182613 = true := by
  dsimp only [t182613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199836_ok,t199837_ok,t199838_ok]
  decide +kernel
def t182612 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t182612_ok : checkTreeNode 12 85 13 [3,1,12,0,9,5,6,0,7,8,2] [] [] t182612 = true := by
  decide +kernel
def t182611 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t182611_ok : checkTreeNode 12 85 13 [3,1,0,0,9,5,6,0,7,8,2] [12] [] t182611 = true := by
  decide +kernel
def t182610 : CertTree := (.branch false t199833 [(2,t199834),(4,t199835)])
theorem t182610_ok : checkTreeNode 12 85 13 [3,1,0,9,0,5,6,12,7,8,2] [] [] t182610 = true := by
  dsimp only [t182610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199833_ok,t199834_ok,t199835_ok]
  decide +kernel
def t182609 : CertTree := (.conflictDup 4 6 8 11)
theorem t182609_ok : checkTreeNode 12 85 13 [3,1,0,9,12,5,6,0,7,8,2] [] [] t182609 = true := by
  decide +kernel
def t182608 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t182608_ok : checkTreeNode 12 85 13 [3,1,12,9,0,5,6,0,7,8,2] [] [] t182608 = true := by
  decide +kernel
def t182607 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t182607_ok : checkTreeNode 12 85 13 [3,1,0,9,0,5,6,0,7,8,2] [12] [] t182607 = true := by
  decide +kernel
def t182606 : CertTree := (.conflictDup 4 7 8 10)
theorem t182606_ok : checkTreeNode 12 85 13 [3,1,0,0,9,5,6,7,12,8,2] [] [] t182606 = true := by
  decide +kernel
def t182605 : CertTree := (.advance 6 8 t199832)
theorem t182605_ok : checkTreeNode 12 85 13 [3,1,0,12,9,5,6,7,0,8,2] [] [] t182605 = true := by
  dsimp only [t182605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199832_ok]
  decide +kernel
def t182604 : CertTree := (.conflictDup 1 3 6 8)
theorem t182604_ok : checkTreeNode 12 85 13 [3,1,12,0,9,5,6,7,0,8,2] [] [] t182604 = true := by
  decide +kernel
def t182603 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t182603_ok : checkTreeNode 12 85 13 [3,1,0,0,9,5,6,7,0,8,2] [12] [] t182603 = true := by
  decide +kernel
def t182602 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t182602_ok : checkTreeNode 12 85 13 [3,1,0,9,0,5,6,7,12,8,2] [] [] t182602 = true := by
  decide +kernel
def t182601 : CertTree := (.advance 6 8 t199831)
theorem t182601_ok : checkTreeNode 12 85 13 [3,1,0,9,12,5,6,7,0,8,2] [] [] t182601 = true := by
  dsimp only [t182601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199831_ok]
  decide +kernel
def t182600 : CertTree := (.conflictDup 1 3 6 8)
theorem t182600_ok : checkTreeNode 12 85 13 [3,1,12,9,0,5,6,7,0,8,2] [] [] t182600 = true := by
  decide +kernel
def t182599 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t182599_ok : checkTreeNode 12 85 13 [3,1,0,9,0,5,6,7,0,8,2] [12] [] t182599 = true := by
  decide +kernel
def t182598 : CertTree := (.branch false t199827 [(2,t199828),(3,t199829),(8,t199830)])
theorem t182598_ok : checkTreeNode 12 85 13 [3,1,0,0,7,5,6,9,0,8,2] [] [] t182598 = true := by
  dsimp only [t182598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199827_ok,t199828_ok,t199829_ok,t199830_ok]
  decide +kernel
def t182597 : CertTree := (.branch false t199823 [(2,t199824),(7,t199825),(8,t199826)])
theorem t182597_ok : checkTreeNode 12 85 13 [3,1,0,9,7,5,6,0,0,8,2] [] [] t182597 = true := by
  dsimp only [t182597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199823_ok,t199824_ok,t199825_ok,t199826_ok]
  decide +kernel
def t182596 : CertTree := (.branch false t199820 [(2,t199821),(4,t199822)])
theorem t182596_ok : checkTreeNode 12 85 13 [3,1,0,7,0,5,6,12,9,8,2] [] [] t182596 = true := by
  dsimp only [t182596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199820_ok,t199821_ok,t199822_ok]
  decide +kernel
def t182595 : CertTree := (.conflictDup 3 5 8 11)
theorem t182595_ok : checkTreeNode 12 85 13 [3,1,0,7,12,5,6,0,9,8,2] [] [] t182595 = true := by
  decide +kernel
def t182594 : CertTree := (.conflictDup 2 4 8 11)
theorem t182594_ok : checkTreeNode 12 85 13 [3,1,12,7,0,5,6,0,9,8,2] [] [] t182594 = true := by
  decide +kernel
def t182593 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t182593_ok : checkTreeNode 12 85 13 [3,1,0,7,0,5,6,0,9,8,2] [12] [] t182593 = true := by
  decide +kernel
def t182592 : CertTree := (.conflictDup 5 8 8 10)
theorem t182592_ok : checkTreeNode 12 85 13 [3,1,0,7,0,5,6,9,12,8,2] [] [] t182592 = true := by
  decide +kernel
def t182591 : CertTree := (.branch false t199817 [(2,t199818),(8,t199819)])
theorem t182591_ok : checkTreeNode 12 85 13 [3,1,0,7,12,5,6,9,0,8,2] [] [] t182591 = true := by
  dsimp only [t182591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199817_ok,t199818_ok,t199819_ok]
  decide +kernel
def t182590 : CertTree := (.conflictDup 1 4 5 8)
theorem t182590_ok : checkTreeNode 12 85 13 [3,1,12,7,0,5,6,9,0,8,2] [] [] t182590 = true := by
  decide +kernel
def t182589 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t182589_ok : checkTreeNode 12 85 13 [3,1,0,7,0,5,6,9,0,8,2] [12] [] t182589 = true := by
  decide +kernel
def t182588 : CertTree := (.conflictDup 4 7 8 10)
theorem t182588_ok : checkTreeNode 12 85 13 [3,1,0,7,9,5,6,0,12,8,2] [] [] t182588 = true := by
  decide +kernel
def t182587 : CertTree := (.branch false t199814 [(2,t199815),(8,t199816)])
theorem t182587_ok : checkTreeNode 12 85 13 [3,1,0,7,9,5,6,12,0,8,2] [] [] t182587 = true := by
  dsimp only [t182587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199814_ok,t199815_ok,t199816_ok]
  decide +kernel
def t182586 : CertTree := (.conflictDup 1 4 4 7)
theorem t182586_ok : checkTreeNode 12 85 13 [3,1,12,7,9,5,6,0,0,8,2] [] [] t182586 = true := by
  decide +kernel
def t182585 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t182585_ok : checkTreeNode 12 85 13 [3,1,0,7,9,5,6,0,0,8,2] [12] [] t182585 = true := by
  decide +kernel
def t152323 : CertTree := (.branch false t182643 [(2,t182644),(4,t182645),(7,t182646)])
theorem t152323_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,6,0,8,7,2] [] [] t152323 = true := by
  dsimp only [t152323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182643_ok,t182644_ok,t182645_ok,t182646_ok]
  decide +kernel
def t152322 : CertTree := (.branch false t182639 [(2,t182640),(3,t182641),(8,t182642)])
theorem t152322_ok : checkTreeNode 12 85 12 [3,1,0,0,10,5,6,8,0,7,2] [] [] t152322 = true := by
  dsimp only [t152322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182639_ok,t182640_ok,t182641_ok,t182642_ok]
  decide +kernel
def t152321 : CertTree := (.branch false t182635 [(2,t182636),(4,t182637),(8,t182638)])
theorem t152321_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,6,8,0,7,2] [] [] t152321 = true := by
  dsimp only [t152321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182635_ok,t182636_ok,t182637_ok,t182638_ok]
  decide +kernel
def t152320 : CertTree := (.branch false t182631 [(2,t182632),(3,t182633),(8,t182634)])
theorem t152320_ok : checkTreeNode 12 85 12 [3,1,0,0,8,5,6,10,0,7,2] [] [] t152320 = true := by
  dsimp only [t152320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182631_ok,t182632_ok,t182633_ok,t182634_ok]
  decide +kernel
def t152319 : CertTree := (.branch false t182627 [(2,t182628),(7,t182629),(8,t182630)])
theorem t152319_ok : checkTreeNode 12 85 12 [3,1,0,10,8,5,6,0,0,7,2] [] [] t152319 = true := by
  dsimp only [t152319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182627_ok,t182628_ok,t182629_ok,t182630_ok]
  decide +kernel
def t152318 : CertTree := (.branch false t182623 [(2,t182624),(4,t182625),(7,t182626)])
theorem t152318_ok : checkTreeNode 12 85 12 [3,1,0,8,0,5,6,0,10,7,2] [] [] t152318 = true := by
  dsimp only [t152318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182623_ok,t182624_ok,t182625_ok,t182626_ok]
  decide +kernel
def t152317 : CertTree := (.branch false t182619 [(2,t182620),(4,t182621),(8,t182622)])
theorem t152317_ok : checkTreeNode 12 85 12 [3,1,0,8,0,5,6,10,0,7,2] [] [] t152317 = true := by
  dsimp only [t152317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182619_ok,t182620_ok,t182621_ok,t182622_ok]
  decide +kernel
def t152316 : CertTree := (.branch false t182615 [(2,t182616),(7,t182617),(8,t182618)])
theorem t152316_ok : checkTreeNode 12 85 12 [3,1,0,8,10,5,6,0,0,7,2] [] [] t152316 = true := by
  dsimp only [t152316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182615_ok,t182616_ok,t182617_ok,t182618_ok]
  decide +kernel
def t152315 : CertTree := (.branch false t182611 [(2,t182612),(3,t182613),(7,t182614)])
theorem t152315_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,6,0,7,8,2] [] [] t152315 = true := by
  dsimp only [t152315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182611_ok,t182612_ok,t182613_ok,t182614_ok]
  decide +kernel
def t152314 : CertTree := (.branch false t182607 [(2,t182608),(4,t182609),(7,t182610)])
theorem t152314_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,6,0,7,8,2] [] [] t152314 = true := by
  dsimp only [t152314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182607_ok,t182608_ok,t182609_ok,t182610_ok]
  decide +kernel
def t152313 : CertTree := (.branch false t182603 [(2,t182604),(3,t182605),(8,t182606)])
theorem t152313_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,6,7,0,8,2] [] [] t152313 = true := by
  dsimp only [t152313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182603_ok,t182604_ok,t182605_ok,t182606_ok]
  decide +kernel
def t152312 : CertTree := (.branch false t182599 [(2,t182600),(4,t182601),(8,t182602)])
theorem t152312_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,6,7,0,8,2] [] [] t152312 = true := by
  dsimp only [t152312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182599_ok,t182600_ok,t182601_ok,t182602_ok]
  decide +kernel
def t152311 : CertTree := (.advance 4 6 t182598)
theorem t152311_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,6,9,0,8,2] [] [] t152311 = true := by
  dsimp only [t152311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182598_ok]
  decide +kernel
def t152310 : CertTree := (.advance 4 6 t182597)
theorem t152310_ok : checkTreeNode 12 85 12 [3,1,0,9,7,5,6,0,0,8,2] [] [] t152310 = true := by
  dsimp only [t152310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182597_ok]
  decide +kernel
def t152309 : CertTree := (.branch false t182593 [(2,t182594),(4,t182595),(7,t182596)])
theorem t152309_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,6,0,9,8,2] [] [] t152309 = true := by
  dsimp only [t152309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182593_ok,t182594_ok,t182595_ok,t182596_ok]
  decide +kernel
def t152308 : CertTree := (.branch false t182589 [(2,t182590),(4,t182591),(8,t182592)])
theorem t152308_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,6,9,0,8,2] [] [] t152308 = true := by
  dsimp only [t152308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182589_ok,t182590_ok,t182591_ok,t182592_ok]
  decide +kernel
def t152307 : CertTree := (.branch false t182585 [(2,t182586),(7,t182587),(8,t182588)])
theorem t152307_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,6,0,0,8,2] [] [] t152307 = true := by
  dsimp only [t152307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182585_ok,t182586_ok,t182587_ok,t182588_ok]
  decide +kernel
def t112670 : CertTree := (.dual 10000 [(667,p 0x44f24418820c2),(666,p 0x3cd24418820c2),(667,p 0x34b1c318818c2)] [])
theorem t112670_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,6,10,8,7,2] [] [] t112670 = true := by
  decide +kernel
def t112669 : CertTree := (.conflictDup 4 6 8 10)
theorem t112669_ok : checkTreeNode 12 85 11 [3,1,0,0,10,5,6,0,8,7,2] [] [] t112669 = true := by
  decide +kernel
def t112668 : CertTree := (.advance 5 7 t152323)
theorem t112668_ok : checkTreeNode 12 85 11 [3,1,0,10,0,5,6,0,8,7,2] [] [] t112668 = true := by
  dsimp only [t112668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152323_ok]
  decide +kernel
def t112667 : CertTree := (.conflictDup 1 3 5 7)
theorem t112667_ok : checkTreeNode 12 85 11 [3,1,10,0,0,5,6,0,8,7,2] [] [] t112667 = true := by
  decide +kernel
def t112666 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t112666_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,6,0,8,7,2] [10] [] t112666 = true := by
  decide +kernel
def t112665 : CertTree := (.conflictDup 5 8 8 11)
theorem t112665_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,6,8,10,7,2] [] [] t112665 = true := by
  decide +kernel
def t112664 : CertTree := (.advance 5 7 t152322)
theorem t112664_ok : checkTreeNode 12 85 11 [3,1,0,0,10,5,6,8,0,7,2] [] [] t112664 = true := by
  dsimp only [t112664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152322_ok]
  decide +kernel
def t112663 : CertTree := (.advance 5 7 t152321)
theorem t112663_ok : checkTreeNode 12 85 11 [3,1,0,10,0,5,6,8,0,7,2] [] [] t112663 = true := by
  dsimp only [t112663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152321_ok]
  decide +kernel
def t112662 : CertTree := (.conflictDup 0 3 6 8)
theorem t112662_ok : checkTreeNode 12 85 11 [3,1,10,0,0,5,6,8,0,7,2] [] [] t112662 = true := by
  decide +kernel
def t112661 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t112661_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,6,8,0,7,2] [10] [] t112661 = true := by
  decide +kernel
def t112660 : CertTree := (.conflictDup 4 7 8 11)
theorem t112660_ok : checkTreeNode 12 85 11 [3,1,0,0,8,5,6,0,10,7,2] [] [] t112660 = true := by
  decide +kernel
def t112659 : CertTree := (.advance 5 7 t152320)
theorem t112659_ok : checkTreeNode 12 85 11 [3,1,0,0,8,5,6,10,0,7,2] [] [] t112659 = true := by
  dsimp only [t112659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152320_ok]
  decide +kernel
def t112658 : CertTree := (.advance 5 7 t152319)
theorem t112658_ok : checkTreeNode 12 85 11 [3,1,0,10,8,5,6,0,0,7,2] [] [] t112658 = true := by
  dsimp only [t112658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152319_ok]
  decide +kernel
def t112657 : CertTree := (.conflictDup 1 3 5 7)
theorem t112657_ok : checkTreeNode 12 85 11 [3,1,10,0,8,5,6,0,0,7,2] [] [] t112657 = true := by
  decide +kernel
def t112656 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t112656_ok : checkTreeNode 12 85 11 [3,1,0,0,8,5,6,0,0,7,2] [10] [] t112656 = true := by
  decide +kernel
def t112655 : CertTree := (.advance 5 7 t152318)
theorem t112655_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,6,0,10,7,2] [] [] t112655 = true := by
  dsimp only [t112655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152318_ok]
  decide +kernel
def t112654 : CertTree := (.advance 5 7 t152317)
theorem t112654_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,6,10,0,7,2] [] [] t112654 = true := by
  dsimp only [t112654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152317_ok]
  decide +kernel
def t112653 : CertTree := (.advance 5 7 t152316)
theorem t112653_ok : checkTreeNode 12 85 11 [3,1,0,8,10,5,6,0,0,7,2] [] [] t112653 = true := by
  dsimp only [t112653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152316_ok]
  decide +kernel
def t112652 : CertTree := (.conflictDup 1 3 5 7)
theorem t112652_ok : checkTreeNode 12 85 11 [3,1,10,8,0,5,6,0,0,7,2] [] [] t112652 = true := by
  decide +kernel
def t112651 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t112651_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,6,0,0,7,2] [10] [] t112651 = true := by
  decide +kernel
def t112650 : CertTree := (.advance 5 7 t152315)
theorem t112650_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,6,0,7,8,2] [] [] t112650 = true := by
  dsimp only [t112650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152315_ok]
  decide +kernel
def t112649 : CertTree := (.advance 5 7 t152314)
theorem t112649_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,6,0,7,8,2] [] [] t112649 = true := by
  dsimp only [t112649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152314_ok]
  decide +kernel
def t112648 : CertTree := (.conflictDup 4 7 8 11)
theorem t112648_ok : checkTreeNode 12 85 11 [3,1,0,9,8,5,6,0,7,10,2] [] [] t112648 = true := by
  decide +kernel
def t112647 : CertTree := (.conflictDup 3 5 7 9)
theorem t112647_ok : checkTreeNode 12 85 11 [3,1,0,9,8,5,6,10,7,0,2] [] [] t112647 = true := by
  decide +kernel
def t112646 : CertTree := (.conflictDup 1 3 5 7)
theorem t112646_ok : checkTreeNode 12 85 11 [3,1,10,9,8,5,6,0,7,0,2] [] [] t112646 = true := by
  decide +kernel
def t112645 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112645_ok : checkTreeNode 12 85 11 [3,1,0,9,8,5,6,0,7,0,2] [10] [] t112645 = true := by
  decide +kernel
def t112644 : CertTree := (.conflictDup 3 5 8 10)
theorem t112644_ok : checkTreeNode 12 85 11 [3,1,0,8,9,5,6,0,7,10,2] [] [] t112644 = true := by
  decide +kernel
def t112643 : CertTree := (.conflictDup 3 5 7 9)
theorem t112643_ok : checkTreeNode 12 85 11 [3,1,0,8,9,5,6,10,7,0,2] [] [] t112643 = true := by
  decide +kernel
def t112642 : CertTree := (.conflictDup 1 3 5 7)
theorem t112642_ok : checkTreeNode 12 85 11 [3,1,10,8,9,5,6,0,7,0,2] [] [] t112642 = true := by
  decide +kernel
def t112641 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112641_ok : checkTreeNode 12 85 11 [3,1,0,8,9,5,6,0,7,0,2] [10] [] t112641 = true := by
  decide +kernel
def t112640 : CertTree := (.advance 5 7 t152313)
theorem t112640_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,6,7,0,8,2] [] [] t112640 = true := by
  dsimp only [t112640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152313_ok]
  decide +kernel
def t112639 : CertTree := (.advance 5 7 t152312)
theorem t112639_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,6,7,0,8,2] [] [] t112639 = true := by
  dsimp only [t112639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152312_ok]
  decide +kernel
def t112638 : CertTree := (.advance 5 7 t152311)
theorem t112638_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,6,9,0,8,2] [] [] t112638 = true := by
  dsimp only [t112638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152311_ok]
  decide +kernel
def t112637 : CertTree := (.advance 5 7 t152310)
theorem t112637_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,6,0,0,8,2] [] [] t112637 = true := by
  dsimp only [t112637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152310_ok]
  decide +kernel
def t112636 : CertTree := (.advance 5 7 t152309)
theorem t112636_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,6,0,9,8,2] [] [] t112636 = true := by
  dsimp only [t112636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152309_ok]
  decide +kernel
def t112635 : CertTree := (.advance 5 7 t152308)
theorem t112635_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,6,9,0,8,2] [] [] t112635 = true := by
  dsimp only [t112635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152308_ok]
  decide +kernel
def t112634 : CertTree := (.advance 5 7 t152307)
theorem t112634_ok : checkTreeNode 12 85 11 [3,1,0,7,9,5,6,0,0,8,2] [] [] t112634 = true := by
  dsimp only [t112634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152307_ok]
  decide +kernel
def t112633 : CertTree := (.conflictDup 4 7 8 11)
theorem t112633_ok : checkTreeNode 12 85 11 [3,1,0,7,9,5,6,0,8,10,2] [] [] t112633 = true := by
  decide +kernel
def t112632 : CertTree := (.conflictDup 3 5 6 8)
theorem t112632_ok : checkTreeNode 12 85 11 [3,1,0,7,9,5,6,10,8,0,2] [] [] t112632 = true := by
  decide +kernel
def t112631 : CertTree := (.conflictDup 1 3 5 7)
theorem t112631_ok : checkTreeNode 12 85 11 [3,1,10,7,9,5,6,0,8,0,2] [] [] t112631 = true := by
  decide +kernel
def t112630 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112630_ok : checkTreeNode 12 85 11 [3,1,0,7,9,5,6,0,8,0,2] [10] [] t112630 = true := by
  decide +kernel
def t74048 : CertTree := (.branch false t112666 [(2,t112667),(3,t112668),(4,t112669),(7,t112670)])
theorem t74048_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,6,0,8,7,2] [] [] t74048 = true := by
  dsimp only [t74048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112666_ok,t112667_ok,t112668_ok,t112669_ok,t112670_ok]
  decide +kernel
def t74047 : CertTree := (.branch false t112661 [(2,t112662),(3,t112663),(4,t112664),(8,t112665)])
theorem t74047_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,6,8,0,7,2] [] [] t74047 = true := by
  dsimp only [t74047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112661_ok,t112662_ok,t112663_ok,t112664_ok,t112665_ok]
  decide +kernel
def t74046 : CertTree := (.branch false t112656 [(2,t112657),(3,t112658),(7,t112659),(8,t112660)])
theorem t74046_ok : checkTreeNode 12 85 10 [3,1,0,0,8,5,6,0,0,7,2] [] [] t74046 = true := by
  dsimp only [t74046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112656_ok,t112657_ok,t112658_ok,t112659_ok,t112660_ok]
  decide +kernel
def t74045 : CertTree := (.branch false t112651 [(2,t112652),(4,t112653),(7,t112654),(8,t112655)])
theorem t74045_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,6,0,0,7,2] [] [] t74045 = true := by
  dsimp only [t74045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112651_ok,t112652_ok,t112653_ok,t112654_ok,t112655_ok]
  decide +kernel
def t74044 : CertTree := (.conflictDup 6 8 8 10)
theorem t74044_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,6,9,7,8,2] [] [] t74044 = true := by
  decide +kernel
def t74043 : CertTree := (.advance 9 11 t112650)
theorem t74043_ok : checkTreeNode 12 85 10 [3,1,0,0,9,5,6,0,7,8,2] [] [] t74043 = true := by
  dsimp only [t74043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112650_ok]
  decide +kernel
def t74042 : CertTree := (.advance 9 11 t112649)
theorem t74042_ok : checkTreeNode 12 85 10 [3,1,0,9,0,5,6,0,7,8,2] [] [] t74042 = true := by
  dsimp only [t74042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112649_ok]
  decide +kernel
def t74041 : CertTree := (.conflictDup 1 3 9 11)
theorem t74041_ok : checkTreeNode 12 85 10 [3,1,9,0,0,5,6,0,7,8,2] [] [] t74041 = true := by
  decide +kernel
def t74040 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t74040_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,6,0,7,8,2] [9] [] t74040 = true := by
  decide +kernel
def t74039 : CertTree := (.conflictDup 5 7 9 11)
theorem t74039_ok : checkTreeNode 12 85 10 [3,1,0,0,8,5,6,0,7,9,2] [] [] t74039 = true := by
  decide +kernel
def t74038 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t74038_ok : checkTreeNode 12 85 10 [3,1,0,0,8,5,6,9,7,0,2] [] [] t74038 = true := by
  decide +kernel
def t74037 : CertTree := (.branch false t112645 [(2,t112646),(7,t112647),(9,t112648)])
theorem t74037_ok : checkTreeNode 12 85 10 [3,1,0,9,8,5,6,0,7,0,2] [] [] t74037 = true := by
  dsimp only [t74037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112645_ok,t112646_ok,t112647_ok,t112648_ok]
  decide +kernel
def t74036 : CertTree := (.conflictDup 0 3 4 6)
theorem t74036_ok : checkTreeNode 12 85 10 [3,1,9,0,8,5,6,0,7,0,2] [] [] t74036 = true := by
  decide +kernel
def t74035 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t74035_ok : checkTreeNode 12 85 10 [3,1,0,0,8,5,6,0,7,0,2] [9] [] t74035 = true := by
  decide +kernel
def t74034 : CertTree := (.conflictDup 5 7 9 11)
theorem t74034_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,6,0,7,9,2] [] [] t74034 = true := by
  decide +kernel
def t74033 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74033_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,6,9,7,0,2] [] [] t74033 = true := by
  decide +kernel
def t74032 : CertTree := (.branch false t112641 [(2,t112642),(7,t112643),(9,t112644)])
theorem t74032_ok : checkTreeNode 12 85 10 [3,1,0,8,9,5,6,0,7,0,2] [] [] t74032 = true := by
  dsimp only [t74032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112641_ok,t112642_ok,t112643_ok,t112644_ok]
  decide +kernel
def t74031 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t74031_ok : checkTreeNode 12 85 10 [3,1,9,8,0,5,6,0,7,0,2] [] [] t74031 = true := by
  decide +kernel
def t74030 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t74030_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,6,0,7,0,2] [9] [] t74030 = true := by
  decide +kernel
def t74029 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t74029_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,6,7,9,8,2] [] [] t74029 = true := by
  decide +kernel
def t74028 : CertTree := (.advance 9 11 t112640)
theorem t74028_ok : checkTreeNode 12 85 10 [3,1,0,0,9,5,6,7,0,8,2] [] [] t74028 = true := by
  dsimp only [t74028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112640_ok]
  decide +kernel
def t74027 : CertTree := (.advance 9 11 t112639)
theorem t74027_ok : checkTreeNode 12 85 10 [3,1,0,9,0,5,6,7,0,8,2] [] [] t74027 = true := by
  dsimp only [t74027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112639_ok]
  decide +kernel
def t74026 : CertTree := (.conflictDup 1 3 9 11)
theorem t74026_ok : checkTreeNode 12 85 10 [3,1,9,0,0,5,6,7,0,8,2] [] [] t74026 = true := by
  decide +kernel
def t74025 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t74025_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,6,7,0,8,2] [9] [] t74025 = true := by
  decide +kernel
def t74024 : CertTree := (.conflictDup 5 7 9 11)
theorem t74024_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,6,7,0,9,2] [] [] t74024 = true := by
  decide +kernel
def t74023 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74023_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,6,7,9,0,2] [] [] t74023 = true := by
  decide +kernel
def t74022 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t74022_ok : checkTreeNode 12 85 10 [3,1,0,8,9,5,6,7,0,0,2] [] [] t74022 = true := by
  decide +kernel
def t74021 : CertTree := (.conflictDup 0 3 6 8)
theorem t74021_ok : checkTreeNode 12 85 10 [3,1,9,8,0,5,6,7,0,0,2] [] [] t74021 = true := by
  decide +kernel
def t74020 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t74020_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,6,7,0,0,2] [9] [] t74020 = true := by
  decide +kernel
def t74019 : CertTree := (.dual 10000 [(3333,p 0x890838b1c318818c2),(3334,p 0x84202108)] [])
theorem t74019_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,6,0,9,8,2] [] [] t74019 = true := by
  decide +kernel
def t74018 : CertTree := (.advance 9 11 t112638)
theorem t74018_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,6,9,0,8,2] [] [] t74018 = true := by
  dsimp only [t74018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112638_ok]
  decide +kernel
def t74017 : CertTree := (.advance 9 11 t112637)
theorem t74017_ok : checkTreeNode 12 85 10 [3,1,0,9,7,5,6,0,0,8,2] [] [] t74017 = true := by
  dsimp only [t74017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112637_ok]
  decide +kernel
def t74016 : CertTree := (.conflictDup 1 3 9 11)
theorem t74016_ok : checkTreeNode 12 85 10 [3,1,9,0,7,5,6,0,0,8,2] [] [] t74016 = true := by
  decide +kernel
def t74015 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t74015_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,6,0,0,8,2] [9] [] t74015 = true := by
  decide +kernel
def t74014 : CertTree := (.conflictDup 5 7 9 11)
theorem t74014_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,6,0,8,9,2] [] [] t74014 = true := by
  decide +kernel
def t74013 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t74013_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,6,9,8,0,2] [] [] t74013 = true := by
  decide +kernel
def t74012 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t74012_ok : checkTreeNode 12 85 10 [3,1,0,9,7,5,6,0,8,0,2] [] [] t74012 = true := by
  decide +kernel
def t74011 : CertTree := (.dual 10000 [(526,p 0xb96a497290712830941478c41862083102),(1053,p 0x2e5a924c841c2908),(1053,p 0x16a5084202108)] [])
theorem t74011_ok : checkTreeNode 12 85 10 [3,1,9,0,7,5,6,0,8,0,2] [] [] t74011 = true := by
  decide +kernel
def t74010 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t74010_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,6,0,8,0,2] [9] [] t74010 = true := by
  decide +kernel
def t74009 : CertTree := (.advance 9 11 t112636)
theorem t74009_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,6,0,9,8,2] [] [] t74009 = true := by
  dsimp only [t74009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112636_ok]
  decide +kernel
def t74008 : CertTree := (.advance 9 11 t112635)
theorem t74008_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,6,9,0,8,2] [] [] t74008 = true := by
  dsimp only [t74008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112635_ok]
  decide +kernel
def t74007 : CertTree := (.advance 9 11 t112634)
theorem t74007_ok : checkTreeNode 12 85 10 [3,1,0,7,9,5,6,0,0,8,2] [] [] t74007 = true := by
  dsimp only [t74007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112634_ok]
  decide +kernel
def t74006 : CertTree := (.conflictDup 1 3 9 11)
theorem t74006_ok : checkTreeNode 12 85 10 [3,1,9,7,0,5,6,0,0,8,2] [] [] t74006 = true := by
  decide +kernel
def t74005 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t74005_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,6,0,0,8,2] [9] [] t74005 = true := by
  decide +kernel
def t74004 : CertTree := (.conflictDup 5 7 9 11)
theorem t74004_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,6,0,8,9,2] [] [] t74004 = true := by
  decide +kernel
def t74003 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74003_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,6,9,8,0,2] [] [] t74003 = true := by
  decide +kernel
def t74002 : CertTree := (.branch false t112630 [(2,t112631),(7,t112632),(9,t112633)])
theorem t74002_ok : checkTreeNode 12 85 10 [3,1,0,7,9,5,6,0,8,0,2] [] [] t74002 = true := by
  dsimp only [t74002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112630_ok,t112631_ok,t112632_ok,t112633_ok]
  decide +kernel
def t74001 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t74001_ok : checkTreeNode 12 85 10 [3,1,9,7,0,5,6,0,8,0,2] [] [] t74001 = true := by
  decide +kernel
def t74000 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t74000_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,6,0,8,0,2] [9] [] t74000 = true := by
  decide +kernel
def t73999 : CertTree := (.conflictDup 5 7 9 11)
theorem t73999_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,6,8,0,9,2] [] [] t73999 = true := by
  decide +kernel
def t73998 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73998_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,6,8,9,0,2] [] [] t73998 = true := by
  decide +kernel
def t73997 : CertTree := (.conflictDup 4 6 6 8)
theorem t73997_ok : checkTreeNode 12 85 10 [3,1,0,7,9,5,6,8,0,0,2] [] [] t73997 = true := by
  decide +kernel
def t73996 : CertTree := (.dual 10000 [(64,p 0x5d72d2812938f18a40c51852882942),(1019,p 0x175cb4a04a4e3c62902946),(63,p 0x175c94a04a4e3c62902946),(128,p 0x5d725281e2948),(382,p 0x172d291a2948),(382,p 0x5c94a4314a),(64,p 0x5494a4314a),(382,p 0xa528294a)] [])
theorem t73996_ok : checkTreeNode 12 85 10 [3,1,9,7,0,5,6,8,0,0,2] [] [] t73996 = true := by
  decide +kernel
def t73995 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t73995_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,6,8,0,0,2] [9] [] t73995 = true := by
  decide +kernel
def t39890 : CertTree := (.advance 9 11 t74048)
theorem t39890_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,6,0,8,7,2] [] [] t39890 = true := by
  dsimp only [t39890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74048_ok]
  decide +kernel
def t39889 : CertTree := (.advance 9 11 t74047)
theorem t39889_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,6,8,0,7,2] [] [] t39889 = true := by
  dsimp only [t39889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74047_ok]
  decide +kernel
def t39888 : CertTree := (.advance 9 11 t74046)
theorem t39888_ok : checkTreeNode 12 85 9 [3,1,0,0,8,5,6,0,0,7,2] [] [] t39888 = true := by
  dsimp only [t39888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74046_ok]
  decide +kernel
def t39887 : CertTree := (.advance 9 11 t74045)
theorem t39887_ok : checkTreeNode 12 85 9 [3,1,0,8,0,5,6,0,0,7,2] [] [] t39887 = true := by
  dsimp only [t39887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74045_ok]
  decide +kernel
def t39886 : CertTree := (.conflictDup 1 3 9 11)
theorem t39886_ok : checkTreeNode 12 85 9 [3,1,8,0,0,5,6,0,0,7,2] [] [] t39886 = true := by
  decide +kernel
def t39885 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t39885_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,6,0,0,7,2] [8] [] t39885 = true := by
  decide +kernel
def t39884 : CertTree := (.branch false t74040 [(2,t74041),(3,t74042),(4,t74043),(7,t74044)])
theorem t39884_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,6,0,7,8,2] [] [] t39884 = true := by
  dsimp only [t39884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74040_ok,t74041_ok,t74042_ok,t74043_ok,t74044_ok]
  decide +kernel
def t39883 : CertTree := (.dual 6 [(1,p 0x5cb5245a903cd24418820c2)] [])
theorem t39883_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,6,8,7,0,2] [] [] t39883 = true := by
  decide +kernel
def t39882 : CertTree := (.branch false t74035 [(2,t74036),(3,t74037),(7,t74038),(9,t74039)])
theorem t39882_ok : checkTreeNode 12 85 9 [3,1,0,0,8,5,6,0,7,0,2] [] [] t39882 = true := by
  dsimp only [t39882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74035_ok,t74036_ok,t74037_ok,t74038_ok,t74039_ok]
  decide +kernel
def t39881 : CertTree := (.branch false t74030 [(2,t74031),(4,t74032),(7,t74033),(9,t74034)])
theorem t39881_ok : checkTreeNode 12 85 9 [3,1,0,8,0,5,6,0,7,0,2] [] [] t39881 = true := by
  dsimp only [t39881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74030_ok,t74031_ok,t74032_ok,t74033_ok,t74034_ok]
  decide +kernel
def t39880 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e58841842082102),(1666,p 0x5a9421081a2108)] [])
theorem t39880_ok : checkTreeNode 12 85 9 [3,1,8,0,0,5,6,0,7,0,2] [] [] t39880 = true := by
  decide +kernel
def t39879 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t39879_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,6,0,7,0,2] [8] [] t39879 = true := by
  decide +kernel
def t39878 : CertTree := (.branch false t74025 [(2,t74026),(3,t74027),(4,t74028),(8,t74029)])
theorem t39878_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,6,7,0,8,2] [] [] t39878 = true := by
  dsimp only [t39878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74025_ok,t74026_ok,t74027_ok,t74028_ok,t74029_ok]
  decide +kernel
def t39877 : CertTree := (.dual 9999 [(30,p 0x172d4916a40b51c5a8c5d144818840c2),(149,p 0x172d4916a40b51c5a8c5d134618830c2),(29,p 0x172d4916a40b51c5a8c55134618830c2),(1151,p 0x5cb5245a903cd24418820c2),(139,p 0xb528314a1c318818c2),(139,p 0xb528314a)] [])
theorem t39877_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,6,7,8,0,2] [] [] t39877 = true := by
  decide +kernel
def t39876 : CertTree := (.conflictDup 4 6 6 8)
theorem t39876_ok : checkTreeNode 12 85 9 [3,1,0,0,8,5,6,7,0,0,2] [] [] t39876 = true := by
  decide +kernel
def t39875 : CertTree := (.branch false t74020 [(2,t74021),(4,t74022),(8,t74023),(9,t74024)])
theorem t39875_ok : checkTreeNode 12 85 9 [3,1,0,8,0,5,6,7,0,0,2] [] [] t39875 = true := by
  dsimp only [t39875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74020_ok,t74021_ok,t74022_ok,t74023_ok,t74024_ok]
  decide +kernel
def t39874 : CertTree := (.dual 9999 [(250,p 0x175cb4a05a4e2d262688e41872083902),(937,p 0x5d525281a48841842082102),(688,p 0x5d525281a2108),(937,p 0x5d325281a2108),(375,p 0x2d4a162108)] [])
theorem t39874_ok : checkTreeNode 12 85 9 [3,1,8,0,0,5,6,7,0,0,2] [] [] t39874 = true := by
  decide +kernel
def t39873 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t39873_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,6,7,0,0,2] [8] [] t39873 = true := by
  decide +kernel
def t39872 : CertTree := (.branch false t74015 [(2,t74016),(3,t74017),(7,t74018),(8,t74019)])
theorem t39872_ok : checkTreeNode 12 85 9 [3,1,0,0,7,5,6,0,0,8,2] [] [] t39872 = true := by
  dsimp only [t39872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74015_ok,t74016_ok,t74017_ok,t74018_ok,t74019_ok]
  decide +kernel
def t39871 : CertTree := (.branch false t74010 [(2,t74011),(3,t74012),(7,t74013),(9,t74014)])
theorem t39871_ok : checkTreeNode 12 85 9 [3,1,0,0,7,5,6,0,8,0,2] [] [] t39871 = true := by
  dsimp only [t39871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74010_ok,t74011_ok,t74012_ok,t74013_ok,t74014_ok]
  decide +kernel
def t39870 : CertTree := (.dual 9998 [(403,p 0x175cb4a05a4e2d261292913c718830c2),(887,p 0x2eb92940b1c318818c2),(565,p 0xb92948b1c318818c2),(645,p 0x5c94a42108)] [])
theorem t39870_ok : checkTreeNode 12 85 9 [3,1,0,0,7,5,6,8,0,0,2] [] [] t39870 = true := by
  decide +kernel
def t39869 : CertTree := (.dual 9998 [(714,p 0x175d72d0712830941442083c718830c2),(715,p 0xba64210),(1428,p 0x2e4a52)] [])
theorem t39869_ok : checkTreeNode 12 85 9 [3,1,0,8,7,5,6,0,0,0,2] [] [] t39869 = true := by
  decide +kernel
def t39868 : CertTree := (.conflictDup 0 3 4 6)
theorem t39868_ok : checkTreeNode 12 85 9 [3,1,8,0,7,5,6,0,0,0,2] [] [] t39868 = true := by
  decide +kernel
def t39867 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t39867_ok : checkTreeNode 12 85 9 [3,1,0,0,7,5,6,0,0,0,2] [8] [] t39867 = true := by
  decide +kernel
def t39866 : CertTree := (.branch false t74005 [(2,t74006),(4,t74007),(7,t74008),(8,t74009)])
theorem t39866_ok : checkTreeNode 12 85 9 [3,1,0,7,0,5,6,0,0,8,2] [] [] t39866 = true := by
  dsimp only [t39866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74005_ok,t74006_ok,t74007_ok,t74008_ok,t74009_ok]
  decide +kernel
def t39865 : CertTree := (.branch false t74000 [(2,t74001),(4,t74002),(7,t74003),(9,t74004)])
theorem t39865_ok : checkTreeNode 12 85 9 [3,1,0,7,0,5,6,0,8,0,2] [] [] t39865 = true := by
  dsimp only [t39865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74000_ok,t74001_ok,t74002_ok,t74003_ok,t74004_ok]
  decide +kernel
def t39864 : CertTree := (.branch false t73995 [(2,t73996),(4,t73997),(8,t73998),(9,t73999)])
theorem t39864_ok : checkTreeNode 12 85 9 [3,1,0,7,0,5,6,8,0,0,2] [] [] t39864 = true := by
  dsimp only [t39864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73995_ok,t73996_ok,t73997_ok,t73998_ok,t73999_ok]
  decide +kernel
def t39863 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t39863_ok : checkTreeNode 12 85 9 [3,1,0,7,8,5,6,0,0,0,2] [] [] t39863 = true := by
  decide +kernel
def t39862 : CertTree := (.dual 10000 [(714,p 0x2eba64a0e21061e3148),(715,p 0x2eba6420e21061a2948),(714,p 0x175d121071a2948),(714,p 0x174d121071a2948),(714,p 0x264210)] [])
theorem t39862_ok : checkTreeNode 12 85 9 [3,1,8,7,0,5,6,0,0,0,2] [] [] t39862 = true := by
  decide +kernel
def t39861 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t39861_ok : checkTreeNode 12 85 9 [3,1,0,7,0,5,6,0,0,0,2] [8] [] t39861 = true := by
  decide +kernel
def t19713 : CertTree := (.branch false t39885 [(2,t39886),(3,t39887),(4,t39888),(7,t39889),(8,t39890)])
theorem t19713_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,6,0,0,7,2] [] [] t19713 = true := by
  dsimp only [t19713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39885_ok,t39886_ok,t39887_ok,t39888_ok,t39889_ok,t39890_ok]
  decide +kernel
def t19712 : CertTree := (.branch false t39879 [(2,t39880),(3,t39881),(4,t39882),(7,t39883),(9,t39884)])
theorem t19712_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,6,0,7,0,2] [] [] t19712 = true := by
  dsimp only [t19712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39879_ok,t39880_ok,t39881_ok,t39882_ok,t39883_ok,t39884_ok]
  decide +kernel
def t19711 : CertTree := (.branch false t39873 [(2,t39874),(3,t39875),(4,t39876),(8,t39877),(9,t39878)])
theorem t19711_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,6,7,0,0,2] [] [] t19711 = true := by
  dsimp only [t19711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39873_ok,t39874_ok,t39875_ok,t39876_ok,t39877_ok,t39878_ok]
  decide +kernel
def t19710 : CertTree := (.branch false t39867 [(2,t39868),(3,t39869),(7,t39870),(8,t39871),(9,t39872)])
theorem t19710_ok : checkTreeNode 12 85 8 [3,1,0,0,7,5,6,0,0,0,2] [] [] t19710 = true := by
  dsimp only [t19710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39867_ok,t39868_ok,t39869_ok,t39870_ok,t39871_ok,t39872_ok]
  decide +kernel
def t19709 : CertTree := (.branch false t39861 [(2,t39862),(4,t39863),(7,t39864),(8,t39865),(9,t39866)])
theorem t19709_ok : checkTreeNode 12 85 8 [3,1,0,7,0,5,6,0,0,0,2] [] [] t19709 = true := by
  dsimp only [t19709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39861_ok,t39862_ok,t39863_ok,t39864_ok,t39865_ok,t39866_ok]
  decide +kernel
def t19708 : CertTree := (.conflictDup 0 3 5 7)
theorem t19708_ok : checkTreeNode 12 85 8 [3,1,7,0,0,5,6,0,0,0,2] [] [] t19708 = true := by
  decide +kernel
def t19707 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t19707_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,6,0,0,0,2] [7] [] t19707 = true := by
  decide +kernel
def t9069 : CertTree := (.branch false t19707 [(2,t19708),(3,t19709),(4,t19710),(7,t19711),(8,t19712),(9,t19713)])
theorem t9069_ok : checkTreeNode 12 85 7 [3,1,0,0,0,5,6,0,0,0,2] [] [] t9069 = true := by
  dsimp only [t9069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19707_ok,t19708_ok,t19709_ok,t19710_ok,t19711_ok,t19712_ok,t19713_ok]
  decide +kernel
end Pure12L85
