import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207104 : CertTree := (.conflictDup 2 4 8 11)
theorem t207104_ok : checkTreeNode 12 85 15 [2,1,14,6,7,8,10,12,11,5,4] [] [] t207104 = true := by
  decide +kernel
def t207103 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207103_ok : checkTreeNode 12 85 15 [2,1,0,6,7,8,10,12,11,5,4] [14] [] t207103 = true := by
  decide +kernel
def t198951 : CertTree := (.branch false t207103 [(2,t207104)])
theorem t198951_ok : checkTreeNode 12 85 14 [2,1,0,6,7,8,10,12,11,5,4] [] [] t198951 = true := by
  dsimp only [t198951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207103_ok,t207104_ok]
  decide +kernel
def t198848 : CertTree := (.conflictDup 3 5 8 10)
theorem t198848_ok : checkTreeNode 12 85 14 [2,1,0,11,8,9,5,7,13,6,4] [] [] t198848 = true := by
  decide +kernel
def t198847 : CertTree := (.conflictDup 1 3 5 7)
theorem t198847_ok : checkTreeNode 12 85 14 [2,1,13,11,8,9,5,7,0,6,4] [] [] t198847 = true := by
  decide +kernel
def t198846 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198846_ok : checkTreeNode 12 85 14 [2,1,0,11,8,9,5,7,0,6,4] [13] [] t198846 = true := by
  decide +kernel
def t198845 : CertTree := (.conflictDup 5 8 8 11)
theorem t198845_ok : checkTreeNode 12 85 14 [2,1,0,9,8,11,5,7,13,6,4] [] [] t198845 = true := by
  decide +kernel
def t198844 : CertTree := (.conflictDup 1 4 5 8)
theorem t198844_ok : checkTreeNode 12 85 14 [2,1,13,9,8,11,5,7,0,6,4] [] [] t198844 = true := by
  decide +kernel
def t198843 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198843_ok : checkTreeNode 12 85 14 [2,1,0,9,8,11,5,7,0,6,4] [13] [] t198843 = true := by
  decide +kernel
def t198842 : CertTree := (.conflictDup 3 5 8 10)
theorem t198842_ok : checkTreeNode 12 85 14 [2,1,0,8,11,9,5,7,13,6,4] [] [] t198842 = true := by
  decide +kernel
def t198841 : CertTree := (.conflictDup 2 4 5 8)
theorem t198841_ok : checkTreeNode 12 85 14 [2,1,13,8,11,9,5,7,0,6,4] [] [] t198841 = true := by
  decide +kernel
def t198840 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198840_ok : checkTreeNode 12 85 14 [2,1,0,8,11,9,5,7,0,6,4] [13] [] t198840 = true := by
  decide +kernel
def t198839 : CertTree := (.conflictDup 5 8 8 11)
theorem t198839_ok : checkTreeNode 12 85 14 [2,1,0,8,9,11,5,7,13,6,4] [] [] t198839 = true := by
  decide +kernel
def t198838 : CertTree := (.conflictDup 0 3 5 7)
theorem t198838_ok : checkTreeNode 12 85 14 [2,1,13,8,9,11,5,7,0,6,4] [] [] t198838 = true := by
  decide +kernel
def t198837 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198837_ok : checkTreeNode 12 85 14 [2,1,0,8,9,11,5,7,0,6,4] [13] [] t198837 = true := by
  decide +kernel
def t198836 : CertTree := (.conflictDup 6 8 8 11)
theorem t198836_ok : checkTreeNode 12 85 14 [2,1,0,11,9,7,5,13,8,6,4] [] [] t198836 = true := by
  decide +kernel
def t198835 : CertTree := (.conflictDup 1 3 8 10)
theorem t198835_ok : checkTreeNode 12 85 14 [2,1,13,11,9,7,5,0,8,6,4] [] [] t198835 = true := by
  decide +kernel
def t198834 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198834_ok : checkTreeNode 12 85 14 [2,1,0,11,9,7,5,0,8,6,4] [13] [] t198834 = true := by
  decide +kernel
def t198833 : CertTree := (.conflictDup 3 5 8 10)
theorem t198833_ok : checkTreeNode 12 85 14 [2,1,0,11,8,7,5,9,13,6,4] [] [] t198833 = true := by
  decide +kernel
def t198832 : CertTree := (.conflictDup 1 3 6 8)
theorem t198832_ok : checkTreeNode 12 85 14 [2,1,13,11,8,7,5,9,0,6,4] [] [] t198832 = true := by
  decide +kernel
def t198831 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198831_ok : checkTreeNode 12 85 14 [2,1,0,11,8,7,5,9,0,6,4] [13] [] t198831 = true := by
  decide +kernel
def t198830 : CertTree := (.conflictDup 5 8 8 11)
theorem t198830_ok : checkTreeNode 12 85 14 [2,1,0,9,8,7,5,11,13,6,4] [] [] t198830 = true := by
  decide +kernel
def t198829 : CertTree := (.conflictDup 0 3 6 8)
theorem t198829_ok : checkTreeNode 12 85 14 [2,1,13,9,8,7,5,11,0,6,4] [] [] t198829 = true := by
  decide +kernel
def t198828 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198828_ok : checkTreeNode 12 85 14 [2,1,0,9,8,7,5,11,0,6,4] [13] [] t198828 = true := by
  decide +kernel
def t198827 : CertTree := (.conflictDup 4 6 7 9)
theorem t198827_ok : checkTreeNode 12 85 14 [2,1,0,8,13,7,5,11,9,6,4] [] [] t198827 = true := by
  decide +kernel
def t198826 : CertTree := (.conflictDup 0 3 6 8)
theorem t198826_ok : checkTreeNode 12 85 14 [2,1,13,8,0,7,5,11,9,6,4] [] [] t198826 = true := by
  decide +kernel
def t198825 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198825_ok : checkTreeNode 12 85 14 [2,1,0,8,0,7,5,11,9,6,4] [13] [] t198825 = true := by
  decide +kernel
def t198824 : CertTree := (.conflictDup 4 7 8 11)
theorem t198824_ok : checkTreeNode 12 85 14 [2,1,0,8,11,7,5,9,13,6,4] [] [] t198824 = true := by
  decide +kernel
def t198823 : CertTree := (.conflictDup 1 3 6 8)
theorem t198823_ok : checkTreeNode 12 85 14 [2,1,13,8,11,7,5,9,0,6,4] [] [] t198823 = true := by
  decide +kernel
def t198822 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198822_ok : checkTreeNode 12 85 14 [2,1,0,8,11,7,5,9,0,6,4] [13] [] t198822 = true := by
  decide +kernel
def t180642 : CertTree := (.conflictDup 4 6 7 9)
theorem t180642_ok : checkTreeNode 12 85 13 [2,1,0,6,7,12,10,8,11,5,4] [] [] t180642 = true := by
  decide +kernel
def t180641 : CertTree := (.conflictDup 0 5 7 11)
theorem t180641_ok : checkTreeNode 12 85 13 [2,1,12,6,7,0,10,8,11,5,4] [] [] t180641 = true := by
  decide +kernel
def t180640 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180640_ok : checkTreeNode 12 85 13 [2,1,0,6,7,0,10,8,11,5,4] [12] [] t180640 = true := by
  decide +kernel
def t180639 : CertTree := (.conflictDup 6 8 8 11)
theorem t180639_ok : checkTreeNode 12 85 13 [2,1,0,6,7,10,12,8,11,5,4] [] [] t180639 = true := by
  decide +kernel
def t180638 : CertTree := (.conflictDup 0 5 7 11)
theorem t180638_ok : checkTreeNode 12 85 13 [2,1,12,6,7,10,0,8,11,5,4] [] [] t180638 = true := by
  decide +kernel
def t180637 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180637_ok : checkTreeNode 12 85 13 [2,1,0,6,7,10,0,8,11,5,4] [12] [] t180637 = true := by
  decide +kernel
def t180636 : CertTree := (.conflictDup 5 7 8 11)
theorem t180636_ok : checkTreeNode 12 85 13 [2,1,0,6,7,10,11,8,12,5,4] [] [] t180636 = true := by
  decide +kernel
def t180635 : CertTree := (.conflictDup 1 4 6 8)
theorem t180635_ok : checkTreeNode 12 85 13 [2,1,12,6,7,10,11,8,0,5,4] [] [] t180635 = true := by
  decide +kernel
def t180634 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180634_ok : checkTreeNode 12 85 13 [2,1,0,6,7,10,11,8,0,5,4] [12] [] t180634 = true := by
  decide +kernel
def t180633 : CertTree := (.conflictDup 5 7 8 11)
theorem t180633_ok : checkTreeNode 12 85 13 [2,1,0,6,7,12,8,10,11,5,4] [] [] t180633 = true := by
  decide +kernel
def t180632 : CertTree := (.conflictDup 1 5 7 10)
theorem t180632_ok : checkTreeNode 12 85 13 [2,1,12,6,7,0,8,10,11,5,4] [] [] t180632 = true := by
  decide +kernel
def t180631 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180631_ok : checkTreeNode 12 85 13 [2,1,0,6,7,0,8,10,11,5,4] [12] [] t180631 = true := by
  decide +kernel
def t180630 : CertTree := (.conflictDup 6 8 8 11)
theorem t180630_ok : checkTreeNode 12 85 13 [2,1,0,6,7,10,8,12,11,5,4] [] [] t180630 = true := by
  decide +kernel
def t180629 : CertTree := (.conflictDup 2 4 5 7)
theorem t180629_ok : checkTreeNode 12 85 13 [2,1,12,6,7,10,8,0,11,5,4] [] [] t180629 = true := by
  decide +kernel
def t180628 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180628_ok : checkTreeNode 12 85 13 [2,1,0,6,7,10,8,0,11,5,4] [12] [] t180628 = true := by
  decide +kernel
def t180627 : CertTree := (.conflictDup 4 6 8 10)
theorem t180627_ok : checkTreeNode 12 85 13 [2,1,0,6,7,10,8,11,12,5,4] [] [] t180627 = true := by
  decide +kernel
def t180626 : CertTree := (.conflictDup 1 4 6 8)
theorem t180626_ok : checkTreeNode 12 85 13 [2,1,12,6,7,10,8,11,0,5,4] [] [] t180626 = true := by
  decide +kernel
def t180625 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180625_ok : checkTreeNode 12 85 13 [2,1,0,6,7,10,8,11,0,5,4] [12] [] t180625 = true := by
  decide +kernel
def t180624 : CertTree := (.advance 3 5 t198951)
theorem t180624_ok : checkTreeNode 12 85 13 [2,1,0,6,7,8,10,12,11,5,4] [] [] t180624 = true := by
  dsimp only [t180624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198951_ok]
  decide +kernel
def t180623 : CertTree := (.conflictDup 2 4 5 7)
theorem t180623_ok : checkTreeNode 12 85 13 [2,1,12,6,7,8,10,0,11,5,4] [] [] t180623 = true := by
  decide +kernel
def t180622 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180622_ok : checkTreeNode 12 85 13 [2,1,0,6,7,8,10,0,11,5,4] [12] [] t180622 = true := by
  decide +kernel
def t180496 : CertTree := (.conflictDup 6 8 8 11)
theorem t180496_ok : checkTreeNode 12 85 13 [2,1,0,8,11,9,5,12,7,6,4] [] [] t180496 = true := by
  decide +kernel
def t180495 : CertTree := (.conflictDup 1 3 8 10)
theorem t180495_ok : checkTreeNode 12 85 13 [2,1,12,8,11,9,5,0,7,6,4] [] [] t180495 = true := by
  decide +kernel
def t180494 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180494_ok : checkTreeNode 12 85 13 [2,1,0,8,11,9,5,0,7,6,4] [12] [] t180494 = true := by
  decide +kernel
def t180493 : CertTree := (.branch false t198846 [(2,t198847),(8,t198848)])
theorem t180493_ok : checkTreeNode 12 85 13 [2,1,0,11,8,9,5,7,0,6,4] [] [] t180493 = true := by
  dsimp only [t180493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198846_ok,t198847_ok,t198848_ok]
  decide +kernel
def t180492 : CertTree := (.branch false t198843 [(2,t198844),(8,t198845)])
theorem t180492_ok : checkTreeNode 12 85 13 [2,1,0,9,8,11,5,7,0,6,4] [] [] t180492 = true := by
  dsimp only [t180492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198843_ok,t198844_ok,t198845_ok]
  decide +kernel
def t180491 : CertTree := (.branch false t198840 [(2,t198841),(8,t198842)])
theorem t180491_ok : checkTreeNode 12 85 13 [2,1,0,8,11,9,5,7,0,6,4] [] [] t180491 = true := by
  dsimp only [t180491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198840_ok,t198841_ok,t198842_ok]
  decide +kernel
def t180490 : CertTree := (.branch false t198837 [(2,t198838),(8,t198839)])
theorem t180490_ok : checkTreeNode 12 85 13 [2,1,0,8,9,11,5,7,0,6,4] [] [] t180490 = true := by
  dsimp only [t180490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198837_ok,t198838_ok,t198839_ok]
  decide +kernel
def t180489 : CertTree := (.branch false t198834 [(2,t198835),(7,t198836)])
theorem t180489_ok : checkTreeNode 12 85 13 [2,1,0,11,9,7,5,0,8,6,4] [] [] t180489 = true := by
  dsimp only [t180489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198834_ok,t198835_ok,t198836_ok]
  decide +kernel
def t180488 : CertTree := (.branch false t198831 [(2,t198832),(8,t198833)])
theorem t180488_ok : checkTreeNode 12 85 13 [2,1,0,11,8,7,5,9,0,6,4] [] [] t180488 = true := by
  dsimp only [t180488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198831_ok,t198832_ok,t198833_ok]
  decide +kernel
def t180487 : CertTree := (.branch false t198828 [(2,t198829),(8,t198830)])
theorem t180487_ok : checkTreeNode 12 85 13 [2,1,0,9,8,7,5,11,0,6,4] [] [] t180487 = true := by
  dsimp only [t180487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198828_ok,t198829_ok,t198830_ok]
  decide +kernel
def t180486 : CertTree := (.branch false t198825 [(2,t198826),(4,t198827)])
theorem t180486_ok : checkTreeNode 12 85 13 [2,1,0,8,0,7,5,11,9,6,4] [] [] t180486 = true := by
  dsimp only [t180486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198825_ok,t198826_ok,t198827_ok]
  decide +kernel
def t180485 : CertTree := (.branch false t198822 [(2,t198823),(8,t198824)])
theorem t180485_ok : checkTreeNode 12 85 13 [2,1,0,8,11,7,5,9,0,6,4] [] [] t180485 = true := by
  dsimp only [t180485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198822_ok,t198823_ok,t198824_ok]
  decide +kernel
def t180484 : CertTree := (.conflictDup 5 8 8 11)
theorem t180484_ok : checkTreeNode 12 85 13 [2,1,0,11,7,9,5,8,12,6,4] [] [] t180484 = true := by
  decide +kernel
def t180483 : CertTree := (.conflictDup 1 3 6 8)
theorem t180483_ok : checkTreeNode 12 85 13 [2,1,12,11,7,9,5,8,0,6,4] [] [] t180483 = true := by
  decide +kernel
def t180482 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180482_ok : checkTreeNode 12 85 13 [2,1,0,11,7,9,5,8,0,6,4] [12] [] t180482 = true := by
  decide +kernel
def t180481 : CertTree := (.conflictDup 5 8 8 11)
theorem t180481_ok : checkTreeNode 12 85 13 [2,1,0,11,7,8,5,9,12,6,4] [] [] t180481 = true := by
  decide +kernel
def t180480 : CertTree := (.conflictDup 1 3 5 7)
theorem t180480_ok : checkTreeNode 12 85 13 [2,1,12,11,7,8,5,9,0,6,4] [] [] t180480 = true := by
  decide +kernel
def t180479 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180479_ok : checkTreeNode 12 85 13 [2,1,0,11,7,8,5,9,0,6,4] [12] [] t180479 = true := by
  decide +kernel
def t180478 : CertTree := (.conflictDup 6 8 8 10)
theorem t180478_ok : checkTreeNode 12 85 13 [2,1,0,9,7,8,5,12,11,6,4] [] [] t180478 = true := by
  decide +kernel
def t180477 : CertTree := (.conflictDup 2 4 8 11)
theorem t180477_ok : checkTreeNode 12 85 13 [2,1,12,9,7,8,5,0,11,6,4] [] [] t180477 = true := by
  decide +kernel
def t180476 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180476_ok : checkTreeNode 12 85 13 [2,1,0,9,7,8,5,0,11,6,4] [12] [] t180476 = true := by
  decide +kernel
def t180475 : CertTree := (.conflictDup 4 6 8 10)
theorem t180475_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,5,9,12,6,4] [] [] t180475 = true := by
  decide +kernel
def t180474 : CertTree := (.conflictDup 0 4 4 7)
theorem t180474_ok : checkTreeNode 12 85 13 [2,1,12,8,7,11,5,9,0,6,4] [] [] t180474 = true := by
  decide +kernel
def t180473 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180473_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,5,9,0,6,4] [12] [] t180473 = true := by
  decide +kernel
def t149253 : CertTree := (.conflictDup 6 8 8 11)
theorem t149253_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,11,8,10,5,4] [] [] t149253 = true := by
  decide +kernel
def t149252 : CertTree := (.conflictDup 4 6 7 9)
theorem t149252_ok : checkTreeNode 12 85 12 [2,1,0,6,7,11,0,8,10,5,4] [] [] t149252 = true := by
  decide +kernel
def t149251 : CertTree := (.conflictDup 0 5 7 11)
theorem t149251_ok : checkTreeNode 12 85 12 [2,1,11,6,7,0,0,8,10,5,4] [] [] t149251 = true := by
  decide +kernel
def t149250 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t149250_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,0,8,10,5,4] [11] [] t149250 = true := by
  decide +kernel
def t149249 : CertTree := (.branch false t180640 [(2,t180641),(5,t180642)])
theorem t149249_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,10,8,11,5,4] [] [] t149249 = true := by
  dsimp only [t149249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180640_ok,t180641_ok,t180642_ok]
  decide +kernel
def t149248 : CertTree := (.conflictDup 4 6 6 8)
theorem t149248_ok : checkTreeNode 12 85 12 [2,1,0,6,7,11,10,8,0,5,4] [] [] t149248 = true := by
  decide +kernel
def t149247 : CertTree := (.conflictDup 1 4 6 8)
theorem t149247_ok : checkTreeNode 12 85 12 [2,1,11,6,7,0,10,8,0,5,4] [] [] t149247 = true := by
  decide +kernel
def t149246 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149246_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,10,8,0,5,4] [11] [] t149246 = true := by
  decide +kernel
def t149245 : CertTree := (.branch false t180637 [(2,t180638),(6,t180639)])
theorem t149245_ok : checkTreeNode 12 85 12 [2,1,0,6,7,10,0,8,11,5,4] [] [] t149245 = true := by
  dsimp only [t149245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180637_ok,t180638_ok,t180639_ok]
  decide +kernel
def t149244 : CertTree := (.branch false t180634 [(2,t180635),(8,t180636)])
theorem t149244_ok : checkTreeNode 12 85 12 [2,1,0,6,7,10,11,8,0,5,4] [] [] t149244 = true := by
  dsimp only [t149244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180634_ok,t180635_ok,t180636_ok]
  decide +kernel
def t149243 : CertTree := (.conflictDup 2 4 4 6)
theorem t149243_ok : checkTreeNode 12 85 12 [2,1,11,6,7,10,0,8,0,5,4] [] [] t149243 = true := by
  decide +kernel
def t149242 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149242_ok : checkTreeNode 12 85 12 [2,1,0,6,7,10,0,8,0,5,4] [11] [] t149242 = true := by
  decide +kernel
def t149241 : CertTree := (.conflictDup 6 8 8 11)
theorem t149241_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,8,11,10,5,4] [] [] t149241 = true := by
  decide +kernel
def t149240 : CertTree := (.conflictDup 5 7 8 11)
theorem t149240_ok : checkTreeNode 12 85 12 [2,1,0,6,7,11,8,0,10,5,4] [] [] t149240 = true := by
  decide +kernel
def t149239 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t149239_ok : checkTreeNode 12 85 12 [2,1,11,6,7,0,8,0,10,5,4] [] [] t149239 = true := by
  decide +kernel
def t149238 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t149238_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,8,0,10,5,4] [11] [] t149238 = true := by
  decide +kernel
def t149237 : CertTree := (.branch false t180631 [(2,t180632),(5,t180633)])
theorem t149237_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,8,10,11,5,4] [] [] t149237 = true := by
  dsimp only [t149237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180631_ok,t180632_ok,t180633_ok]
  decide +kernel
def t149236 : CertTree := (.conflictDup 4 6 6 8)
theorem t149236_ok : checkTreeNode 12 85 12 [2,1,0,6,7,11,8,10,0,5,4] [] [] t149236 = true := by
  decide +kernel
def t149235 : CertTree := (.conflictDup 1 4 6 8)
theorem t149235_ok : checkTreeNode 12 85 12 [2,1,11,6,7,0,8,10,0,5,4] [] [] t149235 = true := by
  decide +kernel
def t149234 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149234_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,8,10,0,5,4] [11] [] t149234 = true := by
  decide +kernel
def t149233 : CertTree := (.branch false t180628 [(2,t180629),(7,t180630)])
theorem t149233_ok : checkTreeNode 12 85 12 [2,1,0,6,7,10,8,0,11,5,4] [] [] t149233 = true := by
  dsimp only [t149233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180628_ok,t180629_ok,t180630_ok]
  decide +kernel
def t149232 : CertTree := (.branch false t180625 [(2,t180626),(8,t180627)])
theorem t149232_ok : checkTreeNode 12 85 12 [2,1,0,6,7,10,8,11,0,5,4] [] [] t149232 = true := by
  dsimp only [t149232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180625_ok,t180626_ok,t180627_ok]
  decide +kernel
def t149231 : CertTree := (.conflictDup 1 4 5 7)
theorem t149231_ok : checkTreeNode 12 85 12 [2,1,11,6,7,10,8,0,0,5,4] [] [] t149231 = true := by
  decide +kernel
def t149230 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149230_ok : checkTreeNode 12 85 12 [2,1,0,6,7,10,8,0,0,5,4] [11] [] t149230 = true := by
  decide +kernel
def t149229 : CertTree := (.conflictDup 3 6 7 9)
theorem t149229_ok : checkTreeNode 12 85 12 [2,1,0,6,7,8,0,10,11,5,4] [] [] t149229 = true := by
  decide +kernel
def t149228 : CertTree := (.conflictDup 3 6 6 8)
theorem t149228_ok : checkTreeNode 12 85 12 [2,1,0,6,7,8,11,10,0,5,4] [] [] t149228 = true := by
  decide +kernel
def t149227 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t149227_ok : checkTreeNode 12 85 12 [2,1,11,6,7,8,0,10,0,5,4] [] [] t149227 = true := by
  decide +kernel
def t149226 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149226_ok : checkTreeNode 12 85 12 [2,1,0,6,7,8,0,10,0,5,4] [11] [] t149226 = true := by
  decide +kernel
def t149225 : CertTree := (.branch false t180622 [(2,t180623),(7,t180624)])
theorem t149225_ok : checkTreeNode 12 85 12 [2,1,0,6,7,8,10,0,11,5,4] [] [] t149225 = true := by
  dsimp only [t149225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180622_ok,t180623_ok,t180624_ok]
  decide +kernel
def t149224 : CertTree := (.conflictDup 3 6 6 8)
theorem t149224_ok : checkTreeNode 12 85 12 [2,1,0,6,7,8,10,11,0,5,4] [] [] t149224 = true := by
  decide +kernel
def t149223 : CertTree := (.conflictDup 1 4 5 7)
theorem t149223_ok : checkTreeNode 12 85 12 [2,1,11,6,7,8,10,0,0,5,4] [] [] t149223 = true := by
  decide +kernel
def t149222 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149222_ok : checkTreeNode 12 85 12 [2,1,0,6,7,8,10,0,0,5,4] [11] [] t149222 = true := by
  decide +kernel
def t149052 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t149052_ok : checkTreeNode 12 85 12 [2,1,0,8,0,9,5,11,7,6,4] [] [] t149052 = true := by
  decide +kernel
def t149051 : CertTree := (.branch false t180494 [(2,t180495),(7,t180496)])
theorem t149051_ok : checkTreeNode 12 85 12 [2,1,0,8,11,9,5,0,7,6,4] [] [] t149051 = true := by
  dsimp only [t149051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180494_ok,t180495_ok,t180496_ok]
  decide +kernel
def t149050 : CertTree := (.conflictDup 0 3 5 7)
theorem t149050_ok : checkTreeNode 12 85 12 [2,1,11,8,0,9,5,0,7,6,4] [] [] t149050 = true := by
  decide +kernel
def t149049 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149049_ok : checkTreeNode 12 85 12 [2,1,0,8,0,9,5,0,7,6,4] [11] [] t149049 = true := by
  decide +kernel
def t149048 : CertTree := (.conflictDup 4 6 8 10)
theorem t149048_ok : checkTreeNode 12 85 12 [2,1,0,0,9,8,5,7,11,6,4] [] [] t149048 = true := by
  decide +kernel
def t149047 : CertTree := (.conflictDup 3 5 5 8)
theorem t149047_ok : checkTreeNode 12 85 12 [2,1,0,11,9,8,5,7,0,6,4] [] [] t149047 = true := by
  decide +kernel
def t149046 : CertTree := (.conflictDup 1 3 6 8)
theorem t149046_ok : checkTreeNode 12 85 12 [2,1,11,0,9,8,5,7,0,6,4] [] [] t149046 = true := by
  decide +kernel
def t149045 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149045_ok : checkTreeNode 12 85 12 [2,1,0,0,9,8,5,7,0,6,4] [11] [] t149045 = true := by
  decide +kernel
def t149044 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t149044_ok : checkTreeNode 12 85 12 [2,1,0,9,0,8,5,7,11,6,4] [] [] t149044 = true := by
  decide +kernel
def t149043 : CertTree := (.conflictDup 3 5 5 8)
theorem t149043_ok : checkTreeNode 12 85 12 [2,1,0,9,11,8,5,7,0,6,4] [] [] t149043 = true := by
  decide +kernel
def t149042 : CertTree := (.conflictDup 1 3 6 8)
theorem t149042_ok : checkTreeNode 12 85 12 [2,1,11,9,0,8,5,7,0,6,4] [] [] t149042 = true := by
  decide +kernel
def t149041 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149041_ok : checkTreeNode 12 85 12 [2,1,0,9,0,8,5,7,0,6,4] [11] [] t149041 = true := by
  decide +kernel
def t149040 : CertTree := (.conflictDup 5 8 8 11)
theorem t149040_ok : checkTreeNode 12 85 12 [2,1,0,0,8,9,5,7,11,6,4] [] [] t149040 = true := by
  decide +kernel
def t149039 : CertTree := (.advance 6 8 t180493)
theorem t149039_ok : checkTreeNode 12 85 12 [2,1,0,11,8,9,5,7,0,6,4] [] [] t149039 = true := by
  dsimp only [t149039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180493_ok]
  decide +kernel
def t149038 : CertTree := (.conflictDup 1 3 6 8)
theorem t149038_ok : checkTreeNode 12 85 12 [2,1,11,0,8,9,5,7,0,6,4] [] [] t149038 = true := by
  decide +kernel
def t149037 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149037_ok : checkTreeNode 12 85 12 [2,1,0,0,8,9,5,7,0,6,4] [11] [] t149037 = true := by
  decide +kernel
def t149036 : CertTree := (.conflictDup 3 5 8 10)
theorem t149036_ok : checkTreeNode 12 85 12 [2,1,0,9,8,0,5,7,11,6,4] [] [] t149036 = true := by
  decide +kernel
def t149035 : CertTree := (.advance 6 8 t180492)
theorem t149035_ok : checkTreeNode 12 85 12 [2,1,0,9,8,11,5,7,0,6,4] [] [] t149035 = true := by
  dsimp only [t149035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180492_ok]
  decide +kernel
def t149034 : CertTree := (.conflictDup 1 3 6 8)
theorem t149034_ok : checkTreeNode 12 85 12 [2,1,11,9,8,0,5,7,0,6,4] [] [] t149034 = true := by
  decide +kernel
def t149033 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149033_ok : checkTreeNode 12 85 12 [2,1,0,9,8,0,5,7,0,6,4] [11] [] t149033 = true := by
  decide +kernel
def t149032 : CertTree := (.conflictDup 5 8 8 11)
theorem t149032_ok : checkTreeNode 12 85 12 [2,1,0,8,0,9,5,7,11,6,4] [] [] t149032 = true := by
  decide +kernel
def t149031 : CertTree := (.advance 6 8 t180491)
theorem t149031_ok : checkTreeNode 12 85 12 [2,1,0,8,11,9,5,7,0,6,4] [] [] t149031 = true := by
  dsimp only [t149031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180491_ok]
  decide +kernel
def t149030 : CertTree := (.conflictDup 1 3 6 8)
theorem t149030_ok : checkTreeNode 12 85 12 [2,1,11,8,0,9,5,7,0,6,4] [] [] t149030 = true := by
  decide +kernel
def t149029 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149029_ok : checkTreeNode 12 85 12 [2,1,0,8,0,9,5,7,0,6,4] [11] [] t149029 = true := by
  decide +kernel
def t149028 : CertTree := (.conflictDup 3 5 8 10)
theorem t149028_ok : checkTreeNode 12 85 12 [2,1,0,8,9,0,5,7,11,6,4] [] [] t149028 = true := by
  decide +kernel
def t149027 : CertTree := (.advance 6 8 t180490)
theorem t149027_ok : checkTreeNode 12 85 12 [2,1,0,8,9,11,5,7,0,6,4] [] [] t149027 = true := by
  dsimp only [t149027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180490_ok]
  decide +kernel
def t149026 : CertTree := (.conflictDup 1 3 6 8)
theorem t149026_ok : checkTreeNode 12 85 12 [2,1,11,8,9,0,5,7,0,6,4] [] [] t149026 = true := by
  decide +kernel
def t149025 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149025_ok : checkTreeNode 12 85 12 [2,1,0,8,9,0,5,7,0,6,4] [11] [] t149025 = true := by
  decide +kernel
def t149024 : CertTree := (.conflictDup 4 6 6 8)
theorem t149024_ok : checkTreeNode 12 85 12 [2,1,0,0,9,7,5,11,8,6,4] [] [] t149024 = true := by
  decide +kernel
def t149023 : CertTree := (.advance 5 7 t180489)
theorem t149023_ok : checkTreeNode 12 85 12 [2,1,0,11,9,7,5,0,8,6,4] [] [] t149023 = true := by
  dsimp only [t149023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180489_ok]
  decide +kernel
def t149022 : CertTree := (.conflictDup 0 3 8 10)
theorem t149022_ok : checkTreeNode 12 85 12 [2,1,11,0,9,7,5,0,8,6,4] [] [] t149022 = true := by
  decide +kernel
def t149021 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t149021_ok : checkTreeNode 12 85 12 [2,1,0,0,9,7,5,0,8,6,4] [11] [] t149021 = true := by
  decide +kernel
def t149020 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t149020_ok : checkTreeNode 12 85 12 [2,1,0,9,0,7,5,11,8,6,4] [] [] t149020 = true := by
  decide +kernel
def t149019 : CertTree := (.conflictDup 4 6 8 11)
theorem t149019_ok : checkTreeNode 12 85 12 [2,1,0,9,11,7,5,0,8,6,4] [] [] t149019 = true := by
  decide +kernel
def t149018 : CertTree := (.conflictDup 0 3 8 10)
theorem t149018_ok : checkTreeNode 12 85 12 [2,1,11,9,0,7,5,0,8,6,4] [] [] t149018 = true := by
  decide +kernel
def t149017 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149017_ok : checkTreeNode 12 85 12 [2,1,0,9,0,7,5,0,8,6,4] [11] [] t149017 = true := by
  decide +kernel
def t149016 : CertTree := (.conflictDup 4 7 8 11)
theorem t149016_ok : checkTreeNode 12 85 12 [2,1,0,0,9,7,5,8,11,6,4] [] [] t149016 = true := by
  decide +kernel
def t149015 : CertTree := (.conflictDup 3 5 5 8)
theorem t149015_ok : checkTreeNode 12 85 12 [2,1,0,11,9,7,5,8,0,6,4] [] [] t149015 = true := by
  decide +kernel
def t149014 : CertTree := (.conflictDup 1 3 5 7)
theorem t149014_ok : checkTreeNode 12 85 12 [2,1,11,0,9,7,5,8,0,6,4] [] [] t149014 = true := by
  decide +kernel
def t149013 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149013_ok : checkTreeNode 12 85 12 [2,1,0,0,9,7,5,8,0,6,4] [11] [] t149013 = true := by
  decide +kernel
def t149012 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t149012_ok : checkTreeNode 12 85 12 [2,1,0,9,0,7,5,8,11,6,4] [] [] t149012 = true := by
  decide +kernel
def t149011 : CertTree := (.conflictDup 3 5 5 8)
theorem t149011_ok : checkTreeNode 12 85 12 [2,1,0,9,11,7,5,8,0,6,4] [] [] t149011 = true := by
  decide +kernel
def t149010 : CertTree := (.conflictDup 2 4 5 8)
theorem t149010_ok : checkTreeNode 12 85 12 [2,1,11,9,0,7,5,8,0,6,4] [] [] t149010 = true := by
  decide +kernel
def t149009 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149009_ok : checkTreeNode 12 85 12 [2,1,0,9,0,7,5,8,0,6,4] [11] [] t149009 = true := by
  decide +kernel
def t149008 : CertTree := (.conflictDup 5 8 8 11)
theorem t149008_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,5,9,11,6,4] [] [] t149008 = true := by
  decide +kernel
def t149007 : CertTree := (.advance 5 7 t180488)
theorem t149007_ok : checkTreeNode 12 85 12 [2,1,0,11,8,7,5,9,0,6,4] [] [] t149007 = true := by
  dsimp only [t149007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180488_ok]
  decide +kernel
def t149006 : CertTree := (.conflictDup 0 3 6 8)
theorem t149006_ok : checkTreeNode 12 85 12 [2,1,11,0,8,7,5,9,0,6,4] [] [] t149006 = true := by
  decide +kernel
def t149005 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149005_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,5,9,0,6,4] [11] [] t149005 = true := by
  decide +kernel
def t149004 : CertTree := (.conflictDup 3 5 8 10)
theorem t149004_ok : checkTreeNode 12 85 12 [2,1,0,9,8,7,5,0,11,6,4] [] [] t149004 = true := by
  decide +kernel
def t149003 : CertTree := (.advance 5 7 t180487)
theorem t149003_ok : checkTreeNode 12 85 12 [2,1,0,9,8,7,5,11,0,6,4] [] [] t149003 = true := by
  dsimp only [t149003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180487_ok]
  decide +kernel
def t149002 : CertTree := (.conflictDup 1 3 5 7)
theorem t149002_ok : checkTreeNode 12 85 12 [2,1,11,9,8,7,5,0,0,6,4] [] [] t149002 = true := by
  decide +kernel
def t149001 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149001_ok : checkTreeNode 12 85 12 [2,1,0,9,8,7,5,0,0,6,4] [11] [] t149001 = true := by
  decide +kernel
def t149000 : CertTree := (.advance 5 7 t180486)
theorem t149000_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,5,11,9,6,4] [] [] t149000 = true := by
  dsimp only [t149000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180486_ok]
  decide +kernel
def t148999 : CertTree := (.conflictDup 3 5 8 11)
theorem t148999_ok : checkTreeNode 12 85 12 [2,1,0,8,11,7,5,0,9,6,4] [] [] t148999 = true := by
  decide +kernel
def t148998 : CertTree := (.conflictDup 2 4 8 11)
theorem t148998_ok : checkTreeNode 12 85 12 [2,1,11,8,0,7,5,0,9,6,4] [] [] t148998 = true := by
  decide +kernel
def t148997 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t148997_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,5,0,9,6,4] [11] [] t148997 = true := by
  decide +kernel
def t148996 : CertTree := (.conflictDup 5 8 8 11)
theorem t148996_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,5,9,11,6,4] [] [] t148996 = true := by
  decide +kernel
def t148995 : CertTree := (.advance 5 7 t180485)
theorem t148995_ok : checkTreeNode 12 85 12 [2,1,0,8,11,7,5,9,0,6,4] [] [] t148995 = true := by
  dsimp only [t148995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180485_ok]
  decide +kernel
def t148994 : CertTree := (.conflictDup 0 3 6 8)
theorem t148994_ok : checkTreeNode 12 85 12 [2,1,11,8,0,7,5,9,0,6,4] [] [] t148994 = true := by
  decide +kernel
def t148993 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148993_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,5,9,0,6,4] [11] [] t148993 = true := by
  decide +kernel
def t148992 : CertTree := (.conflictDup 4 7 8 11)
theorem t148992_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,5,0,11,6,4] [] [] t148992 = true := by
  decide +kernel
def t148991 : CertTree := (.conflictDup 4 6 6 8)
theorem t148991_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,5,11,0,6,4] [] [] t148991 = true := by
  decide +kernel
def t148990 : CertTree := (.conflictDup 1 3 5 7)
theorem t148990_ok : checkTreeNode 12 85 12 [2,1,11,8,9,7,5,0,0,6,4] [] [] t148990 = true := by
  decide +kernel
def t148989 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148989_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,5,0,0,6,4] [11] [] t148989 = true := by
  decide +kernel
def t148988 : CertTree := (.conflictDup 3 5 6 8)
theorem t148988_ok : checkTreeNode 12 85 12 [2,1,0,9,7,0,5,11,8,6,4] [] [] t148988 = true := by
  decide +kernel
def t148987 : CertTree := (.conflictDup 4 6 8 11)
theorem t148987_ok : checkTreeNode 12 85 12 [2,1,0,9,7,11,5,0,8,6,4] [] [] t148987 = true := by
  decide +kernel
def t148986 : CertTree := (.conflictDup 0 3 8 10)
theorem t148986_ok : checkTreeNode 12 85 12 [2,1,11,9,7,0,5,0,8,6,4] [] [] t148986 = true := by
  decide +kernel
def t148985 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t148985_ok : checkTreeNode 12 85 12 [2,1,0,9,7,0,5,0,8,6,4] [11] [] t148985 = true := by
  decide +kernel
def t148984 : CertTree := (.conflictDup 4 7 7 10)
theorem t148984_ok : checkTreeNode 12 85 12 [2,1,0,0,7,11,5,8,9,6,4] [] [] t148984 = true := by
  decide +kernel
def t148983 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t148983_ok : checkTreeNode 12 85 12 [2,1,0,11,7,0,5,8,9,6,4] [] [] t148983 = true := by
  decide +kernel
def t148982 : CertTree := (.dual 10003 [(667,p 0x44731468a41852082902),(2000,p 0x3c63142908)] [])
theorem t148982_ok : checkTreeNode 12 85 12 [2,1,11,0,7,0,5,8,9,6,4] [] [] t148982 = true := by
  decide +kernel
def t148981 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148981_ok : checkTreeNode 12 85 12 [2,1,0,0,7,0,5,8,9,6,4] [11] [] t148981 = true := by
  decide +kernel
def t148980 : CertTree := (.conflictDup 4 7 8 11)
theorem t148980_ok : checkTreeNode 12 85 12 [2,1,0,0,7,9,5,8,11,6,4] [] [] t148980 = true := by
  decide +kernel
def t148979 : CertTree := (.branch false t180482 [(2,t180483),(8,t180484)])
theorem t148979_ok : checkTreeNode 12 85 12 [2,1,0,11,7,9,5,8,0,6,4] [] [] t148979 = true := by
  dsimp only [t148979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180482_ok,t180483_ok,t180484_ok]
  decide +kernel
def t148978 : CertTree := (.conflictDup 0 3 5 7)
theorem t148978_ok : checkTreeNode 12 85 12 [2,1,11,0,7,9,5,8,0,6,4] [] [] t148978 = true := by
  decide +kernel
def t148977 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148977_ok : checkTreeNode 12 85 12 [2,1,0,0,7,9,5,8,0,6,4] [11] [] t148977 = true := by
  decide +kernel
def t148976 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t148976_ok : checkTreeNode 12 85 12 [2,1,0,9,7,0,5,8,11,6,4] [] [] t148976 = true := by
  decide +kernel
def t148975 : CertTree := (.conflictDup 3 5 5 7)
theorem t148975_ok : checkTreeNode 12 85 12 [2,1,0,9,7,11,5,8,0,6,4] [] [] t148975 = true := by
  decide +kernel
def t148974 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t148974_ok : checkTreeNode 12 85 12 [2,1,11,9,7,0,5,8,0,6,4] [] [] t148974 = true := by
  decide +kernel
def t148973 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148973_ok : checkTreeNode 12 85 12 [2,1,0,9,7,0,5,8,0,6,4] [11] [] t148973 = true := by
  decide +kernel
def t148972 : CertTree := (.conflictDup 4 7 7 9)
theorem t148972_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,5,9,11,6,4] [] [] t148972 = true := by
  decide +kernel
def t148971 : CertTree := (.branch false t180479 [(2,t180480),(8,t180481)])
theorem t148971_ok : checkTreeNode 12 85 12 [2,1,0,11,7,8,5,9,0,6,4] [] [] t148971 = true := by
  dsimp only [t148971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180479_ok,t180480_ok,t180481_ok]
  decide +kernel
def t148970 : CertTree := (.conflictDup 0 3 6 8)
theorem t148970_ok : checkTreeNode 12 85 12 [2,1,11,0,7,8,5,9,0,6,4] [] [] t148970 = true := by
  decide +kernel
def t148969 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148969_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,5,9,0,6,4] [11] [] t148969 = true := by
  decide +kernel
def t148968 : CertTree := (.branch false t180476 [(2,t180477),(7,t180478)])
theorem t148968_ok : checkTreeNode 12 85 12 [2,1,0,9,7,8,5,0,11,6,4] [] [] t148968 = true := by
  dsimp only [t148968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180476_ok,t180477_ok,t180478_ok]
  decide +kernel
def t148967 : CertTree := (.conflictDup 3 5 6 8)
theorem t148967_ok : checkTreeNode 12 85 12 [2,1,0,9,7,8,5,11,0,6,4] [] [] t148967 = true := by
  decide +kernel
def t148966 : CertTree := (.conflictDup 2 4 4 7)
theorem t148966_ok : checkTreeNode 12 85 12 [2,1,11,9,7,8,5,0,0,6,4] [] [] t148966 = true := by
  decide +kernel
def t148965 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148965_ok : checkTreeNode 12 85 12 [2,1,0,9,7,8,5,0,0,6,4] [11] [] t148965 = true := by
  decide +kernel
def t148964 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t148964_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,5,9,11,6,4] [] [] t148964 = true := by
  decide +kernel
def t148963 : CertTree := (.branch false t180473 [(2,t180474),(8,t180475)])
theorem t148963_ok : checkTreeNode 12 85 12 [2,1,0,8,7,11,5,9,0,6,4] [] [] t148963 = true := by
  dsimp only [t148963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180473_ok,t180474_ok,t180475_ok]
  decide +kernel
def t148962 : CertTree := (.conflictDup 0 3 6 8)
theorem t148962_ok : checkTreeNode 12 85 12 [2,1,11,8,7,0,5,9,0,6,4] [] [] t148962 = true := by
  decide +kernel
def t148961 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148961_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,5,9,0,6,4] [11] [] t148961 = true := by
  decide +kernel
def t148960 : CertTree := (.conflictDup 4 7 8 11)
theorem t148960_ok : checkTreeNode 12 85 12 [2,1,0,8,7,9,5,0,11,6,4] [] [] t148960 = true := by
  decide +kernel
def t148959 : CertTree := (.conflictDup 4 6 6 8)
theorem t148959_ok : checkTreeNode 12 85 12 [2,1,0,8,7,9,5,11,0,6,4] [] [] t148959 = true := by
  decide +kernel
def t148958 : CertTree := (.conflictDup 0 3 5 7)
theorem t148958_ok : checkTreeNode 12 85 12 [2,1,11,8,7,9,5,0,0,6,4] [] [] t148958 = true := by
  decide +kernel
def t148957 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148957_ok : checkTreeNode 12 85 12 [2,1,0,8,7,9,5,0,0,6,4] [11] [] t148957 = true := by
  decide +kernel
def t110141 : CertTree := (.branch false t149250 [(2,t149251),(5,t149252),(6,t149253)])
theorem t110141_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,0,8,10,5,4] [] [] t110141 = true := by
  dsimp only [t110141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149250_ok,t149251_ok,t149252_ok,t149253_ok]
  decide +kernel
def t110140 : CertTree := (.branch false t149246 [(2,t149247),(5,t149248),(8,t149249)])
theorem t110140_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,10,8,0,5,4] [] [] t110140 = true := by
  dsimp only [t110140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149246_ok,t149247_ok,t149248_ok,t149249_ok]
  decide +kernel
def t110139 : CertTree := (.branch false t149242 [(2,t149243),(6,t149244),(8,t149245)])
theorem t110139_ok : checkTreeNode 12 85 11 [2,1,0,6,7,10,0,8,0,5,4] [] [] t110139 = true := by
  dsimp only [t110139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149242_ok,t149243_ok,t149244_ok,t149245_ok]
  decide +kernel
def t110138 : CertTree := (.conflictDup 0 3 3 5)
theorem t110138_ok : checkTreeNode 12 85 11 [2,1,10,6,7,0,0,8,0,5,4] [] [] t110138 = true := by
  decide +kernel
def t110137 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t110137_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,0,8,0,5,4] [10] [] t110137 = true := by
  decide +kernel
def t110136 : CertTree := (.branch false t149238 [(2,t149239),(5,t149240),(7,t149241)])
theorem t110136_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,8,0,10,5,4] [] [] t110136 = true := by
  dsimp only [t110136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149238_ok,t149239_ok,t149240_ok,t149241_ok]
  decide +kernel
def t110135 : CertTree := (.branch false t149234 [(2,t149235),(5,t149236),(8,t149237)])
theorem t110135_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,8,10,0,5,4] [] [] t110135 = true := by
  dsimp only [t110135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149234_ok,t149235_ok,t149236_ok,t149237_ok]
  decide +kernel
def t110134 : CertTree := (.branch false t149230 [(2,t149231),(7,t149232),(8,t149233)])
theorem t110134_ok : checkTreeNode 12 85 11 [2,1,0,6,7,10,8,0,0,5,4] [] [] t110134 = true := by
  dsimp only [t110134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149230_ok,t149231_ok,t149232_ok,t149233_ok]
  decide +kernel
def t110133 : CertTree := (.conflictDup 0 3 3 5)
theorem t110133_ok : checkTreeNode 12 85 11 [2,1,10,6,7,0,8,0,0,5,4] [] [] t110133 = true := by
  decide +kernel
def t110132 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110132_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,8,0,0,5,4] [10] [] t110132 = true := by
  decide +kernel
def t110131 : CertTree := (.conflictDup 4 6 8 10)
theorem t110131_ok : checkTreeNode 12 85 11 [2,1,0,6,7,8,0,0,10,5,4] [] [] t110131 = true := by
  decide +kernel
def t110130 : CertTree := (.branch false t149226 [(2,t149227),(6,t149228),(8,t149229)])
theorem t110130_ok : checkTreeNode 12 85 11 [2,1,0,6,7,8,0,10,0,5,4] [] [] t110130 = true := by
  dsimp only [t110130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149226_ok,t149227_ok,t149228_ok,t149229_ok]
  decide +kernel
def t110129 : CertTree := (.branch false t149222 [(2,t149223),(7,t149224),(8,t149225)])
theorem t110129_ok : checkTreeNode 12 85 11 [2,1,0,6,7,8,10,0,0,5,4] [] [] t110129 = true := by
  dsimp only [t110129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149222_ok,t149223_ok,t149224_ok,t149225_ok]
  decide +kernel
def t110128 : CertTree := (.conflictDup 0 3 3 5)
theorem t110128_ok : checkTreeNode 12 85 11 [2,1,10,6,7,8,0,0,0,5,4] [] [] t110128 = true := by
  decide +kernel
def t110127 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t110127_ok : checkTreeNode 12 85 11 [2,1,0,6,7,8,0,0,0,5,4] [10] [] t110127 = true := by
  decide +kernel
def t109603 : CertTree := (.branch false t149049 [(2,t149050),(4,t149051),(7,t149052)])
theorem t109603_ok : checkTreeNode 12 85 11 [2,1,0,8,0,9,5,0,7,6,4] [] [] t109603 = true := by
  dsimp only [t109603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149049_ok,t149050_ok,t149051_ok,t149052_ok]
  decide +kernel
def t109602 : CertTree := (.branch false t149045 [(2,t149046),(3,t149047),(8,t149048)])
theorem t109602_ok : checkTreeNode 12 85 11 [2,1,0,0,9,8,5,7,0,6,4] [] [] t109602 = true := by
  dsimp only [t109602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149045_ok,t149046_ok,t149047_ok,t149048_ok]
  decide +kernel
def t109601 : CertTree := (.branch false t149041 [(2,t149042),(4,t149043),(8,t149044)])
theorem t109601_ok : checkTreeNode 12 85 11 [2,1,0,9,0,8,5,7,0,6,4] [] [] t109601 = true := by
  dsimp only [t109601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149041_ok,t149042_ok,t149043_ok,t149044_ok]
  decide +kernel
def t109600 : CertTree := (.branch false t149037 [(2,t149038),(3,t149039),(8,t149040)])
theorem t109600_ok : checkTreeNode 12 85 11 [2,1,0,0,8,9,5,7,0,6,4] [] [] t109600 = true := by
  dsimp only [t109600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149037_ok,t149038_ok,t149039_ok,t149040_ok]
  decide +kernel
def t109599 : CertTree := (.branch false t149033 [(2,t149034),(5,t149035),(8,t149036)])
theorem t109599_ok : checkTreeNode 12 85 11 [2,1,0,9,8,0,5,7,0,6,4] [] [] t109599 = true := by
  dsimp only [t109599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149033_ok,t149034_ok,t149035_ok,t149036_ok]
  decide +kernel
def t109598 : CertTree := (.branch false t149029 [(2,t149030),(4,t149031),(8,t149032)])
theorem t109598_ok : checkTreeNode 12 85 11 [2,1,0,8,0,9,5,7,0,6,4] [] [] t109598 = true := by
  dsimp only [t109598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149029_ok,t149030_ok,t149031_ok,t149032_ok]
  decide +kernel
def t109597 : CertTree := (.branch false t149025 [(2,t149026),(5,t149027),(8,t149028)])
theorem t109597_ok : checkTreeNode 12 85 11 [2,1,0,8,9,0,5,7,0,6,4] [] [] t109597 = true := by
  dsimp only [t109597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149025_ok,t149026_ok,t149027_ok,t149028_ok]
  decide +kernel
def t109596 : CertTree := (.branch false t149021 [(2,t149022),(3,t149023),(7,t149024)])
theorem t109596_ok : checkTreeNode 12 85 11 [2,1,0,0,9,7,5,0,8,6,4] [] [] t109596 = true := by
  dsimp only [t109596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149021_ok,t149022_ok,t149023_ok,t149024_ok]
  decide +kernel
def t109595 : CertTree := (.branch false t149017 [(2,t149018),(4,t149019),(7,t149020)])
theorem t109595_ok : checkTreeNode 12 85 11 [2,1,0,9,0,7,5,0,8,6,4] [] [] t109595 = true := by
  dsimp only [t109595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149017_ok,t149018_ok,t149019_ok,t149020_ok]
  decide +kernel
def t109594 : CertTree := (.branch false t149013 [(2,t149014),(3,t149015),(8,t149016)])
theorem t109594_ok : checkTreeNode 12 85 11 [2,1,0,0,9,7,5,8,0,6,4] [] [] t109594 = true := by
  dsimp only [t109594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149013_ok,t149014_ok,t149015_ok,t149016_ok]
  decide +kernel
def t109593 : CertTree := (.branch false t149009 [(2,t149010),(4,t149011),(8,t149012)])
theorem t109593_ok : checkTreeNode 12 85 11 [2,1,0,9,0,7,5,8,0,6,4] [] [] t109593 = true := by
  dsimp only [t109593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149009_ok,t149010_ok,t149011_ok,t149012_ok]
  decide +kernel
def t109592 : CertTree := (.branch false t149005 [(2,t149006),(3,t149007),(8,t149008)])
theorem t109592_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,5,9,0,6,4] [] [] t109592 = true := by
  dsimp only [t109592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149005_ok,t149006_ok,t149007_ok,t149008_ok]
  decide +kernel
def t109591 : CertTree := (.branch false t149001 [(2,t149002),(7,t149003),(8,t149004)])
theorem t109591_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,5,0,0,6,4] [] [] t109591 = true := by
  dsimp only [t109591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149001_ok,t149002_ok,t149003_ok,t149004_ok]
  decide +kernel
def t109590 : CertTree := (.branch false t148997 [(2,t148998),(4,t148999),(7,t149000)])
theorem t109590_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,5,0,9,6,4] [] [] t109590 = true := by
  dsimp only [t109590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148997_ok,t148998_ok,t148999_ok,t149000_ok]
  decide +kernel
def t109589 : CertTree := (.branch false t148993 [(2,t148994),(4,t148995),(8,t148996)])
theorem t109589_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,5,9,0,6,4] [] [] t109589 = true := by
  dsimp only [t109589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148993_ok,t148994_ok,t148995_ok,t148996_ok]
  decide +kernel
def t109588 : CertTree := (.branch false t148989 [(2,t148990),(7,t148991),(8,t148992)])
theorem t109588_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,5,0,0,6,4] [] [] t109588 = true := by
  dsimp only [t109588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148989_ok,t148990_ok,t148991_ok,t148992_ok]
  decide +kernel
def t109587 : CertTree := (.branch false t148985 [(2,t148986),(5,t148987),(7,t148988)])
theorem t109587_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,5,0,8,6,4] [] [] t109587 = true := by
  dsimp only [t109587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148985_ok,t148986_ok,t148987_ok,t148988_ok]
  decide +kernel
def t109586 : CertTree := (.branch false t148981 [(2,t148982),(3,t148983),(5,t148984)])
theorem t109586_ok : checkTreeNode 12 85 11 [2,1,0,0,7,0,5,8,9,6,4] [] [] t109586 = true := by
  dsimp only [t109586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148981_ok,t148982_ok,t148983_ok,t148984_ok]
  decide +kernel
def t109585 : CertTree := (.branch false t148977 [(2,t148978),(3,t148979),(8,t148980)])
theorem t109585_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,5,8,0,6,4] [] [] t109585 = true := by
  dsimp only [t109585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148977_ok,t148978_ok,t148979_ok,t148980_ok]
  decide +kernel
def t109584 : CertTree := (.branch false t148973 [(2,t148974),(5,t148975),(8,t148976)])
theorem t109584_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,5,8,0,6,4] [] [] t109584 = true := by
  dsimp only [t109584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148973_ok,t148974_ok,t148975_ok,t148976_ok]
  decide +kernel
def t109583 : CertTree := (.branch false t148969 [(2,t148970),(3,t148971),(8,t148972)])
theorem t109583_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,5,9,0,6,4] [] [] t109583 = true := by
  dsimp only [t109583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148969_ok,t148970_ok,t148971_ok,t148972_ok]
  decide +kernel
def t109582 : CertTree := (.branch false t148965 [(2,t148966),(7,t148967),(8,t148968)])
theorem t109582_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,5,0,0,6,4] [] [] t109582 = true := by
  dsimp only [t109582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148965_ok,t148966_ok,t148967_ok,t148968_ok]
  decide +kernel
def t109581 : CertTree := (.branch false t148961 [(2,t148962),(5,t148963),(8,t148964)])
theorem t109581_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,5,9,0,6,4] [] [] t109581 = true := by
  dsimp only [t109581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148961_ok,t148962_ok,t148963_ok,t148964_ok]
  decide +kernel
def t109580 : CertTree := (.branch false t148957 [(2,t148958),(7,t148959),(8,t148960)])
theorem t109580_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,5,0,0,6,4] [] [] t109580 = true := by
  dsimp only [t109580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148957_ok,t148958_ok,t148959_ok,t148960_ok]
  decide +kernel
def t72388 : CertTree := (.branch false t110137 [(2,t110138),(5,t110139),(6,t110140),(8,t110141)])
theorem t72388_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,0,8,0,5,4] [] [] t72388 = true := by
  dsimp only [t72388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110137_ok,t110138_ok,t110139_ok,t110140_ok,t110141_ok]
  decide +kernel
def t72387 : CertTree := (.branch false t110132 [(2,t110133),(5,t110134),(7,t110135),(8,t110136)])
theorem t72387_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,8,0,0,5,4] [] [] t72387 = true := by
  dsimp only [t72387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110132_ok,t110133_ok,t110134_ok,t110135_ok,t110136_ok]
  decide +kernel
def t72386 : CertTree := (.branch false t110127 [(2,t110128),(6,t110129),(7,t110130),(8,t110131)])
theorem t72386_ok : checkTreeNode 12 85 10 [2,1,0,6,7,8,0,0,0,5,4] [] [] t72386 = true := by
  dsimp only [t72386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110127_ok,t110128_ok,t110129_ok,t110130_ok,t110131_ok]
  decide +kernel
def t71859 : CertTree := (.dual 9999 [(333,p 0x990628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x88e628b1c318818c2)] [])
theorem t71859_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,5,9,7,6,4] [] [] t71859 = true := by
  decide +kernel
def t71858 : CertTree := (.conflictDup 4 6 8 11)
theorem t71858_ok : checkTreeNode 12 85 10 [2,1,0,0,8,9,5,0,7,6,4] [] [] t71858 = true := by
  decide +kernel
def t71857 : CertTree := (.conflictDup 3 5 8 11)
theorem t71857_ok : checkTreeNode 12 85 10 [2,1,0,9,8,0,5,0,7,6,4] [] [] t71857 = true := by
  decide +kernel
def t71856 : CertTree := (.conflictDup 1 3 9 11)
theorem t71856_ok : checkTreeNode 12 85 10 [2,1,9,0,8,0,5,0,7,6,4] [] [] t71856 = true := by
  decide +kernel
def t71855 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t71855_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,5,0,7,6,4] [9] [] t71855 = true := by
  decide +kernel
def t71854 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t71854_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,5,9,7,6,4] [] [] t71854 = true := by
  decide +kernel
def t71853 : CertTree := (.advance 9 11 t109603)
theorem t71853_ok : checkTreeNode 12 85 10 [2,1,0,8,0,9,5,0,7,6,4] [] [] t71853 = true := by
  dsimp only [t71853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109603_ok]
  decide +kernel
def t71852 : CertTree := (.conflictDup 3 5 8 11)
theorem t71852_ok : checkTreeNode 12 85 10 [2,1,0,8,9,0,5,0,7,6,4] [] [] t71852 = true := by
  decide +kernel
def t71851 : CertTree := (.conflictDup 1 3 9 11)
theorem t71851_ok : checkTreeNode 12 85 10 [2,1,9,8,0,0,5,0,7,6,4] [] [] t71851 = true := by
  decide +kernel
def t71850 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t71850_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,5,0,7,6,4] [9] [] t71850 = true := by
  decide +kernel
def t71849 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t71849_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,5,7,9,6,4] [] [] t71849 = true := by
  decide +kernel
def t71848 : CertTree := (.advance 9 11 t109602)
theorem t71848_ok : checkTreeNode 12 85 10 [2,1,0,0,9,8,5,7,0,6,4] [] [] t71848 = true := by
  dsimp only [t71848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109602_ok]
  decide +kernel
def t71847 : CertTree := (.advance 9 11 t109601)
theorem t71847_ok : checkTreeNode 12 85 10 [2,1,0,9,0,8,5,7,0,6,4] [] [] t71847 = true := by
  dsimp only [t71847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109601_ok]
  decide +kernel
def t71846 : CertTree := (.conflictDup 1 3 9 11)
theorem t71846_ok : checkTreeNode 12 85 10 [2,1,9,0,0,8,5,7,0,6,4] [] [] t71846 = true := by
  decide +kernel
def t71845 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t71845_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,5,7,0,6,4] [9] [] t71845 = true := by
  decide +kernel
def t71844 : CertTree := (.dual 9999 [(333,p 0x990628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x88e628b1c318818c2)] [])
theorem t71844_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,5,7,9,6,4] [] [] t71844 = true := by
  decide +kernel
def t71843 : CertTree := (.advance 9 11 t109600)
theorem t71843_ok : checkTreeNode 12 85 10 [2,1,0,0,8,9,5,7,0,6,4] [] [] t71843 = true := by
  dsimp only [t71843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109600_ok]
  decide +kernel
def t71842 : CertTree := (.advance 9 11 t109599)
theorem t71842_ok : checkTreeNode 12 85 10 [2,1,0,9,8,0,5,7,0,6,4] [] [] t71842 = true := by
  dsimp only [t71842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109599_ok]
  decide +kernel
def t71841 : CertTree := (.conflictDup 1 3 9 11)
theorem t71841_ok : checkTreeNode 12 85 10 [2,1,9,0,8,0,5,7,0,6,4] [] [] t71841 = true := by
  decide +kernel
def t71840 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71840_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,5,7,0,6,4] [9] [] t71840 = true := by
  decide +kernel
def t71839 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t71839_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,5,7,9,6,4] [] [] t71839 = true := by
  decide +kernel
def t71838 : CertTree := (.advance 9 11 t109598)
theorem t71838_ok : checkTreeNode 12 85 10 [2,1,0,8,0,9,5,7,0,6,4] [] [] t71838 = true := by
  dsimp only [t71838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109598_ok]
  decide +kernel
def t71837 : CertTree := (.advance 9 11 t109597)
theorem t71837_ok : checkTreeNode 12 85 10 [2,1,0,8,9,0,5,7,0,6,4] [] [] t71837 = true := by
  dsimp only [t71837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109597_ok]
  decide +kernel
def t71836 : CertTree := (.conflictDup 1 3 9 11)
theorem t71836_ok : checkTreeNode 12 85 10 [2,1,9,8,0,0,5,7,0,6,4] [] [] t71836 = true := by
  decide +kernel
def t71835 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71835_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,5,7,0,6,4] [9] [] t71835 = true := by
  decide +kernel
def t71834 : CertTree := (.conflictDup 6 8 8 10)
theorem t71834_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,5,9,8,6,4] [] [] t71834 = true := by
  decide +kernel
def t71833 : CertTree := (.advance 9 11 t109596)
theorem t71833_ok : checkTreeNode 12 85 10 [2,1,0,0,9,7,5,0,8,6,4] [] [] t71833 = true := by
  dsimp only [t71833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109596_ok]
  decide +kernel
def t71832 : CertTree := (.advance 9 11 t109595)
theorem t71832_ok : checkTreeNode 12 85 10 [2,1,0,9,0,7,5,0,8,6,4] [] [] t71832 = true := by
  dsimp only [t71832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109595_ok]
  decide +kernel
def t71831 : CertTree := (.conflictDup 1 3 9 11)
theorem t71831_ok : checkTreeNode 12 85 10 [2,1,9,0,0,7,5,0,8,6,4] [] [] t71831 = true := by
  decide +kernel
def t71830 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t71830_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,5,0,8,6,4] [9] [] t71830 = true := by
  decide +kernel
def t71829 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t71829_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,5,8,9,6,4] [] [] t71829 = true := by
  decide +kernel
def t71828 : CertTree := (.advance 9 11 t109594)
theorem t71828_ok : checkTreeNode 12 85 10 [2,1,0,0,9,7,5,8,0,6,4] [] [] t71828 = true := by
  dsimp only [t71828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109594_ok]
  decide +kernel
def t71827 : CertTree := (.advance 9 11 t109593)
theorem t71827_ok : checkTreeNode 12 85 10 [2,1,0,9,0,7,5,8,0,6,4] [] [] t71827 = true := by
  dsimp only [t71827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109593_ok]
  decide +kernel
def t71826 : CertTree := (.conflictDup 1 3 9 11)
theorem t71826_ok : checkTreeNode 12 85 10 [2,1,9,0,0,7,5,8,0,6,4] [] [] t71826 = true := by
  decide +kernel
def t71825 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t71825_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,5,8,0,6,4] [9] [] t71825 = true := by
  decide +kernel
def t71824 : CertTree := (.conflictDup 4 6 8 10)
theorem t71824_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,5,0,9,6,4] [] [] t71824 = true := by
  decide +kernel
def t71823 : CertTree := (.advance 9 11 t109592)
theorem t71823_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,5,9,0,6,4] [] [] t71823 = true := by
  dsimp only [t71823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109592_ok]
  decide +kernel
def t71822 : CertTree := (.advance 9 11 t109591)
theorem t71822_ok : checkTreeNode 12 85 10 [2,1,0,9,8,7,5,0,0,6,4] [] [] t71822 = true := by
  dsimp only [t71822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109591_ok]
  decide +kernel
def t71821 : CertTree := (.conflictDup 1 3 9 11)
theorem t71821_ok : checkTreeNode 12 85 10 [2,1,9,0,8,7,5,0,0,6,4] [] [] t71821 = true := by
  decide +kernel
def t71820 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t71820_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,5,0,0,6,4] [9] [] t71820 = true := by
  decide +kernel
def t71819 : CertTree := (.advance 9 11 t109590)
theorem t71819_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,5,0,9,6,4] [] [] t71819 = true := by
  dsimp only [t71819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109590_ok]
  decide +kernel
def t71818 : CertTree := (.advance 9 11 t109589)
theorem t71818_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,5,9,0,6,4] [] [] t71818 = true := by
  dsimp only [t71818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109589_ok]
  decide +kernel
def t71817 : CertTree := (.advance 9 11 t109588)
theorem t71817_ok : checkTreeNode 12 85 10 [2,1,0,8,9,7,5,0,0,6,4] [] [] t71817 = true := by
  dsimp only [t71817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109588_ok]
  decide +kernel
def t71816 : CertTree := (.conflictDup 1 3 9 11)
theorem t71816_ok : checkTreeNode 12 85 10 [2,1,9,8,0,7,5,0,0,6,4] [] [] t71816 = true := by
  decide +kernel
def t71815 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t71815_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,5,0,0,6,4] [9] [] t71815 = true := by
  decide +kernel
def t71814 : CertTree := (.conflictDup 6 8 8 10)
theorem t71814_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,5,9,8,6,4] [] [] t71814 = true := by
  decide +kernel
def t71813 : CertTree := (.conflictDup 5 7 8 10)
theorem t71813_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,5,0,8,6,4] [] [] t71813 = true := by
  decide +kernel
def t71812 : CertTree := (.advance 9 11 t109587)
theorem t71812_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,5,0,8,6,4] [] [] t71812 = true := by
  dsimp only [t71812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109587_ok]
  decide +kernel
def t71811 : CertTree := (.conflictDup 1 3 9 11)
theorem t71811_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,5,0,8,6,4] [] [] t71811 = true := by
  decide +kernel
def t71810 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t71810_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,5,0,8,6,4] [9] [] t71810 = true := by
  decide +kernel
def t71809 : CertTree := (.advance 9 11 t109586)
theorem t71809_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,5,8,9,6,4] [] [] t71809 = true := by
  dsimp only [t71809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109586_ok]
  decide +kernel
def t71808 : CertTree := (.advance 9 11 t109585)
theorem t71808_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,5,8,0,6,4] [] [] t71808 = true := by
  dsimp only [t71808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109585_ok]
  decide +kernel
def t71807 : CertTree := (.advance 9 11 t109584)
theorem t71807_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,5,8,0,6,4] [] [] t71807 = true := by
  dsimp only [t71807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109584_ok]
  decide +kernel
def t71806 : CertTree := (.conflictDup 1 3 9 11)
theorem t71806_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,5,8,0,6,4] [] [] t71806 = true := by
  decide +kernel
def t71805 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71805_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,5,8,0,6,4] [9] [] t71805 = true := by
  decide +kernel
def t71804 : CertTree := (.conflictDup 4 6 8 10)
theorem t71804_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,5,0,9,6,4] [] [] t71804 = true := by
  decide +kernel
def t71803 : CertTree := (.advance 9 11 t109583)
theorem t71803_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,5,9,0,6,4] [] [] t71803 = true := by
  dsimp only [t71803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109583_ok]
  decide +kernel
def t71802 : CertTree := (.advance 9 11 t109582)
theorem t71802_ok : checkTreeNode 12 85 10 [2,1,0,9,7,8,5,0,0,6,4] [] [] t71802 = true := by
  dsimp only [t71802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109582_ok]
  decide +kernel
def t71801 : CertTree := (.conflictDup 1 3 9 11)
theorem t71801_ok : checkTreeNode 12 85 10 [2,1,9,0,7,8,5,0,0,6,4] [] [] t71801 = true := by
  decide +kernel
def t71800 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t71800_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,5,0,0,6,4] [9] [] t71800 = true := by
  decide +kernel
def t71799 : CertTree := (.conflictDup 3 5 8 10)
theorem t71799_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,5,0,9,6,4] [] [] t71799 = true := by
  decide +kernel
def t71798 : CertTree := (.advance 9 11 t109581)
theorem t71798_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,5,9,0,6,4] [] [] t71798 = true := by
  dsimp only [t71798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109581_ok]
  decide +kernel
def t71797 : CertTree := (.advance 9 11 t109580)
theorem t71797_ok : checkTreeNode 12 85 10 [2,1,0,8,7,9,5,0,0,6,4] [] [] t71797 = true := by
  dsimp only [t71797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109580_ok]
  decide +kernel
def t71796 : CertTree := (.conflictDup 1 3 9 11)
theorem t71796_ok : checkTreeNode 12 85 10 [2,1,9,8,7,0,5,0,0,6,4] [] [] t71796 = true := by
  decide +kernel
def t71795 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t71795_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,5,0,0,6,4] [9] [] t71795 = true := by
  decide +kernel
def t38841 : CertTree := (.conflictDup 3 5 8 10)
theorem t38841_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,0,0,8,5,4] [] [] t38841 = true := by
  decide +kernel
def t38840 : CertTree := (.advance 9 11 t72388)
theorem t38840_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,0,8,0,5,4] [] [] t38840 = true := by
  dsimp only [t38840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72388_ok]
  decide +kernel
def t38839 : CertTree := (.advance 9 11 t72387)
theorem t38839_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,8,0,0,5,4] [] [] t38839 = true := by
  dsimp only [t38839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72387_ok]
  decide +kernel
def t38838 : CertTree := (.advance 9 11 t72386)
theorem t38838_ok : checkTreeNode 12 85 9 [2,1,0,6,7,8,0,0,0,5,4] [] [] t38838 = true := by
  dsimp only [t38838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72386_ok]
  decide +kernel
def t38837 : CertTree := (.conflictDup 1 3 9 11)
theorem t38837_ok : checkTreeNode 12 85 9 [2,1,8,6,7,0,0,0,0,5,4] [] [] t38837 = true := by
  decide +kernel
def t38836 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t38836_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,0,0,0,5,4] [8] [] t38836 = true := by
  decide +kernel
def t38559 : CertTree := (.conflictDup 6 8 8 10)
theorem t38559_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,5,8,7,6,4] [] [] t38559 = true := by
  decide +kernel
def t38558 : CertTree := (.conflictDup 5 7 8 10)
theorem t38558_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,5,0,7,6,4] [] [] t38558 = true := by
  decide +kernel
def t38557 : CertTree := (.branch false t71855 [(2,t71856),(3,t71857),(5,t71858),(7,t71859)])
theorem t38557_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,5,0,7,6,4] [] [] t38557 = true := by
  dsimp only [t38557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71855_ok,t71856_ok,t71857_ok,t71858_ok,t71859_ok]
  decide +kernel
def t38556 : CertTree := (.branch false t71850 [(2,t71851),(4,t71852),(5,t71853),(7,t71854)])
theorem t38556_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,5,0,7,6,4] [] [] t38556 = true := by
  dsimp only [t38556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71850_ok,t71851_ok,t71852_ok,t71853_ok,t71854_ok]
  decide +kernel
def t38555 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t38555_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,5,0,7,6,4] [] [] t38555 = true := by
  decide +kernel
def t38554 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t38554_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,5,0,7,6,4] [8] [] t38554 = true := by
  decide +kernel
def t38553 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t38553_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,5,7,8,6,4] [] [] t38553 = true := by
  decide +kernel
def t38552 : CertTree := (.branch false t71845 [(2,t71846),(3,t71847),(4,t71848),(8,t71849)])
theorem t38552_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,5,7,0,6,4] [] [] t38552 = true := by
  dsimp only [t38552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71845_ok,t71846_ok,t71847_ok,t71848_ok,t71849_ok]
  decide +kernel
def t38551 : CertTree := (.branch false t71840 [(2,t71841),(3,t71842),(5,t71843),(8,t71844)])
theorem t38551_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,5,7,0,6,4] [] [] t38551 = true := by
  dsimp only [t38551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71840_ok,t71841_ok,t71842_ok,t71843_ok,t71844_ok]
  decide +kernel
def t38550 : CertTree := (.branch false t71835 [(2,t71836),(4,t71837),(5,t71838),(8,t71839)])
theorem t38550_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,5,7,0,6,4] [] [] t38550 = true := by
  dsimp only [t38550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71835_ok,t71836_ok,t71837_ok,t71838_ok,t71839_ok]
  decide +kernel
def t38549 : CertTree := (.dual 10002 [(667,p 0xb96940b49c89e58a41842082102),(333,p 0xb96940a49c89e2108),(667,p 0x4c94a06962108),(4333,p 0x6962108),(667,p 0x162108)] [])
theorem t38549_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,5,7,0,6,4] [] [] t38549 = true := by
  decide +kernel
def t38548 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t38548_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,5,7,0,6,4] [8] [] t38548 = true := by
  decide +kernel
def t38547 : CertTree := (.branch false t71830 [(2,t71831),(3,t71832),(4,t71833),(7,t71834)])
theorem t38547_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,5,0,8,6,4] [] [] t38547 = true := by
  dsimp only [t38547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71830_ok,t71831_ok,t71832_ok,t71833_ok,t71834_ok]
  decide +kernel
def t38546 : CertTree := (.branch false t71825 [(2,t71826),(3,t71827),(4,t71828),(8,t71829)])
theorem t38546_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,5,8,0,6,4] [] [] t38546 = true := by
  dsimp only [t38546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71825_ok,t71826_ok,t71827_ok,t71828_ok,t71829_ok]
  decide +kernel
def t38545 : CertTree := (.branch false t71820 [(2,t71821),(3,t71822),(7,t71823),(8,t71824)])
theorem t38545_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,5,0,0,6,4] [] [] t38545 = true := by
  dsimp only [t38545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71820_ok,t71821_ok,t71822_ok,t71823_ok,t71824_ok]
  decide +kernel
def t38544 : CertTree := (.branch false t71815 [(2,t71816),(4,t71817),(7,t71818),(8,t71819)])
theorem t38544_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,5,0,0,6,4] [] [] t38544 = true := by
  dsimp only [t38544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71815_ok,t71816_ok,t71817_ok,t71818_ok,t71819_ok]
  decide +kernel
def t38543 : CertTree := (.dual 10001 [(1667,p 0xaa6420e2106162108),(3333,p 0x132108162108),(1667,p 0x2529162108),(3333,p 0x162108)] [])
theorem t38543_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,5,0,0,6,4] [] [] t38543 = true := by
  decide +kernel
def t38542 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t38542_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,5,0,0,6,4] [8] [] t38542 = true := by
  decide +kernel
def t38541 : CertTree := (.branch false t71810 [(2,t71811),(3,t71812),(5,t71813),(7,t71814)])
theorem t38541_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,5,0,8,6,4] [] [] t38541 = true := by
  dsimp only [t38541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71810_ok,t71811_ok,t71812_ok,t71813_ok,t71814_ok]
  decide +kernel
def t38540 : CertTree := (.branch false t71805 [(2,t71806),(3,t71807),(5,t71808),(8,t71809)])
theorem t38540_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,5,8,0,6,4] [] [] t38540 = true := by
  dsimp only [t38540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71805_ok,t71806_ok,t71807_ok,t71808_ok,t71809_ok]
  decide +kernel
def t38539 : CertTree := (.branch false t71800 [(2,t71801),(3,t71802),(7,t71803),(8,t71804)])
theorem t38539_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,5,0,0,6,4] [] [] t38539 = true := by
  dsimp only [t38539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71800_ok,t71801_ok,t71802_ok,t71803_ok,t71804_ok]
  decide +kernel
def t38538 : CertTree := (.branch false t71795 [(2,t71796),(5,t71797),(7,t71798),(8,t71799)])
theorem t38538_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,5,0,0,6,4] [] [] t38538 = true := by
  dsimp only [t38538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71795_ok,t71796_ok,t71797_ok,t71798_ok,t71799_ok]
  decide +kernel
def t38537 : CertTree := (.dual 1 [(1,p 0x99084063182108)] [])
theorem t38537_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,5,0,0,6,4] [] [] t38537 = true := by
  decide +kernel
def t38536 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t38536_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,5,0,0,6,4] [8] [] t38536 = true := by
  decide +kernel
def t19297 : CertTree := (.branch false t38836 [(2,t38837),(5,t38838),(6,t38839),(7,t38840),(8,t38841)])
theorem t19297_ok : checkTreeNode 12 85 8 [2,1,0,6,7,0,0,0,0,5,4] [] [] t19297 = true := by
  dsimp only [t19297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38836_ok,t38837_ok,t38838_ok,t38839_ok,t38840_ok,t38841_ok]
  decide +kernel
def t19296 : CertTree := (.dual 48 [(2,p 0x175d74d11ca40c51852882942),(1,p 0x5d74d13c62902946),(2,p 0x2eba289e3148),(3,p 0x2e8a279a2948),(1,p 0x2279a294a)] [])
theorem t19296_ok : checkTreeNode 12 85 8 [2,1,7,6,0,0,0,0,0,5,4] [] [] t19296 = true := by
  decide +kernel
def t19295 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t19295_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,0,0,5,4] [7] [] t19295 = true := by
  decide +kernel
def t19210 : CertTree := (.branch false t38554 [(2,t38555),(3,t38556),(4,t38557),(5,t38558),(7,t38559)])
theorem t19210_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,0,7,6,4] [] [] t19210 = true := by
  dsimp only [t19210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38554_ok,t38555_ok,t38556_ok,t38557_ok,t38558_ok,t38559_ok]
  decide +kernel
def t19209 : CertTree := (.branch false t38548 [(2,t38549),(3,t38550),(4,t38551),(5,t38552),(8,t38553)])
theorem t19209_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,7,0,6,4] [] [] t19209 = true := by
  dsimp only [t19209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38548_ok,t38549_ok,t38550_ok,t38551_ok,t38552_ok,t38553_ok]
  decide +kernel
def t19208 : CertTree := (.branch false t38542 [(2,t38543),(3,t38544),(4,t38545),(7,t38546),(8,t38547)])
theorem t19208_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,5,0,0,6,4] [] [] t19208 = true := by
  dsimp only [t19208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38542_ok,t38543_ok,t38544_ok,t38545_ok,t38546_ok,t38547_ok]
  decide +kernel
def t19207 : CertTree := (.branch false t38536 [(2,t38537),(3,t38538),(5,t38539),(7,t38540),(8,t38541)])
theorem t19207_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,5,0,0,6,4] [] [] t19207 = true := by
  dsimp only [t19207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38536_ok,t38537_ok,t38538_ok,t38539_ok,t38540_ok,t38541_ok]
  decide +kernel
end Pure12L85
