import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201701 : CertTree := (.conflictDup 3 6 8 11)
theorem t201701_ok : checkTreeNode 12 85 15 [1,2,0,11,8,5,7,9,14,4,6] [] [] t201701 = true := by
  decide +kernel
def t201700 : CertTree := (.conflictDup 1 3 6 8)
theorem t201700_ok : checkTreeNode 12 85 15 [1,2,14,11,8,5,7,9,0,4,6] [] [] t201700 = true := by
  decide +kernel
def t201699 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201699_ok : checkTreeNode 12 85 15 [1,2,0,11,8,5,7,9,0,4,6] [14] [] t201699 = true := by
  decide +kernel
def t201698 : CertTree := (.conflictDup 6 8 8 11)
theorem t201698_ok : checkTreeNode 12 85 15 [1,2,0,9,8,5,7,14,11,4,6] [] [] t201698 = true := by
  decide +kernel
def t201697 : CertTree := (.conflictDup 0 3 3 5)
theorem t201697_ok : checkTreeNode 12 85 15 [1,2,14,9,8,5,7,0,11,4,6] [] [] t201697 = true := by
  decide +kernel
def t201696 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201696_ok : checkTreeNode 12 85 15 [1,2,0,9,8,5,7,0,11,4,6] [14] [] t201696 = true := by
  decide +kernel
def t201695 : CertTree := (.conflictDup 6 8 8 10)
theorem t201695_ok : checkTreeNode 12 85 15 [1,2,0,9,8,5,7,11,14,4,6] [] [] t201695 = true := by
  decide +kernel
def t201694 : CertTree := (.conflictDup 2 4 5 8)
theorem t201694_ok : checkTreeNode 12 85 15 [1,2,14,9,8,5,7,11,0,4,6] [] [] t201694 = true := by
  decide +kernel
def t201693 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201693_ok : checkTreeNode 12 85 15 [1,2,0,9,8,5,7,11,0,4,6] [14] [] t201693 = true := by
  decide +kernel
def t201692 : CertTree := (.conflictDup 5 7 8 11)
theorem t201692_ok : checkTreeNode 12 85 15 [1,2,0,11,7,5,14,8,9,4,6] [] [] t201692 = true := by
  decide +kernel
def t201691 : CertTree := (.conflictDup 1 4 7 11)
theorem t201691_ok : checkTreeNode 12 85 15 [1,2,14,11,7,5,0,8,9,4,6] [] [] t201691 = true := by
  decide +kernel
def t201690 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201690_ok : checkTreeNode 12 85 15 [1,2,0,11,7,5,0,8,9,4,6] [14] [] t201690 = true := by
  decide +kernel
def t201689 : CertTree := (.conflictDup 3 5 8 10)
theorem t201689_ok : checkTreeNode 12 85 15 [1,2,0,11,7,5,8,9,14,4,6] [] [] t201689 = true := by
  decide +kernel
def t201688 : CertTree := (.conflictDup 0 3 6 8)
theorem t201688_ok : checkTreeNode 12 85 15 [1,2,14,11,7,5,8,9,0,4,6] [] [] t201688 = true := by
  decide +kernel
def t201687 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201687_ok : checkTreeNode 12 85 15 [1,2,0,11,7,5,8,9,0,4,6] [14] [] t201687 = true := by
  decide +kernel
def t201686 : CertTree := (.conflictDup 5 8 8 11)
theorem t201686_ok : checkTreeNode 12 85 15 [1,2,0,9,7,5,8,11,14,4,6] [] [] t201686 = true := by
  decide +kernel
def t201685 : CertTree := (.conflictDup 1 3 3 5)
theorem t201685_ok : checkTreeNode 12 85 15 [1,2,14,9,7,5,8,11,0,4,6] [] [] t201685 = true := by
  decide +kernel
def t201684 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201684_ok : checkTreeNode 12 85 15 [1,2,0,9,7,5,8,11,0,4,6] [14] [] t201684 = true := by
  decide +kernel
def t201683 : CertTree := (.conflictDup 4 7 7 9)
theorem t201683_ok : checkTreeNode 12 85 15 [1,2,0,8,7,5,11,14,9,4,6] [] [] t201683 = true := by
  decide +kernel
def t201682 : CertTree := (.conflictDup 1 3 5 7)
theorem t201682_ok : checkTreeNode 12 85 15 [1,2,14,8,7,5,11,0,9,4,6] [] [] t201682 = true := by
  decide +kernel
def t201681 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201681_ok : checkTreeNode 12 85 15 [1,2,0,8,7,5,11,0,9,4,6] [14] [] t201681 = true := by
  decide +kernel
def t186796 : CertTree := (.conflictDup 3 5 6 8)
theorem t186796_ok : checkTreeNode 12 85 14 [1,2,0,8,13,5,9,12,7,4,6] [] [] t186796 = true := by
  decide +kernel
def t186795 : CertTree := (.conflictDup 1 4 7 10)
theorem t186795_ok : checkTreeNode 12 85 14 [1,2,13,8,0,5,9,12,7,4,6] [] [] t186795 = true := by
  decide +kernel
def t186794 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t186794_ok : checkTreeNode 12 85 14 [1,2,0,8,0,5,9,12,7,4,6] [13] [] t186794 = true := by
  decide +kernel
def t186793 : CertTree := (.branch false t201699 [(2,t201700),(8,t201701)])
theorem t186793_ok : checkTreeNode 12 85 14 [1,2,0,11,8,5,7,9,0,4,6] [] [] t186793 = true := by
  dsimp only [t186793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201699_ok,t201700_ok,t201701_ok]
  decide +kernel
def t186792 : CertTree := (.branch false t201696 [(2,t201697),(7,t201698)])
theorem t186792_ok : checkTreeNode 12 85 14 [1,2,0,9,8,5,7,0,11,4,6] [] [] t186792 = true := by
  dsimp only [t186792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201696_ok,t201697_ok,t201698_ok]
  decide +kernel
def t186791 : CertTree := (.branch false t201693 [(2,t201694),(8,t201695)])
theorem t186791_ok : checkTreeNode 12 85 14 [1,2,0,9,8,5,7,11,0,4,6] [] [] t186791 = true := by
  dsimp only [t186791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201693_ok,t201694_ok,t201695_ok]
  decide +kernel
def t186790 : CertTree := (.conflictDup 5 8 8 11)
theorem t186790_ok : checkTreeNode 12 85 14 [1,2,0,8,9,5,7,11,13,4,6] [] [] t186790 = true := by
  decide +kernel
def t186789 : CertTree := (.conflictDup 1 4 5 8)
theorem t186789_ok : checkTreeNode 12 85 14 [1,2,13,8,9,5,7,11,0,4,6] [] [] t186789 = true := by
  decide +kernel
def t186788 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186788_ok : checkTreeNode 12 85 14 [1,2,0,8,9,5,7,11,0,4,6] [13] [] t186788 = true := by
  decide +kernel
def t186787 : CertTree := (.branch false t201690 [(2,t201691),(6,t201692)])
theorem t186787_ok : checkTreeNode 12 85 14 [1,2,0,11,7,5,0,8,9,4,6] [] [] t186787 = true := by
  dsimp only [t186787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201690_ok,t201691_ok,t201692_ok]
  decide +kernel
def t186786 : CertTree := (.conflictDup 3 6 8 11)
theorem t186786_ok : checkTreeNode 12 85 14 [1,2,0,11,7,5,9,8,13,4,6] [] [] t186786 = true := by
  decide +kernel
def t186785 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c)] [])
theorem t186785_ok : checkTreeNode 12 85 14 [1,2,13,11,7,5,9,8,0,4,6] [] [] t186785 = true := by
  decide +kernel
def t186784 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186784_ok : checkTreeNode 12 85 14 [1,2,0,11,7,5,9,8,0,4,6] [13] [] t186784 = true := by
  decide +kernel
def t186783 : CertTree := (.branch false t201687 [(2,t201688),(8,t201689)])
theorem t186783_ok : checkTreeNode 12 85 14 [1,2,0,11,7,5,8,9,0,4,6] [] [] t186783 = true := by
  dsimp only [t186783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201687_ok,t201688_ok,t201689_ok]
  decide +kernel
def t186782 : CertTree := (.branch false t201684 [(2,t201685),(8,t201686)])
theorem t186782_ok : checkTreeNode 12 85 14 [1,2,0,9,7,5,8,11,0,4,6] [] [] t186782 = true := by
  dsimp only [t186782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201684_ok,t201685_ok,t201686_ok]
  decide +kernel
def t186781 : CertTree := (.branch false t201681 [(2,t201682),(7,t201683)])
theorem t186781_ok : checkTreeNode 12 85 14 [1,2,0,8,7,5,11,0,9,4,6] [] [] t186781 = true := by
  dsimp only [t186781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201681_ok,t201682_ok,t201683_ok]
  decide +kernel
def t186780 : CertTree := (.conflictDup 4 6 8 11)
theorem t186780_ok : checkTreeNode 12 85 14 [1,2,0,7,13,5,9,11,8,4,6] [] [] t186780 = true := by
  decide +kernel
def t186779 : CertTree := (.conflictDup 0 4 7 10)
theorem t186779_ok : checkTreeNode 12 85 14 [1,2,13,7,0,5,9,11,8,4,6] [] [] t186779 = true := by
  decide +kernel
def t186778 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t186778_ok : checkTreeNode 12 85 14 [1,2,0,7,0,5,9,11,8,4,6] [13] [] t186778 = true := by
  decide +kernel
def t186777 : CertTree := (.conflictDup 5 7 8 11)
theorem t186777_ok : checkTreeNode 12 85 14 [1,2,0,7,9,5,13,11,8,4,6] [] [] t186777 = true := by
  decide +kernel
def t186776 : CertTree := (.conflictDup 2 5 7 11)
theorem t186776_ok : checkTreeNode 12 85 14 [1,2,13,7,9,5,0,11,8,4,6] [] [] t186776 = true := by
  decide +kernel
def t186775 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186775_ok : checkTreeNode 12 85 14 [1,2,0,7,9,5,0,11,8,4,6] [13] [] t186775 = true := by
  decide +kernel
def t158072 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t158072_ok : checkTreeNode 12 85 13 [1,2,0,9,0,5,8,12,7,4,6] [] [] t158072 = true := by
  decide +kernel
def t158071 : CertTree := (.conflictDup 4 6 8 11)
theorem t158071_ok : checkTreeNode 12 85 13 [1,2,0,9,12,5,8,0,7,4,6] [] [] t158071 = true := by
  decide +kernel
def t158070 : CertTree := (.dual 10002 [(1429,p 0x2e420e21061e3148),(1428,p 0x8420314a)] [])
theorem t158070_ok : checkTreeNode 12 85 13 [1,2,12,9,0,5,8,0,7,4,6] [] [] t158070 = true := by
  decide +kernel
def t158069 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158069_ok : checkTreeNode 12 85 13 [1,2,0,9,0,5,8,0,7,4,6] [12] [] t158069 = true := by
  decide +kernel
def t158068 : CertTree := (.branch false t186794 [(2,t186795),(4,t186796)])
theorem t158068_ok : checkTreeNode 12 85 13 [1,2,0,8,0,5,9,12,7,4,6] [] [] t158068 = true := by
  dsimp only [t158068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186794_ok,t186795_ok,t186796_ok]
  decide +kernel
def t158067 : CertTree := (.conflictDup 4 6 8 11)
theorem t158067_ok : checkTreeNode 12 85 13 [1,2,0,8,12,5,9,0,7,4,6] [] [] t158067 = true := by
  decide +kernel
def t158066 : CertTree := (.conflictDup 1 3 5 7)
theorem t158066_ok : checkTreeNode 12 85 13 [1,2,12,8,0,5,9,0,7,4,6] [] [] t158066 = true := by
  decide +kernel
def t158065 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158065_ok : checkTreeNode 12 85 13 [1,2,0,8,0,5,9,0,7,4,6] [12] [] t158065 = true := by
  decide +kernel
def t158064 : CertTree := (.conflictDup 4 7 8 11)
theorem t158064_ok : checkTreeNode 12 85 13 [1,2,0,11,8,5,9,7,12,4,6] [] [] t158064 = true := by
  decide +kernel
def t158063 : CertTree := (.conflictDup 1 3 5 7)
theorem t158063_ok : checkTreeNode 12 85 13 [1,2,12,11,8,5,9,7,0,4,6] [] [] t158063 = true := by
  decide +kernel
def t158062 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158062_ok : checkTreeNode 12 85 13 [1,2,0,11,8,5,9,7,0,4,6] [12] [] t158062 = true := by
  decide +kernel
def t158061 : CertTree := (.conflictDup 3 6 8 11)
theorem t158061_ok : checkTreeNode 12 85 13 [1,2,0,9,8,5,11,7,12,4,6] [] [] t158061 = true := by
  decide +kernel
def t158060 : CertTree := (.conflictDup 1 4 5 8)
theorem t158060_ok : checkTreeNode 12 85 13 [1,2,12,9,8,5,11,7,0,4,6] [] [] t158060 = true := by
  decide +kernel
def t158059 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158059_ok : checkTreeNode 12 85 13 [1,2,0,9,8,5,11,7,0,4,6] [12] [] t158059 = true := by
  decide +kernel
def t158058 : CertTree := (.conflictDup 3 6 8 11)
theorem t158058_ok : checkTreeNode 12 85 13 [1,2,0,8,9,5,11,7,12,4,6] [] [] t158058 = true := by
  decide +kernel
def t158057 : CertTree := (.conflictDup 0 4 5 8)
theorem t158057_ok : checkTreeNode 12 85 13 [1,2,12,8,9,5,11,7,0,4,6] [] [] t158057 = true := by
  decide +kernel
def t158056 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158056_ok : checkTreeNode 12 85 13 [1,2,0,8,9,5,11,7,0,4,6] [12] [] t158056 = true := by
  decide +kernel
def t158055 : CertTree := (.advance 4 6 t186793)
theorem t158055_ok : checkTreeNode 12 85 13 [1,2,0,11,8,5,7,9,0,4,6] [] [] t158055 = true := by
  dsimp only [t158055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186793_ok]
  decide +kernel
def t158054 : CertTree := (.advance 4 6 t186792)
theorem t158054_ok : checkTreeNode 12 85 13 [1,2,0,9,8,5,7,0,11,4,6] [] [] t158054 = true := by
  dsimp only [t158054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186792_ok]
  decide +kernel
def t158053 : CertTree := (.advance 4 6 t186791)
theorem t158053_ok : checkTreeNode 12 85 13 [1,2,0,9,8,5,7,11,0,4,6] [] [] t158053 = true := by
  dsimp only [t158053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186791_ok]
  decide +kernel
def t158052 : CertTree := (.branch false t186788 [(2,t186789),(8,t186790)])
theorem t158052_ok : checkTreeNode 12 85 13 [1,2,0,8,9,5,7,11,0,4,6] [] [] t158052 = true := by
  dsimp only [t158052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186788_ok,t186789_ok,t186790_ok]
  decide +kernel
def t158051 : CertTree := (.advance 8 10 t186787)
theorem t158051_ok : checkTreeNode 12 85 13 [1,2,0,11,7,5,0,8,9,4,6] [] [] t158051 = true := by
  dsimp only [t158051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186787_ok]
  decide +kernel
def t158050 : CertTree := (.branch false t186784 [(2,t186785),(8,t186786)])
theorem t158050_ok : checkTreeNode 12 85 13 [1,2,0,11,7,5,9,8,0,4,6] [] [] t158050 = true := by
  dsimp only [t158050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186784_ok,t186785_ok,t186786_ok]
  decide +kernel
def t158049 : CertTree := (.advance 5 7 t186783)
theorem t158049_ok : checkTreeNode 12 85 13 [1,2,0,11,7,5,8,9,0,4,6] [] [] t158049 = true := by
  dsimp only [t158049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186783_ok]
  decide +kernel
def t158048 : CertTree := (.advance 5 7 t186782)
theorem t158048_ok : checkTreeNode 12 85 13 [1,2,0,9,7,5,8,11,0,4,6] [] [] t158048 = true := by
  dsimp only [t158048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186782_ok]
  decide +kernel
def t158047 : CertTree := (.advance 8 10 t186781)
theorem t158047_ok : checkTreeNode 12 85 13 [1,2,0,8,7,5,11,0,9,4,6] [] [] t158047 = true := by
  dsimp only [t158047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186781_ok]
  decide +kernel
def t158046 : CertTree := (.branch false t186778 [(2,t186779),(4,t186780)])
theorem t158046_ok : checkTreeNode 12 85 13 [1,2,0,7,0,5,9,11,8,4,6] [] [] t158046 = true := by
  dsimp only [t158046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186778_ok,t186779_ok,t186780_ok]
  decide +kernel
def t158045 : CertTree := (.branch false t186775 [(2,t186776),(6,t186777)])
theorem t158045_ok : checkTreeNode 12 85 13 [1,2,0,7,9,5,0,11,8,4,6] [] [] t158045 = true := by
  dsimp only [t158045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186775_ok,t186776_ok,t186777_ok]
  decide +kernel
def t158044 : CertTree := (.conflictDup 5 7 7 9)
theorem t158044_ok : checkTreeNode 12 85 13 [1,2,0,7,11,5,12,8,9,4,6] [] [] t158044 = true := by
  decide +kernel
def t158043 : CertTree := (.conflictDup 2 4 8 11)
theorem t158043_ok : checkTreeNode 12 85 13 [1,2,12,7,11,5,0,8,9,4,6] [] [] t158043 = true := by
  decide +kernel
def t158042 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158042_ok : checkTreeNode 12 85 13 [1,2,0,7,11,5,0,8,9,4,6] [12] [] t158042 = true := by
  decide +kernel
def t158041 : CertTree := (.conflictDup 3 5 7 9)
theorem t158041_ok : checkTreeNode 12 85 13 [1,2,0,7,12,5,9,8,11,4,6] [] [] t158041 = true := by
  decide +kernel
def t158040 : CertTree := (.conflictDup 1 4 8 11)
theorem t158040_ok : checkTreeNode 12 85 13 [1,2,12,7,0,5,9,8,11,4,6] [] [] t158040 = true := by
  decide +kernel
def t158039 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158039_ok : checkTreeNode 12 85 13 [1,2,0,7,0,5,9,8,11,4,6] [12] [] t158039 = true := by
  decide +kernel
def t158038 : CertTree := (.conflictDup 5 8 8 11)
theorem t158038_ok : checkTreeNode 12 85 13 [1,2,0,7,11,5,9,8,12,4,6] [] [] t158038 = true := by
  decide +kernel
def t158037 : CertTree := (.conflictDup 0 4 5 8)
theorem t158037_ok : checkTreeNode 12 85 13 [1,2,12,7,11,5,9,8,0,4,6] [] [] t158037 = true := by
  decide +kernel
def t158036 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158036_ok : checkTreeNode 12 85 13 [1,2,0,7,11,5,9,8,0,4,6] [12] [] t158036 = true := by
  decide +kernel
def t158035 : CertTree := (.conflictDup 3 6 7 10)
theorem t158035_ok : checkTreeNode 12 85 13 [1,2,0,7,12,5,8,9,11,4,6] [] [] t158035 = true := by
  decide +kernel
def t158034 : CertTree := (.conflictDup 1 4 8 11)
theorem t158034_ok : checkTreeNode 12 85 13 [1,2,12,7,0,5,8,9,11,4,6] [] [] t158034 = true := by
  decide +kernel
def t158033 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158033_ok : checkTreeNode 12 85 13 [1,2,0,7,0,5,8,9,11,4,6] [12] [] t158033 = true := by
  decide +kernel
def t158032 : CertTree := (.conflictDup 5 8 8 11)
theorem t158032_ok : checkTreeNode 12 85 13 [1,2,0,7,11,5,8,9,12,4,6] [] [] t158032 = true := by
  decide +kernel
def t158031 : CertTree := (.conflictDup 0 4 5 8)
theorem t158031_ok : checkTreeNode 12 85 13 [1,2,12,7,11,5,8,9,0,4,6] [] [] t158031 = true := by
  decide +kernel
def t158030 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158030_ok : checkTreeNode 12 85 13 [1,2,0,7,11,5,8,9,0,4,6] [12] [] t158030 = true := by
  decide +kernel
def t158029 : CertTree := (.conflictDup 4 7 8 11)
theorem t158029_ok : checkTreeNode 12 85 13 [1,2,0,7,9,5,8,11,12,4,6] [] [] t158029 = true := by
  decide +kernel
def t158028 : CertTree := (.conflictDup 2 4 6 8)
theorem t158028_ok : checkTreeNode 12 85 13 [1,2,12,7,9,5,8,11,0,4,6] [] [] t158028 = true := by
  decide +kernel
def t158027 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158027_ok : checkTreeNode 12 85 13 [1,2,0,7,9,5,8,11,0,4,6] [12] [] t158027 = true := by
  decide +kernel
def t118402 : CertTree := (.branch false t158069 [(2,t158070),(4,t158071),(7,t158072)])
theorem t118402_ok : checkTreeNode 12 85 12 [1,2,0,9,0,5,8,0,7,4,6] [] [] t118402 = true := by
  dsimp only [t118402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158069_ok,t158070_ok,t158071_ok,t158072_ok]
  decide +kernel
def t118401 : CertTree := (.branch false t158065 [(2,t158066),(4,t158067),(7,t158068)])
theorem t118401_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,9,0,7,4,6] [] [] t118401 = true := by
  dsimp only [t118401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158065_ok,t158066_ok,t158067_ok,t158068_ok]
  decide +kernel
def t118400 : CertTree := (.conflictDup 6 8 8 10)
theorem t118400_ok : checkTreeNode 12 85 12 [1,2,0,0,9,5,8,7,11,4,6] [] [] t118400 = true := by
  decide +kernel
def t118399 : CertTree := (.conflictDup 3 5 5 8)
theorem t118399_ok : checkTreeNode 12 85 12 [1,2,0,11,9,5,8,7,0,4,6] [] [] t118399 = true := by
  decide +kernel
def t118398 : CertTree := (.conflictDup 1 3 5 7)
theorem t118398_ok : checkTreeNode 12 85 12 [1,2,11,0,9,5,8,7,0,4,6] [] [] t118398 = true := by
  decide +kernel
def t118397 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118397_ok : checkTreeNode 12 85 12 [1,2,0,0,9,5,8,7,0,4,6] [11] [] t118397 = true := by
  decide +kernel
def t118396 : CertTree := (.conflictDup 6 8 8 10)
theorem t118396_ok : checkTreeNode 12 85 12 [1,2,0,9,0,5,8,7,11,4,6] [] [] t118396 = true := by
  decide +kernel
def t118395 : CertTree := (.conflictDup 3 5 5 8)
theorem t118395_ok : checkTreeNode 12 85 12 [1,2,0,9,11,5,8,7,0,4,6] [] [] t118395 = true := by
  decide +kernel
def t118394 : CertTree := (.conflictDup 2 4 5 8)
theorem t118394_ok : checkTreeNode 12 85 12 [1,2,11,9,0,5,8,7,0,4,6] [] [] t118394 = true := by
  decide +kernel
def t118393 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118393_ok : checkTreeNode 12 85 12 [1,2,0,9,0,5,8,7,0,4,6] [11] [] t118393 = true := by
  decide +kernel
def t118392 : CertTree := (.conflictDup 5 8 8 11)
theorem t118392_ok : checkTreeNode 12 85 12 [1,2,0,0,8,5,9,7,11,4,6] [] [] t118392 = true := by
  decide +kernel
def t118391 : CertTree := (.branch false t158062 [(2,t158063),(8,t158064)])
theorem t118391_ok : checkTreeNode 12 85 12 [1,2,0,11,8,5,9,7,0,4,6] [] [] t118391 = true := by
  dsimp only [t118391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158062_ok,t158063_ok,t158064_ok]
  decide +kernel
def t118390 : CertTree := (.conflictDup 0 3 5 7)
theorem t118390_ok : checkTreeNode 12 85 12 [1,2,11,0,8,5,9,7,0,4,6] [] [] t118390 = true := by
  decide +kernel
def t118389 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118389_ok : checkTreeNode 12 85 12 [1,2,0,0,8,5,9,7,0,4,6] [11] [] t118389 = true := by
  decide +kernel
def t118388 : CertTree := (.conflictDup 3 6 7 10)
theorem t118388_ok : checkTreeNode 12 85 12 [1,2,0,9,8,5,0,7,11,4,6] [] [] t118388 = true := by
  decide +kernel
def t118387 : CertTree := (.branch false t158059 [(2,t158060),(8,t158061)])
theorem t118387_ok : checkTreeNode 12 85 12 [1,2,0,9,8,5,11,7,0,4,6] [] [] t118387 = true := by
  dsimp only [t118387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158059_ok,t158060_ok,t158061_ok]
  decide +kernel
def t118386 : CertTree := (.conflictDup 1 3 4 6)
theorem t118386_ok : checkTreeNode 12 85 12 [1,2,11,9,8,5,0,7,0,4,6] [] [] t118386 = true := by
  decide +kernel
def t118385 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118385_ok : checkTreeNode 12 85 12 [1,2,0,9,8,5,0,7,0,4,6] [11] [] t118385 = true := by
  decide +kernel
def t118384 : CertTree := (.conflictDup 5 8 8 11)
theorem t118384_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,9,7,11,4,6] [] [] t118384 = true := by
  decide +kernel
def t118383 : CertTree := (.conflictDup 4 6 6 8)
theorem t118383_ok : checkTreeNode 12 85 12 [1,2,0,8,11,5,9,7,0,4,6] [] [] t118383 = true := by
  decide +kernel
def t118382 : CertTree := (.conflictDup 1 4 5 8)
theorem t118382_ok : checkTreeNode 12 85 12 [1,2,11,8,0,5,9,7,0,4,6] [] [] t118382 = true := by
  decide +kernel
def t118381 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118381_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,9,7,0,4,6] [11] [] t118381 = true := by
  decide +kernel
def t118380 : CertTree := (.conflictDup 3 6 7 10)
theorem t118380_ok : checkTreeNode 12 85 12 [1,2,0,8,9,5,0,7,11,4,6] [] [] t118380 = true := by
  decide +kernel
def t118379 : CertTree := (.branch false t158056 [(2,t158057),(8,t158058)])
theorem t118379_ok : checkTreeNode 12 85 12 [1,2,0,8,9,5,11,7,0,4,6] [] [] t118379 = true := by
  dsimp only [t118379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158056_ok,t158057_ok,t158058_ok]
  decide +kernel
def t118378 : CertTree := (.conflictDup 0 3 4 6)
theorem t118378_ok : checkTreeNode 12 85 12 [1,2,11,8,9,5,0,7,0,4,6] [] [] t118378 = true := by
  decide +kernel
def t118377 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118377_ok : checkTreeNode 12 85 12 [1,2,0,8,9,5,0,7,0,4,6] [11] [] t118377 = true := by
  decide +kernel
def t118376 : CertTree := (.conflictDup 4 7 8 11)
theorem t118376_ok : checkTreeNode 12 85 12 [1,2,0,0,9,5,7,8,11,4,6] [] [] t118376 = true := by
  decide +kernel
def t118375 : CertTree := (.conflictDup 3 5 5 8)
theorem t118375_ok : checkTreeNode 12 85 12 [1,2,0,11,9,5,7,8,0,4,6] [] [] t118375 = true := by
  decide +kernel
def t118374 : CertTree := (.conflictDup 0 3 4 6)
theorem t118374_ok : checkTreeNode 12 85 12 [1,2,11,0,9,5,7,8,0,4,6] [] [] t118374 = true := by
  decide +kernel
def t118373 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118373_ok : checkTreeNode 12 85 12 [1,2,0,0,9,5,7,8,0,4,6] [11] [] t118373 = true := by
  decide +kernel
def t118372 : CertTree := (.conflictDup 6 8 8 10)
theorem t118372_ok : checkTreeNode 12 85 12 [1,2,0,9,0,5,7,8,11,4,6] [] [] t118372 = true := by
  decide +kernel
def t118371 : CertTree := (.conflictDup 3 5 5 8)
theorem t118371_ok : checkTreeNode 12 85 12 [1,2,0,9,11,5,7,8,0,4,6] [] [] t118371 = true := by
  decide +kernel
def t118370 : CertTree := (.conflictDup 2 4 5 8)
theorem t118370_ok : checkTreeNode 12 85 12 [1,2,11,9,0,5,7,8,0,4,6] [] [] t118370 = true := by
  decide +kernel
def t118369 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118369_ok : checkTreeNode 12 85 12 [1,2,0,9,0,5,7,8,0,4,6] [11] [] t118369 = true := by
  decide +kernel
def t118368 : CertTree := (.conflictDup 5 8 8 11)
theorem t118368_ok : checkTreeNode 12 85 12 [1,2,0,0,8,5,7,9,11,4,6] [] [] t118368 = true := by
  decide +kernel
def t118367 : CertTree := (.advance 5 7 t158055)
theorem t118367_ok : checkTreeNode 12 85 12 [1,2,0,11,8,5,7,9,0,4,6] [] [] t118367 = true := by
  dsimp only [t118367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158055_ok]
  decide +kernel
def t118366 : CertTree := (.conflictDup 1 3 4 6)
theorem t118366_ok : checkTreeNode 12 85 12 [1,2,11,0,8,5,7,9,0,4,6] [] [] t118366 = true := by
  decide +kernel
def t118365 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118365_ok : checkTreeNode 12 85 12 [1,2,0,0,8,5,7,9,0,4,6] [11] [] t118365 = true := by
  decide +kernel
def t118364 : CertTree := (.advance 5 7 t158054)
theorem t118364_ok : checkTreeNode 12 85 12 [1,2,0,9,8,5,7,0,11,4,6] [] [] t118364 = true := by
  dsimp only [t118364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158054_ok]
  decide +kernel
def t118363 : CertTree := (.advance 5 7 t158053)
theorem t118363_ok : checkTreeNode 12 85 12 [1,2,0,9,8,5,7,11,0,4,6] [] [] t118363 = true := by
  dsimp only [t118363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158053_ok]
  decide +kernel
def t118362 : CertTree := (.conflictDup 2 4 4 7)
theorem t118362_ok : checkTreeNode 12 85 12 [1,2,11,9,8,5,7,0,0,4,6] [] [] t118362 = true := by
  decide +kernel
def t118361 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118361_ok : checkTreeNode 12 85 12 [1,2,0,9,8,5,7,0,0,4,6] [11] [] t118361 = true := by
  decide +kernel
def t118360 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t118360_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,7,11,9,4,6] [] [] t118360 = true := by
  decide +kernel
def t118359 : CertTree := (.conflictDup 3 5 8 11)
theorem t118359_ok : checkTreeNode 12 85 12 [1,2,0,8,11,5,7,0,9,4,6] [] [] t118359 = true := by
  decide +kernel
def t118358 : CertTree := (.conflictDup 2 4 8 11)
theorem t118358_ok : checkTreeNode 12 85 12 [1,2,11,8,0,5,7,0,9,4,6] [] [] t118358 = true := by
  decide +kernel
def t118357 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t118357_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,7,0,9,4,6] [11] [] t118357 = true := by
  decide +kernel
def t118356 : CertTree := (.conflictDup 5 8 8 11)
theorem t118356_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,7,9,11,4,6] [] [] t118356 = true := by
  decide +kernel
def t118355 : CertTree := (.conflictDup 4 6 6 8)
theorem t118355_ok : checkTreeNode 12 85 12 [1,2,0,8,11,5,7,9,0,4,6] [] [] t118355 = true := by
  decide +kernel
def t118354 : CertTree := (.conflictDup 1 4 5 8)
theorem t118354_ok : checkTreeNode 12 85 12 [1,2,11,8,0,5,7,9,0,4,6] [] [] t118354 = true := by
  decide +kernel
def t118353 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118353_ok : checkTreeNode 12 85 12 [1,2,0,8,0,5,7,9,0,4,6] [11] [] t118353 = true := by
  decide +kernel
def t118352 : CertTree := (.conflictDup 4 7 8 11)
theorem t118352_ok : checkTreeNode 12 85 12 [1,2,0,8,9,5,7,0,11,4,6] [] [] t118352 = true := by
  decide +kernel
def t118351 : CertTree := (.advance 5 7 t158052)
theorem t118351_ok : checkTreeNode 12 85 12 [1,2,0,8,9,5,7,11,0,4,6] [] [] t118351 = true := by
  dsimp only [t118351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158052_ok]
  decide +kernel
def t118350 : CertTree := (.conflictDup 1 4 4 7)
theorem t118350_ok : checkTreeNode 12 85 12 [1,2,11,8,9,5,7,0,0,4,6] [] [] t118350 = true := by
  decide +kernel
def t118349 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118349_ok : checkTreeNode 12 85 12 [1,2,0,8,9,5,7,0,0,4,6] [11] [] t118349 = true := by
  decide +kernel
def t118348 : CertTree := (.conflictDup 6 8 8 11)
theorem t118348_ok : checkTreeNode 12 85 12 [1,2,0,0,7,5,11,8,9,4,6] [] [] t118348 = true := by
  decide +kernel
def t118347 : CertTree := (.advance 4 6 t158051)
theorem t118347_ok : checkTreeNode 12 85 12 [1,2,0,11,7,5,0,8,9,4,6] [] [] t118347 = true := by
  dsimp only [t118347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158051_ok]
  decide +kernel
def t118346 : CertTree := (.conflictDup 1 3 8 10)
theorem t118346_ok : checkTreeNode 12 85 12 [1,2,11,0,7,5,0,8,9,4,6] [] [] t118346 = true := by
  decide +kernel
def t118345 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118345_ok : checkTreeNode 12 85 12 [1,2,0,0,7,5,0,8,9,4,6] [11] [] t118345 = true := by
  decide +kernel
def t118344 : CertTree := (.conflictDup 4 7 8 11)
theorem t118344_ok : checkTreeNode 12 85 12 [1,2,0,0,7,5,9,8,11,4,6] [] [] t118344 = true := by
  decide +kernel
def t118343 : CertTree := (.advance 4 6 t158050)
theorem t118343_ok : checkTreeNode 12 85 12 [1,2,0,11,7,5,9,8,0,4,6] [] [] t118343 = true := by
  dsimp only [t118343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158050_ok]
  decide +kernel
def t118342 : CertTree := (.conflictDup 0 3 5 7)
theorem t118342_ok : checkTreeNode 12 85 12 [1,2,11,0,7,5,9,8,0,4,6] [] [] t118342 = true := by
  decide +kernel
def t118341 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118341_ok : checkTreeNode 12 85 12 [1,2,0,0,7,5,9,8,0,4,6] [11] [] t118341 = true := by
  decide +kernel
def t118340 : CertTree := (.conflictDup 3 6 8 11)
theorem t118340_ok : checkTreeNode 12 85 12 [1,2,0,9,7,5,0,8,11,4,6] [] [] t118340 = true := by
  decide +kernel
def t118339 : CertTree := (.conflictDup 3 5 5 7)
theorem t118339_ok : checkTreeNode 12 85 12 [1,2,0,9,7,5,11,8,0,4,6] [] [] t118339 = true := by
  decide +kernel
def t118338 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t118338_ok : checkTreeNode 12 85 12 [1,2,11,9,7,5,0,8,0,4,6] [] [] t118338 = true := by
  decide +kernel
def t118337 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118337_ok : checkTreeNode 12 85 12 [1,2,0,9,7,5,0,8,0,4,6] [11] [] t118337 = true := by
  decide +kernel
def t118336 : CertTree := (.conflictDup 4 7 7 9)
theorem t118336_ok : checkTreeNode 12 85 12 [1,2,0,0,7,5,8,9,11,4,6] [] [] t118336 = true := by
  decide +kernel
def t118335 : CertTree := (.advance 4 6 t158049)
theorem t118335_ok : checkTreeNode 12 85 12 [1,2,0,11,7,5,8,9,0,4,6] [] [] t118335 = true := by
  dsimp only [t118335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158049_ok]
  decide +kernel
def t118334 : CertTree := (.conflictDup 1 3 5 7)
theorem t118334_ok : checkTreeNode 12 85 12 [1,2,11,0,7,5,8,9,0,4,6] [] [] t118334 = true := by
  decide +kernel
def t118333 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118333_ok : checkTreeNode 12 85 12 [1,2,0,0,7,5,8,9,0,4,6] [11] [] t118333 = true := by
  decide +kernel
def t118332 : CertTree := (.conflictDup 3 6 8 11)
theorem t118332_ok : checkTreeNode 12 85 12 [1,2,0,9,7,5,8,0,11,4,6] [] [] t118332 = true := by
  decide +kernel
def t118331 : CertTree := (.advance 4 6 t158048)
theorem t118331_ok : checkTreeNode 12 85 12 [1,2,0,9,7,5,8,11,0,4,6] [] [] t118331 = true := by
  dsimp only [t118331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158048_ok]
  decide +kernel
def t118330 : CertTree := (.conflictDup 1 3 5 7)
theorem t118330_ok : checkTreeNode 12 85 12 [1,2,11,9,7,5,8,0,0,4,6] [] [] t118330 = true := by
  decide +kernel
def t118329 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118329_ok : checkTreeNode 12 85 12 [1,2,0,9,7,5,8,0,0,4,6] [11] [] t118329 = true := by
  decide +kernel
def t118328 : CertTree := (.conflictDup 3 6 7 9)
theorem t118328_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,0,11,9,4,6] [] [] t118328 = true := by
  decide +kernel
def t118327 : CertTree := (.advance 4 6 t158047)
theorem t118327_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,11,0,9,4,6] [] [] t118327 = true := by
  dsimp only [t118327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158047_ok]
  decide +kernel
def t118326 : CertTree := (.conflictDup 2 4 8 11)
theorem t118326_ok : checkTreeNode 12 85 12 [1,2,11,8,7,5,0,0,9,4,6] [] [] t118326 = true := by
  decide +kernel
def t118325 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t118325_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,0,0,9,4,6] [11] [] t118325 = true := by
  decide +kernel
def t118324 : CertTree := (.conflictDup 3 5 8 10)
theorem t118324_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,0,9,11,4,6] [] [] t118324 = true := by
  decide +kernel
def t118323 : CertTree := (.conflictDup 3 6 6 8)
theorem t118323_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,11,9,0,4,6] [] [] t118323 = true := by
  decide +kernel
def t118322 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t118322_ok : checkTreeNode 12 85 12 [1,2,11,8,7,5,0,9,0,4,6] [] [] t118322 = true := by
  decide +kernel
def t118321 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118321_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,0,9,0,4,6] [11] [] t118321 = true := by
  decide +kernel
def t118320 : CertTree := (.conflictDup 4 7 8 11)
theorem t118320_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,9,0,11,4,6] [] [] t118320 = true := by
  decide +kernel
def t118319 : CertTree := (.conflictDup 3 6 6 8)
theorem t118319_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,9,11,0,4,6] [] [] t118319 = true := by
  decide +kernel
def t118318 : CertTree := (.conflictDup 0 3 5 7)
theorem t118318_ok : checkTreeNode 12 85 12 [1,2,11,8,7,5,9,0,0,4,6] [] [] t118318 = true := by
  decide +kernel
def t118317 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118317_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,9,0,0,4,6] [11] [] t118317 = true := by
  decide +kernel
def t118316 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t118316_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,11,9,8,4,6] [] [] t118316 = true := by
  decide +kernel
def t118315 : CertTree := (.conflictDup 3 5 8 11)
theorem t118315_ok : checkTreeNode 12 85 12 [1,2,0,7,11,5,0,9,8,4,6] [] [] t118315 = true := by
  decide +kernel
def t118314 : CertTree := (.conflictDup 2 4 8 11)
theorem t118314_ok : checkTreeNode 12 85 12 [1,2,11,7,0,5,0,9,8,4,6] [] [] t118314 = true := by
  decide +kernel
def t118313 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t118313_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,0,9,8,4,6] [11] [] t118313 = true := by
  decide +kernel
def t118312 : CertTree := (.advance 8 10 t158046)
theorem t118312_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,9,11,8,4,6] [] [] t118312 = true := by
  dsimp only [t118312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158046_ok]
  decide +kernel
def t118311 : CertTree := (.conflictDup 3 5 8 11)
theorem t118311_ok : checkTreeNode 12 85 12 [1,2,0,7,11,5,9,0,8,4,6] [] [] t118311 = true := by
  decide +kernel
def t118310 : CertTree := (.conflictDup 2 4 8 11)
theorem t118310_ok : checkTreeNode 12 85 12 [1,2,11,7,0,5,9,0,8,4,6] [] [] t118310 = true := by
  decide +kernel
def t118309 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t118309_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,9,0,8,4,6] [11] [] t118309 = true := by
  decide +kernel
def t118308 : CertTree := (.advance 8 10 t158045)
theorem t118308_ok : checkTreeNode 12 85 12 [1,2,0,7,9,5,0,11,8,4,6] [] [] t118308 = true := by
  dsimp only [t118308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158045_ok]
  decide +kernel
def t118307 : CertTree := (.conflictDup 3 5 5 7)
theorem t118307_ok : checkTreeNode 12 85 12 [1,2,0,7,9,5,11,0,8,4,6] [] [] t118307 = true := by
  decide +kernel
def t118306 : CertTree := (.conflictDup 2 4 8 11)
theorem t118306_ok : checkTreeNode 12 85 12 [1,2,11,7,9,5,0,0,8,4,6] [] [] t118306 = true := by
  decide +kernel
def t118305 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t118305_ok : checkTreeNode 12 85 12 [1,2,0,7,9,5,0,0,8,4,6] [11] [] t118305 = true := by
  decide +kernel
def t118304 : CertTree := (.conflictDup 6 8 8 11)
theorem t118304_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,11,8,9,4,6] [] [] t118304 = true := by
  decide +kernel
def t118303 : CertTree := (.branch false t158042 [(2,t158043),(6,t158044)])
theorem t118303_ok : checkTreeNode 12 85 12 [1,2,0,7,11,5,0,8,9,4,6] [] [] t118303 = true := by
  dsimp only [t118303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158042_ok,t158043_ok,t158044_ok]
  decide +kernel
def t118302 : CertTree := (.conflictDup 1 3 8 10)
theorem t118302_ok : checkTreeNode 12 85 12 [1,2,11,7,0,5,0,8,9,4,6] [] [] t118302 = true := by
  decide +kernel
def t118301 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t118301_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,0,8,9,4,6] [11] [] t118301 = true := by
  decide +kernel
def t118300 : CertTree := (.branch false t158039 [(2,t158040),(4,t158041)])
theorem t118300_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,9,8,11,4,6] [] [] t118300 = true := by
  dsimp only [t118300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158039_ok,t158040_ok,t158041_ok]
  decide +kernel
def t118299 : CertTree := (.branch false t158036 [(2,t158037),(8,t158038)])
theorem t118299_ok : checkTreeNode 12 85 12 [1,2,0,7,11,5,9,8,0,4,6] [] [] t118299 = true := by
  dsimp only [t118299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158036_ok,t158037_ok,t158038_ok]
  decide +kernel
def t118298 : CertTree := (.conflictDup 0 3 5 7)
theorem t118298_ok : checkTreeNode 12 85 12 [1,2,11,7,0,5,9,8,0,4,6] [] [] t118298 = true := by
  decide +kernel
def t118297 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118297_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,9,8,0,4,6] [11] [] t118297 = true := by
  decide +kernel
def t118296 : CertTree := (.conflictDup 3 6 8 11)
theorem t118296_ok : checkTreeNode 12 85 12 [1,2,0,7,9,5,0,8,11,4,6] [] [] t118296 = true := by
  decide +kernel
def t118295 : CertTree := (.conflictDup 3 5 5 7)
theorem t118295_ok : checkTreeNode 12 85 12 [1,2,0,7,9,5,11,8,0,4,6] [] [] t118295 = true := by
  decide +kernel
def t118294 : CertTree := (.conflictDup 0 3 4 6)
theorem t118294_ok : checkTreeNode 12 85 12 [1,2,11,7,9,5,0,8,0,4,6] [] [] t118294 = true := by
  decide +kernel
def t118293 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118293_ok : checkTreeNode 12 85 12 [1,2,0,7,9,5,0,8,0,4,6] [11] [] t118293 = true := by
  decide +kernel
def t118292 : CertTree := (.branch false t158033 [(2,t158034),(4,t158035)])
theorem t118292_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,8,9,11,4,6] [] [] t118292 = true := by
  dsimp only [t118292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158033_ok,t158034_ok,t158035_ok]
  decide +kernel
def t118291 : CertTree := (.branch false t158030 [(2,t158031),(8,t158032)])
theorem t118291_ok : checkTreeNode 12 85 12 [1,2,0,7,11,5,8,9,0,4,6] [] [] t118291 = true := by
  dsimp only [t118291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158030_ok,t158031_ok,t158032_ok]
  decide +kernel
def t118290 : CertTree := (.conflictDup 1 3 5 7)
theorem t118290_ok : checkTreeNode 12 85 12 [1,2,11,7,0,5,8,9,0,4,6] [] [] t118290 = true := by
  decide +kernel
def t118289 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118289_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,8,9,0,4,6] [11] [] t118289 = true := by
  decide +kernel
def t118288 : CertTree := (.conflictDup 3 6 8 11)
theorem t118288_ok : checkTreeNode 12 85 12 [1,2,0,7,9,5,8,0,11,4,6] [] [] t118288 = true := by
  decide +kernel
def t118287 : CertTree := (.branch false t158027 [(2,t158028),(8,t158029)])
theorem t118287_ok : checkTreeNode 12 85 12 [1,2,0,7,9,5,8,11,0,4,6] [] [] t118287 = true := by
  dsimp only [t118287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158027_ok,t158028_ok,t158029_ok]
  decide +kernel
def t118286 : CertTree := (.conflictDup 1 3 5 7)
theorem t118286_ok : checkTreeNode 12 85 12 [1,2,11,7,9,5,8,0,0,4,6] [] [] t118286 = true := by
  decide +kernel
def t118285 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118285_ok : checkTreeNode 12 85 12 [1,2,0,7,9,5,8,0,0,4,6] [11] [] t118285 = true := by
  decide +kernel
def t118284 : CertTree := (.conflictDup 3 5 8 10)
theorem t118284_ok : checkTreeNode 12 85 12 [1,2,0,7,8,5,0,9,11,4,6] [] [] t118284 = true := by
  decide +kernel
def t118283 : CertTree := (.conflictDup 3 6 6 8)
theorem t118283_ok : checkTreeNode 12 85 12 [1,2,0,7,8,5,11,9,0,4,6] [] [] t118283 = true := by
  decide +kernel
def t118282 : CertTree := (.conflictDup 1 3 4 6)
theorem t118282_ok : checkTreeNode 12 85 12 [1,2,11,7,8,5,0,9,0,4,6] [] [] t118282 = true := by
  decide +kernel
def t118281 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118281_ok : checkTreeNode 12 85 12 [1,2,0,7,8,5,0,9,0,4,6] [11] [] t118281 = true := by
  decide +kernel
def t118280 : CertTree := (.conflictDup 3 5 8 10)
theorem t118280_ok : checkTreeNode 12 85 12 [1,2,0,7,8,5,9,0,11,4,6] [] [] t118280 = true := by
  decide +kernel
def t118279 : CertTree := (.conflictDup 3 6 6 8)
theorem t118279_ok : checkTreeNode 12 85 12 [1,2,0,7,8,5,9,11,0,4,6] [] [] t118279 = true := by
  decide +kernel
def t118278 : CertTree := (.conflictDup 0 3 5 7)
theorem t118278_ok : checkTreeNode 12 85 12 [1,2,11,7,8,5,9,0,0,4,6] [] [] t118278 = true := by
  decide +kernel
def t118277 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118277_ok : checkTreeNode 12 85 12 [1,2,0,7,8,5,9,0,0,4,6] [11] [] t118277 = true := by
  decide +kernel
def t80780 : CertTree := (.advance 8 10 t118402)
theorem t80780_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,8,0,7,4,6] [] [] t80780 = true := by
  dsimp only [t80780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118402_ok]
  decide +kernel
def t80779 : CertTree := (.advance 8 10 t118401)
theorem t80779_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,9,0,7,4,6] [] [] t80779 = true := by
  dsimp only [t80779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118401_ok]
  decide +kernel
def t80778 : CertTree := (.branch false t118397 [(2,t118398),(3,t118399),(8,t118400)])
theorem t80778_ok : checkTreeNode 12 85 11 [1,2,0,0,9,5,8,7,0,4,6] [] [] t80778 = true := by
  dsimp only [t80778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118397_ok,t118398_ok,t118399_ok,t118400_ok]
  decide +kernel
def t80777 : CertTree := (.branch false t118393 [(2,t118394),(4,t118395),(8,t118396)])
theorem t80777_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,8,7,0,4,6] [] [] t80777 = true := by
  dsimp only [t80777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118393_ok,t118394_ok,t118395_ok,t118396_ok]
  decide +kernel
def t80776 : CertTree := (.branch false t118389 [(2,t118390),(3,t118391),(8,t118392)])
theorem t80776_ok : checkTreeNode 12 85 11 [1,2,0,0,8,5,9,7,0,4,6] [] [] t80776 = true := by
  dsimp only [t80776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118389_ok,t118390_ok,t118391_ok,t118392_ok]
  decide +kernel
def t80775 : CertTree := (.branch false t118385 [(2,t118386),(6,t118387),(8,t118388)])
theorem t80775_ok : checkTreeNode 12 85 11 [1,2,0,9,8,5,0,7,0,4,6] [] [] t80775 = true := by
  dsimp only [t80775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118385_ok,t118386_ok,t118387_ok,t118388_ok]
  decide +kernel
def t80774 : CertTree := (.branch false t118381 [(2,t118382),(4,t118383),(8,t118384)])
theorem t80774_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,9,7,0,4,6] [] [] t80774 = true := by
  dsimp only [t80774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118381_ok,t118382_ok,t118383_ok,t118384_ok]
  decide +kernel
def t80773 : CertTree := (.branch false t118377 [(2,t118378),(6,t118379),(8,t118380)])
theorem t80773_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,0,7,0,4,6] [] [] t80773 = true := by
  dsimp only [t80773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118377_ok,t118378_ok,t118379_ok,t118380_ok]
  decide +kernel
def t80772 : CertTree := (.branch false t118373 [(2,t118374),(3,t118375),(8,t118376)])
theorem t80772_ok : checkTreeNode 12 85 11 [1,2,0,0,9,5,7,8,0,4,6] [] [] t80772 = true := by
  dsimp only [t80772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118373_ok,t118374_ok,t118375_ok,t118376_ok]
  decide +kernel
def t80771 : CertTree := (.branch false t118369 [(2,t118370),(4,t118371),(8,t118372)])
theorem t80771_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,7,8,0,4,6] [] [] t80771 = true := by
  dsimp only [t80771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118369_ok,t118370_ok,t118371_ok,t118372_ok]
  decide +kernel
def t80770 : CertTree := (.branch false t118365 [(2,t118366),(3,t118367),(8,t118368)])
theorem t80770_ok : checkTreeNode 12 85 11 [1,2,0,0,8,5,7,9,0,4,6] [] [] t80770 = true := by
  dsimp only [t80770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118365_ok,t118366_ok,t118367_ok,t118368_ok]
  decide +kernel
def t80769 : CertTree := (.branch false t118361 [(2,t118362),(7,t118363),(8,t118364)])
theorem t80769_ok : checkTreeNode 12 85 11 [1,2,0,9,8,5,7,0,0,4,6] [] [] t80769 = true := by
  dsimp only [t80769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118361_ok,t118362_ok,t118363_ok,t118364_ok]
  decide +kernel
def t80768 : CertTree := (.branch false t118357 [(2,t118358),(4,t118359),(7,t118360)])
theorem t80768_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,7,0,9,4,6] [] [] t80768 = true := by
  dsimp only [t80768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118357_ok,t118358_ok,t118359_ok,t118360_ok]
  decide +kernel
def t80767 : CertTree := (.branch false t118353 [(2,t118354),(4,t118355),(8,t118356)])
theorem t80767_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,7,9,0,4,6] [] [] t80767 = true := by
  dsimp only [t80767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118353_ok,t118354_ok,t118355_ok,t118356_ok]
  decide +kernel
def t80766 : CertTree := (.branch false t118349 [(2,t118350),(7,t118351),(8,t118352)])
theorem t80766_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,7,0,0,4,6] [] [] t80766 = true := by
  dsimp only [t80766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118349_ok,t118350_ok,t118351_ok,t118352_ok]
  decide +kernel
def t80765 : CertTree := (.branch false t118345 [(2,t118346),(3,t118347),(6,t118348)])
theorem t80765_ok : checkTreeNode 12 85 11 [1,2,0,0,7,5,0,8,9,4,6] [] [] t80765 = true := by
  dsimp only [t80765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118345_ok,t118346_ok,t118347_ok,t118348_ok]
  decide +kernel
def t80764 : CertTree := (.branch false t118341 [(2,t118342),(3,t118343),(8,t118344)])
theorem t80764_ok : checkTreeNode 12 85 11 [1,2,0,0,7,5,9,8,0,4,6] [] [] t80764 = true := by
  dsimp only [t80764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118341_ok,t118342_ok,t118343_ok,t118344_ok]
  decide +kernel
def t80763 : CertTree := (.branch false t118337 [(2,t118338),(6,t118339),(8,t118340)])
theorem t80763_ok : checkTreeNode 12 85 11 [1,2,0,9,7,5,0,8,0,4,6] [] [] t80763 = true := by
  dsimp only [t80763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118337_ok,t118338_ok,t118339_ok,t118340_ok]
  decide +kernel
def t80762 : CertTree := (.branch false t118333 [(2,t118334),(3,t118335),(8,t118336)])
theorem t80762_ok : checkTreeNode 12 85 11 [1,2,0,0,7,5,8,9,0,4,6] [] [] t80762 = true := by
  dsimp only [t80762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118333_ok,t118334_ok,t118335_ok,t118336_ok]
  decide +kernel
def t80761 : CertTree := (.branch false t118329 [(2,t118330),(7,t118331),(8,t118332)])
theorem t80761_ok : checkTreeNode 12 85 11 [1,2,0,9,7,5,8,0,0,4,6] [] [] t80761 = true := by
  dsimp only [t80761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118329_ok,t118330_ok,t118331_ok,t118332_ok]
  decide +kernel
def t80760 : CertTree := (.branch false t118325 [(2,t118326),(6,t118327),(7,t118328)])
theorem t80760_ok : checkTreeNode 12 85 11 [1,2,0,8,7,5,0,0,9,4,6] [] [] t80760 = true := by
  dsimp only [t80760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118325_ok,t118326_ok,t118327_ok,t118328_ok]
  decide +kernel
def t80759 : CertTree := (.branch false t118321 [(2,t118322),(6,t118323),(8,t118324)])
theorem t80759_ok : checkTreeNode 12 85 11 [1,2,0,8,7,5,0,9,0,4,6] [] [] t80759 = true := by
  dsimp only [t80759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118321_ok,t118322_ok,t118323_ok,t118324_ok]
  decide +kernel
def t80758 : CertTree := (.branch false t118317 [(2,t118318),(7,t118319),(8,t118320)])
theorem t80758_ok : checkTreeNode 12 85 11 [1,2,0,8,7,5,9,0,0,4,6] [] [] t80758 = true := by
  dsimp only [t80758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118317_ok,t118318_ok,t118319_ok,t118320_ok]
  decide +kernel
def t80757 : CertTree := (.branch false t118313 [(2,t118314),(4,t118315),(6,t118316)])
theorem t80757_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,0,9,8,4,6] [] [] t80757 = true := by
  dsimp only [t80757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118313_ok,t118314_ok,t118315_ok,t118316_ok]
  decide +kernel
def t80756 : CertTree := (.branch false t118309 [(2,t118310),(4,t118311),(7,t118312)])
theorem t80756_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,9,0,8,4,6] [] [] t80756 = true := by
  dsimp only [t80756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118309_ok,t118310_ok,t118311_ok,t118312_ok]
  decide +kernel
def t80755 : CertTree := (.branch false t118305 [(2,t118306),(6,t118307),(7,t118308)])
theorem t80755_ok : checkTreeNode 12 85 11 [1,2,0,7,9,5,0,0,8,4,6] [] [] t80755 = true := by
  dsimp only [t80755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118305_ok,t118306_ok,t118307_ok,t118308_ok]
  decide +kernel
def t80754 : CertTree := (.branch false t118301 [(2,t118302),(4,t118303),(6,t118304)])
theorem t80754_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,0,8,9,4,6] [] [] t80754 = true := by
  dsimp only [t80754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118301_ok,t118302_ok,t118303_ok,t118304_ok]
  decide +kernel
def t80753 : CertTree := (.branch false t118297 [(2,t118298),(4,t118299),(8,t118300)])
theorem t80753_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,9,8,0,4,6] [] [] t80753 = true := by
  dsimp only [t80753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118297_ok,t118298_ok,t118299_ok,t118300_ok]
  decide +kernel
def t80752 : CertTree := (.branch false t118293 [(2,t118294),(6,t118295),(8,t118296)])
theorem t80752_ok : checkTreeNode 12 85 11 [1,2,0,7,9,5,0,8,0,4,6] [] [] t80752 = true := by
  dsimp only [t80752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118293_ok,t118294_ok,t118295_ok,t118296_ok]
  decide +kernel
def t80751 : CertTree := (.branch false t118289 [(2,t118290),(4,t118291),(8,t118292)])
theorem t80751_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,8,9,0,4,6] [] [] t80751 = true := by
  dsimp only [t80751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118289_ok,t118290_ok,t118291_ok,t118292_ok]
  decide +kernel
def t80750 : CertTree := (.branch false t118285 [(2,t118286),(7,t118287),(8,t118288)])
theorem t80750_ok : checkTreeNode 12 85 11 [1,2,0,7,9,5,8,0,0,4,6] [] [] t80750 = true := by
  dsimp only [t80750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118285_ok,t118286_ok,t118287_ok,t118288_ok]
  decide +kernel
def t80749 : CertTree := (.branch false t118281 [(2,t118282),(6,t118283),(8,t118284)])
theorem t80749_ok : checkTreeNode 12 85 11 [1,2,0,7,8,5,0,9,0,4,6] [] [] t80749 = true := by
  dsimp only [t80749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118281_ok,t118282_ok,t118283_ok,t118284_ok]
  decide +kernel
def t80748 : CertTree := (.branch false t118277 [(2,t118278),(7,t118279),(8,t118280)])
theorem t80748_ok : checkTreeNode 12 85 11 [1,2,0,7,8,5,9,0,0,4,6] [] [] t80748 = true := by
  dsimp only [t80748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118277_ok,t118278_ok,t118279_ok,t118280_ok]
  decide +kernel
def t45162 : CertTree := (.conflictDup 6 8 8 11)
theorem t45162_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,8,9,7,4,6] [] [] t45162 = true := by
  decide +kernel
def t45161 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t45161_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,8,0,7,4,6] [] [] t45161 = true := by
  decide +kernel
def t45160 : CertTree := (.advance 9 11 t80780)
theorem t45160_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,8,0,7,4,6] [] [] t45160 = true := by
  dsimp only [t45160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80780_ok]
  decide +kernel
def t45159 : CertTree := (.conflictDup 1 3 8 10)
theorem t45159_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,8,0,7,4,6] [] [] t45159 = true := by
  decide +kernel
def t45158 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t45158_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,8,0,7,4,6] [9] [] t45158 = true := by
  decide +kernel
def t45157 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] [])
theorem t45157_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,9,7,4,6] [] [] t45157 = true := by
  decide +kernel
def t45156 : CertTree := (.advance 9 11 t80779)
theorem t45156_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,9,0,7,4,6] [] [] t45156 = true := by
  dsimp only [t45156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80779_ok]
  decide +kernel
def t45155 : CertTree := (.conflictDup 3 5 8 11)
theorem t45155_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,0,0,7,4,6] [] [] t45155 = true := by
  decide +kernel
def t45154 : CertTree := (.conflictDup 2 4 8 11)
theorem t45154_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,0,0,7,4,6] [] [] t45154 = true := by
  decide +kernel
def t45153 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t45153_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,0,7,4,6] [9] [] t45153 = true := by
  decide +kernel
def t45152 : CertTree := (.conflictDup 5 7 8 10)
theorem t45152_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,8,7,9,4,6] [] [] t45152 = true := by
  decide +kernel
def t45151 : CertTree := (.advance 9 11 t80778)
theorem t45151_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,8,7,0,4,6] [] [] t45151 = true := by
  dsimp only [t45151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80778_ok]
  decide +kernel
def t45150 : CertTree := (.advance 9 11 t80777)
theorem t45150_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,8,7,0,4,6] [] [] t45150 = true := by
  dsimp only [t45150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80777_ok]
  decide +kernel
def t45149 : CertTree := (.dual 10 [(1,p 0x2e5a5025271e48841842082102),(1,p 0x1525281a2108),(5,p 0x162108)] [])
theorem t45149_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,8,7,0,4,6] [] [] t45149 = true := by
  decide +kernel
def t45148 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t45148_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,8,7,0,4,6] [9] [] t45148 = true := by
  decide +kernel
def t45147 : CertTree := (.conflictDup 4 6 8 10)
theorem t45147_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,0,7,9,4,6] [] [] t45147 = true := by
  decide +kernel
def t45146 : CertTree := (.advance 9 11 t80776)
theorem t45146_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,9,7,0,4,6] [] [] t45146 = true := by
  dsimp only [t45146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80776_ok]
  decide +kernel
def t45145 : CertTree := (.advance 9 11 t80775)
theorem t45145_ok : checkTreeNode 12 85 10 [1,2,0,9,8,5,0,7,0,4,6] [] [] t45145 = true := by
  dsimp only [t45145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80775_ok]
  decide +kernel
def t45144 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t45144_ok : checkTreeNode 12 85 10 [1,2,9,0,8,5,0,7,0,4,6] [] [] t45144 = true := by
  decide +kernel
def t45143 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t45143_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,0,7,0,4,6] [9] [] t45143 = true := by
  decide +kernel
def t45142 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] [])
theorem t45142_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,7,9,4,6] [] [] t45142 = true := by
  decide +kernel
def t45141 : CertTree := (.advance 9 11 t80774)
theorem t45141_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,9,7,0,4,6] [] [] t45141 = true := by
  dsimp only [t45141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80774_ok]
  decide +kernel
def t45140 : CertTree := (.advance 9 11 t80773)
theorem t45140_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,0,7,0,4,6] [] [] t45140 = true := by
  dsimp only [t45140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80773_ok]
  decide +kernel
def t45139 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t45139_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,0,7,0,4,6] [] [] t45139 = true := by
  decide +kernel
def t45138 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t45138_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,7,0,4,6] [9] [] t45138 = true := by
  decide +kernel
def t45137 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t45137_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,7,8,9,4,6] [] [] t45137 = true := by
  decide +kernel
def t45136 : CertTree := (.advance 9 11 t80772)
theorem t45136_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,7,8,0,4,6] [] [] t45136 = true := by
  dsimp only [t45136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80772_ok]
  decide +kernel
def t45135 : CertTree := (.advance 9 11 t80771)
theorem t45135_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,7,8,0,4,6] [] [] t45135 = true := by
  dsimp only [t45135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80771_ok]
  decide +kernel
def t45134 : CertTree := (.conflictDup 0 3 5 7)
theorem t45134_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,7,8,0,4,6] [] [] t45134 = true := by
  decide +kernel
def t45133 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t45133_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,7,8,0,4,6] [9] [] t45133 = true := by
  decide +kernel
def t45132 : CertTree := (.conflictDup 4 6 8 10)
theorem t45132_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,7,0,9,4,6] [] [] t45132 = true := by
  decide +kernel
def t45131 : CertTree := (.advance 9 11 t80770)
theorem t45131_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,7,9,0,4,6] [] [] t45131 = true := by
  dsimp only [t45131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80770_ok]
  decide +kernel
def t45130 : CertTree := (.advance 9 11 t80769)
theorem t45130_ok : checkTreeNode 12 85 10 [1,2,0,9,8,5,7,0,0,4,6] [] [] t45130 = true := by
  dsimp only [t45130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80769_ok]
  decide +kernel
def t45129 : CertTree := (.conflictDup 0 3 5 7)
theorem t45129_ok : checkTreeNode 12 85 10 [1,2,9,0,8,5,7,0,0,4,6] [] [] t45129 = true := by
  decide +kernel
def t45128 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t45128_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,7,0,0,4,6] [9] [] t45128 = true := by
  decide +kernel
def t45127 : CertTree := (.advance 9 11 t80768)
theorem t45127_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,7,0,9,4,6] [] [] t45127 = true := by
  dsimp only [t45127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80768_ok]
  decide +kernel
def t45126 : CertTree := (.advance 9 11 t80767)
theorem t45126_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,7,9,0,4,6] [] [] t45126 = true := by
  dsimp only [t45126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80767_ok]
  decide +kernel
def t45125 : CertTree := (.advance 9 11 t80766)
theorem t45125_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,7,0,0,4,6] [] [] t45125 = true := by
  dsimp only [t45125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80766_ok]
  decide +kernel
def t45124 : CertTree := (.conflictDup 0 3 5 7)
theorem t45124_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,7,0,0,4,6] [] [] t45124 = true := by
  decide +kernel
def t45123 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t45123_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,7,0,0,4,6] [9] [] t45123 = true := by
  decide +kernel
def t45122 : CertTree := (.advance 9 11 t80765)
theorem t45122_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,0,8,9,4,6] [] [] t45122 = true := by
  dsimp only [t45122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80765_ok]
  decide +kernel
def t45121 : CertTree := (.advance 9 11 t80764)
theorem t45121_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,9,8,0,4,6] [] [] t45121 = true := by
  dsimp only [t45121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80764_ok]
  decide +kernel
def t45120 : CertTree := (.advance 9 11 t80763)
theorem t45120_ok : checkTreeNode 12 85 10 [1,2,0,9,7,5,0,8,0,4,6] [] [] t45120 = true := by
  dsimp only [t45120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80763_ok]
  decide +kernel
def t45119 : CertTree := (.conflictDup 0 3 4 6)
theorem t45119_ok : checkTreeNode 12 85 10 [1,2,9,0,7,5,0,8,0,4,6] [] [] t45119 = true := by
  decide +kernel
def t45118 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t45118_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,0,8,0,4,6] [9] [] t45118 = true := by
  decide +kernel
def t45117 : CertTree := (.conflictDup 5 7 8 10)
theorem t45117_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,8,0,9,4,6] [] [] t45117 = true := by
  decide +kernel
def t45116 : CertTree := (.advance 9 11 t80762)
theorem t45116_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,8,9,0,4,6] [] [] t45116 = true := by
  dsimp only [t45116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80762_ok]
  decide +kernel
def t45115 : CertTree := (.advance 9 11 t80761)
theorem t45115_ok : checkTreeNode 12 85 10 [1,2,0,9,7,5,8,0,0,4,6] [] [] t45115 = true := by
  dsimp only [t45115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80761_ok]
  decide +kernel
def t45114 : CertTree := (.conflictDup 0 3 4 6)
theorem t45114_ok : checkTreeNode 12 85 10 [1,2,9,0,7,5,8,0,0,4,6] [] [] t45114 = true := by
  decide +kernel
def t45113 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t45113_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,8,0,0,4,6] [9] [] t45113 = true := by
  decide +kernel
def t45112 : CertTree := (.advance 9 11 t80760)
theorem t45112_ok : checkTreeNode 12 85 10 [1,2,0,8,7,5,0,0,9,4,6] [] [] t45112 = true := by
  dsimp only [t45112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80760_ok]
  decide +kernel
def t45111 : CertTree := (.advance 9 11 t80759)
theorem t45111_ok : checkTreeNode 12 85 10 [1,2,0,8,7,5,0,9,0,4,6] [] [] t45111 = true := by
  dsimp only [t45111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80759_ok]
  decide +kernel
def t45110 : CertTree := (.advance 9 11 t80758)
theorem t45110_ok : checkTreeNode 12 85 10 [1,2,0,8,7,5,9,0,0,4,6] [] [] t45110 = true := by
  dsimp only [t45110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80758_ok]
  decide +kernel
def t45109 : CertTree := (.conflictDup 0 3 4 6)
theorem t45109_ok : checkTreeNode 12 85 10 [1,2,9,8,7,5,0,0,0,4,6] [] [] t45109 = true := by
  decide +kernel
def t45108 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t45108_ok : checkTreeNode 12 85 10 [1,2,0,8,7,5,0,0,0,4,6] [9] [] t45108 = true := by
  decide +kernel
def t45107 : CertTree := (.advance 9 11 t80757)
theorem t45107_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,9,8,4,6] [] [] t45107 = true := by
  dsimp only [t45107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80757_ok]
  decide +kernel
def t45106 : CertTree := (.advance 9 11 t80756)
theorem t45106_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,9,0,8,4,6] [] [] t45106 = true := by
  dsimp only [t45106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80756_ok]
  decide +kernel
def t45105 : CertTree := (.advance 9 11 t80755)
theorem t45105_ok : checkTreeNode 12 85 10 [1,2,0,7,9,5,0,0,8,4,6] [] [] t45105 = true := by
  dsimp only [t45105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80755_ok]
  decide +kernel
def t45104 : CertTree := (.conflictDup 1 4 8 11)
theorem t45104_ok : checkTreeNode 12 85 10 [1,2,9,7,0,5,0,0,8,4,6] [] [] t45104 = true := by
  decide +kernel
def t45103 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t45103_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,0,8,4,6] [9] [] t45103 = true := by
  decide +kernel
def t45102 : CertTree := (.advance 9 11 t80754)
theorem t45102_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,8,9,4,6] [] [] t45102 = true := by
  dsimp only [t45102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80754_ok]
  decide +kernel
def t45101 : CertTree := (.advance 9 11 t80753)
theorem t45101_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,9,8,0,4,6] [] [] t45101 = true := by
  dsimp only [t45101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80753_ok]
  decide +kernel
def t45100 : CertTree := (.advance 9 11 t80752)
theorem t45100_ok : checkTreeNode 12 85 10 [1,2,0,7,9,5,0,8,0,4,6] [] [] t45100 = true := by
  dsimp only [t45100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80752_ok]
  decide +kernel
def t45099 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e3148),(714,p 0x992941120e61a3148)] [])
theorem t45099_ok : checkTreeNode 12 85 10 [1,2,9,7,0,5,0,8,0,4,6] [] [] t45099 = true := by
  decide +kernel
def t45098 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t45098_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,8,0,4,6] [9] [] t45098 = true := by
  decide +kernel
def t45097 : CertTree := (.conflictDup 5 7 8 10)
theorem t45097_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,8,0,9,4,6] [] [] t45097 = true := by
  decide +kernel
def t45096 : CertTree := (.advance 9 11 t80751)
theorem t45096_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,8,9,0,4,6] [] [] t45096 = true := by
  dsimp only [t45096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80751_ok]
  decide +kernel
def t45095 : CertTree := (.advance 9 11 t80750)
theorem t45095_ok : checkTreeNode 12 85 10 [1,2,0,7,9,5,8,0,0,4,6] [] [] t45095 = true := by
  dsimp only [t45095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80750_ok]
  decide +kernel
def t45094 : CertTree := (.dual 10003 [(93,p 0xbae4a0e2506223148),(1388,p 0xba6420e21061e3148),(834,p 0x2e9908388418394a),(278,p 0x264210)] [])
theorem t45094_ok : checkTreeNode 12 85 10 [1,2,9,7,0,5,8,0,0,4,6] [] [] t45094 = true := by
  decide +kernel
def t45093 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t45093_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,8,0,0,4,6] [9] [] t45093 = true := by
  decide +kernel
def t45092 : CertTree := (.conflictDup 4 6 8 10)
theorem t45092_ok : checkTreeNode 12 85 10 [1,2,0,7,8,5,0,0,9,4,6] [] [] t45092 = true := by
  decide +kernel
def t45091 : CertTree := (.advance 9 11 t80749)
theorem t45091_ok : checkTreeNode 12 85 10 [1,2,0,7,8,5,0,9,0,4,6] [] [] t45091 = true := by
  dsimp only [t45091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80749_ok]
  decide +kernel
def t45090 : CertTree := (.advance 9 11 t80748)
theorem t45090_ok : checkTreeNode 12 85 10 [1,2,0,7,8,5,9,0,0,4,6] [] [] t45090 = true := by
  dsimp only [t45090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80748_ok]
  decide +kernel
def t45089 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t45089_ok : checkTreeNode 12 85 10 [1,2,9,7,8,5,0,0,0,4,6] [] [] t45089 = true := by
  decide +kernel
def t45088 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t45088_ok : checkTreeNode 12 85 10 [1,2,0,7,8,5,0,0,0,4,6] [9] [] t45088 = true := by
  decide +kernel
def t22892 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34d1c318818c2)] [])
theorem t22892_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,8,7,4,6] [] [] t22892 = true := by
  decide +kernel
def t22891 : CertTree := (.branch false t45158 [(2,t45159),(3,t45160),(4,t45161),(7,t45162)])
theorem t22891_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,8,0,7,4,6] [] [] t22891 = true := by
  dsimp only [t22891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45158_ok,t45159_ok,t45160_ok,t45161_ok,t45162_ok]
  decide +kernel
def t22890 : CertTree := (.dual 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] [])
theorem t22890_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,0,0,7,4,6] [] [] t22890 = true := by
  decide +kernel
def t22889 : CertTree := (.branch false t45153 [(2,t45154),(4,t45155),(6,t45156),(7,t45157)])
theorem t22889_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,0,0,7,4,6] [] [] t22889 = true := by
  dsimp only [t22889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45153_ok,t45154_ok,t45155_ok,t45156_ok,t45157_ok]
  decide +kernel
def t22888 : CertTree := (.conflictDup 1 3 9 11)
theorem t22888_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,0,0,7,4,6] [] [] t22888 = true := by
  decide +kernel
def t22887 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t22887_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,0,7,4,6] [8] [] t22887 = true := by
  decide +kernel
def t22886 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34d1c318818c2)] [])
theorem t22886_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,7,8,4,6] [] [] t22886 = true := by
  decide +kernel
def t22885 : CertTree := (.branch false t45148 [(2,t45149),(3,t45150),(4,t45151),(8,t45152)])
theorem t22885_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,8,7,0,4,6] [] [] t22885 = true := by
  dsimp only [t22885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45148_ok,t45149_ok,t45150_ok,t45151_ok,t45152_ok]
  decide +kernel
def t22884 : CertTree := (.branch false t45143 [(2,t45144),(3,t45145),(6,t45146),(8,t45147)])
theorem t22884_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,0,7,0,4,6] [] [] t22884 = true := by
  dsimp only [t22884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45143_ok,t45144_ok,t45145_ok,t45146_ok,t45147_ok]
  decide +kernel
def t22883 : CertTree := (.branch false t45138 [(2,t45139),(4,t45140),(6,t45141),(8,t45142)])
theorem t22883_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,0,7,0,4,6] [] [] t22883 = true := by
  dsimp only [t22883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45138_ok,t45139_ok,t45140_ok,t45141_ok,t45142_ok]
  decide +kernel
def t22882 : CertTree := (.conflictDup 1 3 9 11)
theorem t22882_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,0,7,0,4,6] [] [] t22882 = true := by
  decide +kernel
def t22881 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t22881_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,7,0,4,6] [8] [] t22881 = true := by
  decide +kernel
def t22880 : CertTree := (.conflictDup 5 7 8 10)
theorem t22880_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,7,0,8,4,6] [] [] t22880 = true := by
  decide +kernel
def t22879 : CertTree := (.branch false t45133 [(2,t45134),(3,t45135),(4,t45136),(8,t45137)])
theorem t22879_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,7,8,0,4,6] [] [] t22879 = true := by
  dsimp only [t22879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45133_ok,t45134_ok,t45135_ok,t45136_ok,t45137_ok]
  decide +kernel
def t22878 : CertTree := (.branch false t45128 [(2,t45129),(3,t45130),(7,t45131),(8,t45132)])
theorem t22878_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,7,0,0,4,6] [] [] t22878 = true := by
  dsimp only [t22878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45128_ok,t45129_ok,t45130_ok,t45131_ok,t45132_ok]
  decide +kernel
def t22877 : CertTree := (.branch false t45123 [(2,t45124),(4,t45125),(7,t45126),(8,t45127)])
theorem t22877_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,7,0,0,4,6] [] [] t22877 = true := by
  dsimp only [t22877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45123_ok,t45124_ok,t45125_ok,t45126_ok,t45127_ok]
  decide +kernel
def t22876 : CertTree := (.conflictDup 1 3 9 11)
theorem t22876_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,7,0,0,4,6] [] [] t22876 = true := by
  decide +kernel
def t22875 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t22875_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,7,0,0,4,6] [8] [] t22875 = true := by
  decide +kernel
def t22874 : CertTree := (.conflictDup 4 6 8 10)
theorem t22874_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,0,8,4,6] [] [] t22874 = true := by
  decide +kernel
def t22873 : CertTree := (.branch false t45118 [(2,t45119),(3,t45120),(6,t45121),(8,t45122)])
theorem t22873_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,8,0,4,6] [] [] t22873 = true := by
  dsimp only [t22873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45118_ok,t45119_ok,t45120_ok,t45121_ok,t45122_ok]
  decide +kernel
def t22872 : CertTree := (.branch false t45113 [(2,t45114),(3,t45115),(7,t45116),(8,t45117)])
theorem t22872_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,8,0,0,4,6] [] [] t22872 = true := by
  dsimp only [t22872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45113_ok,t45114_ok,t45115_ok,t45116_ok,t45117_ok]
  decide +kernel
def t22871 : CertTree := (.branch false t45108 [(2,t45109),(6,t45110),(7,t45111),(8,t45112)])
theorem t22871_ok : checkTreeNode 12 85 9 [1,2,0,8,7,5,0,0,0,4,6] [] [] t22871 = true := by
  dsimp only [t22871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45108_ok,t45109_ok,t45110_ok,t45111_ok,t45112_ok]
  decide +kernel
def t22870 : CertTree := (.conflictDup 1 3 9 11)
theorem t22870_ok : checkTreeNode 12 85 9 [1,2,8,0,7,5,0,0,0,4,6] [] [] t22870 = true := by
  decide +kernel
def t22869 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t22869_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,0,0,4,6] [8] [] t22869 = true := by
  decide +kernel
def t22868 : CertTree := (.branch false t45103 [(2,t45104),(4,t45105),(6,t45106),(7,t45107)])
theorem t22868_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,0,0,8,4,6] [] [] t22868 = true := by
  dsimp only [t22868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45103_ok,t45104_ok,t45105_ok,t45106_ok,t45107_ok]
  decide +kernel
def t22867 : CertTree := (.branch false t45098 [(2,t45099),(4,t45100),(6,t45101),(8,t45102)])
theorem t22867_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,0,8,0,4,6] [] [] t22867 = true := by
  dsimp only [t22867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45098_ok,t45099_ok,t45100_ok,t45101_ok,t45102_ok]
  decide +kernel
def t22866 : CertTree := (.branch false t45093 [(2,t45094),(4,t45095),(7,t45096),(8,t45097)])
theorem t22866_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,8,0,0,4,6] [] [] t22866 = true := by
  dsimp only [t22866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45093_ok,t45094_ok,t45095_ok,t45096_ok,t45097_ok]
  decide +kernel
def t22865 : CertTree := (.branch false t45088 [(2,t45089),(6,t45090),(7,t45091),(8,t45092)])
theorem t22865_ok : checkTreeNode 12 85 9 [1,2,0,7,8,5,0,0,0,4,6] [] [] t22865 = true := by
  dsimp only [t22865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45088_ok,t45089_ok,t45090_ok,t45091_ok,t45092_ok]
  decide +kernel
def t22864 : CertTree := (.conflictDup 1 3 9 11)
theorem t22864_ok : checkTreeNode 12 85 9 [1,2,8,7,0,5,0,0,0,4,6] [] [] t22864 = true := by
  decide +kernel
def t22863 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t22863_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,0,0,0,4,6] [8] [] t22863 = true := by
  decide +kernel
def t11091 : CertTree := (.branch false t22887 [(2,t22888),(3,t22889),(4,t22890),(6,t22891),(7,t22892)])
theorem t11091_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,0,7,4,6] [] [] t11091 = true := by
  dsimp only [t11091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22887_ok,t22888_ok,t22889_ok,t22890_ok,t22891_ok,t22892_ok]
  decide +kernel
def t11090 : CertTree := (.branch false t22881 [(2,t22882),(3,t22883),(4,t22884),(6,t22885),(8,t22886)])
theorem t11090_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,7,0,4,6] [] [] t11090 = true := by
  dsimp only [t11090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22881_ok,t22882_ok,t22883_ok,t22884_ok,t22885_ok,t22886_ok]
  decide +kernel
def t11089 : CertTree := (.branch false t22875 [(2,t22876),(3,t22877),(4,t22878),(7,t22879),(8,t22880)])
theorem t11089_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,7,0,0,4,6] [] [] t11089 = true := by
  dsimp only [t11089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22875_ok,t22876_ok,t22877_ok,t22878_ok,t22879_ok,t22880_ok]
  decide +kernel
def t11088 : CertTree := (.branch false t22869 [(2,t22870),(3,t22871),(6,t22872),(7,t22873),(8,t22874)])
theorem t11088_ok : checkTreeNode 12 85 8 [1,2,0,0,7,5,0,0,0,4,6] [] [] t11088 = true := by
  dsimp only [t11088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22869_ok,t22870_ok,t22871_ok,t22872_ok,t22873_ok,t22874_ok]
  decide +kernel
def t11087 : CertTree := (.branch false t22863 [(2,t22864),(4,t22865),(6,t22866),(7,t22867),(8,t22868)])
theorem t11087_ok : checkTreeNode 12 85 8 [1,2,0,7,0,5,0,0,0,4,6] [] [] t11087 = true := by
  dsimp only [t11087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22863_ok,t22864_ok,t22865_ok,t22866_ok,t22867_ok,t22868_ok]
  decide +kernel
def t11086 : CertTree := (.conflictDup 0 3 9 11)
theorem t11086_ok : checkTreeNode 12 85 8 [1,2,7,0,0,5,0,0,0,4,6] [] [] t11086 = true := by
  decide +kernel
def t11085 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t11085_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,0,0,4,6] [7] [] t11085 = true := by
  decide +kernel
def t4517 : CertTree := (.dual 10002 [(1429,p 0xb96b51744841c79a58841842082102),(2857,p 0xb96b51544841c7962108)] [])
theorem t4517_ok : checkTreeNode 12 85 7 [1,2,6,0,0,0,5,0,0,4,0] [] [] t4517 = true := by
  decide +kernel
def t4516 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f34518828c2),(1,p 0x172d6a2eb9283913cd2c418820c2),(2,p 0x172d6a2eb9083913cd24418820c2),(3,p 0x172d6a2e890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t4516_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,5,0,0,4,0] [6] [] t4516 = true := by
  decide +kernel
def t4515 : CertTree := (.branch false t11085 [(2,t11086),(3,t11087),(4,t11088),(6,t11089),(7,t11090),(8,t11091)])
theorem t4515_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,0,0,0,4,6] [] [] t4515 = true := by
  dsimp only [t4515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11085_ok,t11086_ok,t11087_ok,t11088_ok,t11089_ok,t11090_ok,t11091_ok]
  decide +kernel
end Pure12L85
