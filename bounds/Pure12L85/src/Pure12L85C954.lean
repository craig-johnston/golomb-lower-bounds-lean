import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206613 : CertTree := (.conflictDup 5 7 7 11)
theorem t206613_ok : checkTreeNode 12 85 15 [1,6,0,12,4,14,9,10,8,3,2] [] [] t206613 = true := by
  decide +kernel
def t206612 : CertTree := (.conflictDup 0 3 7 10)
theorem t206612_ok : checkTreeNode 12 85 15 [1,6,14,12,4,0,9,10,8,3,2] [] [] t206612 = true := by
  decide +kernel
def t206611 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206611_ok : checkTreeNode 12 85 15 [1,6,0,12,4,0,9,10,8,3,2] [14] [] t206611 = true := by
  decide +kernel
def t206610 : CertTree := (.conflictDup 5 7 7 10)
theorem t206610_ok : checkTreeNode 12 85 15 [1,6,10,0,4,14,9,12,8,3,2] [] [] t206610 = true := by
  decide +kernel
def t206609 : CertTree := (.conflictDup 1 5 6 11)
theorem t206609_ok : checkTreeNode 12 85 15 [1,6,10,14,4,0,9,12,8,3,2] [] [] t206609 = true := by
  decide +kernel
def t206608 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206608_ok : checkTreeNode 12 85 15 [1,6,10,0,4,0,9,12,8,3,2] [14] [] t206608 = true := by
  decide +kernel
def t197624 : CertTree := (.conflictDup 3 5 6 8)
theorem t197624_ok : checkTreeNode 12 85 14 [1,6,0,8,13,4,11,10,9,3,2] [] [] t197624 = true := by
  decide +kernel
def t197623 : CertTree := (.conflictDup 1 3 7 9)
theorem t197623_ok : checkTreeNode 12 85 14 [1,6,13,8,0,4,11,10,9,3,2] [] [] t197623 = true := by
  decide +kernel
def t197622 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197622_ok : checkTreeNode 12 85 14 [1,6,0,8,0,4,11,10,9,3,2] [13] [] t197622 = true := by
  decide +kernel
def t197403 : CertTree := (.branch false t206611 [(2,t206612),(5,t206613)])
theorem t197403_ok : checkTreeNode 12 85 14 [1,6,0,12,4,0,9,10,8,3,2] [] [] t197403 = true := by
  dsimp only [t197403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206611_ok,t206612_ok,t206613_ok]
  decide +kernel
def t197402 : CertTree := (.branch false t206608 [(3,t206609),(5,t206610)])
theorem t197402_ok : checkTreeNode 12 85 14 [1,6,10,0,4,0,9,12,8,3,2] [] [] t197402 = true := by
  dsimp only [t197402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206608_ok,t206609_ok,t206610_ok]
  decide +kernel
def t197401 : CertTree := (.conflictDup 4 6 7 9)
theorem t197401_ok : checkTreeNode 12 85 14 [1,6,0,11,4,13,10,8,9,3,2] [] [] t197401 = true := by
  decide +kernel
def t197400 : CertTree := (.conflictDup 0 3 7 10)
theorem t197400_ok : checkTreeNode 12 85 14 [1,6,13,11,4,0,10,8,9,3,2] [] [] t197400 = true := by
  decide +kernel
def t197399 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197399_ok : checkTreeNode 12 85 14 [1,6,0,11,4,0,10,8,9,3,2] [13] [] t197399 = true := by
  decide +kernel
def t178074 : CertTree := (.branch false t197622 [(2,t197623),(4,t197624)])
theorem t178074_ok : checkTreeNode 12 85 13 [1,6,0,8,0,4,11,10,9,3,2] [] [] t178074 = true := by
  dsimp only [t178074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197622_ok,t197623_ok,t197624_ok]
  decide +kernel
def t178073 : CertTree := (.conflictDup 5 7 8 10)
theorem t178073_ok : checkTreeNode 12 85 13 [1,6,0,8,10,4,11,9,12,3,2] [] [] t178073 = true := by
  decide +kernel
def t178072 : CertTree := (.conflictDup 2 4 6 8)
theorem t178072_ok : checkTreeNode 12 85 13 [1,6,12,8,10,4,11,9,0,3,2] [] [] t178072 = true := by
  decide +kernel
def t178071 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178071_ok : checkTreeNode 12 85 13 [1,6,0,8,10,4,11,9,0,3,2] [12] [] t178071 = true := by
  decide +kernel
def t178070 : CertTree := (.conflictDup 0 3 8 11)
theorem t178070_ok : checkTreeNode 12 85 13 [1,6,10,8,11,4,0,9,12,3,2] [] [] t178070 = true := by
  decide +kernel
def t178069 : CertTree := (.conflictDup 0 4 5 8)
theorem t178069_ok : checkTreeNode 12 85 13 [1,6,10,8,11,4,12,9,0,3,2] [] [] t178069 = true := by
  decide +kernel
def t178068 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178068_ok : checkTreeNode 12 85 13 [1,6,10,8,11,4,0,9,0,3,2] [12] [] t178068 = true := by
  decide +kernel
def t178067 : CertTree := (.conflictDup 4 6 8 11)
theorem t178067_ok : checkTreeNode 12 85 13 [1,6,0,8,12,4,9,10,11,3,2] [] [] t178067 = true := by
  decide +kernel
def t178066 : CertTree := (.conflictDup 1 4 7 11)
theorem t178066_ok : checkTreeNode 12 85 13 [1,6,12,8,0,4,9,10,11,3,2] [] [] t178066 = true := by
  decide +kernel
def t178065 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178065_ok : checkTreeNode 12 85 13 [1,6,0,8,0,4,9,10,11,3,2] [12] [] t178065 = true := by
  decide +kernel
def t178064 : CertTree := (.conflictDup 4 7 7 9)
theorem t178064_ok : checkTreeNode 12 85 13 [1,6,0,8,10,4,9,11,12,3,2] [] [] t178064 = true := by
  decide +kernel
def t178063 : CertTree := (.conflictDup 2 4 6 8)
theorem t178063_ok : checkTreeNode 12 85 13 [1,6,12,8,10,4,9,11,0,3,2] [] [] t178063 = true := by
  decide +kernel
def t178062 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178062_ok : checkTreeNode 12 85 13 [1,6,0,8,10,4,9,11,0,3,2] [12] [] t178062 = true := by
  decide +kernel
def t178061 : CertTree := (.conflictDup 2 4 8 11)
theorem t178061_ok : checkTreeNode 12 85 13 [1,6,9,8,0,4,10,11,12,3,2] [] [] t178061 = true := by
  decide +kernel
def t178060 : CertTree := (.conflictDup 0 3 4 6)
theorem t178060_ok : checkTreeNode 12 85 13 [1,6,9,8,12,4,10,11,0,3,2] [] [] t178060 = true := by
  decide +kernel
def t178059 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t178059_ok : checkTreeNode 12 85 13 [1,6,9,8,0,4,10,11,0,3,2] [12] [] t178059 = true := by
  decide +kernel
def t178058 : CertTree := (.conflictDup 2 4 8 11)
theorem t178058_ok : checkTreeNode 12 85 13 [1,6,9,8,10,4,0,11,12,3,2] [] [] t178058 = true := by
  decide +kernel
def t178057 : CertTree := (.conflictDup 1 4 6 8)
theorem t178057_ok : checkTreeNode 12 85 13 [1,6,9,8,10,4,12,11,0,3,2] [] [] t178057 = true := by
  decide +kernel
def t178056 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178056_ok : checkTreeNode 12 85 13 [1,6,9,8,10,4,0,11,0,3,2] [12] [] t178056 = true := by
  decide +kernel
def t178055 : CertTree := (.conflictDup 0 3 8 10)
theorem t178055_ok : checkTreeNode 12 85 13 [1,6,8,11,9,4,0,10,12,3,2] [] [] t178055 = true := by
  decide +kernel
def t178054 : CertTree := (.conflictDup 0 4 5 8)
theorem t178054_ok : checkTreeNode 12 85 13 [1,6,8,11,9,4,12,10,0,3,2] [] [] t178054 = true := by
  decide +kernel
def t178053 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178053_ok : checkTreeNode 12 85 13 [1,6,8,11,9,4,0,10,0,3,2] [12] [] t178053 = true := by
  decide +kernel
def t178052 : CertTree := (.conflictDup 0 3 8 10)
theorem t178052_ok : checkTreeNode 12 85 13 [1,6,8,10,9,4,0,11,12,3,2] [] [] t178052 = true := by
  decide +kernel
def t178051 : CertTree := (.conflictDup 3 6 6 8)
theorem t178051_ok : checkTreeNode 12 85 13 [1,6,8,10,9,4,12,11,0,3,2] [] [] t178051 = true := by
  decide +kernel
def t178050 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178050_ok : checkTreeNode 12 85 13 [1,6,8,10,9,4,0,11,0,3,2] [12] [] t178050 = true := by
  decide +kernel
def t177651 : CertTree := (.conflictDup 5 7 7 10)
theorem t177651_ok : checkTreeNode 12 85 13 [1,6,0,0,4,12,9,10,8,3,2] [] [] t177651 = true := by
  decide +kernel
def t177650 : CertTree := (.advance 8 11 t197403)
theorem t177650_ok : checkTreeNode 12 85 13 [1,6,0,12,4,0,9,10,8,3,2] [] [] t177650 = true := by
  dsimp only [t177650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197403_ok]
  decide +kernel
def t177649 : CertTree := (.conflictDup 1 3 7 9)
theorem t177649_ok : checkTreeNode 12 85 13 [1,6,12,0,4,0,9,10,8,3,2] [] [] t177649 = true := by
  decide +kernel
def t177648 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t177648_ok : checkTreeNode 12 85 13 [1,6,0,0,4,0,9,10,8,3,2] [12] [] t177648 = true := by
  decide +kernel
def t177647 : CertTree := (.advance 8 11 t197402)
theorem t177647_ok : checkTreeNode 12 85 13 [1,6,10,0,4,0,9,12,8,3,2] [] [] t177647 = true := by
  dsimp only [t177647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197402_ok]
  decide +kernel
def t177646 : CertTree := (.conflictDup 1 3 4 6)
theorem t177646_ok : checkTreeNode 12 85 13 [1,6,10,0,4,12,9,0,8,3,2] [] [] t177646 = true := by
  decide +kernel
def t177645 : CertTree := (.conflictDup 1 3 3 5)
theorem t177645_ok : checkTreeNode 12 85 13 [1,6,10,12,4,0,9,0,8,3,2] [] [] t177645 = true := by
  decide +kernel
def t177644 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t177644_ok : checkTreeNode 12 85 13 [1,6,10,0,4,0,9,0,8,3,2] [12] [] t177644 = true := by
  decide +kernel
def t177643 : CertTree := (.branch false t197399 [(2,t197400),(5,t197401)])
theorem t177643_ok : checkTreeNode 12 85 13 [1,6,0,11,4,0,10,8,9,3,2] [] [] t177643 = true := by
  dsimp only [t177643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197399_ok,t197400_ok,t197401_ok]
  decide +kernel
def t177642 : CertTree := (.conflictDup 6 8 8 11)
theorem t177642_ok : checkTreeNode 12 85 13 [1,6,0,11,4,10,9,8,12,3,2] [] [] t177642 = true := by
  decide +kernel
def t177641 : CertTree := (.conflictDup 2 5 5 8)
theorem t177641_ok : checkTreeNode 12 85 13 [1,6,12,11,4,10,9,8,0,3,2] [] [] t177641 = true := by
  decide +kernel
def t177640 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177640_ok : checkTreeNode 12 85 13 [1,6,0,11,4,10,9,8,0,3,2] [12] [] t177640 = true := by
  decide +kernel
def t177639 : CertTree := (.conflictDup 6 8 8 11)
theorem t177639_ok : checkTreeNode 12 85 13 [1,6,0,10,4,11,9,8,12,3,2] [] [] t177639 = true := by
  decide +kernel
def t177638 : CertTree := (.conflictDup 1 4 5 8)
theorem t177638_ok : checkTreeNode 12 85 13 [1,6,12,10,4,11,9,8,0,3,2] [] [] t177638 = true := by
  decide +kernel
def t177637 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177637_ok : checkTreeNode 12 85 13 [1,6,0,10,4,11,9,8,0,3,2] [12] [] t177637 = true := by
  decide +kernel
def t177636 : CertTree := (.conflictDup 3 5 8 10)
theorem t177636_ok : checkTreeNode 12 85 13 [1,6,0,11,4,9,10,8,12,3,2] [] [] t177636 = true := by
  decide +kernel
def t177635 : CertTree := (.conflictDup 1 3 6 8)
theorem t177635_ok : checkTreeNode 12 85 13 [1,6,12,11,4,9,10,8,0,3,2] [] [] t177635 = true := by
  decide +kernel
def t177634 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177634_ok : checkTreeNode 12 85 13 [1,6,0,11,4,9,10,8,0,3,2] [12] [] t177634 = true := by
  decide +kernel
def t177633 : CertTree := (.conflictDup 3 6 7 10)
theorem t177633_ok : checkTreeNode 12 85 13 [1,6,0,10,4,9,11,8,12,3,2] [] [] t177633 = true := by
  decide +kernel
def t177632 : CertTree := (.conflictDup 0 3 6 8)
theorem t177632_ok : checkTreeNode 12 85 13 [1,6,12,10,4,9,11,8,0,3,2] [] [] t177632 = true := by
  decide +kernel
def t177631 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177631_ok : checkTreeNode 12 85 13 [1,6,0,10,4,9,11,8,0,3,2] [12] [] t177631 = true := by
  decide +kernel
def t177630 : CertTree := (.conflictDup 1 3 8 11)
theorem t177630_ok : checkTreeNode 12 85 13 [1,6,11,10,4,9,0,8,12,3,2] [] [] t177630 = true := by
  decide +kernel
def t177629 : CertTree := (.conflictDup 2 4 5 7)
theorem t177629_ok : checkTreeNode 12 85 13 [1,6,11,10,4,9,12,8,0,3,2] [] [] t177629 = true := by
  decide +kernel
def t177628 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177628_ok : checkTreeNode 12 85 13 [1,6,11,10,4,9,0,8,0,3,2] [12] [] t177628 = true := by
  decide +kernel
def t177627 : CertTree := (.conflictDup 0 3 8 11)
theorem t177627_ok : checkTreeNode 12 85 13 [1,6,10,0,4,9,11,8,12,3,2] [] [] t177627 = true := by
  decide +kernel
def t177626 : CertTree := (.conflictDup 1 4 5 8)
theorem t177626_ok : checkTreeNode 12 85 13 [1,6,10,12,4,9,11,8,0,3,2] [] [] t177626 = true := by
  decide +kernel
def t177625 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177625_ok : checkTreeNode 12 85 13 [1,6,10,0,4,9,11,8,0,3,2] [12] [] t177625 = true := by
  decide +kernel
def t177624 : CertTree := (.conflictDup 0 3 8 11)
theorem t177624_ok : checkTreeNode 12 85 13 [1,6,10,11,4,9,0,8,12,3,2] [] [] t177624 = true := by
  decide +kernel
def t177623 : CertTree := (.conflictDup 2 4 5 7)
theorem t177623_ok : checkTreeNode 12 85 13 [1,6,10,11,4,9,12,8,0,3,2] [] [] t177623 = true := by
  decide +kernel
def t177622 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177622_ok : checkTreeNode 12 85 13 [1,6,10,11,4,9,0,8,0,3,2] [12] [] t177622 = true := by
  decide +kernel
def t177621 : CertTree := (.conflictDup 4 6 8 11)
theorem t177621_ok : checkTreeNode 12 85 13 [1,6,0,9,4,12,10,8,11,3,2] [] [] t177621 = true := by
  decide +kernel
def t177620 : CertTree := (.conflictDup 0 3 7 9)
theorem t177620_ok : checkTreeNode 12 85 13 [1,6,12,9,4,0,10,8,11,3,2] [] [] t177620 = true := by
  decide +kernel
def t177619 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t177619_ok : checkTreeNode 12 85 13 [1,6,0,9,4,0,10,8,11,3,2] [12] [] t177619 = true := by
  decide +kernel
def t177618 : CertTree := (.conflictDup 4 6 8 10)
theorem t177618_ok : checkTreeNode 12 85 13 [1,6,0,9,4,11,10,8,12,3,2] [] [] t177618 = true := by
  decide +kernel
def t177617 : CertTree := (.conflictDup 1 3 6 8)
theorem t177617_ok : checkTreeNode 12 85 13 [1,6,12,9,4,11,10,8,0,3,2] [] [] t177617 = true := by
  decide +kernel
def t177616 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177616_ok : checkTreeNode 12 85 13 [1,6,0,9,4,11,10,8,0,3,2] [12] [] t177616 = true := by
  decide +kernel
def t177615 : CertTree := (.conflictDup 4 7 7 11)
theorem t177615_ok : checkTreeNode 12 85 13 [1,6,0,9,4,10,11,8,12,3,2] [] [] t177615 = true := by
  decide +kernel
def t177614 : CertTree := (.conflictDup 0 3 6 8)
theorem t177614_ok : checkTreeNode 12 85 13 [1,6,12,9,4,10,11,8,0,3,2] [] [] t177614 = true := by
  decide +kernel
def t177613 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177613_ok : checkTreeNode 12 85 13 [1,6,0,9,4,10,11,8,0,3,2] [12] [] t177613 = true := by
  decide +kernel
def t177612 : CertTree := (.conflictDup 1 3 8 11)
theorem t177612_ok : checkTreeNode 12 85 13 [1,6,11,9,4,10,0,8,12,3,2] [] [] t177612 = true := by
  decide +kernel
def t177611 : CertTree := (.conflictDup 2 4 6 8)
theorem t177611_ok : checkTreeNode 12 85 13 [1,6,11,9,4,10,12,8,0,3,2] [] [] t177611 = true := by
  decide +kernel
def t177610 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177610_ok : checkTreeNode 12 85 13 [1,6,11,9,4,10,0,8,0,3,2] [12] [] t177610 = true := by
  decide +kernel
def t177609 : CertTree := (.conflictDup 0 3 8 11)
theorem t177609_ok : checkTreeNode 12 85 13 [1,6,10,9,4,11,0,8,12,3,2] [] [] t177609 = true := by
  decide +kernel
def t177608 : CertTree := (.conflictDup 2 5 5 7)
theorem t177608_ok : checkTreeNode 12 85 13 [1,6,10,9,4,11,12,8,0,3,2] [] [] t177608 = true := by
  decide +kernel
def t177607 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177607_ok : checkTreeNode 12 85 13 [1,6,10,9,4,11,0,8,0,3,2] [12] [] t177607 = true := by
  decide +kernel
def t177606 : CertTree := (.conflictDup 1 3 8 10)
theorem t177606_ok : checkTreeNode 12 85 13 [1,6,9,0,4,10,11,8,12,3,2] [] [] t177606 = true := by
  decide +kernel
def t177605 : CertTree := (.conflictDup 2 4 5 7)
theorem t177605_ok : checkTreeNode 12 85 13 [1,6,9,12,4,10,11,8,0,3,2] [] [] t177605 = true := by
  decide +kernel
def t177604 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177604_ok : checkTreeNode 12 85 13 [1,6,9,0,4,10,11,8,0,3,2] [12] [] t177604 = true := by
  decide +kernel
def t145243 : CertTree := (.advance 8 10 t178074)
theorem t145243_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,11,10,9,3,2] [] [] t145243 = true := by
  dsimp only [t145243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178074_ok]
  decide +kernel
def t145242 : CertTree := (.conflictDup 3 5 7 9)
theorem t145242_ok : checkTreeNode 12 85 12 [1,6,0,8,11,4,0,10,9,3,2] [] [] t145242 = true := by
  decide +kernel
def t145241 : CertTree := (.conflictDup 2 4 7 9)
theorem t145241_ok : checkTreeNode 12 85 12 [1,6,11,8,0,4,0,10,9,3,2] [] [] t145241 = true := by
  decide +kernel
def t145240 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145240_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,0,10,9,3,2] [11] [] t145240 = true := by
  decide +kernel
def t145239 : CertTree := (.conflictDup 0 4 7 11)
theorem t145239_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,0,11,9,3,2] [] [] t145239 = true := by
  decide +kernel
def t145238 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t145238_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,11,0,9,3,2] [] [] t145238 = true := by
  decide +kernel
def t145237 : CertTree := (.dual 10001 [(1667,p 0xb9e39cc),(3333,p 0x89e39cc)] [])
theorem t145237_ok : checkTreeNode 12 85 12 [1,6,10,8,11,4,0,0,9,3,2] [] [] t145237 = true := by
  decide +kernel
def t145236 : CertTree := (.dual 48 [(2,p 0x2eb9273111ca40c51852882942),(1,p 0xba641cc3c62902946),(2,p 0x5d120e61e3148),(3,p 0x4511ce61a2948),(1,p 0x44739c294a)] [])
theorem t145236_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,0,0,9,3,2] [11] [] t145236 = true := by
  decide +kernel
def t145235 : CertTree := (.conflictDup 5 7 8 11)
theorem t145235_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,11,9,10,3,2] [] [] t145235 = true := by
  decide +kernel
def t145234 : CertTree := (.conflictDup 4 6 8 11)
theorem t145234_ok : checkTreeNode 12 85 12 [1,6,0,8,11,4,0,9,10,3,2] [] [] t145234 = true := by
  decide +kernel
def t145233 : CertTree := (.conflictDup 2 4 7 9)
theorem t145233_ok : checkTreeNode 12 85 12 [1,6,11,8,0,4,0,9,10,3,2] [] [] t145233 = true := by
  decide +kernel
def t145232 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145232_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,0,9,10,3,2] [11] [] t145232 = true := by
  decide +kernel
def t145231 : CertTree := (.conflictDup 5 7 8 10)
theorem t145231_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,10,9,11,3,2] [] [] t145231 = true := by
  decide +kernel
def t145230 : CertTree := (.conflictDup 3 5 6 8)
theorem t145230_ok : checkTreeNode 12 85 12 [1,6,0,8,11,4,10,9,0,3,2] [] [] t145230 = true := by
  decide +kernel
def t145229 : CertTree := (.conflictDup 2 4 6 8)
theorem t145229_ok : checkTreeNode 12 85 12 [1,6,11,8,0,4,10,9,0,3,2] [] [] t145229 = true := by
  decide +kernel
def t145228 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145228_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,10,9,0,3,2] [11] [] t145228 = true := by
  decide +kernel
def t145227 : CertTree := (.conflictDup 4 6 8 10)
theorem t145227_ok : checkTreeNode 12 85 12 [1,6,0,8,10,4,0,9,11,3,2] [] [] t145227 = true := by
  decide +kernel
def t145226 : CertTree := (.branch false t178071 [(2,t178072),(8,t178073)])
theorem t145226_ok : checkTreeNode 12 85 12 [1,6,0,8,10,4,11,9,0,3,2] [] [] t145226 = true := by
  dsimp only [t145226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178071_ok,t178072_ok,t178073_ok]
  decide +kernel
def t145225 : CertTree := (.conflictDup 0 3 3 5)
theorem t145225_ok : checkTreeNode 12 85 12 [1,6,11,8,10,4,0,9,0,3,2] [] [] t145225 = true := by
  decide +kernel
def t145224 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t145224_ok : checkTreeNode 12 85 12 [1,6,0,8,10,4,0,9,0,3,2] [11] [] t145224 = true := by
  decide +kernel
def t145223 : CertTree := (.conflictDup 1 3 8 11)
theorem t145223_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,0,9,11,3,2] [] [] t145223 = true := by
  decide +kernel
def t145222 : CertTree := (.conflictDup 1 4 5 8)
theorem t145222_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,11,9,0,3,2] [] [] t145222 = true := by
  decide +kernel
def t145221 : CertTree := (.branch false t178068 [(6,t178069),(8,t178070)])
theorem t145221_ok : checkTreeNode 12 85 12 [1,6,10,8,11,4,0,9,0,3,2] [] [] t145221 = true := by
  dsimp only [t145221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178068_ok,t178069_ok,t178070_ok]
  decide +kernel
def t145220 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145220_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,0,9,0,3,2] [11] [] t145220 = true := by
  decide +kernel
def t145219 : CertTree := (.branch false t178065 [(2,t178066),(4,t178067)])
theorem t145219_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,9,10,11,3,2] [] [] t145219 = true := by
  dsimp only [t145219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178065_ok,t178066_ok,t178067_ok]
  decide +kernel
def t145218 : CertTree := (.conflictDup 3 5 6 8)
theorem t145218_ok : checkTreeNode 12 85 12 [1,6,0,8,11,4,9,10,0,3,2] [] [] t145218 = true := by
  decide +kernel
def t145217 : CertTree := (.conflictDup 2 4 6 8)
theorem t145217_ok : checkTreeNode 12 85 12 [1,6,11,8,0,4,9,10,0,3,2] [] [] t145217 = true := by
  decide +kernel
def t145216 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145216_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,9,10,0,3,2] [11] [] t145216 = true := by
  decide +kernel
def t145215 : CertTree := (.conflictDup 4 6 8 10)
theorem t145215_ok : checkTreeNode 12 85 12 [1,6,0,8,10,4,9,0,11,3,2] [] [] t145215 = true := by
  decide +kernel
def t145214 : CertTree := (.branch false t178062 [(2,t178063),(8,t178064)])
theorem t145214_ok : checkTreeNode 12 85 12 [1,6,0,8,10,4,9,11,0,3,2] [] [] t145214 = true := by
  dsimp only [t145214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178062_ok,t178063_ok,t178064_ok]
  decide +kernel
def t145213 : CertTree := (.conflictDup 0 3 3 5)
theorem t145213_ok : checkTreeNode 12 85 12 [1,6,11,8,10,4,9,0,0,3,2] [] [] t145213 = true := by
  decide +kernel
def t145212 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t145212_ok : checkTreeNode 12 85 12 [1,6,0,8,10,4,9,0,0,3,2] [11] [] t145212 = true := by
  decide +kernel
def t145211 : CertTree := (.conflictDup 1 3 8 11)
theorem t145211_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,9,0,11,3,2] [] [] t145211 = true := by
  decide +kernel
def t145210 : CertTree := (.conflictDup 1 4 5 8)
theorem t145210_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,9,11,0,3,2] [] [] t145210 = true := by
  decide +kernel
def t145209 : CertTree := (.conflictDup 1 4 4 7)
theorem t145209_ok : checkTreeNode 12 85 12 [1,6,10,8,11,4,9,0,0,3,2] [] [] t145209 = true := by
  decide +kernel
def t145208 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t145208_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,9,0,0,3,2] [11] [] t145208 = true := by
  decide +kernel
def t145207 : CertTree := (.conflictDup 3 6 7 9)
theorem t145207_ok : checkTreeNode 12 85 12 [1,6,0,8,9,4,0,10,11,3,2] [] [] t145207 = true := by
  decide +kernel
def t145206 : CertTree := (.conflictDup 3 6 6 8)
theorem t145206_ok : checkTreeNode 12 85 12 [1,6,0,8,9,4,11,10,0,3,2] [] [] t145206 = true := by
  decide +kernel
def t145205 : CertTree := (.conflictDup 1 3 3 5)
theorem t145205_ok : checkTreeNode 12 85 12 [1,6,11,8,9,4,0,10,0,3,2] [] [] t145205 = true := by
  decide +kernel
def t145204 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t145204_ok : checkTreeNode 12 85 12 [1,6,0,8,9,4,0,10,0,3,2] [11] [] t145204 = true := by
  decide +kernel
def t145203 : CertTree := (.conflictDup 5 7 8 10)
theorem t145203_ok : checkTreeNode 12 85 12 [1,6,0,8,9,4,10,0,11,3,2] [] [] t145203 = true := by
  decide +kernel
def t145202 : CertTree := (.conflictDup 3 6 6 8)
theorem t145202_ok : checkTreeNode 12 85 12 [1,6,0,8,9,4,10,11,0,3,2] [] [] t145202 = true := by
  decide +kernel
def t145201 : CertTree := (.conflictDup 1 3 3 5)
theorem t145201_ok : checkTreeNode 12 85 12 [1,6,11,8,9,4,10,0,0,3,2] [] [] t145201 = true := by
  decide +kernel
def t145200 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t145200_ok : checkTreeNode 12 85 12 [1,6,0,8,9,4,10,0,0,3,2] [11] [] t145200 = true := by
  decide +kernel
def t145199 : CertTree := (.conflictDup 0 3 8 11)
theorem t145199_ok : checkTreeNode 12 85 12 [1,6,9,8,0,4,0,10,11,3,2] [] [] t145199 = true := by
  decide +kernel
def t145198 : CertTree := (.conflictDup 1 3 5 7)
theorem t145198_ok : checkTreeNode 12 85 12 [1,6,9,8,0,4,11,10,0,3,2] [] [] t145198 = true := by
  decide +kernel
def t145197 : CertTree := (.conflictDup 1 3 4 6)
theorem t145197_ok : checkTreeNode 12 85 12 [1,6,9,8,11,4,0,10,0,3,2] [] [] t145197 = true := by
  decide +kernel
def t145196 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145196_ok : checkTreeNode 12 85 12 [1,6,9,8,0,4,0,10,0,3,2] [11] [] t145196 = true := by
  decide +kernel
def t145195 : CertTree := (.conflictDup 0 3 8 11)
theorem t145195_ok : checkTreeNode 12 85 12 [1,6,9,8,0,4,10,0,11,3,2] [] [] t145195 = true := by
  decide +kernel
def t145194 : CertTree := (.branch false t178059 [(4,t178060),(8,t178061)])
theorem t145194_ok : checkTreeNode 12 85 12 [1,6,9,8,0,4,10,11,0,3,2] [] [] t145194 = true := by
  dsimp only [t145194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178059_ok,t178060_ok,t178061_ok]
  decide +kernel
def t145193 : CertTree := (.conflictDup 1 3 4 6)
theorem t145193_ok : checkTreeNode 12 85 12 [1,6,9,8,11,4,10,0,0,3,2] [] [] t145193 = true := by
  decide +kernel
def t145192 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t145192_ok : checkTreeNode 12 85 12 [1,6,9,8,0,4,10,0,0,3,2] [11] [] t145192 = true := by
  decide +kernel
def t145191 : CertTree := (.conflictDup 0 3 8 11)
theorem t145191_ok : checkTreeNode 12 85 12 [1,6,9,8,10,4,0,0,11,3,2] [] [] t145191 = true := by
  decide +kernel
def t145190 : CertTree := (.branch false t178056 [(6,t178057),(8,t178058)])
theorem t145190_ok : checkTreeNode 12 85 12 [1,6,9,8,10,4,0,11,0,3,2] [] [] t145190 = true := by
  dsimp only [t145190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178056_ok,t178057_ok,t178058_ok]
  decide +kernel
def t145189 : CertTree := (.conflictDup 1 3 5 7)
theorem t145189_ok : checkTreeNode 12 85 12 [1,6,9,8,10,4,11,0,0,3,2] [] [] t145189 = true := by
  decide +kernel
def t145188 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t145188_ok : checkTreeNode 12 85 12 [1,6,9,8,10,4,0,0,0,3,2] [11] [] t145188 = true := by
  decide +kernel
def t145187 : CertTree := (.conflictDup 1 3 8 10)
theorem t145187_ok : checkTreeNode 12 85 12 [1,6,8,10,0,4,0,9,11,3,2] [] [] t145187 = true := by
  decide +kernel
def t145186 : CertTree := (.conflictDup 1 4 5 8)
theorem t145186_ok : checkTreeNode 12 85 12 [1,6,8,10,0,4,11,9,0,3,2] [] [] t145186 = true := by
  decide +kernel
def t145185 : CertTree := (.conflictDup 0 3 4 6)
theorem t145185_ok : checkTreeNode 12 85 12 [1,6,8,10,11,4,0,9,0,3,2] [] [] t145185 = true := by
  decide +kernel
def t145184 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145184_ok : checkTreeNode 12 85 12 [1,6,8,10,0,4,0,9,0,3,2] [11] [] t145184 = true := by
  decide +kernel
def t145183 : CertTree := (.conflictDup 1 3 8 10)
theorem t145183_ok : checkTreeNode 12 85 12 [1,6,8,0,0,4,9,10,11,3,2] [] [] t145183 = true := by
  decide +kernel
def t145182 : CertTree := (.conflictDup 0 3 4 6)
theorem t145182_ok : checkTreeNode 12 85 12 [1,6,8,0,11,4,9,10,0,3,2] [] [] t145182 = true := by
  decide +kernel
def t145181 : CertTree := (.conflictDup 2 4 6 8)
theorem t145181_ok : checkTreeNode 12 85 12 [1,6,8,11,0,4,9,10,0,3,2] [] [] t145181 = true := by
  decide +kernel
def t145180 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t145180_ok : checkTreeNode 12 85 12 [1,6,8,0,0,4,9,10,0,3,2] [11] [] t145180 = true := by
  decide +kernel
def t145179 : CertTree := (.conflictDup 1 3 8 10)
theorem t145179_ok : checkTreeNode 12 85 12 [1,6,8,10,0,4,9,0,11,3,2] [] [] t145179 = true := by
  decide +kernel
def t145178 : CertTree := (.conflictDup 1 4 5 8)
theorem t145178_ok : checkTreeNode 12 85 12 [1,6,8,10,0,4,9,11,0,3,2] [] [] t145178 = true := by
  decide +kernel
def t145177 : CertTree := (.conflictDup 1 4 4 7)
theorem t145177_ok : checkTreeNode 12 85 12 [1,6,8,10,11,4,9,0,0,3,2] [] [] t145177 = true := by
  decide +kernel
def t145176 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t145176_ok : checkTreeNode 12 85 12 [1,6,8,10,0,4,9,0,0,3,2] [11] [] t145176 = true := by
  decide +kernel
def t145175 : CertTree := (.conflictDup 1 3 8 10)
theorem t145175_ok : checkTreeNode 12 85 12 [1,6,8,0,9,4,0,10,11,3,2] [] [] t145175 = true := by
  decide +kernel
def t145174 : CertTree := (.conflictDup 0 3 5 7)
theorem t145174_ok : checkTreeNode 12 85 12 [1,6,8,0,9,4,11,10,0,3,2] [] [] t145174 = true := by
  decide +kernel
def t145173 : CertTree := (.branch false t178053 [(6,t178054),(8,t178055)])
theorem t145173_ok : checkTreeNode 12 85 12 [1,6,8,11,9,4,0,10,0,3,2] [] [] t145173 = true := by
  dsimp only [t145173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178053_ok,t178054_ok,t178055_ok]
  decide +kernel
def t145172 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t145172_ok : checkTreeNode 12 85 12 [1,6,8,0,9,4,0,10,0,3,2] [11] [] t145172 = true := by
  decide +kernel
def t145171 : CertTree := (.conflictDup 1 3 8 10)
theorem t145171_ok : checkTreeNode 12 85 12 [1,6,8,10,9,4,0,0,11,3,2] [] [] t145171 = true := by
  decide +kernel
def t145170 : CertTree := (.branch false t178050 [(6,t178051),(8,t178052)])
theorem t145170_ok : checkTreeNode 12 85 12 [1,6,8,10,9,4,0,11,0,3,2] [] [] t145170 = true := by
  dsimp only [t145170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178050_ok,t178051_ok,t178052_ok]
  decide +kernel
def t145169 : CertTree := (.conflictDup 0 3 5 7)
theorem t145169_ok : checkTreeNode 12 85 12 [1,6,8,10,9,4,11,0,0,3,2] [] [] t145169 = true := by
  decide +kernel
def t145168 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t145168_ok : checkTreeNode 12 85 12 [1,6,8,10,9,4,0,0,0,3,2] [11] [] t145168 = true := by
  decide +kernel
def t145167 : CertTree := (.conflictDup 1 3 8 10)
theorem t145167_ok : checkTreeNode 12 85 12 [1,6,8,9,0,4,0,10,11,3,2] [] [] t145167 = true := by
  decide +kernel
def t145166 : CertTree := (.conflictDup 0 3 5 7)
theorem t145166_ok : checkTreeNode 12 85 12 [1,6,8,9,0,4,11,10,0,3,2] [] [] t145166 = true := by
  decide +kernel
def t145165 : CertTree := (.conflictDup 0 3 4 6)
theorem t145165_ok : checkTreeNode 12 85 12 [1,6,8,9,11,4,0,10,0,3,2] [] [] t145165 = true := by
  decide +kernel
def t145164 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145164_ok : checkTreeNode 12 85 12 [1,6,8,9,0,4,0,10,0,3,2] [11] [] t145164 = true := by
  decide +kernel
def t144826 : CertTree := (.branch false t177648 [(2,t177649),(3,t177650),(5,t177651)])
theorem t144826_ok : checkTreeNode 12 85 12 [1,6,0,0,4,0,9,10,8,3,2] [] [] t144826 = true := by
  dsimp only [t144826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177648_ok,t177649_ok,t177650_ok,t177651_ok]
  decide +kernel
def t144825 : CertTree := (.branch false t177644 [(3,t177645),(5,t177646),(7,t177647)])
theorem t144825_ok : checkTreeNode 12 85 12 [1,6,10,0,4,0,9,0,8,3,2] [] [] t144825 = true := by
  dsimp only [t144825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177644_ok,t177645_ok,t177646_ok,t177647_ok]
  decide +kernel
def t144824 : CertTree := (.dual 4 [(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t144824_ok : checkTreeNode 12 85 12 [1,6,0,0,4,11,10,8,9,3,2] [] [] t144824 = true := by
  decide +kernel
def t144823 : CertTree := (.advance 8 10 t177643)
theorem t144823_ok : checkTreeNode 12 85 12 [1,6,0,11,4,0,10,8,9,3,2] [] [] t144823 = true := by
  dsimp only [t144823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177643_ok]
  decide +kernel
def t144822 : CertTree := (.conflictDup 1 3 7 9)
theorem t144822_ok : checkTreeNode 12 85 12 [1,6,11,0,4,0,10,8,9,3,2] [] [] t144822 = true := by
  decide +kernel
def t144821 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t144821_ok : checkTreeNode 12 85 12 [1,6,0,0,4,0,10,8,9,3,2] [11] [] t144821 = true := by
  decide +kernel
def t144820 : CertTree := (.conflictDup 4 6 8 11)
theorem t144820_ok : checkTreeNode 12 85 12 [1,6,0,0,4,11,9,8,10,3,2] [] [] t144820 = true := by
  decide +kernel
def t144819 : CertTree := (.conflictDup 3 5 8 11)
theorem t144819_ok : checkTreeNode 12 85 12 [1,6,0,11,4,0,9,8,10,3,2] [] [] t144819 = true := by
  decide +kernel
def t144818 : CertTree := (.conflictDup 0 3 7 9)
theorem t144818_ok : checkTreeNode 12 85 12 [1,6,11,0,4,0,9,8,10,3,2] [] [] t144818 = true := by
  decide +kernel
def t144817 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t144817_ok : checkTreeNode 12 85 12 [1,6,0,0,4,0,9,8,10,3,2] [11] [] t144817 = true := by
  decide +kernel
def t144816 : CertTree := (.conflictDup 4 6 8 10)
theorem t144816_ok : checkTreeNode 12 85 12 [1,6,0,0,4,10,9,8,11,3,2] [] [] t144816 = true := by
  decide +kernel
def t144815 : CertTree := (.branch false t177640 [(2,t177641),(8,t177642)])
theorem t144815_ok : checkTreeNode 12 85 12 [1,6,0,11,4,10,9,8,0,3,2] [] [] t144815 = true := by
  dsimp only [t144815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177640_ok,t177641_ok,t177642_ok]
  decide +kernel
def t144814 : CertTree := (.conflictDup 1 3 6 8)
theorem t144814_ok : checkTreeNode 12 85 12 [1,6,11,0,4,10,9,8,0,3,2] [] [] t144814 = true := by
  decide +kernel
def t144813 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t144813_ok : checkTreeNode 12 85 12 [1,6,0,0,4,10,9,8,0,3,2] [11] [] t144813 = true := by
  decide +kernel
def t144812 : CertTree := (.conflictDup 3 5 8 10)
theorem t144812_ok : checkTreeNode 12 85 12 [1,6,0,10,4,0,9,8,11,3,2] [] [] t144812 = true := by
  decide +kernel
def t144811 : CertTree := (.branch false t177637 [(2,t177638),(8,t177639)])
theorem t144811_ok : checkTreeNode 12 85 12 [1,6,0,10,4,11,9,8,0,3,2] [] [] t144811 = true := by
  dsimp only [t144811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177637_ok,t177638_ok,t177639_ok]
  decide +kernel
def t144810 : CertTree := (.conflictDup 1 3 6 8)
theorem t144810_ok : checkTreeNode 12 85 12 [1,6,11,10,4,0,9,8,0,3,2] [] [] t144810 = true := by
  decide +kernel
def t144809 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144809_ok : checkTreeNode 12 85 12 [1,6,0,10,4,0,9,8,0,3,2] [11] [] t144809 = true := by
  decide +kernel
def t144808 : CertTree := (.conflictDup 5 7 7 9)
theorem t144808_ok : checkTreeNode 12 85 12 [1,6,0,0,4,9,10,8,11,3,2] [] [] t144808 = true := by
  decide +kernel
def t144807 : CertTree := (.branch false t177634 [(2,t177635),(8,t177636)])
theorem t144807_ok : checkTreeNode 12 85 12 [1,6,0,11,4,9,10,8,0,3,2] [] [] t144807 = true := by
  dsimp only [t144807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177634_ok,t177635_ok,t177636_ok]
  decide +kernel
def t144806 : CertTree := (.conflictDup 0 3 6 8)
theorem t144806_ok : checkTreeNode 12 85 12 [1,6,11,0,4,9,10,8,0,3,2] [] [] t144806 = true := by
  decide +kernel
def t144805 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t144805_ok : checkTreeNode 12 85 12 [1,6,0,0,4,9,10,8,0,3,2] [11] [] t144805 = true := by
  decide +kernel
def t144804 : CertTree := (.conflictDup 3 5 8 10)
theorem t144804_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,0,8,11,3,2] [] [] t144804 = true := by
  decide +kernel
def t144803 : CertTree := (.branch false t177631 [(2,t177632),(8,t177633)])
theorem t144803_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,11,8,0,3,2] [] [] t144803 = true := by
  dsimp only [t144803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177631_ok,t177632_ok,t177633_ok]
  decide +kernel
def t144802 : CertTree := (.branch false t177628 [(6,t177629),(8,t177630)])
theorem t144802_ok : checkTreeNode 12 85 12 [1,6,11,10,4,9,0,8,0,3,2] [] [] t144802 = true := by
  dsimp only [t144802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177628_ok,t177629_ok,t177630_ok]
  decide +kernel
def t144801 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144801_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,0,8,0,3,2] [11] [] t144801 = true := by
  decide +kernel
def t144800 : CertTree := (.conflictDup 1 3 8 11)
theorem t144800_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,0,8,11,3,2] [] [] t144800 = true := by
  decide +kernel
def t144799 : CertTree := (.branch false t177625 [(3,t177626),(8,t177627)])
theorem t144799_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,11,8,0,3,2] [] [] t144799 = true := by
  dsimp only [t144799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177625_ok,t177626_ok,t177627_ok]
  decide +kernel
def t144798 : CertTree := (.branch false t177622 [(6,t177623),(8,t177624)])
theorem t144798_ok : checkTreeNode 12 85 12 [1,6,10,11,4,9,0,8,0,3,2] [] [] t144798 = true := by
  dsimp only [t144798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177622_ok,t177623_ok,t177624_ok]
  decide +kernel
def t144797 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t144797_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,0,8,0,3,2] [11] [] t144797 = true := by
  decide +kernel
def t144796 : CertTree := (.branch false t177619 [(2,t177620),(5,t177621)])
theorem t144796_ok : checkTreeNode 12 85 12 [1,6,0,9,4,0,10,8,11,3,2] [] [] t144796 = true := by
  dsimp only [t144796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177619_ok,t177620_ok,t177621_ok]
  decide +kernel
def t144795 : CertTree := (.branch false t177616 [(2,t177617),(8,t177618)])
theorem t144795_ok : checkTreeNode 12 85 12 [1,6,0,9,4,11,10,8,0,3,2] [] [] t144795 = true := by
  dsimp only [t144795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177616_ok,t177617_ok,t177618_ok]
  decide +kernel
def t144794 : CertTree := (.conflictDup 0 3 6 8)
theorem t144794_ok : checkTreeNode 12 85 12 [1,6,11,9,4,0,10,8,0,3,2] [] [] t144794 = true := by
  decide +kernel
def t144793 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144793_ok : checkTreeNode 12 85 12 [1,6,0,9,4,0,10,8,0,3,2] [11] [] t144793 = true := by
  decide +kernel
def t144792 : CertTree := (.conflictDup 4 6 8 10)
theorem t144792_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,0,8,11,3,2] [] [] t144792 = true := by
  decide +kernel
def t144791 : CertTree := (.branch false t177613 [(2,t177614),(8,t177615)])
theorem t144791_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,11,8,0,3,2] [] [] t144791 = true := by
  dsimp only [t144791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177613_ok,t177614_ok,t177615_ok]
  decide +kernel
def t144790 : CertTree := (.branch false t177610 [(6,t177611),(8,t177612)])
theorem t144790_ok : checkTreeNode 12 85 12 [1,6,11,9,4,10,0,8,0,3,2] [] [] t144790 = true := by
  dsimp only [t144790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177610_ok,t177611_ok,t177612_ok]
  decide +kernel
def t144789 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144789_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,0,8,0,3,2] [11] [] t144789 = true := by
  decide +kernel
def t144788 : CertTree := (.conflictDup 1 3 8 11)
theorem t144788_ok : checkTreeNode 12 85 12 [1,6,10,9,4,0,0,8,11,3,2] [] [] t144788 = true := by
  decide +kernel
def t144787 : CertTree := (.conflictDup 2 4 6 8)
theorem t144787_ok : checkTreeNode 12 85 12 [1,6,10,9,4,0,11,8,0,3,2] [] [] t144787 = true := by
  decide +kernel
def t144786 : CertTree := (.branch false t177607 [(6,t177608),(8,t177609)])
theorem t144786_ok : checkTreeNode 12 85 12 [1,6,10,9,4,11,0,8,0,3,2] [] [] t144786 = true := by
  dsimp only [t144786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177607_ok,t177608_ok,t177609_ok]
  decide +kernel
def t144785 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t144785_ok : checkTreeNode 12 85 12 [1,6,10,9,4,0,0,8,0,3,2] [11] [] t144785 = true := by
  decide +kernel
def t144784 : CertTree := (.conflictDup 0 3 8 11)
theorem t144784_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,10,8,11,3,2] [] [] t144784 = true := by
  decide +kernel
def t144783 : CertTree := (.conflictDup 1 3 4 6)
theorem t144783_ok : checkTreeNode 12 85 12 [1,6,9,0,4,11,10,8,0,3,2] [] [] t144783 = true := by
  decide +kernel
def t144782 : CertTree := (.conflictDup 1 3 3 5)
theorem t144782_ok : checkTreeNode 12 85 12 [1,6,9,11,4,0,10,8,0,3,2] [] [] t144782 = true := by
  decide +kernel
def t144781 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t144781_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,10,8,0,3,2] [11] [] t144781 = true := by
  decide +kernel
def t144780 : CertTree := (.conflictDup 0 3 8 11)
theorem t144780_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,0,8,11,3,2] [] [] t144780 = true := by
  decide +kernel
def t144779 : CertTree := (.branch false t177604 [(3,t177605),(8,t177606)])
theorem t144779_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,11,8,0,3,2] [] [] t144779 = true := by
  dsimp only [t144779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177604_ok,t177605_ok,t177606_ok]
  decide +kernel
def t144778 : CertTree := (.conflictDup 1 3 3 5)
theorem t144778_ok : checkTreeNode 12 85 12 [1,6,9,11,4,10,0,8,0,3,2] [] [] t144778 = true := by
  decide +kernel
def t144777 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t144777_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,0,8,0,3,2] [11] [] t144777 = true := by
  decide +kernel
def t144776 : CertTree := (.conflictDup 0 3 8 11)
theorem t144776_ok : checkTreeNode 12 85 12 [1,6,9,10,4,0,0,8,11,3,2] [] [] t144776 = true := by
  decide +kernel
def t144775 : CertTree := (.conflictDup 2 4 6 8)
theorem t144775_ok : checkTreeNode 12 85 12 [1,6,9,10,4,0,11,8,0,3,2] [] [] t144775 = true := by
  decide +kernel
def t144774 : CertTree := (.conflictDup 1 3 4 6)
theorem t144774_ok : checkTreeNode 12 85 12 [1,6,9,10,4,11,0,8,0,3,2] [] [] t144774 = true := by
  decide +kernel
def t144773 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t144773_ok : checkTreeNode 12 85 12 [1,6,9,10,4,0,0,8,0,3,2] [11] [] t144773 = true := by
  decide +kernel
def t105881 : CertTree := (.branch false t145240 [(2,t145241),(4,t145242),(6,t145243)])
theorem t105881_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,0,10,9,3,2] [] [] t105881 = true := by
  dsimp only [t105881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145240_ok,t145241_ok,t145242_ok,t145243_ok]
  decide +kernel
def t105880 : CertTree := (.conflictDup 5 7 8 11)
theorem t105880_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,10,0,9,3,2] [] [] t105880 = true := by
  decide +kernel
def t105879 : CertTree := (.conflictDup 4 6 8 11)
theorem t105879_ok : checkTreeNode 12 85 11 [1,6,0,8,10,4,0,0,9,3,2] [] [] t105879 = true := by
  decide +kernel
def t105878 : CertTree := (.branch false t145236 [(4,t145237),(6,t145238),(7,t145239)])
theorem t105878_ok : checkTreeNode 12 85 11 [1,6,10,8,0,4,0,0,9,3,2] [] [] t105878 = true := by
  dsimp only [t105878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145236_ok,t145237_ok,t145238_ok,t145239_ok]
  decide +kernel
def t105877 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t105877_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,0,0,9,3,2] [10] [] t105877 = true := by
  decide +kernel
def t105876 : CertTree := (.branch false t145232 [(2,t145233),(4,t145234),(6,t145235)])
theorem t105876_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,0,9,10,3,2] [] [] t105876 = true := by
  dsimp only [t105876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145232_ok,t145233_ok,t145234_ok,t145235_ok]
  decide +kernel
def t105875 : CertTree := (.branch false t145228 [(2,t145229),(4,t145230),(8,t145231)])
theorem t105875_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,10,9,0,3,2] [] [] t105875 = true := by
  dsimp only [t105875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145228_ok,t145229_ok,t145230_ok,t145231_ok]
  decide +kernel
def t105874 : CertTree := (.branch false t145224 [(2,t145225),(6,t145226),(8,t145227)])
theorem t105874_ok : checkTreeNode 12 85 11 [1,6,0,8,10,4,0,9,0,3,2] [] [] t105874 = true := by
  dsimp only [t105874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145224_ok,t145225_ok,t145226_ok,t145227_ok]
  decide +kernel
def t105873 : CertTree := (.branch false t145220 [(4,t145221),(6,t145222),(8,t145223)])
theorem t105873_ok : checkTreeNode 12 85 11 [1,6,10,8,0,4,0,9,0,3,2] [] [] t105873 = true := by
  dsimp only [t105873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145220_ok,t145221_ok,t145222_ok,t145223_ok]
  decide +kernel
def t105872 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105872_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,0,9,0,3,2] [10] [] t105872 = true := by
  decide +kernel
def t105871 : CertTree := (.conflictDup 5 7 8 10)
theorem t105871_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,9,0,10,3,2] [] [] t105871 = true := by
  decide +kernel
def t105870 : CertTree := (.branch false t145216 [(2,t145217),(4,t145218),(8,t145219)])
theorem t105870_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,9,10,0,3,2] [] [] t105870 = true := by
  dsimp only [t105870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145216_ok,t145217_ok,t145218_ok,t145219_ok]
  decide +kernel
def t105869 : CertTree := (.branch false t145212 [(2,t145213),(7,t145214),(8,t145215)])
theorem t105869_ok : checkTreeNode 12 85 11 [1,6,0,8,10,4,9,0,0,3,2] [] [] t105869 = true := by
  dsimp only [t105869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145212_ok,t145213_ok,t145214_ok,t145215_ok]
  decide +kernel
def t105868 : CertTree := (.branch false t145208 [(4,t145209),(7,t145210),(8,t145211)])
theorem t105868_ok : checkTreeNode 12 85 11 [1,6,10,8,0,4,9,0,0,3,2] [] [] t105868 = true := by
  dsimp only [t105868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145208_ok,t145209_ok,t145210_ok,t145211_ok]
  decide +kernel
def t105867 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t105867_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,9,0,0,3,2] [10] [] t105867 = true := by
  decide +kernel
def t105866 : CertTree := (.conflictDup 4 6 8 10)
theorem t105866_ok : checkTreeNode 12 85 11 [1,6,0,8,9,4,0,0,10,3,2] [] [] t105866 = true := by
  decide +kernel
def t105865 : CertTree := (.branch false t145204 [(2,t145205),(6,t145206),(8,t145207)])
theorem t105865_ok : checkTreeNode 12 85 11 [1,6,0,8,9,4,0,10,0,3,2] [] [] t105865 = true := by
  dsimp only [t105865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145204_ok,t145205_ok,t145206_ok,t145207_ok]
  decide +kernel
def t105864 : CertTree := (.branch false t145200 [(2,t145201),(7,t145202),(8,t145203)])
theorem t105864_ok : checkTreeNode 12 85 11 [1,6,0,8,9,4,10,0,0,3,2] [] [] t105864 = true := by
  dsimp only [t105864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145200_ok,t145201_ok,t145202_ok,t145203_ok]
  decide +kernel
def t105863 : CertTree := (.conflictDup 0 3 3 5)
theorem t105863_ok : checkTreeNode 12 85 11 [1,6,10,8,9,4,0,0,0,3,2] [] [] t105863 = true := by
  decide +kernel
def t105862 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t105862_ok : checkTreeNode 12 85 11 [1,6,0,8,9,4,0,0,0,3,2] [10] [] t105862 = true := by
  decide +kernel
def t105861 : CertTree := (.conflictDup 1 3 8 11)
theorem t105861_ok : checkTreeNode 12 85 11 [1,6,9,8,0,4,0,0,10,3,2] [] [] t105861 = true := by
  decide +kernel
def t105860 : CertTree := (.branch false t145196 [(4,t145197),(6,t145198),(8,t145199)])
theorem t105860_ok : checkTreeNode 12 85 11 [1,6,9,8,0,4,0,10,0,3,2] [] [] t105860 = true := by
  dsimp only [t105860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145196_ok,t145197_ok,t145198_ok,t145199_ok]
  decide +kernel
def t105859 : CertTree := (.branch false t145192 [(4,t145193),(7,t145194),(8,t145195)])
theorem t105859_ok : checkTreeNode 12 85 11 [1,6,9,8,0,4,10,0,0,3,2] [] [] t105859 = true := by
  dsimp only [t105859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145192_ok,t145193_ok,t145194_ok,t145195_ok]
  decide +kernel
def t105858 : CertTree := (.branch false t145188 [(6,t145189),(7,t145190),(8,t145191)])
theorem t105858_ok : checkTreeNode 12 85 11 [1,6,9,8,10,4,0,0,0,3,2] [] [] t105858 = true := by
  dsimp only [t105858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145188_ok,t145189_ok,t145190_ok,t145191_ok]
  decide +kernel
def t105857 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t105857_ok : checkTreeNode 12 85 11 [1,6,9,8,0,4,0,0,0,3,2] [10] [] t105857 = true := by
  decide +kernel
def t105856 : CertTree := (.conflictDup 0 3 8 11)
theorem t105856_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,0,9,10,3,2] [] [] t105856 = true := by
  decide +kernel
def t105855 : CertTree := (.conflictDup 1 3 5 7)
theorem t105855_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,10,9,0,3,2] [] [] t105855 = true := by
  decide +kernel
def t105854 : CertTree := (.conflictDup 1 3 4 6)
theorem t105854_ok : checkTreeNode 12 85 11 [1,6,8,0,10,4,0,9,0,3,2] [] [] t105854 = true := by
  decide +kernel
def t105853 : CertTree := (.branch false t145184 [(4,t145185),(6,t145186),(8,t145187)])
theorem t105853_ok : checkTreeNode 12 85 11 [1,6,8,10,0,4,0,9,0,3,2] [] [] t105853 = true := by
  dsimp only [t105853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145184_ok,t145185_ok,t145186_ok,t145187_ok]
  decide +kernel
def t105852 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t105852_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,0,9,0,3,2] [10] [] t105852 = true := by
  decide +kernel
def t105851 : CertTree := (.conflictDup 0 3 8 11)
theorem t105851_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,9,0,10,3,2] [] [] t105851 = true := by
  decide +kernel
def t105850 : CertTree := (.branch false t145180 [(3,t145181),(4,t145182),(8,t145183)])
theorem t105850_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,9,10,0,3,2] [] [] t105850 = true := by
  dsimp only [t105850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145180_ok,t145181_ok,t145182_ok,t145183_ok]
  decide +kernel
def t105849 : CertTree := (.conflictDup 1 3 4 6)
theorem t105849_ok : checkTreeNode 12 85 11 [1,6,8,0,10,4,9,0,0,3,2] [] [] t105849 = true := by
  decide +kernel
def t105848 : CertTree := (.branch false t145176 [(4,t145177),(7,t145178),(8,t145179)])
theorem t105848_ok : checkTreeNode 12 85 11 [1,6,8,10,0,4,9,0,0,3,2] [] [] t105848 = true := by
  dsimp only [t105848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145176_ok,t145177_ok,t145178_ok,t145179_ok]
  decide +kernel
def t105847 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t105847_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,9,0,0,3,2] [10] [] t105847 = true := by
  decide +kernel
def t105846 : CertTree := (.conflictDup 0 3 8 11)
theorem t105846_ok : checkTreeNode 12 85 11 [1,6,8,0,9,4,0,0,10,3,2] [] [] t105846 = true := by
  decide +kernel
def t105845 : CertTree := (.branch false t145172 [(3,t145173),(6,t145174),(8,t145175)])
theorem t105845_ok : checkTreeNode 12 85 11 [1,6,8,0,9,4,0,10,0,3,2] [] [] t105845 = true := by
  dsimp only [t105845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145172_ok,t145173_ok,t145174_ok,t145175_ok]
  decide +kernel
def t105844 : CertTree := (.conflictDup 1 3 5 7)
theorem t105844_ok : checkTreeNode 12 85 11 [1,6,8,0,9,4,10,0,0,3,2] [] [] t105844 = true := by
  decide +kernel
def t105843 : CertTree := (.branch false t145168 [(6,t145169),(7,t145170),(8,t145171)])
theorem t105843_ok : checkTreeNode 12 85 11 [1,6,8,10,9,4,0,0,0,3,2] [] [] t105843 = true := by
  dsimp only [t105843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145168_ok,t145169_ok,t145170_ok,t145171_ok]
  decide +kernel
def t105842 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t105842_ok : checkTreeNode 12 85 11 [1,6,8,0,9,4,0,0,0,3,2] [10] [] t105842 = true := by
  decide +kernel
def t105841 : CertTree := (.conflictDup 0 3 8 11)
theorem t105841_ok : checkTreeNode 12 85 11 [1,6,8,9,0,4,0,0,10,3,2] [] [] t105841 = true := by
  decide +kernel
def t105840 : CertTree := (.branch false t145164 [(4,t145165),(6,t145166),(8,t145167)])
theorem t105840_ok : checkTreeNode 12 85 11 [1,6,8,9,0,4,0,10,0,3,2] [] [] t105840 = true := by
  dsimp only [t105840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145164_ok,t145165_ok,t145166_ok,t145167_ok]
  decide +kernel
def t105839 : CertTree := (.conflictDup 1 3 5 7)
theorem t105839_ok : checkTreeNode 12 85 11 [1,6,8,9,0,4,10,0,0,3,2] [] [] t105839 = true := by
  decide +kernel
def t105838 : CertTree := (.conflictDup 1 3 4 6)
theorem t105838_ok : checkTreeNode 12 85 11 [1,6,8,9,10,4,0,0,0,3,2] [] [] t105838 = true := by
  decide +kernel
def t105837 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t105837_ok : checkTreeNode 12 85 11 [1,6,8,9,0,4,0,0,0,3,2] [10] [] t105837 = true := by
  decide +kernel
def t105591 : CertTree := (.advance 8 10 t144826)
theorem t105591_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,9,10,8,3,2] [] [] t105591 = true := by
  dsimp only [t105591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144826_ok]
  decide +kernel
def t105590 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t105590_ok : checkTreeNode 12 85 11 [1,6,0,0,4,10,9,0,8,3,2] [] [] t105590 = true := by
  decide +kernel
def t105589 : CertTree := (.dual 1 [(1,p 0x10840631818c6)] [])
theorem t105589_ok : checkTreeNode 12 85 11 [1,6,0,10,4,0,9,0,8,3,2] [] [] t105589 = true := by
  decide +kernel
def t105588 : CertTree := (.advance 8 10 t144825)
theorem t105588_ok : checkTreeNode 12 85 11 [1,6,10,0,4,0,9,0,8,3,2] [] [] t105588 = true := by
  dsimp only [t105588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144825_ok]
  decide +kernel
def t105587 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t105587_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,9,0,8,3,2] [10] [] t105587 = true := by
  decide +kernel
def t105586 : CertTree := (.branch false t144821 [(2,t144822),(3,t144823),(5,t144824)])
theorem t105586_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,10,8,9,3,2] [] [] t105586 = true := by
  dsimp only [t105586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144821_ok,t144822_ok,t144823_ok,t144824_ok]
  decide +kernel
def t105585 : CertTree := (.conflictDup 4 6 8 11)
theorem t105585_ok : checkTreeNode 12 85 11 [1,6,0,0,4,10,0,8,9,3,2] [] [] t105585 = true := by
  decide +kernel
def t105584 : CertTree := (.conflictDup 3 5 8 11)
theorem t105584_ok : checkTreeNode 12 85 11 [1,6,0,10,4,0,0,8,9,3,2] [] [] t105584 = true := by
  decide +kernel
def t105583 : CertTree := (.conflictDup 0 3 7 9)
theorem t105583_ok : checkTreeNode 12 85 11 [1,6,10,0,4,0,0,8,9,3,2] [] [] t105583 = true := by
  decide +kernel
def t105582 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t105582_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,0,8,9,3,2] [10] [] t105582 = true := by
  decide +kernel
def t105581 : CertTree := (.branch false t144817 [(2,t144818),(3,t144819),(5,t144820)])
theorem t105581_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,9,8,10,3,2] [] [] t105581 = true := by
  dsimp only [t105581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144817_ok,t144818_ok,t144819_ok,t144820_ok]
  decide +kernel
def t105580 : CertTree := (.branch false t144813 [(2,t144814),(3,t144815),(8,t144816)])
theorem t105580_ok : checkTreeNode 12 85 11 [1,6,0,0,4,10,9,8,0,3,2] [] [] t105580 = true := by
  dsimp only [t105580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144813_ok,t144814_ok,t144815_ok,t144816_ok]
  decide +kernel
def t105579 : CertTree := (.branch false t144809 [(2,t144810),(5,t144811),(8,t144812)])
theorem t105579_ok : checkTreeNode 12 85 11 [1,6,0,10,4,0,9,8,0,3,2] [] [] t105579 = true := by
  dsimp only [t105579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144809_ok,t144810_ok,t144811_ok,t144812_ok]
  decide +kernel
def t105578 : CertTree := (.conflictDup 0 3 6 8)
theorem t105578_ok : checkTreeNode 12 85 11 [1,6,10,0,4,0,9,8,0,3,2] [] [] t105578 = true := by
  decide +kernel
def t105577 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t105577_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,9,8,0,3,2] [10] [] t105577 = true := by
  decide +kernel
def t105576 : CertTree := (.conflictDup 4 6 8 10)
theorem t105576_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,0,8,10,3,2] [] [] t105576 = true := by
  decide +kernel
def t105575 : CertTree := (.branch false t144805 [(2,t144806),(3,t144807),(8,t144808)])
theorem t105575_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,10,8,0,3,2] [] [] t105575 = true := by
  dsimp only [t105575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144805_ok,t144806_ok,t144807_ok,t144808_ok]
  decide +kernel
def t105574 : CertTree := (.branch false t144801 [(2,t144802),(6,t144803),(8,t144804)])
theorem t105574_ok : checkTreeNode 12 85 11 [1,6,0,10,4,9,0,8,0,3,2] [] [] t105574 = true := by
  dsimp only [t105574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144801_ok,t144802_ok,t144803_ok,t144804_ok]
  decide +kernel
def t105573 : CertTree := (.branch false t144797 [(3,t144798),(6,t144799),(8,t144800)])
theorem t105573_ok : checkTreeNode 12 85 11 [1,6,10,0,4,9,0,8,0,3,2] [] [] t105573 = true := by
  dsimp only [t105573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144797_ok,t144798_ok,t144799_ok,t144800_ok]
  decide +kernel
def t105572 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t105572_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,0,8,0,3,2] [10] [] t105572 = true := by
  decide +kernel
def t105571 : CertTree := (.conflictDup 3 5 8 10)
theorem t105571_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,0,8,10,3,2] [] [] t105571 = true := by
  decide +kernel
def t105570 : CertTree := (.branch false t144793 [(2,t144794),(5,t144795),(8,t144796)])
theorem t105570_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,10,8,0,3,2] [] [] t105570 = true := by
  dsimp only [t105570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144793_ok,t144794_ok,t144795_ok,t144796_ok]
  decide +kernel
def t105569 : CertTree := (.branch false t144789 [(2,t144790),(6,t144791),(8,t144792)])
theorem t105569_ok : checkTreeNode 12 85 11 [1,6,0,9,4,10,0,8,0,3,2] [] [] t105569 = true := by
  dsimp only [t105569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144789_ok,t144790_ok,t144791_ok,t144792_ok]
  decide +kernel
def t105568 : CertTree := (.branch false t144785 [(5,t144786),(6,t144787),(8,t144788)])
theorem t105568_ok : checkTreeNode 12 85 11 [1,6,10,9,4,0,0,8,0,3,2] [] [] t105568 = true := by
  dsimp only [t105568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144785_ok,t144786_ok,t144787_ok,t144788_ok]
  decide +kernel
def t105567 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t105567_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,0,8,0,3,2] [10] [] t105567 = true := by
  decide +kernel
def t105566 : CertTree := (.conflictDup 1 3 8 11)
theorem t105566_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,0,8,10,3,2] [] [] t105566 = true := by
  decide +kernel
def t105565 : CertTree := (.branch false t144781 [(3,t144782),(5,t144783),(8,t144784)])
theorem t105565_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,10,8,0,3,2] [] [] t105565 = true := by
  dsimp only [t105565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144781_ok,t144782_ok,t144783_ok,t144784_ok]
  decide +kernel
def t105564 : CertTree := (.branch false t144777 [(3,t144778),(6,t144779),(8,t144780)])
theorem t105564_ok : checkTreeNode 12 85 11 [1,6,9,0,4,10,0,8,0,3,2] [] [] t105564 = true := by
  dsimp only [t105564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144777_ok,t144778_ok,t144779_ok,t144780_ok]
  decide +kernel
def t105563 : CertTree := (.branch false t144773 [(5,t144774),(6,t144775),(8,t144776)])
theorem t105563_ok : checkTreeNode 12 85 11 [1,6,9,10,4,0,0,8,0,3,2] [] [] t105563 = true := by
  dsimp only [t105563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144773_ok,t144774_ok,t144775_ok,t144776_ok]
  decide +kernel
def t105562 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t105562_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,0,8,0,3,2] [10] [] t105562 = true := by
  decide +kernel
def t67991 : CertTree := (.branch false t105877 [(2,t105878),(4,t105879),(6,t105880),(7,t105881)])
theorem t67991_ok : checkTreeNode 12 85 10 [1,6,0,8,0,4,0,0,9,3,2] [] [] t67991 = true := by
  dsimp only [t67991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105877_ok,t105878_ok,t105879_ok,t105880_ok,t105881_ok]
  decide +kernel
def t67990 : CertTree := (.branch false t105872 [(2,t105873),(4,t105874),(6,t105875),(8,t105876)])
theorem t67990_ok : checkTreeNode 12 85 10 [1,6,0,8,0,4,0,9,0,3,2] [] [] t67990 = true := by
  dsimp only [t67990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105872_ok,t105873_ok,t105874_ok,t105875_ok,t105876_ok]
  decide +kernel
def t67989 : CertTree := (.branch false t105867 [(2,t105868),(4,t105869),(7,t105870),(8,t105871)])
theorem t67989_ok : checkTreeNode 12 85 10 [1,6,0,8,0,4,9,0,0,3,2] [] [] t67989 = true := by
  dsimp only [t67989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105867_ok,t105868_ok,t105869_ok,t105870_ok,t105871_ok]
  decide +kernel
def t67988 : CertTree := (.branch false t105862 [(2,t105863),(6,t105864),(7,t105865),(8,t105866)])
theorem t67988_ok : checkTreeNode 12 85 10 [1,6,0,8,9,4,0,0,0,3,2] [] [] t67988 = true := by
  dsimp only [t67988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105862_ok,t105863_ok,t105864_ok,t105865_ok,t105866_ok]
  decide +kernel
def t67987 : CertTree := (.branch false t105857 [(4,t105858),(6,t105859),(7,t105860),(8,t105861)])
theorem t67987_ok : checkTreeNode 12 85 10 [1,6,9,8,0,4,0,0,0,3,2] [] [] t67987 = true := by
  dsimp only [t67987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105857_ok,t105858_ok,t105859_ok,t105860_ok,t105861_ok]
  decide +kernel
def t67986 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t67986_ok : checkTreeNode 12 85 10 [1,6,0,8,0,4,0,0,0,3,2] [9] [] t67986 = true := by
  decide +kernel
def t67985 : CertTree := (.conflictDup 1 3 8 11)
theorem t67985_ok : checkTreeNode 12 85 10 [1,6,8,0,0,4,0,0,9,3,2] [] [] t67985 = true := by
  decide +kernel
def t67984 : CertTree := (.branch false t105852 [(3,t105853),(4,t105854),(6,t105855),(8,t105856)])
theorem t67984_ok : checkTreeNode 12 85 10 [1,6,8,0,0,4,0,9,0,3,2] [] [] t67984 = true := by
  dsimp only [t67984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105852_ok,t105853_ok,t105854_ok,t105855_ok,t105856_ok]
  decide +kernel
def t67983 : CertTree := (.branch false t105847 [(3,t105848),(4,t105849),(7,t105850),(8,t105851)])
theorem t67983_ok : checkTreeNode 12 85 10 [1,6,8,0,0,4,9,0,0,3,2] [] [] t67983 = true := by
  dsimp only [t67983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105847_ok,t105848_ok,t105849_ok,t105850_ok,t105851_ok]
  decide +kernel
def t67982 : CertTree := (.branch false t105842 [(3,t105843),(6,t105844),(7,t105845),(8,t105846)])
theorem t67982_ok : checkTreeNode 12 85 10 [1,6,8,0,9,4,0,0,0,3,2] [] [] t67982 = true := by
  dsimp only [t67982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105842_ok,t105843_ok,t105844_ok,t105845_ok,t105846_ok]
  decide +kernel
def t67981 : CertTree := (.branch false t105837 [(4,t105838),(6,t105839),(7,t105840),(8,t105841)])
theorem t67981_ok : checkTreeNode 12 85 10 [1,6,8,9,0,4,0,0,0,3,2] [] [] t67981 = true := by
  dsimp only [t67981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105837_ok,t105838_ok,t105839_ok,t105840_ok,t105841_ok]
  decide +kernel
def t67980 : CertTree := (.dual 48 [(2,p 0x175d724e62278c41852082902),(1,p 0x175d320e61e68a41842082102),(2,p 0x175d120e61e68841842082102),(3,p 0x174511ce61a2908),(1,p 0x111ce7162108)] [])
theorem t67980_ok : checkTreeNode 12 85 10 [1,6,8,0,0,4,0,0,0,3,2] [9] [] t67980 = true := by
  decide +kernel
def t67689 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t67689_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,0,9,8,3,2] [] [] t67689 = true := by
  decide +kernel
def t67688 : CertTree := (.branch false t105587 [(2,t105588),(3,t105589),(5,t105590),(7,t105591)])
theorem t67688_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,9,0,8,3,2] [] [] t67688 = true := by
  dsimp only [t67688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105587_ok,t105588_ok,t105589_ok,t105590_ok,t105591_ok]
  decide +kernel
def t67687 : CertTree := (.conflictDup 4 6 8 11)
theorem t67687_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,0,0,8,3,2] [] [] t67687 = true := by
  decide +kernel
def t67686 : CertTree := (.conflictDup 3 5 8 11)
theorem t67686_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,0,0,8,3,2] [] [] t67686 = true := by
  decide +kernel
def t67685 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t67685_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,0,0,8,3,2] [] [] t67685 = true := by
  decide +kernel
def t67684 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t67684_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,0,0,8,3,2] [9] [] t67684 = true := by
  decide +kernel
def t67683 : CertTree := (.branch false t105582 [(2,t105583),(3,t105584),(5,t105585),(6,t105586)])
theorem t67683_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,0,8,9,3,2] [] [] t67683 = true := by
  dsimp only [t67683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105582_ok,t105583_ok,t105584_ok,t105585_ok,t105586_ok]
  decide +kernel
def t67682 : CertTree := (.branch false t105577 [(2,t105578),(3,t105579),(5,t105580),(8,t105581)])
theorem t67682_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,9,8,0,3,2] [] [] t67682 = true := by
  dsimp only [t67682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105577_ok,t105578_ok,t105579_ok,t105580_ok,t105581_ok]
  decide +kernel
def t67681 : CertTree := (.branch false t105572 [(2,t105573),(3,t105574),(6,t105575),(8,t105576)])
theorem t67681_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,0,8,0,3,2] [] [] t67681 = true := by
  dsimp only [t67681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105572_ok,t105573_ok,t105574_ok,t105575_ok,t105576_ok]
  decide +kernel
def t67680 : CertTree := (.branch false t105567 [(2,t105568),(5,t105569),(6,t105570),(8,t105571)])
theorem t67680_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,0,8,0,3,2] [] [] t67680 = true := by
  dsimp only [t67680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105567_ok,t105568_ok,t105569_ok,t105570_ok,t105571_ok]
  decide +kernel
def t67679 : CertTree := (.branch false t105562 [(3,t105563),(5,t105564),(6,t105565),(8,t105566)])
theorem t67679_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,0,8,0,3,2] [] [] t67679 = true := by
  dsimp only [t67679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105562_ok,t105563_ok,t105564_ok,t105565_ok,t105566_ok]
  decide +kernel
def t67678 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t67678_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,0,8,0,3,2] [9] [] t67678 = true := by
  decide +kernel
def t36534 : CertTree := (.branch false t67986 [(2,t67987),(4,t67988),(6,t67989),(7,t67990),(8,t67991)])
theorem t36534_ok : checkTreeNode 12 85 9 [1,6,0,8,0,4,0,0,0,3,2] [] [] t36534 = true := by
  dsimp only [t36534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67986_ok,t67987_ok,t67988_ok,t67989_ok,t67990_ok,t67991_ok]
  decide +kernel
def t36533 : CertTree := (.branch false t67980 [(3,t67981),(4,t67982),(6,t67983),(7,t67984),(8,t67985)])
theorem t36533_ok : checkTreeNode 12 85 9 [1,6,8,0,0,4,0,0,0,3,2] [] [] t36533 = true := by
  dsimp only [t36533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67980_ok,t67981_ok,t67982_ok,t67983_ok,t67984_ok,t67985_ok]
  decide +kernel
def t36532 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t36532_ok : checkTreeNode 12 85 9 [1,6,0,0,0,4,0,0,0,3,2] [8] [] t36532 = true := by
  decide +kernel
def t36394 : CertTree := (.branch false t67684 [(2,t67685),(3,t67686),(5,t67687),(6,t67688),(7,t67689)])
theorem t36394_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,0,0,8,3,2] [] [] t36394 = true := by
  dsimp only [t36394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67684_ok,t67685_ok,t67686_ok,t67687_ok,t67688_ok,t67689_ok]
  decide +kernel
def t36393 : CertTree := (.branch false t67678 [(2,t67679),(3,t67680),(5,t67681),(6,t67682),(8,t67683)])
theorem t36393_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,0,8,0,3,2] [] [] t36393 = true := by
  dsimp only [t36393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67678_ok,t67679_ok,t67680_ok,t67681_ok,t67682_ok,t67683_ok]
  decide +kernel
end Pure12L85
