import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t180505 : CertTree := (.conflictDup 4 6 8 10)
theorem t180505_ok : checkTreeNode 12 85 13 [2,1,0,6,10,9,8,5,12,7,4] [] [] t180505 = true := by
  decide +kernel
def t180504 : CertTree := (.conflictDup 1 3 6 8)
theorem t180504_ok : checkTreeNode 12 85 13 [2,1,12,6,10,9,8,5,0,7,4] [] [] t180504 = true := by
  decide +kernel
def t180503 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180503_ok : checkTreeNode 12 85 13 [2,1,0,6,10,9,8,5,0,7,4] [12] [] t180503 = true := by
  decide +kernel
def t180502 : CertTree := (.conflictDup 3 6 7 10)
theorem t180502_ok : checkTreeNode 12 85 13 [2,1,0,6,10,8,9,5,12,7,4] [] [] t180502 = true := by
  decide +kernel
def t180501 : CertTree := (.conflictDup 2 4 4 6)
theorem t180501_ok : checkTreeNode 12 85 13 [2,1,12,6,10,8,9,5,0,7,4] [] [] t180501 = true := by
  decide +kernel
def t180500 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180500_ok : checkTreeNode 12 85 13 [2,1,0,6,10,8,9,5,0,7,4] [12] [] t180500 = true := by
  decide +kernel
def t180499 : CertTree := (.conflictDup 3 6 8 11)
theorem t180499_ok : checkTreeNode 12 85 13 [2,1,0,6,8,9,10,5,12,7,4] [] [] t180499 = true := by
  decide +kernel
def t180498 : CertTree := (.conflictDup 0 3 6 8)
theorem t180498_ok : checkTreeNode 12 85 13 [2,1,12,6,8,9,10,5,0,7,4] [] [] t180498 = true := by
  decide +kernel
def t180497 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180497_ok : checkTreeNode 12 85 13 [2,1,0,6,8,9,10,5,0,7,4] [12] [] t180497 = true := by
  decide +kernel
def t149055 : CertTree := (.branch false t180503 [(2,t180504),(8,t180505)])
theorem t149055_ok : checkTreeNode 12 85 12 [2,1,0,6,10,9,8,5,0,7,4] [] [] t149055 = true := by
  dsimp only [t149055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180503_ok,t180504_ok,t180505_ok]
  decide +kernel
def t149054 : CertTree := (.branch false t180500 [(2,t180501),(8,t180502)])
theorem t149054_ok : checkTreeNode 12 85 12 [2,1,0,6,10,8,9,5,0,7,4] [] [] t149054 = true := by
  dsimp only [t149054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180500_ok,t180501_ok,t180502_ok]
  decide +kernel
def t149053 : CertTree := (.branch false t180497 [(2,t180498),(8,t180499)])
theorem t149053_ok : checkTreeNode 12 85 12 [2,1,0,6,8,9,10,5,0,7,4] [] [] t149053 = true := by
  dsimp only [t149053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180497_ok,t180498_ok,t180499_ok]
  decide +kernel
def t109651 : CertTree := (.conflictDup 5 7 8 10)
theorem t109651_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,8,5,10,7,4] [] [] t109651 = true := by
  decide +kernel
def t109650 : CertTree := (.advance 9 11 t149055)
theorem t109650_ok : checkTreeNode 12 85 11 [2,1,0,6,10,9,8,5,0,7,4] [] [] t109650 = true := by
  dsimp only [t109650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149055_ok]
  decide +kernel
def t109649 : CertTree := (.conflictDup 1 3 9 11)
theorem t109649_ok : checkTreeNode 12 85 11 [2,1,10,6,0,9,8,5,0,7,4] [] [] t109649 = true := by
  decide +kernel
def t109648 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109648_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,8,5,0,7,4] [10] [] t109648 = true := by
  decide +kernel
def t109647 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t109647_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,10,5,9,7,4] [] [] t109647 = true := by
  decide +kernel
def t109646 : CertTree := (.conflictDup 3 5 8 10)
theorem t109646_ok : checkTreeNode 12 85 11 [2,1,0,6,10,8,0,5,9,7,4] [] [] t109646 = true := by
  decide +kernel
def t109645 : CertTree := (.conflictDup 1 3 9 11)
theorem t109645_ok : checkTreeNode 12 85 11 [2,1,10,6,0,8,0,5,9,7,4] [] [] t109645 = true := by
  decide +kernel
def t109644 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109644_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,0,5,9,7,4] [10] [] t109644 = true := by
  decide +kernel
def t109643 : CertTree := (.conflictDup 5 7 8 10)
theorem t109643_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,9,5,10,7,4] [] [] t109643 = true := by
  decide +kernel
def t109642 : CertTree := (.advance 9 11 t149054)
theorem t109642_ok : checkTreeNode 12 85 11 [2,1,0,6,10,8,9,5,0,7,4] [] [] t109642 = true := by
  dsimp only [t109642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149054_ok]
  decide +kernel
def t109641 : CertTree := (.conflictDup 1 3 9 11)
theorem t109641_ok : checkTreeNode 12 85 11 [2,1,10,6,0,8,9,5,0,7,4] [] [] t109641 = true := by
  decide +kernel
def t109640 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109640_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,9,5,0,7,4] [10] [] t109640 = true := by
  decide +kernel
def t109639 : CertTree := (.conflictDup 4 6 8 10)
theorem t109639_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,0,5,10,7,4] [] [] t109639 = true := by
  decide +kernel
def t109638 : CertTree := (.conflictDup 3 5 6 8)
theorem t109638_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,10,5,0,7,4] [] [] t109638 = true := by
  decide +kernel
def t109637 : CertTree := (.conflictDup 1 3 9 11)
theorem t109637_ok : checkTreeNode 12 85 11 [2,1,10,6,9,8,0,5,0,7,4] [] [] t109637 = true := by
  decide +kernel
def t109636 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109636_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,0,5,0,7,4] [10] [] t109636 = true := by
  decide +kernel
def t109635 : CertTree := (.conflictDup 4 6 8 10)
theorem t109635_ok : checkTreeNode 12 85 11 [2,1,0,6,8,9,0,5,10,7,4] [] [] t109635 = true := by
  decide +kernel
def t109634 : CertTree := (.advance 9 11 t149053)
theorem t109634_ok : checkTreeNode 12 85 11 [2,1,0,6,8,9,10,5,0,7,4] [] [] t109634 = true := by
  dsimp only [t109634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149053_ok]
  decide +kernel
def t109633 : CertTree := (.conflictDup 1 3 9 11)
theorem t109633_ok : checkTreeNode 12 85 11 [2,1,10,6,8,9,0,5,0,7,4] [] [] t109633 = true := by
  decide +kernel
def t109632 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109632_ok : checkTreeNode 12 85 11 [2,1,0,6,8,9,0,5,0,7,4] [10] [] t109632 = true := by
  decide +kernel
def t109631 : CertTree := (.conflictDup 5 7 7 9)
theorem t109631_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,7,5,10,9,4] [] [] t109631 = true := by
  decide +kernel
def t109630 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t109630_ok : checkTreeNode 12 85 11 [2,1,0,6,10,8,7,5,0,9,4] [] [] t109630 = true := by
  decide +kernel
def t109629 : CertTree := (.conflictDup 0 3 9 11)
theorem t109629_ok : checkTreeNode 12 85 11 [2,1,10,6,0,8,7,5,0,9,4] [] [] t109629 = true := by
  decide +kernel
def t109628 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109628_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,7,5,0,9,4] [10] [] t109628 = true := by
  decide +kernel
def t109627 : CertTree := (.conflictDup 5 7 8 10)
theorem t109627_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,10,5,9,8,4] [] [] t109627 = true := by
  decide +kernel
def t109626 : CertTree := (.conflictDup 4 6 8 10)
theorem t109626_ok : checkTreeNode 12 85 11 [2,1,0,6,10,7,0,5,9,8,4] [] [] t109626 = true := by
  decide +kernel
def t109625 : CertTree := (.conflictDup 1 4 8 10)
theorem t109625_ok : checkTreeNode 12 85 11 [2,1,10,6,0,7,0,5,9,8,4] [] [] t109625 = true := by
  decide +kernel
def t109624 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109624_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,0,5,9,8,4] [10] [] t109624 = true := by
  decide +kernel
def t109623 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t109623_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,9,5,10,8,4] [] [] t109623 = true := by
  decide +kernel
def t109622 : CertTree := (.conflictDup 3 5 5 7)
theorem t109622_ok : checkTreeNode 12 85 11 [2,1,0,6,10,7,9,5,0,8,4] [] [] t109622 = true := by
  decide +kernel
def t109621 : CertTree := (.conflictDup 2 4 5 7)
theorem t109621_ok : checkTreeNode 12 85 11 [2,1,10,6,0,7,9,5,0,8,4] [] [] t109621 = true := by
  decide +kernel
def t109620 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109620_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,9,5,0,8,4] [10] [] t109620 = true := by
  decide +kernel
def t109619 : CertTree := (.conflictDup 3 6 8 11)
theorem t109619_ok : checkTreeNode 12 85 11 [2,1,0,6,9,7,0,5,10,8,4] [] [] t109619 = true := by
  decide +kernel
def t109618 : CertTree := (.conflictDup 3 5 6 8)
theorem t109618_ok : checkTreeNode 12 85 11 [2,1,0,6,9,7,10,5,0,8,4] [] [] t109618 = true := by
  decide +kernel
def t109617 : CertTree := (.conflictDup 2 4 4 6)
theorem t109617_ok : checkTreeNode 12 85 11 [2,1,10,6,9,7,0,5,0,8,4] [] [] t109617 = true := by
  decide +kernel
def t109616 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109616_ok : checkTreeNode 12 85 11 [2,1,0,6,9,7,0,5,0,8,4] [10] [] t109616 = true := by
  decide +kernel
def t109615 : CertTree := (.conflictDup 3 6 8 11)
theorem t109615_ok : checkTreeNode 12 85 11 [2,1,0,6,9,7,0,5,8,10,4] [] [] t109615 = true := by
  decide +kernel
def t109614 : CertTree := (.conflictDup 3 5 6 8)
theorem t109614_ok : checkTreeNode 12 85 11 [2,1,0,6,9,7,10,5,8,0,4] [] [] t109614 = true := by
  decide +kernel
def t109613 : CertTree := (.conflictDup 0 3 7 9)
theorem t109613_ok : checkTreeNode 12 85 11 [2,1,10,6,9,7,0,5,8,0,4] [] [] t109613 = true := by
  decide +kernel
def t109612 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109612_ok : checkTreeNode 12 85 11 [2,1,0,6,9,7,0,5,8,0,4] [10] [] t109612 = true := by
  decide +kernel
def t109611 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t109611_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,10,5,9,8,4] [] [] t109611 = true := by
  decide +kernel
def t109610 : CertTree := (.conflictDup 4 6 8 10)
theorem t109610_ok : checkTreeNode 12 85 11 [2,1,0,6,7,10,0,5,9,8,4] [] [] t109610 = true := by
  decide +kernel
def t109609 : CertTree := (.conflictDup 1 4 8 10)
theorem t109609_ok : checkTreeNode 12 85 11 [2,1,10,6,7,0,0,5,9,8,4] [] [] t109609 = true := by
  decide +kernel
def t109608 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t109608_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,0,5,9,8,4] [10] [] t109608 = true := by
  decide +kernel
def t109607 : CertTree := (.conflictDup 3 6 8 11)
theorem t109607_ok : checkTreeNode 12 85 11 [2,1,0,6,7,9,0,5,10,8,4] [] [] t109607 = true := by
  decide +kernel
def t109606 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t109606_ok : checkTreeNode 12 85 11 [2,1,0,6,7,9,10,5,0,8,4] [] [] t109606 = true := by
  decide +kernel
def t109605 : CertTree := (.conflictDup 2 4 4 6)
theorem t109605_ok : checkTreeNode 12 85 11 [2,1,10,6,7,9,0,5,0,8,4] [] [] t109605 = true := by
  decide +kernel
def t109604 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109604_ok : checkTreeNode 12 85 11 [2,1,0,6,7,9,0,5,0,8,4] [10] [] t109604 = true := by
  decide +kernel
def t71904 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t71904_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,9,5,8,7,4] [] [] t71904 = true := by
  decide +kernel
def t71903 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t71903_ok : checkTreeNode 12 85 10 [2,1,0,6,0,9,0,5,8,7,4] [] [] t71903 = true := by
  decide +kernel
def t71902 : CertTree := (.conflictDup 3 5 8 10)
theorem t71902_ok : checkTreeNode 12 85 10 [2,1,0,6,9,0,0,5,8,7,4] [] [] t71902 = true := by
  decide +kernel
def t71901 : CertTree := (.conflictDup 2 4 8 10)
theorem t71901_ok : checkTreeNode 12 85 10 [2,1,9,6,0,0,0,5,8,7,4] [] [] t71901 = true := by
  decide +kernel
def t71900 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t71900_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,0,5,8,7,4] [9] [] t71900 = true := by
  decide +kernel
def t71899 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t71899_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,8,5,9,7,4] [] [] t71899 = true := by
  decide +kernel
def t71898 : CertTree := (.branch false t109648 [(2,t109649),(4,t109650),(8,t109651)])
theorem t71898_ok : checkTreeNode 12 85 10 [2,1,0,6,0,9,8,5,0,7,4] [] [] t71898 = true := by
  dsimp only [t71898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109648_ok,t109649_ok,t109650_ok,t109651_ok]
  decide +kernel
def t71897 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t71897_ok : checkTreeNode 12 85 10 [2,1,0,6,9,0,8,5,0,7,4] [] [] t71897 = true := by
  decide +kernel
def t71896 : CertTree := (.dual 10003 [(1429,p 0x172d281293913452902946),(4285,p 0x1a294a)] [])
theorem t71896_ok : checkTreeNode 12 85 10 [2,1,9,6,0,0,8,5,0,7,4] [] [] t71896 = true := by
  decide +kernel
def t71895 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71895_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,8,5,0,7,4] [9] [] t71895 = true := by
  decide +kernel
def t71894 : CertTree := (.branch false t109644 [(2,t109645),(4,t109646),(6,t109647)])
theorem t71894_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,0,5,9,7,4] [] [] t71894 = true := by
  dsimp only [t71894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109644_ok,t109645_ok,t109646_ok,t109647_ok]
  decide +kernel
def t71893 : CertTree := (.branch false t109640 [(2,t109641),(4,t109642),(8,t109643)])
theorem t71893_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,9,5,0,7,4] [] [] t71893 = true := by
  dsimp only [t71893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109640_ok,t109641_ok,t109642_ok,t109643_ok]
  decide +kernel
def t71892 : CertTree := (.branch false t109636 [(2,t109637),(6,t109638),(8,t109639)])
theorem t71892_ok : checkTreeNode 12 85 10 [2,1,0,6,9,8,0,5,0,7,4] [] [] t71892 = true := by
  dsimp only [t71892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109636_ok,t109637_ok,t109638_ok,t109639_ok]
  decide +kernel
def t71891 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] [])
theorem t71891_ok : checkTreeNode 12 85 10 [2,1,9,6,0,8,0,5,0,7,4] [] [] t71891 = true := by
  decide +kernel
def t71890 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71890_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,0,5,0,7,4] [9] [] t71890 = true := by
  decide +kernel
def t71889 : CertTree := (.conflictDup 3 5 7 9)
theorem t71889_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,0,5,9,7,4] [] [] t71889 = true := by
  decide +kernel
def t71888 : CertTree := (.conflictDup 3 5 6 8)
theorem t71888_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,9,5,0,7,4] [] [] t71888 = true := by
  decide +kernel
def t71887 : CertTree := (.branch false t109632 [(2,t109633),(6,t109634),(8,t109635)])
theorem t71887_ok : checkTreeNode 12 85 10 [2,1,0,6,8,9,0,5,0,7,4] [] [] t71887 = true := by
  dsimp only [t71887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109632_ok,t109633_ok,t109634_ok,t109635_ok]
  decide +kernel
def t71886 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t71886_ok : checkTreeNode 12 85 10 [2,1,9,6,8,0,0,5,0,7,4] [] [] t71886 = true := by
  decide +kernel
def t71885 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t71885_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,0,5,0,7,4] [9] [] t71885 = true := by
  decide +kernel
def t71884 : CertTree := (.branch false t109628 [(2,t109629),(4,t109630),(8,t109631)])
theorem t71884_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,7,5,0,9,4] [] [] t71884 = true := by
  dsimp only [t71884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109628_ok,t109629_ok,t109630_ok,t109631_ok]
  decide +kernel
def t71883 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71883_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,7,5,9,0,4] [] [] t71883 = true := by
  decide +kernel
def t71882 : CertTree := (.conflictDup 3 5 5 7)
theorem t71882_ok : checkTreeNode 12 85 10 [2,1,0,6,9,8,7,5,0,0,4] [] [] t71882 = true := by
  decide +kernel
def t71881 : CertTree := (.conflictDup 0 3 6 8)
theorem t71881_ok : checkTreeNode 12 85 10 [2,1,9,6,0,8,7,5,0,0,4] [] [] t71881 = true := by
  decide +kernel
def t71880 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71880_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,7,5,0,0,4] [9] [] t71880 = true := by
  decide +kernel
def t71879 : CertTree := (.branch false t109624 [(2,t109625),(4,t109626),(6,t109627)])
theorem t71879_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,0,5,9,8,4] [] [] t71879 = true := by
  dsimp only [t71879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109624_ok,t109625_ok,t109626_ok,t109627_ok]
  decide +kernel
def t71878 : CertTree := (.branch false t109620 [(2,t109621),(4,t109622),(8,t109623)])
theorem t71878_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,9,5,0,8,4] [] [] t71878 = true := by
  dsimp only [t71878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109620_ok,t109621_ok,t109622_ok,t109623_ok]
  decide +kernel
def t71877 : CertTree := (.branch false t109616 [(2,t109617),(6,t109618),(8,t109619)])
theorem t71877_ok : checkTreeNode 12 85 10 [2,1,0,6,9,7,0,5,0,8,4] [] [] t71877 = true := by
  dsimp only [t71877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109616_ok,t109617_ok,t109618_ok,t109619_ok]
  decide +kernel
def t71876 : CertTree := (.conflictDup 0 3 9 11)
theorem t71876_ok : checkTreeNode 12 85 10 [2,1,9,6,0,7,0,5,0,8,4] [] [] t71876 = true := by
  decide +kernel
def t71875 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71875_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,0,5,0,8,4] [9] [] t71875 = true := by
  decide +kernel
def t71874 : CertTree := (.conflictDup 7 9 9 11)
theorem t71874_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,0,5,8,9,4] [] [] t71874 = true := by
  decide +kernel
def t71873 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71873_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,9,5,8,0,4] [] [] t71873 = true := by
  decide +kernel
def t71872 : CertTree := (.branch false t109612 [(2,t109613),(6,t109614),(9,t109615)])
theorem t71872_ok : checkTreeNode 12 85 10 [2,1,0,6,9,7,0,5,8,0,4] [] [] t71872 = true := by
  dsimp only [t71872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109612_ok,t109613_ok,t109614_ok,t109615_ok]
  decide +kernel
def t71871 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t71871_ok : checkTreeNode 12 85 10 [2,1,9,6,0,7,0,5,8,0,4] [] [] t71871 = true := by
  decide +kernel
def t71870 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t71870_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,0,5,8,0,4] [9] [] t71870 = true := by
  decide +kernel
def t71869 : CertTree := (.conflictDup 6 8 9 11)
theorem t71869_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,8,5,0,9,4] [] [] t71869 = true := by
  decide +kernel
def t71868 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71868_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,8,5,9,0,4] [] [] t71868 = true := by
  decide +kernel
def t71867 : CertTree := (.conflictDup 3 5 5 7)
theorem t71867_ok : checkTreeNode 12 85 10 [2,1,0,6,9,7,8,5,0,0,4] [] [] t71867 = true := by
  decide +kernel
def t71866 : CertTree := (.conflictDup 2 4 5 7)
theorem t71866_ok : checkTreeNode 12 85 10 [2,1,9,6,0,7,8,5,0,0,4] [] [] t71866 = true := by
  decide +kernel
def t71865 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71865_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,8,5,0,0,4] [9] [] t71865 = true := by
  decide +kernel
def t71864 : CertTree := (.branch false t109608 [(2,t109609),(5,t109610),(6,t109611)])
theorem t71864_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,0,5,9,8,4] [] [] t71864 = true := by
  dsimp only [t71864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109608_ok,t109609_ok,t109610_ok,t109611_ok]
  decide +kernel
def t71863 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t71863_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,9,5,0,8,4] [] [] t71863 = true := by
  decide +kernel
def t71862 : CertTree := (.branch false t109604 [(2,t109605),(6,t109606),(8,t109607)])
theorem t71862_ok : checkTreeNode 12 85 10 [2,1,0,6,7,9,0,5,0,8,4] [] [] t71862 = true := by
  dsimp only [t71862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109604_ok,t109605_ok,t109606_ok,t109607_ok]
  decide +kernel
def t71861 : CertTree := (.conflictDup 0 3 9 11)
theorem t71861_ok : checkTreeNode 12 85 10 [2,1,9,6,7,0,0,5,0,8,4] [] [] t71861 = true := by
  decide +kernel
def t71860 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t71860_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,0,5,0,8,4] [9] [] t71860 = true := by
  decide +kernel
def t38583 : CertTree := (.branch false t71900 [(2,t71901),(4,t71902),(5,t71903),(6,t71904)])
theorem t38583_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,5,8,7,4] [] [] t38583 = true := by
  dsimp only [t38583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71900_ok,t71901_ok,t71902_ok,t71903_ok,t71904_ok]
  decide +kernel
def t38582 : CertTree := (.branch false t71895 [(2,t71896),(4,t71897),(5,t71898),(8,t71899)])
theorem t38582_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,8,5,0,7,4] [] [] t38582 = true := by
  dsimp only [t38582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71895_ok,t71896_ok,t71897_ok,t71898_ok,t71899_ok]
  decide +kernel
def t38581 : CertTree := (.branch false t71890 [(2,t71891),(4,t71892),(6,t71893),(8,t71894)])
theorem t38581_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,0,5,0,7,4] [] [] t38581 = true := by
  dsimp only [t38581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71890_ok,t71891_ok,t71892_ok,t71893_ok,t71894_ok]
  decide +kernel
def t38580 : CertTree := (.branch false t71885 [(2,t71886),(5,t71887),(6,t71888),(8,t71889)])
theorem t38580_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,0,5,0,7,4] [] [] t38580 = true := by
  dsimp only [t38580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71885_ok,t71886_ok,t71887_ok,t71888_ok,t71889_ok]
  decide +kernel
def t38579 : CertTree := (.conflictDup 0 3 9 11)
theorem t38579_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,0,5,0,7,4] [] [] t38579 = true := by
  decide +kernel
def t38578 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t38578_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,5,0,7,4] [8] [] t38578 = true := by
  decide +kernel
def t38577 : CertTree := (.conflictDup 6 8 9 11)
theorem t38577_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,7,5,0,8,4] [] [] t38577 = true := by
  decide +kernel
def t38576 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c99e39482c518828c2)] [])
theorem t38576_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,7,5,8,0,4] [] [] t38576 = true := by
  decide +kernel
def t38575 : CertTree := (.branch false t71880 [(2,t71881),(4,t71882),(8,t71883),(9,t71884)])
theorem t38575_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,7,5,0,0,4] [] [] t38575 = true := by
  dsimp only [t38575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71880_ok,t71881_ok,t71882_ok,t71883_ok,t71884_ok]
  decide +kernel
def t38574 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t38574_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,7,5,0,0,4] [] [] t38574 = true := by
  decide +kernel
def t38573 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4d11ca40c51852882942),(1,p 0x5d72d281293913c62902946),(2,p 0x175cb4a089e3148),(3,p 0x5cb4a479a2948),(1,p 0x2d4a1a294a)] [])
theorem t38573_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,7,5,0,0,4] [] [] t38573 = true := by
  decide +kernel
def t38572 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t38572_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,7,5,0,0,4] [8] [] t38572 = true := by
  decide +kernel
def t38571 : CertTree := (.branch false t71875 [(2,t71876),(4,t71877),(6,t71878),(8,t71879)])
theorem t38571_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,0,5,0,8,4] [] [] t38571 = true := by
  dsimp only [t38571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71875_ok,t71876_ok,t71877_ok,t71878_ok,t71879_ok]
  decide +kernel
def t38570 : CertTree := (.branch false t71870 [(2,t71871),(4,t71872),(6,t71873),(9,t71874)])
theorem t38570_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,0,5,8,0,4] [] [] t38570 = true := by
  dsimp only [t38570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71870_ok,t71871_ok,t71872_ok,t71873_ok,t71874_ok]
  decide +kernel
def t38569 : CertTree := (.branch false t71865 [(2,t71866),(4,t71867),(8,t71868),(9,t71869)])
theorem t38569_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,8,5,0,0,4] [] [] t38569 = true := by
  dsimp only [t38569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71865_ok,t71866_ok,t71867_ok,t71868_ok,t71869_ok]
  decide +kernel
def t38568 : CertTree := (.dual 9998 [(278,p 0x175cb4a0b94730939441c834618830c2),(555,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t38568_ok : checkTreeNode 12 85 9 [2,1,0,6,8,7,0,5,0,0,4] [] [] t38568 = true := by
  decide +kernel
def t38567 : CertTree := (.dual 8 [(1,p 0x5d72d282241cc3462902946),(1,p 0x2e992941120e61a2948)] [])
theorem t38567_ok : checkTreeNode 12 85 9 [2,1,8,6,0,7,0,5,0,0,4] [] [] t38567 = true := by
  decide +kernel
def t38566 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t38566_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,0,5,0,0,4] [8] [] t38566 = true := by
  decide +kernel
def t38565 : CertTree := (.branch false t71860 [(2,t71861),(5,t71862),(6,t71863),(8,t71864)])
theorem t38565_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,0,5,0,8,4] [] [] t38565 = true := by
  dsimp only [t38565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71860_ok,t71861_ok,t71862_ok,t71863_ok,t71864_ok]
  decide +kernel
def t38564 : CertTree := (.conflictDup 3 5 7 9)
theorem t38564_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,0,5,8,0,4] [] [] t38564 = true := by
  decide +kernel
def t38563 : CertTree := (.conflictDup 3 5 6 8)
theorem t38563_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,8,5,0,0,4] [] [] t38563 = true := by
  decide +kernel
def t38562 : CertTree := (.dual 9997 [(294,p 0x175cb4a0b94730939441c834618830c2),(588,p 0x175cb4a0a92730839439c834618828c2),(1177,p 0x2a4a52)] [])
theorem t38562_ok : checkTreeNode 12 85 9 [2,1,0,6,7,8,0,5,0,0,4] [] [] t38562 = true := by
  decide +kernel
def t38561 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t38561_ok : checkTreeNode 12 85 9 [2,1,8,6,7,0,0,5,0,0,4] [] [] t38561 = true := by
  decide +kernel
def t38560 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t38560_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,0,5,0,0,4] [8] [] t38560 = true := by
  decide +kernel
def t19217 : CertTree := (.branch false t38578 [(2,t38579),(4,t38580),(5,t38581),(6,t38582),(8,t38583)])
theorem t19217_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,5,0,7,4] [] [] t19217 = true := by
  dsimp only [t19217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38578_ok,t38579_ok,t38580_ok,t38581_ok,t38582_ok,t38583_ok]
  decide +kernel
def t19216 : CertTree := (.dual 10003 [(278,p 0x2e5a922d482e9a239482c518828c2),(278,p 0x2e5a922d482a9a239482c518828c2),(833,p 0x2e5a922d482689a314824418820c2),(833,p 0x294a1a294a)] [])
theorem t19216_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,5,7,0,4] [] [] t19216 = true := by
  decide +kernel
def t19215 : CertTree := (.branch false t38572 [(2,t38573),(4,t38574),(5,t38575),(8,t38576),(9,t38577)])
theorem t19215_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,7,5,0,0,4] [] [] t19215 = true := by
  dsimp only [t19215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38572_ok,t38573_ok,t38574_ok,t38575_ok,t38576_ok,t38577_ok]
  decide +kernel
def t19214 : CertTree := (.branch false t38566 [(2,t38567),(4,t38568),(6,t38569),(8,t38570),(9,t38571)])
theorem t19214_ok : checkTreeNode 12 85 8 [2,1,0,6,0,7,0,5,0,0,4] [] [] t19214 = true := by
  dsimp only [t19214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38566_ok,t38567_ok,t38568_ok,t38569_ok,t38570_ok,t38571_ok]
  decide +kernel
def t19213 : CertTree := (.branch false t38560 [(2,t38561),(5,t38562),(6,t38563),(8,t38564),(9,t38565)])
theorem t19213_ok : checkTreeNode 12 85 8 [2,1,0,6,7,0,0,5,0,0,4] [] [] t19213 = true := by
  dsimp only [t19213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38560_ok,t38561_ok,t38562_ok,t38563_ok,t38564_ok,t38565_ok]
  decide +kernel
def t19212 : CertTree := (.dual 48 [(2,p 0x2eb9694174d11ca40c51852882942),(1,p 0xbae5a504d13c62902946),(2,p 0x5d72d282289e3148),(3,p 0x172d292279a2948),(1,p 0xb52879a294a)] [])
theorem t19212_ok : checkTreeNode 12 85 8 [2,1,7,6,0,0,0,5,0,0,4] [] [] t19212 = true := by
  decide +kernel
def t19211 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t19211_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,5,0,0,4] [7] [] t19211 = true := by
  decide +kernel
def t8878 : CertTree := (.branch false t19211 [(2,t19212),(4,t19213),(5,t19214),(6,t19215),(8,t19216),(9,t19217)])
theorem t8878_ok : checkTreeNode 12 85 7 [2,1,0,6,0,0,0,5,0,0,4] [] [] t8878 = true := by
  dsimp only [t8878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19211_ok,t19212_ok,t19213_ok,t19214_ok,t19215_ok,t19216_ok,t19217_ok]
  decide +kernel
end Pure12L85
