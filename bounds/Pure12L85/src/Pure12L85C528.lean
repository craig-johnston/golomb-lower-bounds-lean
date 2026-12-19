import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208677 : CertTree := (.conflictDup 3 6 6 9)
theorem t208677_ok : checkTreeNode 12 85 16 [1,4,0,8,10,6,7,15,2,9,3] [] [] t208677 = true := by
  decide +kernel
def t208676 : CertTree := (.conflictDup 2 4 4 7)
theorem t208676_ok : checkTreeNode 12 85 16 [1,4,15,8,10,6,7,0,2,9,3] [] [] t208676 = true := by
  decide +kernel
def t208675 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208675_ok : checkTreeNode 12 85 16 [1,4,0,8,10,6,7,0,2,9,3] [15] [] t208675 = true := by
  decide +kernel
def t203030 : CertTree := (.conflictDup 3 6 6 9)
theorem t203030_ok : checkTreeNode 12 85 15 [1,4,0,8,13,6,11,14,2,7,3] [] [] t203030 = true := by
  decide +kernel
def t203029 : CertTree := (.conflictDup 0 3 4 6)
theorem t203029_ok : checkTreeNode 12 85 15 [1,4,14,8,13,6,11,0,2,7,3] [] [] t203029 = true := by
  decide +kernel
def t203028 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203028_ok : checkTreeNode 12 85 15 [1,4,0,8,13,6,11,0,2,7,3] [14] [] t203028 = true := by
  decide +kernel
def t203027 : CertTree := (.branch false t208675 [(2,t208676),(7,t208677)])
theorem t203027_ok : checkTreeNode 12 85 15 [1,4,0,8,10,6,7,0,2,9,3] [] [] t203027 = true := by
  dsimp only [t203027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208675_ok,t208676_ok,t208677_ok]
  decide +kernel
def t203026 : CertTree := (.conflictDup 4 7 7 11)
theorem t203026_ok : checkTreeNode 12 85 15 [1,4,0,7,12,6,9,14,2,8,3] [] [] t203026 = true := by
  decide +kernel
def t203025 : CertTree := (.conflictDup 1 3 4 6)
theorem t203025_ok : checkTreeNode 12 85 15 [1,4,14,7,12,6,9,0,2,8,3] [] [] t203025 = true := by
  decide +kernel
def t203024 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203024_ok : checkTreeNode 12 85 15 [1,4,0,7,12,6,9,0,2,8,3] [14] [] t203024 = true := by
  decide +kernel
def t203023 : CertTree := (.conflictDup 4 7 7 11)
theorem t203023_ok : checkTreeNode 12 85 15 [1,4,0,7,9,6,12,14,2,8,3] [] [] t203023 = true := by
  decide +kernel
def t203022 : CertTree := (.conflictDup 1 3 5 7)
theorem t203022_ok : checkTreeNode 12 85 15 [1,4,14,7,9,6,12,0,2,8,3] [] [] t203022 = true := by
  decide +kernel
def t203021 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203021_ok : checkTreeNode 12 85 15 [1,4,0,7,9,6,12,0,2,8,3] [14] [] t203021 = true := by
  decide +kernel
def t190024 : CertTree := (.dual 1 [(1,p 0x529418c6)] [])
theorem t190024_ok : checkTreeNode 12 85 14 [1,4,0,8,0,6,11,13,2,7,3] [] [] t190024 = true := by
  decide +kernel
def t190023 : CertTree := (.branch false t203028 [(2,t203029),(7,t203030)])
theorem t190023_ok : checkTreeNode 12 85 14 [1,4,0,8,13,6,11,0,2,7,3] [] [] t190023 = true := by
  dsimp only [t190023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203028_ok,t203029_ok,t203030_ok]
  decide +kernel
def t190022 : CertTree := (.conflictDup 1 3 5 7)
theorem t190022_ok : checkTreeNode 12 85 14 [1,4,13,8,0,6,11,0,2,7,3] [] [] t190022 = true := by
  decide +kernel
def t190021 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t190021_ok : checkTreeNode 12 85 14 [1,4,0,8,0,6,11,0,2,7,3] [13] [] t190021 = true := by
  decide +kernel
def t190020 : CertTree := (.advance 8 11 t203027)
theorem t190020_ok : checkTreeNode 12 85 14 [1,4,0,8,10,6,7,0,2,9,3] [] [] t190020 = true := by
  dsimp only [t190020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203027_ok]
  decide +kernel
def t190019 : CertTree := (.branch false t203024 [(2,t203025),(7,t203026)])
theorem t190019_ok : checkTreeNode 12 85 14 [1,4,0,7,12,6,9,0,2,8,3] [] [] t190019 = true := by
  dsimp only [t190019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203024_ok,t203025_ok,t203026_ok]
  decide +kernel
def t190018 : CertTree := (.branch false t203021 [(2,t203022),(7,t203023)])
theorem t190018_ok : checkTreeNode 12 85 14 [1,4,0,7,9,6,12,0,2,8,3] [] [] t190018 = true := by
  dsimp only [t190018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203021_ok,t203022_ok,t203023_ok]
  decide +kernel
def t164037 : CertTree := (.branch false t190021 [(2,t190022),(4,t190023),(7,t190024)])
theorem t164037_ok : checkTreeNode 12 85 13 [1,4,0,8,0,6,11,0,2,7,3] [] [] t164037 = true := by
  dsimp only [t164037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190021_ok,t190022_ok,t190023_ok,t190024_ok]
  decide +kernel
def t164036 : CertTree := (.advance 5 7 t190020)
theorem t164036_ok : checkTreeNode 12 85 13 [1,4,0,8,10,6,7,0,2,9,3] [] [] t164036 = true := by
  dsimp only [t164036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190020_ok]
  decide +kernel
def t164035 : CertTree := (.dual 1 [(1,p 0x529418c6)] [])
theorem t164035_ok : checkTreeNode 12 85 13 [1,4,0,7,0,6,9,12,2,8,3] [] [] t164035 = true := by
  decide +kernel
def t164034 : CertTree := (.advance 8 11 t190019)
theorem t164034_ok : checkTreeNode 12 85 13 [1,4,0,7,12,6,9,0,2,8,3] [] [] t164034 = true := by
  dsimp only [t164034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190019_ok]
  decide +kernel
def t164033 : CertTree := (.dual 4 [(1,p 0x25081a2948),(1,p 0x9420294a)] [])
theorem t164033_ok : checkTreeNode 12 85 13 [1,4,12,7,0,6,9,0,2,8,3] [] [] t164033 = true := by
  decide +kernel
def t164032 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t164032_ok : checkTreeNode 12 85 13 [1,4,0,7,0,6,9,0,2,8,3] [12] [] t164032 = true := by
  decide +kernel
def t164031 : CertTree := (.conflictDup 3 6 7 10)
theorem t164031_ok : checkTreeNode 12 85 13 [1,4,0,7,9,6,0,12,2,8,3] [] [] t164031 = true := by
  decide +kernel
def t164030 : CertTree := (.advance 8 11 t190018)
theorem t164030_ok : checkTreeNode 12 85 13 [1,4,0,7,9,6,12,0,2,8,3] [] [] t164030 = true := by
  dsimp only [t164030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190018_ok]
  decide +kernel
def t164029 : CertTree := (.conflictDup 1 3 3 5)
theorem t164029_ok : checkTreeNode 12 85 13 [1,4,12,7,9,6,0,0,2,8,3] [] [] t164029 = true := by
  decide +kernel
def t164028 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t164028_ok : checkTreeNode 12 85 13 [1,4,0,7,9,6,0,0,2,8,3] [12] [] t164028 = true := by
  decide +kernel
def t126597 : CertTree := (.dual 2 [(1,p 0x39ce14a50e18c4),(1,p 0x739c294a)] [])
theorem t126597_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,0,11,2,7,3] [] [] t126597 = true := by
  decide +kernel
def t126596 : CertTree := (.advance 8 11 t164037)
theorem t126596_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,11,0,2,7,3] [] [] t126596 = true := by
  dsimp only [t126596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164037_ok]
  decide +kernel
def t126595 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t126595_ok : checkTreeNode 12 85 12 [1,4,0,8,11,6,0,0,2,7,3] [] [] t126595 = true := by
  decide +kernel
def t126594 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t126594_ok : checkTreeNode 12 85 12 [1,4,11,8,0,6,0,0,2,7,3] [] [] t126594 = true := by
  decide +kernel
def t126593 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t126593_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,0,0,2,7,3] [11] [] t126593 = true := by
  decide +kernel
def t126592 : CertTree := (.conflictDup 4 6 9 11)
theorem t126592_ok : checkTreeNode 12 85 12 [1,4,0,10,8,6,0,7,2,11,3] [] [] t126592 = true := by
  decide +kernel
def t126591 : CertTree := (.conflictDup 3 5 6 8)
theorem t126591_ok : checkTreeNode 12 85 12 [1,4,0,10,8,6,11,7,2,0,3] [] [] t126591 = true := by
  decide +kernel
def t126590 : CertTree := (.dual 6 [(1,p 0x5cb5245a904c839839ca)] [])
theorem t126590_ok : checkTreeNode 12 85 12 [1,4,11,10,8,6,0,7,2,0,3] [] [] t126590 = true := by
  decide +kernel
def t126589 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t126589_ok : checkTreeNode 12 85 12 [1,4,0,10,8,6,0,7,2,0,3] [11] [] t126589 = true := by
  decide +kernel
def t126588 : CertTree := (.advance 9 11 t164036)
theorem t126588_ok : checkTreeNode 12 85 12 [1,4,0,8,10,6,7,0,2,9,3] [] [] t126588 = true := by
  dsimp only [t126588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164036_ok]
  decide +kernel
def t126587 : CertTree := (.conflictDup 3 5 8 11)
theorem t126587_ok : checkTreeNode 12 85 12 [1,4,0,9,7,6,0,8,2,11,3] [] [] t126587 = true := by
  decide +kernel
def t126586 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t126586_ok : checkTreeNode 12 85 12 [1,4,0,9,7,6,11,8,2,0,3] [] [] t126586 = true := by
  decide +kernel
def t126585 : CertTree := (.conflictDup 0 3 3 5)
theorem t126585_ok : checkTreeNode 12 85 12 [1,4,11,9,7,6,0,8,2,0,3] [] [] t126585 = true := by
  decide +kernel
def t126584 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t126584_ok : checkTreeNode 12 85 12 [1,4,0,9,7,6,0,8,2,0,3] [11] [] t126584 = true := by
  decide +kernel
def t126583 : CertTree := (.branch false t164032 [(2,t164033),(4,t164034),(7,t164035)])
theorem t126583_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,9,0,2,8,3] [] [] t126583 = true := by
  dsimp only [t126583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164032_ok,t164033_ok,t164034_ok,t164035_ok]
  decide +kernel
def t126582 : CertTree := (.branch false t164028 [(2,t164029),(6,t164030),(7,t164031)])
theorem t126582_ok : checkTreeNode 12 85 12 [1,4,0,7,9,6,0,0,2,8,3] [] [] t126582 = true := by
  dsimp only [t126582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164028_ok,t164029_ok,t164030_ok,t164031_ok]
  decide +kernel
def t126581 : CertTree := (.conflictDup 3 5 8 11)
theorem t126581_ok : checkTreeNode 12 85 12 [1,4,0,7,9,6,0,8,2,11,3] [] [] t126581 = true := by
  decide +kernel
def t126580 : CertTree := (.dual 10000 [(833,p 0xb96a48b520528e2c518828c2),(417,p 0xb96a48b520528e24418820c2),(1250,p 0x5294)] [])
theorem t126580_ok : checkTreeNode 12 85 12 [1,4,0,7,9,6,11,8,2,0,3] [] [] t126580 = true := by
  decide +kernel
def t126579 : CertTree := (.conflictDup 1 3 4 6)
theorem t126579_ok : checkTreeNode 12 85 12 [1,4,11,7,9,6,0,8,2,0,3] [] [] t126579 = true := by
  decide +kernel
def t126578 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t126578_ok : checkTreeNode 12 85 12 [1,4,0,7,9,6,0,8,2,0,3] [11] [] t126578 = true := by
  decide +kernel
def t89666 : CertTree := (.branch false t126593 [(2,t126594),(4,t126595),(6,t126596),(7,t126597)])
theorem t89666_ok : checkTreeNode 12 85 11 [1,4,0,8,0,6,0,0,2,7,3] [] [] t89666 = true := by
  dsimp only [t89666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126593_ok,t126594_ok,t126595_ok,t126596_ok,t126597_ok]
  decide +kernel
def t89665 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t89665_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,0,7,2,10,3] [] [] t89665 = true := by
  decide +kernel
def t89664 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t89664_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,10,7,2,0,3] [] [] t89664 = true := by
  decide +kernel
def t89663 : CertTree := (.branch false t126589 [(2,t126590),(6,t126591),(9,t126592)])
theorem t89663_ok : checkTreeNode 12 85 11 [1,4,0,10,8,6,0,7,2,0,3] [] [] t89663 = true := by
  dsimp only [t89663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126589_ok,t126590_ok,t126591_ok,t126592_ok]
  decide +kernel
def t89662 : CertTree := (.conflictDup 1 3 4 6)
theorem t89662_ok : checkTreeNode 12 85 11 [1,4,10,0,8,6,0,7,2,0,3] [] [] t89662 = true := by
  decide +kernel
def t89661 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t89661_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,0,7,2,0,3] [10] [] t89661 = true := by
  decide +kernel
def t89660 : CertTree := (.conflictDup 5 7 9 11)
theorem t89660_ok : checkTreeNode 12 85 11 [1,4,0,9,8,6,7,0,2,10,3] [] [] t89660 = true := by
  decide +kernel
def t89659 : CertTree := (.conflictDup 3 5 6 8)
theorem t89659_ok : checkTreeNode 12 85 11 [1,4,0,9,8,6,7,10,2,0,3] [] [] t89659 = true := by
  decide +kernel
def t89658 : CertTree := (.conflictDup 1 3 4 6)
theorem t89658_ok : checkTreeNode 12 85 11 [1,4,10,9,8,6,7,0,2,0,3] [] [] t89658 = true := by
  decide +kernel
def t89657 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89657_ok : checkTreeNode 12 85 11 [1,4,0,9,8,6,7,0,2,0,3] [10] [] t89657 = true := by
  decide +kernel
def t89656 : CertTree := (.conflictDup 7 9 9 11)
theorem t89656_ok : checkTreeNode 12 85 11 [1,4,0,8,0,6,7,10,2,9,3] [] [] t89656 = true := by
  decide +kernel
def t89655 : CertTree := (.advance 8 10 t126588)
theorem t89655_ok : checkTreeNode 12 85 11 [1,4,0,8,10,6,7,0,2,9,3] [] [] t89655 = true := by
  dsimp only [t89655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126588_ok]
  decide +kernel
def t89654 : CertTree := (.conflictDup 1 3 8 11)
theorem t89654_ok : checkTreeNode 12 85 11 [1,4,10,8,0,6,7,0,2,9,3] [] [] t89654 = true := by
  decide +kernel
def t89653 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t89653_ok : checkTreeNode 12 85 11 [1,4,0,8,0,6,7,0,2,9,3] [10] [] t89653 = true := by
  decide +kernel
def t89652 : CertTree := (.conflictDup 5 7 9 11)
theorem t89652_ok : checkTreeNode 12 85 11 [1,4,0,8,9,6,7,0,2,10,3] [] [] t89652 = true := by
  decide +kernel
def t89651 : CertTree := (.conflictDup 3 5 6 8)
theorem t89651_ok : checkTreeNode 12 85 11 [1,4,0,8,9,6,7,10,2,0,3] [] [] t89651 = true := by
  decide +kernel
def t89650 : CertTree := (.conflictDup 1 4 4 7)
theorem t89650_ok : checkTreeNode 12 85 11 [1,4,10,8,9,6,7,0,2,0,3] [] [] t89650 = true := by
  decide +kernel
def t89649 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89649_ok : checkTreeNode 12 85 11 [1,4,0,8,9,6,7,0,2,0,3] [10] [] t89649 = true := by
  decide +kernel
def t89648 : CertTree := (.branch false t126584 [(2,t126585),(6,t126586),(9,t126587)])
theorem t89648_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,0,8,2,0,3] [] [] t89648 = true := by
  dsimp only [t89648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126584_ok,t126585_ok,t126586_ok,t126587_ok]
  decide +kernel
def t89647 : CertTree := (.conflictDup 4 6 9 11)
theorem t89647_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,8,0,2,10,3] [] [] t89647 = true := by
  decide +kernel
def t89646 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t89646_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,8,10,2,0,3] [] [] t89646 = true := by
  decide +kernel
def t89645 : CertTree := (.conflictDup 1 3 5 7)
theorem t89645_ok : checkTreeNode 12 85 11 [1,4,10,9,7,6,8,0,2,0,3] [] [] t89645 = true := by
  decide +kernel
def t89644 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89644_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,8,0,2,0,3] [10] [] t89644 = true := by
  decide +kernel
def t89643 : CertTree := (.conflictDup 4 6 9 11)
theorem t89643_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,0,9,2,10,3] [] [] t89643 = true := by
  decide +kernel
def t89642 : CertTree := (.conflictDup 3 6 6 9)
theorem t89642_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,10,9,2,0,3] [] [] t89642 = true := by
  decide +kernel
def t89641 : CertTree := (.conflictDup 0 3 3 5)
theorem t89641_ok : checkTreeNode 12 85 11 [1,4,10,8,7,6,0,9,2,0,3] [] [] t89641 = true := by
  decide +kernel
def t89640 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t89640_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,0,9,2,0,3] [10] [] t89640 = true := by
  decide +kernel
def t89639 : CertTree := (.advance 9 11 t126583)
theorem t89639_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,9,0,2,8,3] [] [] t89639 = true := by
  dsimp only [t89639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126583_ok]
  decide +kernel
def t89638 : CertTree := (.advance 9 11 t126582)
theorem t89638_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,0,0,2,8,3] [] [] t89638 = true := by
  dsimp only [t89638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126582_ok]
  decide +kernel
def t89637 : CertTree := (.branch false t126578 [(2,t126579),(6,t126580),(9,t126581)])
theorem t89637_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,0,8,2,0,3] [] [] t89637 = true := by
  dsimp only [t89637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126578_ok,t126579_ok,t126580_ok,t126581_ok]
  decide +kernel
def t89636 : CertTree := (.conflictDup 4 6 8 11)
theorem t89636_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,8,0,2,10,3] [] [] t89636 = true := by
  decide +kernel
def t89635 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t89635_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,8,10,2,0,3] [] [] t89635 = true := by
  decide +kernel
def t89634 : CertTree := (.conflictDup 1 3 5 7)
theorem t89634_ok : checkTreeNode 12 85 11 [1,4,10,7,9,6,8,0,2,0,3] [] [] t89634 = true := by
  decide +kernel
def t89633 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89633_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,8,0,2,0,3] [10] [] t89633 = true := by
  decide +kernel
def t89632 : CertTree := (.conflictDup 3 5 8 11)
theorem t89632_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,0,9,2,10,3] [] [] t89632 = true := by
  decide +kernel
def t89631 : CertTree := (.conflictDup 3 6 6 9)
theorem t89631_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,10,9,2,0,3] [] [] t89631 = true := by
  decide +kernel
def t89630 : CertTree := (.conflictDup 1 3 4 6)
theorem t89630_ok : checkTreeNode 12 85 11 [1,4,10,7,8,6,0,9,2,0,3] [] [] t89630 = true := by
  decide +kernel
def t89629 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t89629_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,0,9,2,0,3] [10] [] t89629 = true := by
  decide +kernel
def t89628 : CertTree := (.conflictDup 4 6 8 11)
theorem t89628_ok : checkTreeNode 12 85 11 [1,4,7,0,9,6,8,0,2,10,3] [] [] t89628 = true := by
  decide +kernel
def t89627 : CertTree := (.conflictDup 0 3 7 9)
theorem t89627_ok : checkTreeNode 12 85 11 [1,4,7,0,9,6,8,10,2,0,3] [] [] t89627 = true := by
  decide +kernel
def t89626 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t89626_ok : checkTreeNode 12 85 11 [1,4,7,10,9,6,8,0,2,0,3] [] [] t89626 = true := by
  decide +kernel
def t89625 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t89625_ok : checkTreeNode 12 85 11 [1,4,7,0,9,6,8,0,2,0,3] [10] [] t89625 = true := by
  decide +kernel
def t89624 : CertTree := (.conflictDup 5 7 8 11)
theorem t89624_ok : checkTreeNode 12 85 11 [1,4,7,0,8,6,9,0,2,10,3] [] [] t89624 = true := by
  decide +kernel
def t89623 : CertTree := (.conflictDup 0 3 7 9)
theorem t89623_ok : checkTreeNode 12 85 11 [1,4,7,0,8,6,9,10,2,0,3] [] [] t89623 = true := by
  decide +kernel
def t89622 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t89622_ok : checkTreeNode 12 85 11 [1,4,7,10,8,6,9,0,2,0,3] [] [] t89622 = true := by
  decide +kernel
def t89621 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t89621_ok : checkTreeNode 12 85 11 [1,4,7,0,8,6,9,0,2,0,3] [10] [] t89621 = true := by
  decide +kernel
def t53810 : CertTree := (.advance 9 11 t89666)
theorem t53810_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,0,0,2,7,3] [] [] t53810 = true := by
  dsimp only [t53810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89666_ok]
  decide +kernel
def t53809 : CertTree := (.branch false t89661 [(2,t89662),(3,t89663),(6,t89664),(9,t89665)])
theorem t53809_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,0,7,2,0,3] [] [] t53809 = true := by
  dsimp only [t53809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89661_ok,t89662_ok,t89663_ok,t89664_ok,t89665_ok]
  decide +kernel
def t53808 : CertTree := (.conflictDup 4 6 8 11)
theorem t53808_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,7,0,2,9,3] [] [] t53808 = true := by
  decide +kernel
def t53807 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t53807_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,7,9,2,0,3] [] [] t53807 = true := by
  decide +kernel
def t53806 : CertTree := (.branch false t89657 [(2,t89658),(7,t89659),(9,t89660)])
theorem t53806_ok : checkTreeNode 12 85 10 [1,4,0,9,8,6,7,0,2,0,3] [] [] t53806 = true := by
  dsimp only [t53806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89657_ok,t89658_ok,t89659_ok,t89660_ok]
  decide +kernel
def t53805 : CertTree := (.conflictDup 1 3 5 7)
theorem t53805_ok : checkTreeNode 12 85 10 [1,4,9,0,8,6,7,0,2,0,3] [] [] t53805 = true := by
  decide +kernel
def t53804 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53804_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,7,0,2,0,3] [9] [] t53804 = true := by
  decide +kernel
def t53803 : CertTree := (.branch false t89653 [(2,t89654),(4,t89655),(7,t89656)])
theorem t53803_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,7,0,2,9,3] [] [] t53803 = true := by
  dsimp only [t53803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89653_ok,t89654_ok,t89655_ok,t89656_ok]
  decide +kernel
def t53802 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t53802_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,7,9,2,0,3] [] [] t53802 = true := by
  decide +kernel
def t53801 : CertTree := (.branch false t89649 [(2,t89650),(7,t89651),(9,t89652)])
theorem t53801_ok : checkTreeNode 12 85 10 [1,4,0,8,9,6,7,0,2,0,3] [] [] t53801 = true := by
  dsimp only [t53801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89649_ok,t89650_ok,t89651_ok,t89652_ok]
  decide +kernel
def t53800 : CertTree := (.conflictDup 1 3 5 7)
theorem t53800_ok : checkTreeNode 12 85 10 [1,4,9,8,0,6,7,0,2,0,3] [] [] t53800 = true := by
  decide +kernel
def t53799 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53799_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,7,0,2,0,3] [9] [] t53799 = true := by
  decide +kernel
def t53798 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t53798_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,0,8,2,9,3] [] [] t53798 = true := by
  decide +kernel
def t53797 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t53797_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,9,8,2,0,3] [] [] t53797 = true := by
  decide +kernel
def t53796 : CertTree := (.advance 7 9 t89648)
theorem t53796_ok : checkTreeNode 12 85 10 [1,4,0,9,7,6,0,8,2,0,3] [] [] t53796 = true := by
  dsimp only [t53796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89648_ok]
  decide +kernel
def t53795 : CertTree := (.conflictDup 1 3 4 6)
theorem t53795_ok : checkTreeNode 12 85 10 [1,4,9,0,7,6,0,8,2,0,3] [] [] t53795 = true := by
  decide +kernel
def t53794 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t53794_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,0,8,2,0,3] [9] [] t53794 = true := by
  decide +kernel
def t53793 : CertTree := (.conflictDup 5 7 8 11)
theorem t53793_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,8,0,2,9,3] [] [] t53793 = true := by
  decide +kernel
def t53792 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t53792_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,8,9,2,0,3] [] [] t53792 = true := by
  decide +kernel
def t53791 : CertTree := (.branch false t89644 [(2,t89645),(7,t89646),(9,t89647)])
theorem t53791_ok : checkTreeNode 12 85 10 [1,4,0,9,7,6,8,0,2,0,3] [] [] t53791 = true := by
  dsimp only [t53791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89644_ok,t89645_ok,t89646_ok,t89647_ok]
  decide +kernel
def t53790 : CertTree := (.conflictDup 0 3 5 7)
theorem t53790_ok : checkTreeNode 12 85 10 [1,4,9,0,7,6,8,0,2,0,3] [] [] t53790 = true := by
  decide +kernel
def t53789 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53789_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,8,0,2,0,3] [9] [] t53789 = true := by
  decide +kernel
def t53788 : CertTree := (.dual 4 [(1,p 0x99e39cc1c318818c2),(1,p 0x133c739818c6)] [])
theorem t53788_ok : checkTreeNode 12 85 10 [1,4,0,8,7,6,0,0,2,9,3] [] [] t53788 = true := by
  decide +kernel
def t53787 : CertTree := (.branch false t89640 [(2,t89641),(6,t89642),(9,t89643)])
theorem t53787_ok : checkTreeNode 12 85 10 [1,4,0,8,7,6,0,9,2,0,3] [] [] t53787 = true := by
  dsimp only [t53787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89640_ok,t89641_ok,t89642_ok,t89643_ok]
  decide +kernel
def t53786 : CertTree := (.conflictDup 3 5 5 7)
theorem t53786_ok : checkTreeNode 12 85 10 [1,4,0,8,7,6,9,0,2,0,3] [] [] t53786 = true := by
  decide +kernel
def t53785 : CertTree := (.conflictDup 1 3 4 6)
theorem t53785_ok : checkTreeNode 12 85 10 [1,4,9,8,7,6,0,0,2,0,3] [] [] t53785 = true := by
  decide +kernel
def t53784 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t53784_ok : checkTreeNode 12 85 10 [1,4,0,8,7,6,0,0,2,0,3] [9] [] t53784 = true := by
  decide +kernel
def t53783 : CertTree := (.conflictDup 7 9 9 11)
theorem t53783_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,0,9,2,8,3] [] [] t53783 = true := by
  decide +kernel
def t53782 : CertTree := (.advance 8 10 t89639)
theorem t53782_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,9,0,2,8,3] [] [] t53782 = true := by
  dsimp only [t53782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89639_ok]
  decide +kernel
def t53781 : CertTree := (.advance 8 10 t89638)
theorem t53781_ok : checkTreeNode 12 85 10 [1,4,0,7,9,6,0,0,2,8,3] [] [] t53781 = true := by
  dsimp only [t53781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89638_ok]
  decide +kernel
def t53780 : CertTree := (.conflictDup 1 3 8 11)
theorem t53780_ok : checkTreeNode 12 85 10 [1,4,9,7,0,6,0,0,2,8,3] [] [] t53780 = true := by
  decide +kernel
def t53779 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t53779_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,0,0,2,8,3] [9] [] t53779 = true := by
  decide +kernel
def t53778 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t53778_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,0,8,2,9,3] [] [] t53778 = true := by
  decide +kernel
def t53777 : CertTree := (.dual 10001 [(127,p 0xb96a48b5205a8e2d462a49483c718838c2),(126,p 0xb96a48b5205a8e2d4626394834618830c2),(253,p 0x2e5a922d481e31482c418820c2),(633,p 0x2e5a922d481e314824418820c2),(507,p 0x2e5a9218a50e18c4)] [])
theorem t53777_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,9,8,2,0,3] [] [] t53777 = true := by
  decide +kernel
def t53776 : CertTree := (.advance 7 9 t89637)
theorem t53776_ok : checkTreeNode 12 85 10 [1,4,0,7,9,6,0,8,2,0,3] [] [] t53776 = true := by
  dsimp only [t53776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89637_ok]
  decide +kernel
def t53775 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t53775_ok : checkTreeNode 12 85 10 [1,4,9,7,0,6,0,8,2,0,3] [] [] t53775 = true := by
  decide +kernel
def t53774 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t53774_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,0,8,2,0,3] [9] [] t53774 = true := by
  decide +kernel
def t53773 : CertTree := (.conflictDup 5 7 8 11)
theorem t53773_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,8,0,2,9,3] [] [] t53773 = true := by
  decide +kernel
def t53772 : CertTree := (.dual 9999 [(30,p 0xb96a48b5205a8e2d462e414844818840c2),(149,p 0xb96a48b5205a8e2d462e414834618830c2),(29,p 0xb96a48b5205a8e2d462a414834618830c2),(1151,p 0x2e5a922d481e314824418820c2),(139,p 0xb528314a1c318818c2),(139,p 0xb528314a)] [])
theorem t53772_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,8,9,2,0,3] [] [] t53772 = true := by
  decide +kernel
def t53771 : CertTree := (.branch false t89633 [(2,t89634),(7,t89635),(9,t89636)])
theorem t53771_ok : checkTreeNode 12 85 10 [1,4,0,7,9,6,8,0,2,0,3] [] [] t53771 = true := by
  dsimp only [t53771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89633_ok,t89634_ok,t89635_ok,t89636_ok]
  decide +kernel
def t53770 : CertTree := (.conflictDup 0 3 5 7)
theorem t53770_ok : checkTreeNode 12 85 10 [1,4,9,7,0,6,8,0,2,0,3] [] [] t53770 = true := by
  decide +kernel
def t53769 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53769_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,8,0,2,0,3] [9] [] t53769 = true := by
  decide +kernel
def t53768 : CertTree := (.conflictDup 4 6 8 11)
theorem t53768_ok : checkTreeNode 12 85 10 [1,4,0,7,8,6,0,0,2,9,3] [] [] t53768 = true := by
  decide +kernel
def t53767 : CertTree := (.branch false t89629 [(2,t89630),(6,t89631),(9,t89632)])
theorem t53767_ok : checkTreeNode 12 85 10 [1,4,0,7,8,6,0,9,2,0,3] [] [] t53767 = true := by
  dsimp only [t53767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89629_ok,t89630_ok,t89631_ok,t89632_ok]
  decide +kernel
def t53766 : CertTree := (.conflictDup 3 5 5 7)
theorem t53766_ok : checkTreeNode 12 85 10 [1,4,0,7,8,6,9,0,2,0,3] [] [] t53766 = true := by
  decide +kernel
def t53765 : CertTree := (.conflictDup 0 3 4 6)
theorem t53765_ok : checkTreeNode 12 85 10 [1,4,9,7,8,6,0,0,2,0,3] [] [] t53765 = true := by
  decide +kernel
def t53764 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t53764_ok : checkTreeNode 12 85 10 [1,4,0,7,8,6,0,0,2,0,3] [9] [] t53764 = true := by
  decide +kernel
def t53763 : CertTree := (.conflictDup 0 3 9 11)
theorem t53763_ok : checkTreeNode 12 85 10 [1,4,7,0,0,6,8,0,2,9,3] [] [] t53763 = true := by
  decide +kernel
def t53762 : CertTree := (.conflictDup 1 3 7 9)
theorem t53762_ok : checkTreeNode 12 85 10 [1,4,7,0,0,6,8,9,2,0,3] [] [] t53762 = true := by
  decide +kernel
def t53761 : CertTree := (.branch false t89625 [(3,t89626),(7,t89627),(9,t89628)])
theorem t53761_ok : checkTreeNode 12 85 10 [1,4,7,0,9,6,8,0,2,0,3] [] [] t53761 = true := by
  dsimp only [t53761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89625_ok,t89626_ok,t89627_ok,t89628_ok]
  decide +kernel
def t53760 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t53760_ok : checkTreeNode 12 85 10 [1,4,7,9,0,6,8,0,2,0,3] [] [] t53760 = true := by
  decide +kernel
def t53759 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t53759_ok : checkTreeNode 12 85 10 [1,4,7,0,0,6,8,0,2,0,3] [9] [] t53759 = true := by
  decide +kernel
def t53758 : CertTree := (.conflictDup 0 3 9 11)
theorem t53758_ok : checkTreeNode 12 85 10 [1,4,7,0,8,6,0,0,2,9,3] [] [] t53758 = true := by
  decide +kernel
def t53757 : CertTree := (.conflictDup 1 3 7 9)
theorem t53757_ok : checkTreeNode 12 85 10 [1,4,7,0,8,6,0,9,2,0,3] [] [] t53757 = true := by
  decide +kernel
def t53756 : CertTree := (.branch false t89621 [(3,t89622),(7,t89623),(9,t89624)])
theorem t53756_ok : checkTreeNode 12 85 10 [1,4,7,0,8,6,9,0,2,0,3] [] [] t53756 = true := by
  dsimp only [t53756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89621_ok,t89622_ok,t89623_ok,t89624_ok]
  decide +kernel
def t53755 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t53755_ok : checkTreeNode 12 85 10 [1,4,7,9,8,6,0,0,2,0,3] [] [] t53755 = true := by
  decide +kernel
def t53754 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t53754_ok : checkTreeNode 12 85 10 [1,4,7,0,8,6,0,0,2,0,3] [9] [] t53754 = true := by
  decide +kernel
def t28642 : CertTree := (.conflictDup 7 9 9 11)
theorem t28642_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,8,2,7,3] [] [] t28642 = true := by
  decide +kernel
def t28641 : CertTree := (.dual 4 [(1,p 0x4a102c91c318818c2),(1,p 0x842059218c6),(1,p 0x2108162108),(1,p 0x162108)] [])
theorem t28641_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,8,0,2,7,3] [] [] t28641 = true := by
  decide +kernel
def t28640 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t28640_ok : checkTreeNode 12 85 9 [1,4,0,0,8,6,0,0,2,7,3] [] [] t28640 = true := by
  decide +kernel
def t28639 : CertTree := (.advance 8 10 t53810)
theorem t28639_ok : checkTreeNode 12 85 9 [1,4,0,8,0,6,0,0,2,7,3] [] [] t28639 = true := by
  dsimp only [t28639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53810_ok]
  decide +kernel
def t28638 : CertTree := (.conflictDup 1 3 8 11)
theorem t28638_ok : checkTreeNode 12 85 9 [1,4,8,0,0,6,0,0,2,7,3] [] [] t28638 = true := by
  decide +kernel
def t28637 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t28637_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,0,2,7,3] [8] [] t28637 = true := by
  decide +kernel
def t28636 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t28636_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,7,2,8,3] [] [] t28636 = true := by
  decide +kernel
def t28635 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t28635_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,8,7,2,0,3] [] [] t28635 = true := by
  decide +kernel
def t28634 : CertTree := (.advance 7 9 t53809)
theorem t28634_ok : checkTreeNode 12 85 9 [1,4,0,0,8,6,0,7,2,0,3] [] [] t28634 = true := by
  dsimp only [t28634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53809_ok]
  decide +kernel
def t28633 : CertTree := (.dual 9998 [(769,p 0x172d4916a41324e61e31482c418820c2),(769,p 0x172d4916a41320e61e314824418820c2),(770,p 0xa528294a),(769,p 0x294a)] [])
theorem t28633_ok : checkTreeNode 12 85 9 [1,4,0,8,0,6,0,7,2,0,3] [] [] t28633 = true := by
  decide +kernel
def t28632 : CertTree := (.dual 5001 [(682,p 0x172d4916a41324e61e68a41842082102),(227,p 0x2e5a921ce71a2108)] [])
theorem t28632_ok : checkTreeNode 12 85 9 [1,4,8,0,0,6,0,7,2,0,3] [] [] t28632 = true := by
  decide +kernel
def t28631 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t28631_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,7,2,0,3] [8] [] t28631 = true := by
  decide +kernel
def t28630 : CertTree := (.conflictDup 5 7 8 11)
theorem t28630_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,7,0,2,8,3] [] [] t28630 = true := by
  decide +kernel
def t28629 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t28629_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,7,8,2,0,3] [] [] t28629 = true := by
  decide +kernel
def t28628 : CertTree := (.branch false t53804 [(2,t53805),(3,t53806),(7,t53807),(9,t53808)])
theorem t28628_ok : checkTreeNode 12 85 9 [1,4,0,0,8,6,7,0,2,0,3] [] [] t28628 = true := by
  dsimp only [t28628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53804_ok,t53805_ok,t53806_ok,t53807_ok,t53808_ok]
  decide +kernel
def t28627 : CertTree := (.branch false t53799 [(2,t53800),(4,t53801),(7,t53802),(9,t53803)])
theorem t28627_ok : checkTreeNode 12 85 9 [1,4,0,8,0,6,7,0,2,0,3] [] [] t28627 = true := by
  dsimp only [t28627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53799_ok,t53800_ok,t53801_ok,t53802_ok,t53803_ok]
  decide +kernel
def t28626 : CertTree := (.conflictDup 0 3 5 7)
theorem t28626_ok : checkTreeNode 12 85 9 [1,4,8,0,0,6,7,0,2,0,3] [] [] t28626 = true := by
  decide +kernel
def t28625 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t28625_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,7,0,2,0,3] [8] [] t28625 = true := by
  decide +kernel
def t28624 : CertTree := (.conflictDup 4 6 8 11)
theorem t28624_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,0,0,2,8,3] [] [] t28624 = true := by
  decide +kernel
def t28623 : CertTree := (.branch false t53794 [(2,t53795),(3,t53796),(6,t53797),(9,t53798)])
theorem t28623_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,0,8,2,0,3] [] [] t28623 = true := by
  dsimp only [t28623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53794_ok,t53795_ok,t53796_ok,t53797_ok,t53798_ok]
  decide +kernel
def t28622 : CertTree := (.branch false t53789 [(2,t53790),(3,t53791),(7,t53792),(9,t53793)])
theorem t28622_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,8,0,2,0,3] [] [] t28622 = true := by
  dsimp only [t28622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53789_ok,t53790_ok,t53791_ok,t53792_ok,t53793_ok]
  decide +kernel
def t28621 : CertTree := (.branch false t53784 [(2,t53785),(6,t53786),(7,t53787),(9,t53788)])
theorem t28621_ok : checkTreeNode 12 85 9 [1,4,0,8,7,6,0,0,2,0,3] [] [] t28621 = true := by
  dsimp only [t28621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53784_ok,t53785_ok,t53786_ok,t53787_ok,t53788_ok]
  decide +kernel
def t28620 : CertTree := (.conflictDup 0 3 4 6)
theorem t28620_ok : checkTreeNode 12 85 9 [1,4,8,0,7,6,0,0,2,0,3] [] [] t28620 = true := by
  decide +kernel
def t28619 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t28619_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,0,0,2,0,3] [8] [] t28619 = true := by
  decide +kernel
def t28618 : CertTree := (.branch false t53779 [(2,t53780),(4,t53781),(6,t53782),(7,t53783)])
theorem t28618_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,0,0,2,8,3] [] [] t28618 = true := by
  dsimp only [t28618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53779_ok,t53780_ok,t53781_ok,t53782_ok,t53783_ok]
  decide +kernel
def t28617 : CertTree := (.branch false t53774 [(2,t53775),(4,t53776),(6,t53777),(9,t53778)])
theorem t28617_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,0,8,2,0,3] [] [] t28617 = true := by
  dsimp only [t28617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53774_ok,t53775_ok,t53776_ok,t53777_ok,t53778_ok]
  decide +kernel
def t28616 : CertTree := (.branch false t53769 [(2,t53770),(4,t53771),(7,t53772),(9,t53773)])
theorem t28616_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,8,0,2,0,3] [] [] t28616 = true := by
  dsimp only [t28616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53769_ok,t53770_ok,t53771_ok,t53772_ok,t53773_ok]
  decide +kernel
def t28615 : CertTree := (.branch false t53764 [(2,t53765),(6,t53766),(7,t53767),(9,t53768)])
theorem t28615_ok : checkTreeNode 12 85 9 [1,4,0,7,8,6,0,0,2,0,3] [] [] t28615 = true := by
  dsimp only [t28615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53764_ok,t53765_ok,t53766_ok,t53767_ok,t53768_ok]
  decide +kernel
def t28614 : CertTree := (.dual 9999 [(417,p 0x172d492e992730f18a40c51852882942),(416,p 0x5cb524ba641cc3c62902946),(1250,p 0x2e5a924d11ce61a2948)] [])
theorem t28614_ok : checkTreeNode 12 85 9 [1,4,8,7,0,6,0,0,2,0,3] [] [] t28614 = true := by
  decide +kernel
def t28613 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t28613_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,0,0,2,0,3] [8] [] t28613 = true := by
  decide +kernel
def t28612 : CertTree := (.conflictDup 1 3 9 11)
theorem t28612_ok : checkTreeNode 12 85 9 [1,4,7,0,0,6,0,0,2,8,3] [] [] t28612 = true := by
  decide +kernel
def t28611 : CertTree := (.dual 5001 [(682,p 0x172d4916a41324e61e68a41842082102),(227,p 0x2e5a921ce71a2108)] [])
theorem t28611_ok : checkTreeNode 12 85 9 [1,4,7,0,0,6,0,8,2,0,3] [] [] t28611 = true := by
  decide +kernel
def t28610 : CertTree := (.branch false t53759 [(3,t53760),(4,t53761),(7,t53762),(9,t53763)])
theorem t28610_ok : checkTreeNode 12 85 9 [1,4,7,0,0,6,8,0,2,0,3] [] [] t28610 = true := by
  dsimp only [t28610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53759_ok,t53760_ok,t53761_ok,t53762_ok,t53763_ok]
  decide +kernel
def t28609 : CertTree := (.branch false t53754 [(3,t53755),(6,t53756),(7,t53757),(9,t53758)])
theorem t28609_ok : checkTreeNode 12 85 9 [1,4,7,0,8,6,0,0,2,0,3] [] [] t28609 = true := by
  dsimp only [t28609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53754_ok,t53755_ok,t53756_ok,t53757_ok,t53758_ok]
  decide +kernel
def t28608 : CertTree := (.dual 9999 [(417,p 0x172d492e992730f18a40c51852882942),(416,p 0x5cb524ba641cc3c62902946),(1250,p 0x2e5a924d11ce61a2948)] [])
theorem t28608_ok : checkTreeNode 12 85 9 [1,4,7,8,0,6,0,0,2,0,3] [] [] t28608 = true := by
  decide +kernel
def t28607 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t28607_ok : checkTreeNode 12 85 9 [1,4,7,0,0,6,0,0,2,0,3] [8] [] t28607 = true := by
  decide +kernel
def t14418 : CertTree := (.branch false t28637 [(2,t28638),(3,t28639),(4,t28640),(6,t28641),(7,t28642)])
theorem t14418_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,0,0,2,7,3] [] [] t14418 = true := by
  dsimp only [t14418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28637_ok,t28638_ok,t28639_ok,t28640_ok,t28641_ok,t28642_ok]
  decide +kernel
def t14417 : CertTree := (.branch false t28631 [(2,t28632),(3,t28633),(4,t28634),(6,t28635),(9,t28636)])
theorem t14417_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,0,7,2,0,3] [] [] t14417 = true := by
  dsimp only [t14417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28631_ok,t28632_ok,t28633_ok,t28634_ok,t28635_ok,t28636_ok]
  decide +kernel
def t14416 : CertTree := (.branch false t28625 [(2,t28626),(3,t28627),(4,t28628),(7,t28629),(9,t28630)])
theorem t14416_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,7,0,2,0,3] [] [] t14416 = true := by
  dsimp only [t14416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28625_ok,t28626_ok,t28627_ok,t28628_ok,t28629_ok,t28630_ok]
  decide +kernel
def t14415 : CertTree := (.branch false t28619 [(2,t28620),(3,t28621),(6,t28622),(7,t28623),(9,t28624)])
theorem t14415_ok : checkTreeNode 12 85 8 [1,4,0,0,7,6,0,0,2,0,3] [] [] t14415 = true := by
  dsimp only [t14415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28619_ok,t28620_ok,t28621_ok,t28622_ok,t28623_ok,t28624_ok]
  decide +kernel
def t14414 : CertTree := (.branch false t28613 [(2,t28614),(4,t28615),(6,t28616),(7,t28617),(9,t28618)])
theorem t14414_ok : checkTreeNode 12 85 8 [1,4,0,7,0,6,0,0,2,0,3] [] [] t14414 = true := by
  dsimp only [t14414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28613_ok,t28614_ok,t28615_ok,t28616_ok,t28617_ok,t28618_ok]
  decide +kernel
def t14413 : CertTree := (.branch false t28607 [(3,t28608),(4,t28609),(6,t28610),(7,t28611),(9,t28612)])
theorem t14413_ok : checkTreeNode 12 85 8 [1,4,7,0,0,6,0,0,2,0,3] [] [] t14413 = true := by
  dsimp only [t14413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28607_ok,t28608_ok,t28609_ok,t28610_ok,t28611_ok,t28612_ok]
  decide +kernel
def t14412 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t14412_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,0,0,2,0,3] [7] [] t14412 = true := by
  decide +kernel
def t6688 : CertTree := (.branch false t14412 [(2,t14413),(3,t14414),(4,t14415),(6,t14416),(7,t14417),(9,t14418)])
theorem t6688_ok : checkTreeNode 12 85 7 [1,4,0,0,0,6,0,0,2,0,3] [] [] t6688 = true := by
  dsimp only [t6688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14412_ok,t14413_ok,t14414_ok,t14415_ok,t14416_ok,t14417_ok,t14418_ok]
  decide +kernel
end Pure12L85
