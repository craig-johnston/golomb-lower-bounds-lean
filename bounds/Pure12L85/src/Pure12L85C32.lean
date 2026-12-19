import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201131 : CertTree := (.conflictDup 1 4 8 11)
theorem t201131_ok : checkTreeNode 12 85 14 [4,6,11,1,0,9,7,8,13,3,2] [] [] t201131 = true := by
  decide +kernel
def t201130 : CertTree := (.conflictDup 0 4 4 6)
theorem t201130_ok : checkTreeNode 12 85 14 [4,6,11,1,13,9,7,8,0,3,2] [] [] t201130 = true := by
  decide +kernel
def t201129 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t201129_ok : checkTreeNode 12 85 14 [4,6,11,1,0,9,7,8,0,3,2] [13] [] t201129 = true := by
  decide +kernel
def t201128 : CertTree := (.conflictDup 1 4 8 11)
theorem t201128_ok : checkTreeNode 12 85 14 [4,6,11,1,0,8,7,9,13,3,2] [] [] t201128 = true := by
  decide +kernel
def t201127 : CertTree := (.conflictDup 0 3 4 6)
theorem t201127_ok : checkTreeNode 12 85 14 [4,6,11,1,13,8,7,9,0,3,2] [] [] t201127 = true := by
  decide +kernel
def t201126 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t201126_ok : checkTreeNode 12 85 14 [4,6,11,1,0,8,7,9,0,3,2] [13] [] t201126 = true := by
  decide +kernel
def t185441 : CertTree := (.branch false t201129 [(4,t201130),(8,t201131)])
theorem t185441_ok : checkTreeNode 12 85 13 [4,6,11,1,0,9,7,8,0,3,2] [] [] t185441 = true := by
  dsimp only [t185441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201129_ok,t201130_ok,t201131_ok]
  decide +kernel
def t185440 : CertTree := (.branch false t201126 [(4,t201127),(8,t201128)])
theorem t185440_ok : checkTreeNode 12 85 13 [4,6,11,1,0,8,7,9,0,3,2] [] [] t185440 = true := by
  dsimp only [t185440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201126_ok,t201127_ok,t201128_ok]
  decide +kernel
def t185439 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t185439_ok : checkTreeNode 12 85 13 [4,6,0,1,0,7,9,12,8,3,2] [] [] t185439 = true := by
  decide +kernel
def t185438 : CertTree := (.conflictDup 3 5 8 11)
theorem t185438_ok : checkTreeNode 12 85 13 [4,6,0,1,12,7,9,0,8,3,2] [] [] t185438 = true := by
  decide +kernel
def t185437 : CertTree := (.conflictDup 2 4 8 11)
theorem t185437_ok : checkTreeNode 12 85 13 [4,6,12,1,0,7,9,0,8,3,2] [] [] t185437 = true := by
  decide +kernel
def t185436 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185436_ok : checkTreeNode 12 85 13 [4,6,0,1,0,7,9,0,8,3,2] [12] [] t185436 = true := by
  decide +kernel
def t156682 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t156682_ok : checkTreeNode 12 85 12 [4,6,0,1,0,9,8,7,11,3,2] [] [] t156682 = true := by
  decide +kernel
def t156681 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t156681_ok : checkTreeNode 12 85 12 [4,6,0,1,11,9,8,7,0,3,2] [] [] t156681 = true := by
  decide +kernel
def t156680 : CertTree := (.conflictDup 1 3 5 7)
theorem t156680_ok : checkTreeNode 12 85 12 [4,6,11,1,0,9,8,7,0,3,2] [] [] t156680 = true := by
  decide +kernel
def t156679 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156679_ok : checkTreeNode 12 85 12 [4,6,0,1,0,9,8,7,0,3,2] [11] [] t156679 = true := by
  decide +kernel
def t156678 : CertTree := (.conflictDup 6 8 8 11)
theorem t156678_ok : checkTreeNode 12 85 12 [4,6,0,1,0,8,9,7,11,3,2] [] [] t156678 = true := by
  decide +kernel
def t156677 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t156677_ok : checkTreeNode 12 85 12 [4,6,0,1,11,8,9,7,0,3,2] [] [] t156677 = true := by
  decide +kernel
def t156676 : CertTree := (.conflictDup 1 3 5 7)
theorem t156676_ok : checkTreeNode 12 85 12 [4,6,11,1,0,8,9,7,0,3,2] [] [] t156676 = true := by
  decide +kernel
def t156675 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156675_ok : checkTreeNode 12 85 12 [4,6,0,1,0,8,9,7,0,3,2] [11] [] t156675 = true := by
  decide +kernel
def t156674 : CertTree := (.conflictDup 5 7 8 11)
theorem t156674_ok : checkTreeNode 12 85 12 [4,6,0,1,0,9,7,8,11,3,2] [] [] t156674 = true := by
  decide +kernel
def t156673 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t156673_ok : checkTreeNode 12 85 12 [4,6,0,1,11,9,7,8,0,3,2] [] [] t156673 = true := by
  decide +kernel
def t156672 : CertTree := (.advance 2 4 t185441)
theorem t156672_ok : checkTreeNode 12 85 12 [4,6,11,1,0,9,7,8,0,3,2] [] [] t156672 = true := by
  dsimp only [t156672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185441_ok]
  decide +kernel
def t156671 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156671_ok : checkTreeNode 12 85 12 [4,6,0,1,0,9,7,8,0,3,2] [11] [] t156671 = true := by
  decide +kernel
def t156670 : CertTree := (.dual 10003 [(146,p 0x2241483c718830c2),(631,p 0x1e39482c518820c2),(485,p 0x1e314824418820c2),(97,p 0x162948)] [])
theorem t156670_ok : checkTreeNode 12 85 12 [4,6,0,1,0,8,7,11,9,3,2] [] [] t156670 = true := by
  decide +kernel
def t156669 : CertTree := (.conflictDup 3 5 8 10)
theorem t156669_ok : checkTreeNode 12 85 12 [4,6,0,1,11,8,7,0,9,3,2] [] [] t156669 = true := by
  decide +kernel
def t156668 : CertTree := (.conflictDup 2 4 8 10)
theorem t156668_ok : checkTreeNode 12 85 12 [4,6,11,1,0,8,7,0,9,3,2] [] [] t156668 = true := by
  decide +kernel
def t156667 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156667_ok : checkTreeNode 12 85 12 [4,6,0,1,0,8,7,0,9,3,2] [11] [] t156667 = true := by
  decide +kernel
def t156666 : CertTree := (.conflictDup 6 8 8 11)
theorem t156666_ok : checkTreeNode 12 85 12 [4,6,0,1,0,8,7,9,11,3,2] [] [] t156666 = true := by
  decide +kernel
def t156665 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t156665_ok : checkTreeNode 12 85 12 [4,6,0,1,11,8,7,9,0,3,2] [] [] t156665 = true := by
  decide +kernel
def t156664 : CertTree := (.advance 2 4 t185440)
theorem t156664_ok : checkTreeNode 12 85 12 [4,6,11,1,0,8,7,9,0,3,2] [] [] t156664 = true := by
  dsimp only [t156664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185440_ok]
  decide +kernel
def t156663 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156663_ok : checkTreeNode 12 85 12 [4,6,0,1,0,8,7,9,0,3,2] [11] [] t156663 = true := by
  decide +kernel
def t156662 : CertTree := (.branch false t185436 [(2,t185437),(4,t185438),(7,t185439)])
theorem t156662_ok : checkTreeNode 12 85 12 [4,6,0,1,0,7,9,0,8,3,2] [] [] t156662 = true := by
  dsimp only [t156662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185436_ok,t185437_ok,t185438_ok,t185439_ok]
  decide +kernel
def t156661 : CertTree := (.conflictDup 5 7 8 11)
theorem t156661_ok : checkTreeNode 12 85 12 [4,6,0,1,0,7,9,8,11,3,2] [] [] t156661 = true := by
  decide +kernel
def t156660 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t156660_ok : checkTreeNode 12 85 12 [4,6,0,1,11,7,9,8,0,3,2] [] [] t156660 = true := by
  decide +kernel
def t156659 : CertTree := (.conflictDup 1 3 6 8)
theorem t156659_ok : checkTreeNode 12 85 12 [4,6,11,1,0,7,9,8,0,3,2] [] [] t156659 = true := by
  decide +kernel
def t156658 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156658_ok : checkTreeNode 12 85 12 [4,6,0,1,0,7,9,8,0,3,2] [11] [] t156658 = true := by
  decide +kernel
def t156657 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t156657_ok : checkTreeNode 12 85 12 [4,6,0,1,0,7,8,11,9,3,2] [] [] t156657 = true := by
  decide +kernel
def t156656 : CertTree := (.conflictDup 3 5 8 10)
theorem t156656_ok : checkTreeNode 12 85 12 [4,6,0,1,11,7,8,0,9,3,2] [] [] t156656 = true := by
  decide +kernel
def t156655 : CertTree := (.conflictDup 2 4 8 10)
theorem t156655_ok : checkTreeNode 12 85 12 [4,6,11,1,0,7,8,0,9,3,2] [] [] t156655 = true := by
  decide +kernel
def t156654 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156654_ok : checkTreeNode 12 85 12 [4,6,0,1,0,7,8,0,9,3,2] [11] [] t156654 = true := by
  decide +kernel
def t156653 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t156653_ok : checkTreeNode 12 85 12 [4,6,0,1,0,7,8,9,11,3,2] [] [] t156653 = true := by
  decide +kernel
def t156652 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t156652_ok : checkTreeNode 12 85 12 [4,6,0,1,11,7,8,9,0,3,2] [] [] t156652 = true := by
  decide +kernel
def t156651 : CertTree := (.conflictDup 1 3 6 8)
theorem t156651_ok : checkTreeNode 12 85 12 [4,6,11,1,0,7,8,9,0,3,2] [] [] t156651 = true := by
  decide +kernel
def t156650 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156650_ok : checkTreeNode 12 85 12 [4,6,0,1,0,7,8,9,0,3,2] [11] [] t156650 = true := by
  decide +kernel
def t116671 : CertTree := (.conflictDup 5 7 8 11)
theorem t116671_ok : checkTreeNode 12 85 11 [4,7,0,1,0,9,6,8,10,3,2] [] [] t116671 = true := by
  decide +kernel
def t116670 : CertTree := (.conflictDup 0 2 3 5)
theorem t116670_ok : checkTreeNode 12 85 11 [4,7,0,1,10,9,6,8,0,3,2] [] [] t116670 = true := by
  decide +kernel
def t116669 : CertTree := (.conflictDup 0 2 2 4)
theorem t116669_ok : checkTreeNode 12 85 11 [4,7,10,1,0,9,6,8,0,3,2] [] [] t116669 = true := by
  decide +kernel
def t116668 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t116668_ok : checkTreeNode 12 85 11 [4,7,0,1,0,9,6,8,0,3,2] [10] [] t116668 = true := by
  decide +kernel
def t116667 : CertTree := (.conflictDup 6 8 8 11)
theorem t116667_ok : checkTreeNode 12 85 11 [4,7,0,1,0,8,6,9,10,3,2] [] [] t116667 = true := by
  decide +kernel
def t116666 : CertTree := (.conflictDup 0 2 3 5)
theorem t116666_ok : checkTreeNode 12 85 11 [4,7,0,1,10,8,6,9,0,3,2] [] [] t116666 = true := by
  decide +kernel
def t116665 : CertTree := (.conflictDup 0 2 2 4)
theorem t116665_ok : checkTreeNode 12 85 11 [4,7,10,1,0,8,6,9,0,3,2] [] [] t116665 = true := by
  decide +kernel
def t116664 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t116664_ok : checkTreeNode 12 85 11 [4,7,0,1,0,8,6,9,0,3,2] [10] [] t116664 = true := by
  decide +kernel
def t116663 : CertTree := (.conflictDup 5 7 8 11)
theorem t116663_ok : checkTreeNode 12 85 11 [4,7,0,1,0,6,9,8,10,3,2] [] [] t116663 = true := by
  decide +kernel
def t116662 : CertTree := (.conflictDup 3 6 6 8)
theorem t116662_ok : checkTreeNode 12 85 11 [4,7,0,1,10,6,9,8,0,3,2] [] [] t116662 = true := by
  decide +kernel
def t116661 : CertTree := (.conflictDup 1 3 6 8)
theorem t116661_ok : checkTreeNode 12 85 11 [4,7,10,1,0,6,9,8,0,3,2] [] [] t116661 = true := by
  decide +kernel
def t116660 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t116660_ok : checkTreeNode 12 85 11 [4,7,0,1,0,6,9,8,0,3,2] [10] [] t116660 = true := by
  decide +kernel
def t116659 : CertTree := (.dual 10001 [(435,p 0x1e39482c418820c2),(869,p 0x1a314824418820c2),(870,p 0x34629020c6)] [])
theorem t116659_ok : checkTreeNode 12 85 11 [4,7,0,1,0,6,8,9,10,3,2] [] [] t116659 = true := by
  decide +kernel
def t116658 : CertTree := (.conflictDup 3 6 6 8)
theorem t116658_ok : checkTreeNode 12 85 11 [4,7,0,1,10,6,8,9,0,3,2] [] [] t116658 = true := by
  decide +kernel
def t116657 : CertTree := (.conflictDup 1 3 6 8)
theorem t116657_ok : checkTreeNode 12 85 11 [4,7,10,1,0,6,8,9,0,3,2] [] [] t116657 = true := by
  decide +kernel
def t116656 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t116656_ok : checkTreeNode 12 85 11 [4,7,0,1,0,6,8,9,0,3,2] [10] [] t116656 = true := by
  decide +kernel
def t116655 : CertTree := (.branch false t156679 [(2,t156680),(4,t156681),(8,t156682)])
theorem t116655_ok : checkTreeNode 12 85 11 [4,6,0,1,0,9,8,7,0,3,2] [] [] t116655 = true := by
  dsimp only [t116655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156679_ok,t156680_ok,t156681_ok,t156682_ok]
  decide +kernel
def t116654 : CertTree := (.branch false t156675 [(2,t156676),(4,t156677),(8,t156678)])
theorem t116654_ok : checkTreeNode 12 85 11 [4,6,0,1,0,8,9,7,0,3,2] [] [] t116654 = true := by
  dsimp only [t116654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156675_ok,t156676_ok,t156677_ok,t156678_ok]
  decide +kernel
def t116653 : CertTree := (.branch false t156671 [(2,t156672),(4,t156673),(8,t156674)])
theorem t116653_ok : checkTreeNode 12 85 11 [4,6,0,1,0,9,7,8,0,3,2] [] [] t116653 = true := by
  dsimp only [t116653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156671_ok,t156672_ok,t156673_ok,t156674_ok]
  decide +kernel
def t116652 : CertTree := (.branch false t156667 [(2,t156668),(4,t156669),(7,t156670)])
theorem t116652_ok : checkTreeNode 12 85 11 [4,6,0,1,0,8,7,0,9,3,2] [] [] t116652 = true := by
  dsimp only [t116652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156667_ok,t156668_ok,t156669_ok,t156670_ok]
  decide +kernel
def t116651 : CertTree := (.branch false t156663 [(2,t156664),(4,t156665),(8,t156666)])
theorem t116651_ok : checkTreeNode 12 85 11 [4,6,0,1,0,8,7,9,0,3,2] [] [] t116651 = true := by
  dsimp only [t116651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156663_ok,t156664_ok,t156665_ok,t156666_ok]
  decide +kernel
def t116650 : CertTree := (.advance 8 10 t156662)
theorem t116650_ok : checkTreeNode 12 85 11 [4,6,0,1,0,7,9,0,8,3,2] [] [] t116650 = true := by
  dsimp only [t116650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156662_ok]
  decide +kernel
def t116649 : CertTree := (.branch false t156658 [(2,t156659),(4,t156660),(8,t156661)])
theorem t116649_ok : checkTreeNode 12 85 11 [4,6,0,1,0,7,9,8,0,3,2] [] [] t116649 = true := by
  dsimp only [t116649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156658_ok,t156659_ok,t156660_ok,t156661_ok]
  decide +kernel
def t116648 : CertTree := (.branch false t156654 [(2,t156655),(4,t156656),(7,t156657)])
theorem t116648_ok : checkTreeNode 12 85 11 [4,6,0,1,0,7,8,0,9,3,2] [] [] t116648 = true := by
  dsimp only [t116648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156654_ok,t156655_ok,t156656_ok,t156657_ok]
  decide +kernel
def t116647 : CertTree := (.branch false t156650 [(2,t156651),(4,t156652),(8,t156653)])
theorem t116647_ok : checkTreeNode 12 85 11 [4,6,0,1,0,7,8,9,0,3,2] [] [] t116647 = true := by
  dsimp only [t116647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156650_ok,t156651_ok,t156652_ok,t156653_ok]
  decide +kernel
def t77516 : CertTree := (.conflictDup 6 8 8 11)
theorem t77516_ok : checkTreeNode 12 85 10 [4,7,0,1,0,0,6,8,9,3,2] [] [] t77516 = true := by
  decide +kernel
def t77515 : CertTree := (.branch false t116668 [(2,t116669),(4,t116670),(8,t116671)])
theorem t77515_ok : checkTreeNode 12 85 10 [4,7,0,1,0,9,6,8,0,3,2] [] [] t77515 = true := by
  dsimp only [t77515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116668_ok,t116669_ok,t116670_ok,t116671_ok]
  decide +kernel
def t77514 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e44731439882c518820c2),(1,p 0x318c)] [])
theorem t77514_ok : checkTreeNode 12 85 10 [4,7,0,1,9,0,6,8,0,3,2] [] [] t77514 = true := by
  decide +kernel
def t77513 : CertTree := (.dual 8 [(1,p 0x2e5a5029272278e520528c2944),(1,p 0x318c)] [])
theorem t77513_ok : checkTreeNode 12 85 10 [4,7,9,1,0,0,6,8,0,3,2] [] [] t77513 = true := by
  decide +kernel
def t77512 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77512_ok : checkTreeNode 12 85 10 [4,7,0,1,0,0,6,8,0,3,2] [9] [] t77512 = true := by
  decide +kernel
def t77511 : CertTree := (.conflictDup 5 7 8 11)
theorem t77511_ok : checkTreeNode 12 85 10 [4,7,0,1,0,8,6,0,9,3,2] [] [] t77511 = true := by
  decide +kernel
def t77510 : CertTree := (.branch false t116664 [(2,t116665),(4,t116666),(8,t116667)])
theorem t77510_ok : checkTreeNode 12 85 10 [4,7,0,1,0,8,6,9,0,3,2] [] [] t77510 = true := by
  dsimp only [t77510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116664_ok,t116665_ok,t116666_ok,t116667_ok]
  decide +kernel
def t77509 : CertTree := (.dual 9997 [(172,p 0x5d72d0716830841442083c718830c2),(259,p 0x5d72d0716830841442083c618828c2),(172,p 0x5d7250710830841442083c618828c2),(1207,p 0x1744841c20c6)] [])
theorem t77509_ok : checkTreeNode 12 85 10 [4,7,0,1,9,8,6,0,0,3,2] [] [] t77509 = true := by
  decide +kernel
def t77508 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t77508_ok : checkTreeNode 12 85 10 [4,7,9,1,0,8,6,0,0,3,2] [] [] t77508 = true := by
  decide +kernel
def t77507 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t77507_ok : checkTreeNode 12 85 10 [4,7,0,1,0,8,6,0,0,3,2] [9] [] t77507 = true := by
  decide +kernel
def t77506 : CertTree := (.dual 4 [(1,p 0x890730d18a41220c4)] [])
theorem t77506_ok : checkTreeNode 12 85 10 [4,7,0,1,0,6,0,8,9,3,2] [] [] t77506 = true := by
  decide +kernel
def t77505 : CertTree := (.branch false t116660 [(2,t116661),(4,t116662),(8,t116663)])
theorem t77505_ok : checkTreeNode 12 85 10 [4,7,0,1,0,6,9,8,0,3,2] [] [] t77505 = true := by
  dsimp only [t77505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116660_ok,t116661_ok,t116662_ok,t116663_ok]
  decide +kernel
def t77504 : CertTree := (.dual 40 [(3,p 0x5cb4a0b92730839441c834618828c2),(1,p 0x172d282241cc2c418820c2),(4,p 0x4a52)] [])
theorem t77504_ok : checkTreeNode 12 85 10 [4,7,0,1,9,6,0,8,0,3,2] [] [] t77504 = true := by
  decide +kernel
def t77503 : CertTree := (.dual 11 [(1,p 0x172d282641cc3c62902946),(1,p 0x1725282241cc3462902946),(1,p 0x39ce)] [])
theorem t77503_ok : checkTreeNode 12 85 10 [4,7,9,1,0,6,0,8,0,3,2] [] [] t77503 = true := by
  decide +kernel
def t77502 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77502_ok : checkTreeNode 12 85 10 [4,7,0,1,0,6,0,8,0,3,2] [9] [] t77502 = true := by
  decide +kernel
def t77501 : CertTree := (.conflictDup 5 7 8 11)
theorem t77501_ok : checkTreeNode 12 85 10 [4,7,0,1,0,6,8,0,9,3,2] [] [] t77501 = true := by
  decide +kernel
def t77500 : CertTree := (.branch false t116656 [(2,t116657),(4,t116658),(8,t116659)])
theorem t77500_ok : checkTreeNode 12 85 10 [4,7,0,1,0,6,8,9,0,3,2] [] [] t77500 = true := by
  dsimp only [t77500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116656_ok,t116657_ok,t116658_ok,t116659_ok]
  decide +kernel
def t77499 : CertTree := (.dual 9997 [(172,p 0x5d72d0716830841442083c718830c2),(259,p 0x5d72d0716830841442083c618828c2),(172,p 0x5d7250710830841442083c618828c2),(1207,p 0x1744841c20c6)] [])
theorem t77499_ok : checkTreeNode 12 85 10 [4,7,0,1,9,6,8,0,0,3,2] [] [] t77499 = true := by
  decide +kernel
def t77498 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t77498_ok : checkTreeNode 12 85 10 [4,7,9,1,0,6,8,0,0,3,2] [] [] t77498 = true := by
  decide +kernel
def t77497 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t77497_ok : checkTreeNode 12 85 10 [4,7,0,1,0,6,8,0,0,3,2] [9] [] t77497 = true := by
  decide +kernel
def t77496 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77496_ok : checkTreeNode 12 85 10 [4,6,0,1,0,0,8,7,9,3,2] [] [] t77496 = true := by
  decide +kernel
def t77495 : CertTree := (.advance 0 2 t116655)
theorem t77495_ok : checkTreeNode 12 85 10 [4,6,0,1,0,9,8,7,0,3,2] [] [] t77495 = true := by
  dsimp only [t77495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116655_ok]
  decide +kernel
def t77494 : CertTree := (.conflictDup 0 2 3 5)
theorem t77494_ok : checkTreeNode 12 85 10 [4,6,0,1,9,0,8,7,0,3,2] [] [] t77494 = true := by
  decide +kernel
def t77493 : CertTree := (.conflictDup 1 3 6 8)
theorem t77493_ok : checkTreeNode 12 85 10 [4,6,9,1,0,0,8,7,0,3,2] [] [] t77493 = true := by
  decide +kernel
def t77492 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77492_ok : checkTreeNode 12 85 10 [4,6,0,1,0,0,8,7,0,3,2] [9] [] t77492 = true := by
  decide +kernel
def t77491 : CertTree := (.dual 4 [(1,p 0x890730d18a41220c4)] [])
theorem t77491_ok : checkTreeNode 12 85 10 [4,6,0,1,0,8,0,7,9,3,2] [] [] t77491 = true := by
  decide +kernel
def t77490 : CertTree := (.advance 0 2 t116654)
theorem t77490_ok : checkTreeNode 12 85 10 [4,6,0,1,0,8,9,7,0,3,2] [] [] t77490 = true := by
  dsimp only [t77490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116654_ok]
  decide +kernel
def t77489 : CertTree := (.conflictDup 0 2 3 5)
theorem t77489_ok : checkTreeNode 12 85 10 [4,6,0,1,9,8,0,7,0,3,2] [] [] t77489 = true := by
  decide +kernel
def t77488 : CertTree := (.conflictDup 0 2 2 4)
theorem t77488_ok : checkTreeNode 12 85 10 [4,6,9,1,0,8,0,7,0,3,2] [] [] t77488 = true := by
  decide +kernel
def t77487 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77487_ok : checkTreeNode 12 85 10 [4,6,0,1,0,8,0,7,0,3,2] [9] [] t77487 = true := by
  decide +kernel
def t77486 : CertTree := (.dual 10000 [(256,p 0x89e39482c418820c2),(1026,p 0x89e31482c418820c2),(513,p 0xf34629020c6)] [])
theorem t77486_ok : checkTreeNode 12 85 10 [4,6,0,1,0,0,7,8,9,3,2] [] [] t77486 = true := by
  decide +kernel
def t77485 : CertTree := (.advance 0 2 t116653)
theorem t77485_ok : checkTreeNode 12 85 10 [4,6,0,1,0,9,7,8,0,3,2] [] [] t77485 = true := by
  dsimp only [t77485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116653_ok]
  decide +kernel
def t77484 : CertTree := (.conflictDup 0 2 3 5)
theorem t77484_ok : checkTreeNode 12 85 10 [4,6,0,1,9,0,7,8,0,3,2] [] [] t77484 = true := by
  decide +kernel
def t77483 : CertTree := (.conflictDup 1 3 6 8)
theorem t77483_ok : checkTreeNode 12 85 10 [4,6,9,1,0,0,7,8,0,3,2] [] [] t77483 = true := by
  decide +kernel
def t77482 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77482_ok : checkTreeNode 12 85 10 [4,6,0,1,0,0,7,8,0,3,2] [9] [] t77482 = true := by
  decide +kernel
def t77481 : CertTree := (.advance 0 2 t116652)
theorem t77481_ok : checkTreeNode 12 85 10 [4,6,0,1,0,8,7,0,9,3,2] [] [] t77481 = true := by
  dsimp only [t77481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116652_ok]
  decide +kernel
def t77480 : CertTree := (.advance 0 2 t116651)
theorem t77480_ok : checkTreeNode 12 85 10 [4,6,0,1,0,8,7,9,0,3,2] [] [] t77480 = true := by
  dsimp only [t77480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116651_ok]
  decide +kernel
def t77479 : CertTree := (.conflictDup 0 2 3 5)
theorem t77479_ok : checkTreeNode 12 85 10 [4,6,0,1,9,8,7,0,0,3,2] [] [] t77479 = true := by
  decide +kernel
def t77478 : CertTree := (.conflictDup 1 3 5 7)
theorem t77478_ok : checkTreeNode 12 85 10 [4,6,9,1,0,8,7,0,0,3,2] [] [] t77478 = true := by
  decide +kernel
def t77477 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t77477_ok : checkTreeNode 12 85 10 [4,6,0,1,0,8,7,0,0,3,2] [9] [] t77477 = true := by
  decide +kernel
def t77476 : CertTree := (.dual 4 [(1,p 0x890730d18a41220c4)] [])
theorem t77476_ok : checkTreeNode 12 85 10 [4,6,0,1,0,7,0,9,8,3,2] [] [] t77476 = true := by
  decide +kernel
def t77475 : CertTree := (.advance 0 2 t116650)
theorem t77475_ok : checkTreeNode 12 85 10 [4,6,0,1,0,7,9,0,8,3,2] [] [] t77475 = true := by
  dsimp only [t77475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116650_ok]
  decide +kernel
def t77474 : CertTree := (.conflictDup 0 2 3 5)
theorem t77474_ok : checkTreeNode 12 85 10 [4,6,0,1,9,7,0,0,8,3,2] [] [] t77474 = true := by
  decide +kernel
def t77473 : CertTree := (.conflictDup 0 2 2 4)
theorem t77473_ok : checkTreeNode 12 85 10 [4,6,9,1,0,7,0,0,8,3,2] [] [] t77473 = true := by
  decide +kernel
def t77472 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77472_ok : checkTreeNode 12 85 10 [4,6,0,1,0,7,0,0,8,3,2] [9] [] t77472 = true := by
  decide +kernel
def t77471 : CertTree := (.dual 4 [(1,p 0x890730d18a41220c4)] [])
theorem t77471_ok : checkTreeNode 12 85 10 [4,6,0,1,0,7,0,8,9,3,2] [] [] t77471 = true := by
  decide +kernel
def t77470 : CertTree := (.advance 0 2 t116649)
theorem t77470_ok : checkTreeNode 12 85 10 [4,6,0,1,0,7,9,8,0,3,2] [] [] t77470 = true := by
  dsimp only [t77470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116649_ok]
  decide +kernel
def t77469 : CertTree := (.conflictDup 0 2 3 5)
theorem t77469_ok : checkTreeNode 12 85 10 [4,6,0,1,9,7,0,8,0,3,2] [] [] t77469 = true := by
  decide +kernel
def t77468 : CertTree := (.conflictDup 0 2 2 4)
theorem t77468_ok : checkTreeNode 12 85 10 [4,6,9,1,0,7,0,8,0,3,2] [] [] t77468 = true := by
  decide +kernel
def t77467 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77467_ok : checkTreeNode 12 85 10 [4,6,0,1,0,7,0,8,0,3,2] [9] [] t77467 = true := by
  decide +kernel
def t77466 : CertTree := (.advance 0 2 t116648)
theorem t77466_ok : checkTreeNode 12 85 10 [4,6,0,1,0,7,8,0,9,3,2] [] [] t77466 = true := by
  dsimp only [t77466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116648_ok]
  decide +kernel
def t77465 : CertTree := (.advance 0 2 t116647)
theorem t77465_ok : checkTreeNode 12 85 10 [4,6,0,1,0,7,8,9,0,3,2] [] [] t77465 = true := by
  dsimp only [t77465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116647_ok]
  decide +kernel
def t77464 : CertTree := (.conflictDup 0 2 3 5)
theorem t77464_ok : checkTreeNode 12 85 10 [4,6,0,1,9,7,8,0,0,3,2] [] [] t77464 = true := by
  decide +kernel
def t77463 : CertTree := (.conflictDup 1 3 5 7)
theorem t77463_ok : checkTreeNode 12 85 10 [4,6,9,1,0,7,8,0,0,3,2] [] [] t77463 = true := by
  decide +kernel
def t77462 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t77462_ok : checkTreeNode 12 85 10 [4,6,0,1,0,7,8,0,0,3,2] [9] [] t77462 = true := by
  decide +kernel
def t41981 : CertTree := (.conflictDup 0 2 8 10)
theorem t41981_ok : checkTreeNode 12 85 9 [4,7,0,1,0,0,6,0,8,3,2] [] [] t41981 = true := by
  decide +kernel
def t41980 : CertTree := (.branch false t77512 [(2,t77513),(4,t77514),(5,t77515),(8,t77516)])
theorem t41980_ok : checkTreeNode 12 85 9 [4,7,0,1,0,0,6,8,0,3,2] [] [] t41980 = true := by
  dsimp only [t41980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77512_ok,t77513_ok,t77514_ok,t77515_ok,t77516_ok]
  decide +kernel
def t41979 : CertTree := (.branch false t77507 [(2,t77508),(4,t77509),(7,t77510),(8,t77511)])
theorem t41979_ok : checkTreeNode 12 85 9 [4,7,0,1,0,8,6,0,0,3,2] [] [] t41979 = true := by
  dsimp only [t41979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77507_ok,t77508_ok,t77509_ok,t77510_ok,t77511_ok]
  decide +kernel
def t41978 : CertTree := (.dual 10000 [(444,p 0xbae5a0e448314418834518828c2),(223,p 0xbae5a0e44731439882c518828c2),(444,p 0xbae4a0e44731439882c518820c2),(889,p 0x94a4318c)] [])
theorem t41978_ok : checkTreeNode 12 85 9 [4,7,0,1,8,0,6,0,0,3,2] [] [] t41978 = true := by
  decide +kernel
def t41977 : CertTree := (.dual 8 [(1,p 0x5d729072278e520528c2944),(1,p 0x318c)] [])
theorem t41977_ok : checkTreeNode 12 85 9 [4,7,8,1,0,0,6,0,0,3,2] [] [] t41977 = true := by
  decide +kernel
def t41976 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t41976_ok : checkTreeNode 12 85 9 [4,7,0,1,0,0,6,0,0,3,2] [8] [] t41976 = true := by
  decide +kernel
def t41975 : CertTree := (.conflictDup 0 2 8 10)
theorem t41975_ok : checkTreeNode 12 85 9 [4,7,0,1,0,6,0,0,8,3,2] [] [] t41975 = true := by
  decide +kernel
def t41974 : CertTree := (.branch false t77502 [(2,t77503),(4,t77504),(6,t77505),(8,t77506)])
theorem t41974_ok : checkTreeNode 12 85 9 [4,7,0,1,0,6,0,8,0,3,2] [] [] t41974 = true := by
  dsimp only [t41974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77502_ok,t77503_ok,t77504_ok,t77505_ok,t77506_ok]
  decide +kernel
def t41973 : CertTree := (.branch false t77497 [(2,t77498),(4,t77499),(7,t77500),(8,t77501)])
theorem t41973_ok : checkTreeNode 12 85 9 [4,7,0,1,0,6,8,0,0,3,2] [] [] t41973 = true := by
  dsimp only [t41973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77497_ok,t77498_ok,t77499_ok,t77500_ok,t77501_ok]
  decide +kernel
def t41972 : CertTree := (.dual 16 [(1,p 0xbaeb92730839441c834618830c2),(2,p 0x1744739c20c6),(2,p 0x2239ce)] [])
theorem t41972_ok : checkTreeNode 12 85 9 [4,7,0,1,8,6,0,0,0,3,2] [] [] t41972 = true := by
  decide +kernel
def t41971 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t41971_ok : checkTreeNode 12 85 9 [4,7,8,1,0,6,0,0,0,3,2] [] [] t41971 = true := by
  decide +kernel
def t41970 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t41970_ok : checkTreeNode 12 85 9 [4,7,0,1,0,6,0,0,0,3,2] [8] [] t41970 = true := by
  decide +kernel
def t41969 : CertTree := (.dual 10005 [(455,p 0x2e9a2414834518828c2),(909,p 0x2689a314824418820c2),(454,p 0x6962948)] [])
theorem t41969_ok : checkTreeNode 12 85 9 [4,6,0,1,0,0,0,7,8,3,2] [] [] t41969 = true := by
  decide +kernel
def t41968 : CertTree := (.branch false t77492 [(2,t77493),(4,t77494),(5,t77495),(8,t77496)])
theorem t41968_ok : checkTreeNode 12 85 9 [4,6,0,1,0,0,8,7,0,3,2] [] [] t41968 = true := by
  dsimp only [t41968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77492_ok,t77493_ok,t77494_ok,t77495_ok,t77496_ok]
  decide +kernel
def t41967 : CertTree := (.branch false t77487 [(2,t77488),(4,t77489),(6,t77490),(8,t77491)])
theorem t41967_ok : checkTreeNode 12 85 9 [4,6,0,1,0,8,0,7,0,3,2] [] [] t41967 = true := by
  dsimp only [t41967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77487_ok,t77488_ok,t77489_ok,t77490_ok,t77491_ok]
  decide +kernel
def t41966 : CertTree := (.dual 10002 [(741,p 0xb9694174c8314418834518828c2),(370,p 0xb9694113c631431882c418820c2),(370,p 0x94a4318c)] [])
theorem t41966_ok : checkTreeNode 12 85 9 [4,6,0,1,8,0,0,7,0,3,2] [] [] t41966 = true := by
  decide +kernel
def t41965 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t41965_ok : checkTreeNode 12 85 9 [4,6,8,1,0,0,0,7,0,3,2] [] [] t41965 = true := by
  decide +kernel
def t41964 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41964_ok : checkTreeNode 12 85 9 [4,6,0,1,0,0,0,7,0,3,2] [8] [] t41964 = true := by
  decide +kernel
def t41963 : CertTree := (.dual 10 [(1,p 0x5cb41c89e39482c518820c2),(1,p 0x10840f2c529020c6)] [])
theorem t41963_ok : checkTreeNode 12 85 9 [4,6,0,1,0,0,7,0,8,3,2] [] [] t41963 = true := by
  decide +kernel
def t41962 : CertTree := (.branch false t77482 [(2,t77483),(4,t77484),(5,t77485),(8,t77486)])
theorem t41962_ok : checkTreeNode 12 85 9 [4,6,0,1,0,0,7,8,0,3,2] [] [] t41962 = true := by
  dsimp only [t41962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77482_ok,t77483_ok,t77484_ok,t77485_ok,t77486_ok]
  decide +kernel
def t41961 : CertTree := (.branch false t77477 [(2,t77478),(4,t77479),(7,t77480),(8,t77481)])
theorem t41961_ok : checkTreeNode 12 85 9 [4,6,0,1,0,8,7,0,0,3,2] [] [] t41961 = true := by
  dsimp only [t41961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77477_ok,t77478_ok,t77479_ok,t77480_ok,t77481_ok]
  decide +kernel
def t41960 : CertTree := (.dual 10000 [(444,p 0xbae5a0e448314418834518828c2),(223,p 0xbae5a0e44731439882c518828c2),(444,p 0xbae4a0e44731439882c518820c2),(889,p 0x94a4318c)] [])
theorem t41960_ok : checkTreeNode 12 85 9 [4,6,0,1,8,0,7,0,0,3,2] [] [] t41960 = true := by
  decide +kernel
def t41959 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t41959_ok : checkTreeNode 12 85 9 [4,6,8,1,0,0,7,0,0,3,2] [] [] t41959 = true := by
  decide +kernel
def t41958 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t41958_ok : checkTreeNode 12 85 9 [4,6,0,1,0,0,7,0,0,3,2] [8] [] t41958 = true := by
  decide +kernel
def t41957 : CertTree := (.branch false t77472 [(2,t77473),(4,t77474),(6,t77475),(7,t77476)])
theorem t41957_ok : checkTreeNode 12 85 9 [4,6,0,1,0,7,0,0,8,3,2] [] [] t41957 = true := by
  dsimp only [t41957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77472_ok,t77473_ok,t77474_ok,t77475_ok,t77476_ok]
  decide +kernel
def t41956 : CertTree := (.branch false t77467 [(2,t77468),(4,t77469),(6,t77470),(8,t77471)])
theorem t41956_ok : checkTreeNode 12 85 9 [4,6,0,1,0,7,0,8,0,3,2] [] [] t41956 = true := by
  dsimp only [t41956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77467_ok,t77468_ok,t77469_ok,t77470_ok,t77471_ok]
  decide +kernel
def t41955 : CertTree := (.branch false t77462 [(2,t77463),(4,t77464),(7,t77465),(8,t77466)])
theorem t41955_ok : checkTreeNode 12 85 9 [4,6,0,1,0,7,8,0,0,3,2] [] [] t41955 = true := by
  dsimp only [t41955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77462_ok,t77463_ok,t77464_ok,t77465_ok,t77466_ok]
  decide +kernel
def t41954 : CertTree := (.dual 8 [(1,p 0xbae990730739439c82c518820c2),(1,p 0x9a239ce)] [])
theorem t41954_ok : checkTreeNode 12 85 9 [4,6,0,1,8,7,0,0,0,3,2] [] [] t41954 = true := by
  decide +kernel
def t41953 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t41953_ok : checkTreeNode 12 85 9 [4,6,8,1,0,7,0,0,0,3,2] [] [] t41953 = true := by
  decide +kernel
def t41952 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t41952_ok : checkTreeNode 12 85 9 [4,6,0,1,0,7,0,0,0,3,2] [8] [] t41952 = true := by
  decide +kernel
def t20875 : CertTree := (.dual 11 [(1,p 0xb9683913c72905922082),(2,p 0x10840f2c529048a1082)] [])
theorem t20875_ok : checkTreeNode 12 85 8 [4,0,0,1,0,0,6,0,7,3,2] [] [] t20875 = true := by
  decide +kernel
def t20874 : CertTree := (.dual 10003 [(526,p 0x172d281693934482906962882),(527,p 0x172d281693913c72905922082),(526,p 0x631848a1082)] [])
theorem t20874_ok : checkTreeNode 12 85 8 [4,0,0,1,0,0,6,7,0,3,2] [] [] t20874 = true := by
  decide +kernel
def t20873 : CertTree := (.dual 7 [(1,p 0x175c941c420c3c72905922082)] [])
theorem t20873_ok : checkTreeNode 12 85 8 [4,0,0,1,0,7,6,0,0,3,2] [] [] t20873 = true := by
  decide +kernel
def t20872 : CertTree := (.dual 5000 [(284,p 0x175cb41c99062873106962882),(199,p 0x175cb41c88e62873106962882),(85,p 0x5c842078e628731048a1082),(57,p 0x525218c60a1082)] [])
theorem t20872_ok : checkTreeNode 12 85 8 [4,0,0,1,7,0,6,0,0,3,2] [] [] t20872 = true := by
  decide +kernel
def t20871 : CertTree := (.dual 9999 [(385,p 0x175ca41c89e394818a3162082),(769,p 0x175c941c89e314814a3122082),(384,p 0x174c841c89a314814a3122082),(385,p 0x63181084)] [])
theorem t20871_ok : checkTreeNode 12 85 8 [4,0,7,1,0,0,6,0,0,3,2] [] [] t20871 = true := by
  decide +kernel
def t20870 : CertTree := (.branch false t41976 [(2,t41977),(4,t41978),(5,t41979),(7,t41980),(8,t41981)])
theorem t20870_ok : checkTreeNode 12 85 8 [4,7,0,1,0,0,6,0,0,3,2] [] [] t20870 = true := by
  dsimp only [t20870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41976_ok,t41977_ok,t41978_ok,t41979_ok,t41980_ok,t41981_ok]
  decide +kernel
def t20869 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t20869_ok : checkTreeNode 12 85 8 [4,0,0,1,0,0,6,0,0,3,2] [7] [] t20869 = true := by
  decide +kernel
def t20868 : CertTree := (.dual 7 [(1,p 0xba641cc3c72905922082)] [])
theorem t20868_ok : checkTreeNode 12 85 8 [4,0,0,1,0,6,0,0,7,3,2] [] [] t20868 = true := by
  decide +kernel
def t20867 : CertTree := (.dual 84 [(3,p 0x172d282e59cc44829069a2882),(1,p 0x172d282641cc3c72906962082),(5,p 0x172d282641cc3c62905922082),(1,p 0x172d282241cc3c62905922082)] [])
theorem t20867_ok : checkTreeNode 12 85 8 [4,0,0,1,0,6,0,7,0,3,2] [] [] t20867 = true := by
  decide +kernel
def t20866 : CertTree := (.dual 7 [(1,p 0x175c941c420c3c72905922082)] [])
theorem t20866_ok : checkTreeNode 12 85 8 [4,0,0,1,0,6,7,0,0,3,2] [] [] t20866 = true := by
  decide +kernel
def t20865 : CertTree := (.dual 9997 [(833,p 0x175d724e610728839069a3082),(1667,p 0x94a41084)] [])
theorem t20865_ok : checkTreeNode 12 85 8 [4,0,0,1,7,6,0,0,0,3,2] [] [] t20865 = true := by
  decide +kernel
def t20864 : CertTree := (.dual 10002 [(238,p 0x175d320e61e394818a3122082),(714,p 0x175d320e61e314814a3122082),(238,p 0x175d120e61e314814a3122082),(477,p 0x174d120e61a314814a3122082),(952,p 0x39ce)] [])
theorem t20864_ok : checkTreeNode 12 85 8 [4,0,7,1,0,6,0,0,0,3,2] [] [] t20864 = true := by
  decide +kernel
def t20863 : CertTree := (.branch false t41970 [(2,t41971),(4,t41972),(6,t41973),(7,t41974),(8,t41975)])
theorem t20863_ok : checkTreeNode 12 85 8 [4,7,0,1,0,6,0,0,0,3,2] [] [] t20863 = true := by
  dsimp only [t20863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41970_ok,t41971_ok,t41972_ok,t41973_ok,t41974_ok,t41975_ok]
  decide +kernel
def t20862 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t20862_ok : checkTreeNode 12 85 8 [4,0,0,1,0,6,0,0,0,3,2] [7] [] t20862 = true := by
  decide +kernel
def t20861 : CertTree := (.conflictDup 0 2 8 10)
theorem t20861_ok : checkTreeNode 12 85 8 [4,6,0,1,0,0,0,0,7,3,2] [] [] t20861 = true := by
  decide +kernel
def t20860 : CertTree := (.branch false t41964 [(2,t41965),(4,t41966),(5,t41967),(6,t41968),(8,t41969)])
theorem t20860_ok : checkTreeNode 12 85 8 [4,6,0,1,0,0,0,7,0,3,2] [] [] t20860 = true := by
  dsimp only [t20860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41964_ok,t41965_ok,t41966_ok,t41967_ok,t41968_ok,t41969_ok]
  decide +kernel
def t20859 : CertTree := (.branch false t41958 [(2,t41959),(4,t41960),(5,t41961),(7,t41962),(8,t41963)])
theorem t20859_ok : checkTreeNode 12 85 8 [4,6,0,1,0,0,7,0,0,3,2] [] [] t20859 = true := by
  dsimp only [t20859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41958_ok,t41959_ok,t41960_ok,t41961_ok,t41962_ok,t41963_ok]
  decide +kernel
def t20858 : CertTree := (.branch false t41952 [(2,t41953),(4,t41954),(6,t41955),(7,t41956),(8,t41957)])
theorem t20858_ok : checkTreeNode 12 85 8 [4,6,0,1,0,7,0,0,0,3,2] [] [] t20858 = true := by
  dsimp only [t20858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41952_ok,t41953_ok,t41954_ok,t41955_ok,t41956_ok,t41957_ok]
  decide +kernel
def t20857 : CertTree := (.dual 9 [(1,p 0x175d344731439882c518828c2),(2,p 0x2689e318c)] [])
theorem t20857_ok : checkTreeNode 12 85 8 [4,6,0,1,7,0,0,0,0,3,2] [] [] t20857 = true := by
  decide +kernel
def t20856 : CertTree := (.dual 48 [(2,p 0x175d74d11ca40c51852882942),(1,p 0x5d74d13c62902946),(2,p 0x2eba289e3148),(3,p 0x2e8a279a2948),(1,p 0x2279a294a)] [])
theorem t20856_ok : checkTreeNode 12 85 8 [4,6,7,1,0,0,0,0,0,3,2] [] [] t20856 = true := by
  decide +kernel
def t20855 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t20855_ok : checkTreeNode 12 85 8 [4,6,0,1,0,0,0,0,0,3,2] [7] [] t20855 = true := by
  decide +kernel
def t9821 : CertTree := (.dual 10000 [(296,p 0x175d33c72906962082),(74,p 0x174d13c72906962082),(667,p 0x174d13c62905922082),(74,p 0x1744f3c62905922082),(741,p 0x113cf2c529048a1082),(741,p 0x113cd14a50a1082)] [])
theorem t9821_ok : checkTreeNode 12 85 7 [4,0,0,1,0,0,0,0,6,3,2] [] [] t9821 = true := by
  decide +kernel
def t9820 : CertTree := (.dual 17 [(1,p 0x2e5a505d54482906962882),(1,p 0x2e5a504513462905922082)] [])
theorem t9820_ok : checkTreeNode 12 85 7 [4,0,0,1,0,0,0,6,0,3,2] [] [] t9820 = true := by
  decide +kernel
def t9819 : CertTree := (.branch false t20869 [(1,t20870),(2,t20871),(4,t20872),(5,t20873),(7,t20874),(8,t20875)])
theorem t9819_ok : checkTreeNode 12 85 7 [4,0,0,1,0,0,6,0,0,3,2] [] [] t9819 = true := by
  dsimp only [t9819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20869_ok,t20870_ok,t20871_ok,t20872_ok,t20873_ok,t20874_ok,t20875_ok]
  decide +kernel
def t9818 : CertTree := (.branch false t20862 [(1,t20863),(2,t20864),(4,t20865),(6,t20866),(7,t20867),(8,t20868)])
theorem t9818_ok : checkTreeNode 12 85 7 [4,0,0,1,0,6,0,0,0,3,2] [] [] t9818 = true := by
  dsimp only [t9818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20862_ok,t20863_ok,t20864_ok,t20865_ok,t20866_ok,t20867_ok,t20868_ok]
  decide +kernel
def t9817 : CertTree := (.dual 10002 [(531,p 0x2ebae99062873106962882),(439,p 0x2eba688e62873106962882),(151,p 0x2ea9e68c628631048a1082),(19,p 0xba679a318a18c40a1082),(15,p 0xaa679a318a18c40a1082),(19,p 0xaa279a318a18c40a1082),(351,p 0x1544f18c60a1082),(195,p 0x44f18c60a1082),(20,p 0xf18c60a1082),(317,p 0x1ce70a1082),(34,p 0xa1082)] [])
theorem t9817_ok : checkTreeNode 12 85 7 [4,0,0,1,6,0,0,0,0,3,2] [] [] t9817 = true := by
  decide +kernel
def t9816 : CertTree := (.dual 10001 [(60,p 0x2eba689e39481ca3162882),(181,p 0x2eba689e39481ca3122082),(964,p 0x2eba689e314814a3122082),(60,p 0x2eaa689e314814a3122082),(181,p 0x2e9a289e314814a3122082),(120,p 0x174513cd14a4122082),(121,p 0x4d144f14a50e1882)] [])
theorem t9816_ok : checkTreeNode 12 85 7 [4,0,6,1,0,0,0,0,0,3,2] [] [] t9816 = true := by
  decide +kernel
def t9815 : CertTree := (.branch false t20855 [(2,t20856),(4,t20857),(5,t20858),(6,t20859),(7,t20860),(8,t20861)])
theorem t9815_ok : checkTreeNode 12 85 7 [4,6,0,1,0,0,0,0,0,3,2] [] [] t9815 = true := by
  dsimp only [t9815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20855_ok,t20856_ok,t20857_ok,t20858_ok,t20859_ok,t20860_ok,t20861_ok]
  decide +kernel
def t9814 : CertTree := (.dual 48 [(2,p 0x5d75d34472906962882),(1,p 0x5d74d13c62905922082),(2,p 0x5d74513c62904922082),(3,p 0x5d144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t9814_ok : checkTreeNode 12 85 7 [4,0,0,1,0,0,0,0,0,3,2] [6] [] t9814 = true := by
  decide +kernel
def t3929 : CertTree := (.branch false t9814 [(1,t9815),(2,t9816),(4,t9817),(5,t9818),(6,t9819),(7,t9820),(8,t9821)])
theorem t3929_ok : checkTreeNode 12 85 6 [4,0,0,1,0,0,0,0,0,3,2] [] [] t3929 = true := by
  dsimp only [t3929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9814_ok,t9815_ok,t9816_ok,t9817_ok,t9818_ok,t9819_ok,t9820_ok,t9821_ok]
  decide +kernel
def t1285 : CertTree := (.dual 10003 [(714,p 0x2e9a278e520b249),(715,p 0x2e9a278c520b249),(357,p 0x1e7962948145),(714,p 0x143)] [])
theorem t1285_ok : checkTreeNode 12 85 5 [0,0,0,1,0,0,0,0,4,3,2] [] [] t1285 = true := by
  decide +kernel
def t1284 : CertTree := (.dual 9999 [(606,p 0x5cb4a0ba6890520d2cb),(303,p 0x5cb4a09a268c520b249),(303,p 0x5cb4a08a268c5209249),(303,p 0x318c145),(455,p 0x143)] [])
theorem t1284_ok : checkTreeNode 12 85 5 [0,0,0,1,0,0,0,4,0,3,2] [] [] t1284 = true := by
  decide +kernel
def t1283 : CertTree := (.dual 10003 [(476,p 0x5d72d072278e520b249),(953,p 0x5d525072278e520b249),(1428,p 0x143)] [])
theorem t1283_ok : checkTreeNode 12 85 5 [0,0,0,1,0,0,4,0,0,3,2] [] [] t1283 = true := by
  decide +kernel
def t1282 : CertTree := (.dual 10003 [(1429,p 0x5d74c839878e520b249),(1428,p 0x143)] [])
theorem t1282_ok : checkTreeNode 12 85 5 [0,0,0,1,0,4,0,0,0,3,2] [] [] t1282 = true := by
  decide +kernel
def t1281 : CertTree := (.conflictDup 3 5 9 11)
theorem t1281_ok : checkTreeNode 12 85 5 [0,0,0,1,4,0,0,0,0,3,2] [] [] t1281 = true := by
  decide +kernel
def t1280 : CertTree := (.conflictDup 2 4 9 11)
theorem t1280_ok : checkTreeNode 12 85 5 [0,0,4,1,0,0,0,0,0,3,2] [] [] t1280 = true := by
  decide +kernel
def t1279 : CertTree := (.dual 8 [(1,p 0x5d75513c729058a3109),(1,p 0xc6305),(2,p 0x3)] [])
theorem t1279_ok : checkTreeNode 12 85 5 [0,4,0,1,0,0,0,0,0,3,2] [] [] t1279 = true := by
  decide +kernel
def t1278 : CertTree := (.advance 9 11 t3929)
theorem t1278_ok : checkTreeNode 12 85 5 [4,0,0,1,0,0,0,0,0,3,2] [] [] t1278 = true := by
  dsimp only [t1278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3929_ok]
  decide +kernel
def t1277 : CertTree := (.dual 48 [(2,p 0xbaeba688e520d2cb),(1,p 0xbae9a278c520b249),(2,p 0xbae8a278c5209249),(3,p 0xba289e68a52071c7),(1,p 0x2279a294a145),(15,p 0x3)] [])
theorem t1277_ok : checkTreeNode 12 85 5 [0,0,0,1,0,0,0,0,0,3,2] [4] [] t1277 = true := by
  decide +kernel
def t311 : CertTree := (.dual 48 [(2,p 0x5d75d75d320c51e6962882),(1,p 0x5d75d74d11cc51a5922082),(2,p 0x5d75d74511cc51a4922082),(3,p 0x5d75d144f18c51638e1882),(1,p 0x5cb52889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t311_ok : checkTreeNode 12 85 4 [2,0,0,0,1,0,0,0,0,0,0] [3] [] t311 = true := by
  decide +kernel
def t310 : CertTree := (.branch false t1277 [(0,t1278),(1,t1279),(2,t1280),(4,t1281),(5,t1282),(6,t1283),(7,t1284),(8,t1285)])
theorem t310_ok : checkTreeNode 12 85 4 [0,0,0,1,0,0,0,0,0,3,2] [] [] t310 = true := by
  dsimp only [t310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1277_ok,t1278_ok,t1279_ok,t1280_ok,t1281_ok,t1282_ok,t1283_ok,t1284_ok,t1285_ok]
  decide +kernel
end Pure12L85
