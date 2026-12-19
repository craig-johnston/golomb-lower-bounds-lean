import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208184 : CertTree := (.conflictDup 1 3 8 11)
theorem t208184_ok : checkTreeNode 12 85 16 [1,2,15,5,9,12,8,10,6,7,4] [] [] t208184 = true := by
  decide +kernel
def t208183 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208183_ok : checkTreeNode 12 85 16 [1,2,0,5,9,12,8,10,6,7,4] [15] [] t208183 = true := by
  decide +kernel
def t201757 : CertTree := (.branch false t208183 [(2,t208184)])
theorem t201757_ok : checkTreeNode 12 85 15 [1,2,0,5,9,12,8,10,6,7,4] [] [] t201757 = true := by
  dsimp only [t201757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208183_ok,t208184_ok]
  decide +kernel
def t186924 : CertTree := (.advance 3 5 t201757)
theorem t186924_ok : checkTreeNode 12 85 14 [1,2,0,5,9,12,8,10,6,7,4] [] [] t186924 = true := by
  dsimp only [t186924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201757_ok]
  decide +kernel
def t158668 : CertTree := (.conflictDup 5 7 7 10)
theorem t158668_ok : checkTreeNode 12 85 13 [1,2,0,5,10,9,12,8,6,7,4] [] [] t158668 = true := by
  decide +kernel
def t158667 : CertTree := (.conflictDup 2 4 8 11)
theorem t158667_ok : checkTreeNode 12 85 13 [1,2,12,5,10,9,0,8,6,7,4] [] [] t158667 = true := by
  decide +kernel
def t158666 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158666_ok : checkTreeNode 12 85 13 [1,2,0,5,10,9,0,8,6,7,4] [12] [] t158666 = true := by
  decide +kernel
def t158665 : CertTree := (.advance 8 10 t186924)
theorem t158665_ok : checkTreeNode 12 85 13 [1,2,0,5,9,12,8,10,6,7,4] [] [] t158665 = true := by
  dsimp only [t158665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186924_ok]
  decide +kernel
def t158664 : CertTree := (.conflictDup 2 4 8 11)
theorem t158664_ok : checkTreeNode 12 85 13 [1,2,12,5,9,0,8,10,6,7,4] [] [] t158664 = true := by
  decide +kernel
def t158663 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158663_ok : checkTreeNode 12 85 13 [1,2,0,5,9,0,8,10,6,7,4] [12] [] t158663 = true := by
  decide +kernel
def t158662 : CertTree := (.conflictDup 5 7 7 9)
theorem t158662_ok : checkTreeNode 12 85 13 [1,2,0,5,9,10,8,12,6,7,4] [] [] t158662 = true := by
  decide +kernel
def t158661 : CertTree := (.conflictDup 2 4 8 11)
theorem t158661_ok : checkTreeNode 12 85 13 [1,2,12,5,9,10,8,0,6,7,4] [] [] t158661 = true := by
  decide +kernel
def t158660 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158660_ok : checkTreeNode 12 85 13 [1,2,0,5,9,10,8,0,6,7,4] [12] [] t158660 = true := by
  decide +kernel
def t158659 : CertTree := (.conflictDup 3 5 8 11)
theorem t158659_ok : checkTreeNode 12 85 13 [1,2,0,5,12,8,10,9,6,7,4] [] [] t158659 = true := by
  decide +kernel
def t158658 : CertTree := (.conflictDup 2 4 8 11)
theorem t158658_ok : checkTreeNode 12 85 13 [1,2,12,5,0,8,10,9,6,7,4] [] [] t158658 = true := by
  decide +kernel
def t158657 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158657_ok : checkTreeNode 12 85 13 [1,2,0,5,0,8,10,9,6,7,4] [12] [] t158657 = true := by
  decide +kernel
def t119391 : CertTree := (.branch false t158666 [(2,t158667),(6,t158668)])
theorem t119391_ok : checkTreeNode 12 85 12 [1,2,0,5,10,9,0,8,6,7,4] [] [] t119391 = true := by
  dsimp only [t119391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158666_ok,t158667_ok,t158668_ok]
  decide +kernel
def t119390 : CertTree := (.branch false t158663 [(2,t158664),(5,t158665)])
theorem t119390_ok : checkTreeNode 12 85 12 [1,2,0,5,9,0,8,10,6,7,4] [] [] t119390 = true := by
  dsimp only [t119390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158663_ok,t158664_ok,t158665_ok]
  decide +kernel
def t119389 : CertTree := (.branch false t158660 [(2,t158661),(7,t158662)])
theorem t119389_ok : checkTreeNode 12 85 12 [1,2,0,5,9,10,8,0,6,7,4] [] [] t119389 = true := by
  dsimp only [t119389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158660_ok,t158661_ok,t158662_ok]
  decide +kernel
def t119388 : CertTree := (.branch false t158657 [(2,t158658),(4,t158659)])
theorem t119388_ok : checkTreeNode 12 85 12 [1,2,0,5,0,8,10,9,6,7,4] [] [] t119388 = true := by
  dsimp only [t119388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158657_ok,t158658_ok,t158659_ok]
  decide +kernel
def t119387 : CertTree := (.conflictDup 6 8 8 11)
theorem t119387_ok : checkTreeNode 12 85 12 [1,2,0,5,10,9,11,7,6,8,4] [] [] t119387 = true := by
  decide +kernel
def t119386 : CertTree := (.conflictDup 1 4 8 11)
theorem t119386_ok : checkTreeNode 12 85 12 [1,2,11,5,10,9,0,7,6,8,4] [] [] t119386 = true := by
  decide +kernel
def t119385 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119385_ok : checkTreeNode 12 85 12 [1,2,0,5,10,9,0,7,6,8,4] [11] [] t119385 = true := by
  decide +kernel
def t119384 : CertTree := (.conflictDup 6 8 8 11)
theorem t119384_ok : checkTreeNode 12 85 12 [1,2,0,5,10,9,7,11,6,8,4] [] [] t119384 = true := by
  decide +kernel
def t119383 : CertTree := (.conflictDup 1 4 8 11)
theorem t119383_ok : checkTreeNode 12 85 12 [1,2,11,5,10,9,7,0,6,8,4] [] [] t119383 = true := by
  decide +kernel
def t119382 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t119382_ok : checkTreeNode 12 85 12 [1,2,0,5,10,9,7,0,6,8,4] [11] [] t119382 = true := by
  decide +kernel
def t119381 : CertTree := (.conflictDup 4 6 8 11)
theorem t119381_ok : checkTreeNode 12 85 12 [1,2,0,5,11,7,10,9,6,8,4] [] [] t119381 = true := by
  decide +kernel
def t119380 : CertTree := (.conflictDup 1 4 8 11)
theorem t119380_ok : checkTreeNode 12 85 12 [1,2,11,5,0,7,10,9,6,8,4] [] [] t119380 = true := by
  decide +kernel
def t119379 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t119379_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,10,9,6,8,4] [11] [] t119379 = true := by
  decide +kernel
def t119378 : CertTree := (.conflictDup 4 6 7 9)
theorem t119378_ok : checkTreeNode 12 85 12 [1,2,0,5,10,7,9,11,6,8,4] [] [] t119378 = true := by
  decide +kernel
def t119377 : CertTree := (.conflictDup 1 4 8 11)
theorem t119377_ok : checkTreeNode 12 85 12 [1,2,11,5,10,7,9,0,6,8,4] [] [] t119377 = true := by
  decide +kernel
def t119376 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t119376_ok : checkTreeNode 12 85 12 [1,2,0,5,10,7,9,0,6,8,4] [11] [] t119376 = true := by
  decide +kernel
def t119375 : CertTree := (.conflictDup 6 8 8 11)
theorem t119375_ok : checkTreeNode 12 85 12 [1,2,0,5,7,10,11,8,6,9,4] [] [] t119375 = true := by
  decide +kernel
def t119374 : CertTree := (.conflictDup 1 3 9 11)
theorem t119374_ok : checkTreeNode 12 85 12 [1,2,11,5,7,10,0,8,6,9,4] [] [] t119374 = true := by
  decide +kernel
def t119373 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119373_ok : checkTreeNode 12 85 12 [1,2,0,5,7,10,0,8,6,9,4] [11] [] t119373 = true := by
  decide +kernel
def t119372 : CertTree := (.conflictDup 6 8 8 11)
theorem t119372_ok : checkTreeNode 12 85 12 [1,2,0,5,7,10,8,11,6,9,4] [] [] t119372 = true := by
  decide +kernel
def t119371 : CertTree := (.conflictDup 1 3 9 11)
theorem t119371_ok : checkTreeNode 12 85 12 [1,2,11,5,7,10,8,0,6,9,4] [] [] t119371 = true := by
  decide +kernel
def t119370 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t119370_ok : checkTreeNode 12 85 12 [1,2,0,5,7,10,8,0,6,9,4] [11] [] t119370 = true := by
  decide +kernel
def t81668 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t81668_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,10,8,6,7,4] [] [] t81668 = true := by
  decide +kernel
def t81667 : CertTree := (.advance 9 11 t119391)
theorem t81667_ok : checkTreeNode 12 85 11 [1,2,0,5,10,9,0,8,6,7,4] [] [] t81667 = true := by
  dsimp only [t81667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119391_ok]
  decide +kernel
def t81666 : CertTree := (.conflictDup 1 4 8 11)
theorem t81666_ok : checkTreeNode 12 85 11 [1,2,10,5,0,9,0,8,6,7,4] [] [] t81666 = true := by
  decide +kernel
def t81665 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81665_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,0,8,6,7,4] [10] [] t81665 = true := by
  decide +kernel
def t81664 : CertTree := (.advance 9 11 t119390)
theorem t81664_ok : checkTreeNode 12 85 11 [1,2,0,5,9,0,8,10,6,7,4] [] [] t81664 = true := by
  dsimp only [t81664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119390_ok]
  decide +kernel
def t81663 : CertTree := (.advance 9 11 t119389)
theorem t81663_ok : checkTreeNode 12 85 11 [1,2,0,5,9,10,8,0,6,7,4] [] [] t81663 = true := by
  dsimp only [t81663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119389_ok]
  decide +kernel
def t81662 : CertTree := (.conflictDup 1 4 8 11)
theorem t81662_ok : checkTreeNode 12 85 11 [1,2,10,5,9,0,8,0,6,7,4] [] [] t81662 = true := by
  decide +kernel
def t81661 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81661_ok : checkTreeNode 12 85 11 [1,2,0,5,9,0,8,0,6,7,4] [10] [] t81661 = true := by
  decide +kernel
def t81660 : CertTree := (.advance 9 11 t119388)
theorem t81660_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,10,9,6,7,4] [] [] t81660 = true := by
  dsimp only [t81660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119388_ok]
  decide +kernel
def t81659 : CertTree := (.conflictDup 3 5 7 9)
theorem t81659_ok : checkTreeNode 12 85 11 [1,2,0,5,10,8,0,9,6,7,4] [] [] t81659 = true := by
  decide +kernel
def t81658 : CertTree := (.conflictDup 1 4 8 11)
theorem t81658_ok : checkTreeNode 12 85 11 [1,2,10,5,0,8,0,9,6,7,4] [] [] t81658 = true := by
  decide +kernel
def t81657 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81657_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,0,9,6,7,4] [10] [] t81657 = true := by
  decide +kernel
def t81656 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t81656_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,10,7,6,8,4] [] [] t81656 = true := by
  decide +kernel
def t81655 : CertTree := (.branch false t119385 [(2,t119386),(6,t119387)])
theorem t81655_ok : checkTreeNode 12 85 11 [1,2,0,5,10,9,0,7,6,8,4] [] [] t81655 = true := by
  dsimp only [t81655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119385_ok,t119386_ok,t119387_ok]
  decide +kernel
def t81654 : CertTree := (.conflictDup 1 3 9 11)
theorem t81654_ok : checkTreeNode 12 85 11 [1,2,10,5,0,9,0,7,6,8,4] [] [] t81654 = true := by
  decide +kernel
def t81653 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81653_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,0,7,6,8,4] [10] [] t81653 = true := by
  decide +kernel
def t81652 : CertTree := (.conflictDup 3 5 9 11)
theorem t81652_ok : checkTreeNode 12 85 11 [1,2,0,5,9,8,0,7,6,10,4] [] [] t81652 = true := by
  decide +kernel
def t81651 : CertTree := (.conflictDup 4 6 6 8)
theorem t81651_ok : checkTreeNode 12 85 11 [1,2,0,5,9,8,10,7,6,0,4] [] [] t81651 = true := by
  decide +kernel
def t81650 : CertTree := (.conflictDup 0 3 7 9)
theorem t81650_ok : checkTreeNode 12 85 11 [1,2,10,5,9,8,0,7,6,0,4] [] [] t81650 = true := by
  decide +kernel
def t81649 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t81649_ok : checkTreeNode 12 85 11 [1,2,0,5,9,8,0,7,6,0,4] [10] [] t81649 = true := by
  decide +kernel
def t81648 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t81648_ok : checkTreeNode 12 85 11 [1,2,0,5,0,10,7,9,6,8,4] [] [] t81648 = true := by
  decide +kernel
def t81647 : CertTree := (.conflictDup 3 5 7 9)
theorem t81647_ok : checkTreeNode 12 85 11 [1,2,0,5,10,0,7,9,6,8,4] [] [] t81647 = true := by
  decide +kernel
def t81646 : CertTree := (.conflictDup 1 3 9 11)
theorem t81646_ok : checkTreeNode 12 85 11 [1,2,10,5,0,0,7,9,6,8,4] [] [] t81646 = true := by
  decide +kernel
def t81645 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t81645_ok : checkTreeNode 12 85 11 [1,2,0,5,0,0,7,9,6,8,4] [10] [] t81645 = true := by
  decide +kernel
def t81644 : CertTree := (.conflictDup 5 7 7 9)
theorem t81644_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,7,10,6,8,4] [] [] t81644 = true := by
  decide +kernel
def t81643 : CertTree := (.branch false t119382 [(2,t119383),(7,t119384)])
theorem t81643_ok : checkTreeNode 12 85 11 [1,2,0,5,10,9,7,0,6,8,4] [] [] t81643 = true := by
  dsimp only [t81643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119382_ok,t119383_ok,t119384_ok]
  decide +kernel
def t81642 : CertTree := (.conflictDup 1 3 9 11)
theorem t81642_ok : checkTreeNode 12 85 11 [1,2,10,5,0,9,7,0,6,8,4] [] [] t81642 = true := by
  decide +kernel
def t81641 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t81641_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,7,0,6,8,4] [10] [] t81641 = true := by
  decide +kernel
def t81640 : CertTree := (.conflictDup 3 5 9 11)
theorem t81640_ok : checkTreeNode 12 85 11 [1,2,0,5,9,8,7,0,6,10,4] [] [] t81640 = true := by
  decide +kernel
def t81639 : CertTree := (.conflictDup 4 6 6 8)
theorem t81639_ok : checkTreeNode 12 85 11 [1,2,0,5,9,8,7,10,6,0,4] [] [] t81639 = true := by
  decide +kernel
def t81638 : CertTree := (.conflictDup 2 4 5 7)
theorem t81638_ok : checkTreeNode 12 85 11 [1,2,10,5,9,8,7,0,6,0,4] [] [] t81638 = true := by
  decide +kernel
def t81637 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81637_ok : checkTreeNode 12 85 11 [1,2,0,5,9,8,7,0,6,0,4] [10] [] t81637 = true := by
  decide +kernel
def t81636 : CertTree := (.conflictDup 5 7 8 10)
theorem t81636_ok : checkTreeNode 12 85 11 [1,2,0,5,8,9,7,0,6,10,4] [] [] t81636 = true := by
  decide +kernel
def t81635 : CertTree := (.conflictDup 5 7 7 9)
theorem t81635_ok : checkTreeNode 12 85 11 [1,2,0,5,8,9,7,10,6,0,4] [] [] t81635 = true := by
  decide +kernel
def t81634 : CertTree := (.conflictDup 1 4 4 6)
theorem t81634_ok : checkTreeNode 12 85 11 [1,2,10,5,8,9,7,0,6,0,4] [] [] t81634 = true := by
  decide +kernel
def t81633 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81633_ok : checkTreeNode 12 85 11 [1,2,0,5,8,9,7,0,6,0,4] [10] [] t81633 = true := by
  decide +kernel
def t81632 : CertTree := (.branch false t119379 [(2,t119380),(4,t119381)])
theorem t81632_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,10,9,6,8,4] [] [] t81632 = true := by
  dsimp only [t81632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119379_ok,t119380_ok,t119381_ok]
  decide +kernel
def t81631 : CertTree := (.conflictDup 3 5 7 9)
theorem t81631_ok : checkTreeNode 12 85 11 [1,2,0,5,10,7,0,9,6,8,4] [] [] t81631 = true := by
  decide +kernel
def t81630 : CertTree := (.conflictDup 1 3 9 11)
theorem t81630_ok : checkTreeNode 12 85 11 [1,2,10,5,0,7,0,9,6,8,4] [] [] t81630 = true := by
  decide +kernel
def t81629 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81629_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,0,9,6,8,4] [10] [] t81629 = true := by
  decide +kernel
def t81628 : CertTree := (.conflictDup 5 7 7 9)
theorem t81628_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,9,10,6,8,4] [] [] t81628 = true := by
  decide +kernel
def t81627 : CertTree := (.branch false t119376 [(2,t119377),(7,t119378)])
theorem t81627_ok : checkTreeNode 12 85 11 [1,2,0,5,10,7,9,0,6,8,4] [] [] t81627 = true := by
  dsimp only [t81627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119376_ok,t119377_ok,t119378_ok]
  decide +kernel
def t81626 : CertTree := (.conflictDup 1 3 9 11)
theorem t81626_ok : checkTreeNode 12 85 11 [1,2,10,5,0,7,9,0,6,8,4] [] [] t81626 = true := by
  decide +kernel
def t81625 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t81625_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,9,0,6,8,4] [10] [] t81625 = true := by
  decide +kernel
def t81624 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t81624_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,10,8,6,9,4] [] [] t81624 = true := by
  decide +kernel
def t81623 : CertTree := (.conflictDup 3 5 8 10)
theorem t81623_ok : checkTreeNode 12 85 11 [1,2,0,5,10,7,0,8,6,9,4] [] [] t81623 = true := by
  decide +kernel
def t81622 : CertTree := (.conflictDup 0 3 9 11)
theorem t81622_ok : checkTreeNode 12 85 11 [1,2,10,5,0,7,0,8,6,9,4] [] [] t81622 = true := by
  decide +kernel
def t81621 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81621_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,0,8,6,9,4] [10] [] t81621 = true := by
  decide +kernel
def t81620 : CertTree := (.conflictDup 3 5 9 11)
theorem t81620_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,8,0,6,10,4] [] [] t81620 = true := by
  decide +kernel
def t81619 : CertTree := (.conflictDup 4 6 7 9)
theorem t81619_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,8,10,6,0,4] [] [] t81619 = true := by
  decide +kernel
def t81618 : CertTree := (.conflictDup 2 4 5 7)
theorem t81618_ok : checkTreeNode 12 85 11 [1,2,10,5,9,7,8,0,6,0,4] [] [] t81618 = true := by
  decide +kernel
def t81617 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81617_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,8,0,6,0,4] [10] [] t81617 = true := by
  decide +kernel
def t81616 : CertTree := (.conflictDup 3 6 8 11)
theorem t81616_ok : checkTreeNode 12 85 11 [1,2,0,5,8,7,9,0,6,10,4] [] [] t81616 = true := by
  decide +kernel
def t81615 : CertTree := (.conflictDup 5 7 7 9)
theorem t81615_ok : checkTreeNode 12 85 11 [1,2,0,5,8,7,9,10,6,0,4] [] [] t81615 = true := by
  decide +kernel
def t81614 : CertTree := (.conflictDup 2 4 4 6)
theorem t81614_ok : checkTreeNode 12 85 11 [1,2,10,5,8,7,9,0,6,0,4] [] [] t81614 = true := by
  decide +kernel
def t81613 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81613_ok : checkTreeNode 12 85 11 [1,2,0,5,8,7,9,0,6,0,4] [10] [] t81613 = true := by
  decide +kernel
def t81612 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81612_ok : checkTreeNode 12 85 11 [1,2,0,5,7,0,10,8,6,9,4] [] [] t81612 = true := by
  decide +kernel
def t81611 : CertTree := (.branch false t119373 [(2,t119374),(6,t119375)])
theorem t81611_ok : checkTreeNode 12 85 11 [1,2,0,5,7,10,0,8,6,9,4] [] [] t81611 = true := by
  dsimp only [t81611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119373_ok,t119374_ok,t119375_ok]
  decide +kernel
def t81610 : CertTree := (.conflictDup 0 3 9 11)
theorem t81610_ok : checkTreeNode 12 85 11 [1,2,10,5,7,0,0,8,6,9,4] [] [] t81610 = true := by
  decide +kernel
def t81609 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81609_ok : checkTreeNode 12 85 11 [1,2,0,5,7,0,0,8,6,9,4] [10] [] t81609 = true := by
  decide +kernel
def t81608 : CertTree := (.conflictDup 7 9 9 11)
theorem t81608_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,0,8,6,10,4] [] [] t81608 = true := by
  decide +kernel
def t81607 : CertTree := (.dual 10000 [(833,p 0xb96a48b520528e2c518828c2),(417,p 0xb96a48b520528e24418820c2),(1250,p 0x5294)] [])
theorem t81607_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,10,8,6,0,4] [] [] t81607 = true := by
  decide +kernel
def t81606 : CertTree := (.conflictDup 1 3 3 5)
theorem t81606_ok : checkTreeNode 12 85 11 [1,2,10,5,7,9,0,8,6,0,4] [] [] t81606 = true := by
  decide +kernel
def t81605 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t81605_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,0,8,6,0,4] [10] [] t81605 = true := by
  decide +kernel
def t81604 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81604_ok : checkTreeNode 12 85 11 [1,2,0,5,7,0,8,10,6,9,4] [] [] t81604 = true := by
  decide +kernel
def t81603 : CertTree := (.branch false t119370 [(2,t119371),(7,t119372)])
theorem t81603_ok : checkTreeNode 12 85 11 [1,2,0,5,7,10,8,0,6,9,4] [] [] t81603 = true := by
  dsimp only [t81603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119370_ok,t119371_ok,t119372_ok]
  decide +kernel
def t81602 : CertTree := (.conflictDup 0 3 9 11)
theorem t81602_ok : checkTreeNode 12 85 11 [1,2,10,5,7,0,8,0,6,9,4] [] [] t81602 = true := by
  decide +kernel
def t81601 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81601_ok : checkTreeNode 12 85 11 [1,2,0,5,7,0,8,0,6,9,4] [10] [] t81601 = true := by
  decide +kernel
def t81600 : CertTree := (.conflictDup 4 6 8 10)
theorem t81600_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,8,0,6,10,4] [] [] t81600 = true := by
  decide +kernel
def t81599 : CertTree := (.conflictDup 4 6 7 9)
theorem t81599_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,8,10,6,0,4] [] [] t81599 = true := by
  decide +kernel
def t81598 : CertTree := (.conflictDup 1 4 5 7)
theorem t81598_ok : checkTreeNode 12 85 11 [1,2,10,5,7,9,8,0,6,0,4] [] [] t81598 = true := by
  decide +kernel
def t81597 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81597_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,8,0,6,0,4] [10] [] t81597 = true := by
  decide +kernel
def t81596 : CertTree := (.conflictDup 3 6 8 11)
theorem t81596_ok : checkTreeNode 12 85 11 [1,2,0,5,7,8,9,0,6,10,4] [] [] t81596 = true := by
  decide +kernel
def t81595 : CertTree := (.dual 10000 [(81,p 0xb96a48b5205a8e34618830c2),(651,p 0xb96a48b5205a8e34518828c2),(81,p 0x5cb5245a9034518828c2),(163,p 0x5cb5245a902c418820c2),(81,p 0x5cb52452902c418820c2),(163,p 0x2e5a92)] [])
theorem t81595_ok : checkTreeNode 12 85 11 [1,2,0,5,7,8,9,10,6,0,4] [] [] t81595 = true := by
  decide +kernel
def t81594 : CertTree := (.conflictDup 1 4 5 7)
theorem t81594_ok : checkTreeNode 12 85 11 [1,2,10,5,7,8,9,0,6,0,4] [] [] t81594 = true := by
  decide +kernel
def t81593 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81593_ok : checkTreeNode 12 85 11 [1,2,0,5,7,8,9,0,6,0,4] [10] [] t81593 = true := by
  decide +kernel
def t45803 : CertTree := (.conflictDup 6 8 8 11)
theorem t45803_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,9,8,6,7,4] [] [] t45803 = true := by
  decide +kernel
def t45802 : CertTree := (.branch false t81665 [(2,t81666),(4,t81667),(6,t81668)])
theorem t45802_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,0,8,6,7,4] [] [] t45802 = true := by
  dsimp only [t45802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81665_ok,t81666_ok,t81667_ok,t81668_ok]
  decide +kernel
def t45801 : CertTree := (.conflictDup 3 5 7 9)
theorem t45801_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,0,8,6,7,4] [] [] t45801 = true := by
  decide +kernel
def t45800 : CertTree := (.conflictDup 1 3 9 11)
theorem t45800_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,0,8,6,7,4] [] [] t45800 = true := by
  decide +kernel
def t45799 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t45799_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,0,8,6,7,4] [9] [] t45799 = true := by
  decide +kernel
def t45798 : CertTree := (.conflictDup 6 8 8 11)
theorem t45798_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,8,9,6,7,4] [] [] t45798 = true := by
  decide +kernel
def t45797 : CertTree := (.conflictDup 5 7 8 11)
theorem t45797_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,8,0,6,7,4] [] [] t45797 = true := by
  decide +kernel
def t45796 : CertTree := (.branch false t81661 [(2,t81662),(5,t81663),(7,t81664)])
theorem t45796_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,8,0,6,7,4] [] [] t45796 = true := by
  dsimp only [t45796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81661_ok,t81662_ok,t81663_ok,t81664_ok]
  decide +kernel
def t45795 : CertTree := (.conflictDup 1 3 9 11)
theorem t45795_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,8,0,6,7,4] [] [] t45795 = true := by
  decide +kernel
def t45794 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t45794_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,8,0,6,7,4] [9] [] t45794 = true := by
  decide +kernel
def t45793 : CertTree := (.branch false t81657 [(2,t81658),(4,t81659),(6,t81660)])
theorem t45793_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,9,6,7,4] [] [] t45793 = true := by
  dsimp only [t45793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81657_ok,t81658_ok,t81659_ok,t81660_ok]
  decide +kernel
def t45792 : CertTree := (.conflictDup 5 7 8 11)
theorem t45792_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,9,0,6,7,4] [] [] t45792 = true := by
  decide +kernel
def t45791 : CertTree := (.conflictDup 4 6 8 11)
theorem t45791_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,0,0,6,7,4] [] [] t45791 = true := by
  decide +kernel
def t45790 : CertTree := (.conflictDup 1 3 9 11)
theorem t45790_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,0,0,6,7,4] [] [] t45790 = true := by
  decide +kernel
def t45789 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t45789_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,0,6,7,4] [9] [] t45789 = true := by
  decide +kernel
def t45788 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t45788_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,9,7,6,8,4] [] [] t45788 = true := by
  decide +kernel
def t45787 : CertTree := (.branch false t81653 [(2,t81654),(4,t81655),(6,t81656)])
theorem t45787_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,0,7,6,8,4] [] [] t45787 = true := by
  dsimp only [t45787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81653_ok,t81654_ok,t81655_ok,t81656_ok]
  decide +kernel
def t45786 : CertTree := (.conflictDup 3 5 8 10)
theorem t45786_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,0,7,6,8,4] [] [] t45786 = true := by
  decide +kernel
def t45785 : CertTree := (.conflictDup 0 3 9 11)
theorem t45785_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,0,7,6,8,4] [] [] t45785 = true := by
  decide +kernel
def t45784 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t45784_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,0,7,6,8,4] [9] [] t45784 = true := by
  decide +kernel
def t45783 : CertTree := (.conflictDup 7 9 9 11)
theorem t45783_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,7,6,9,4] [] [] t45783 = true := by
  decide +kernel
def t45782 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t45782_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,9,7,6,0,4] [] [] t45782 = true := by
  decide +kernel
def t45781 : CertTree := (.branch false t81649 [(2,t81650),(6,t81651),(9,t81652)])
theorem t45781_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,0,7,6,0,4] [] [] t45781 = true := by
  dsimp only [t45781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81649_ok,t81650_ok,t81651_ok,t81652_ok]
  decide +kernel
def t45780 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t45780_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,0,7,6,0,4] [] [] t45780 = true := by
  decide +kernel
def t45779 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t45779_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,7,6,0,4] [9] [] t45779 = true := by
  decide +kernel
def t45778 : CertTree := (.branch false t81645 [(2,t81646),(4,t81647),(5,t81648)])
theorem t45778_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,7,9,6,8,4] [] [] t45778 = true := by
  dsimp only [t45778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81645_ok,t81646_ok,t81647_ok,t81648_ok]
  decide +kernel
def t45777 : CertTree := (.branch false t81641 [(2,t81642),(4,t81643),(7,t81644)])
theorem t45777_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,7,0,6,8,4] [] [] t45777 = true := by
  dsimp only [t45777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81641_ok,t81642_ok,t81643_ok,t81644_ok]
  decide +kernel
def t45776 : CertTree := (.conflictDup 3 5 8 10)
theorem t45776_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,7,0,6,8,4] [] [] t45776 = true := by
  decide +kernel
def t45775 : CertTree := (.conflictDup 0 3 9 11)
theorem t45775_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,7,0,6,8,4] [] [] t45775 = true := by
  decide +kernel
def t45774 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t45774_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,7,0,6,8,4] [9] [] t45774 = true := by
  decide +kernel
def t45773 : CertTree := (.conflictDup 5 7 8 10)
theorem t45773_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,7,0,6,9,4] [] [] t45773 = true := by
  decide +kernel
def t45772 : CertTree := (.conflictDup 5 7 7 9)
theorem t45772_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,7,9,6,0,4] [] [] t45772 = true := by
  decide +kernel
def t45771 : CertTree := (.branch false t81637 [(2,t81638),(7,t81639),(9,t81640)])
theorem t45771_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,7,0,6,0,4] [] [] t45771 = true := by
  dsimp only [t45771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81637_ok,t81638_ok,t81639_ok,t81640_ok]
  decide +kernel
def t45770 : CertTree := (.dual 10000 [(833,p 0x2e5a925c941c420c3c62902946),(834,p 0x172d4926420e21061e3148),(416,p 0xb96a489420314a)] [])
theorem t45770_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,7,0,6,0,4] [] [] t45770 = true := by
  decide +kernel
def t45769 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t45769_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,7,0,6,0,4] [9] [] t45769 = true := by
  decide +kernel
def t45768 : CertTree := (.conflictDup 3 5 9 11)
theorem t45768_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,7,0,6,9,4] [] [] t45768 = true := by
  decide +kernel
def t45767 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t45767_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,7,9,6,0,4] [] [] t45767 = true := by
  decide +kernel
def t45766 : CertTree := (.branch false t81633 [(2,t81634),(7,t81635),(9,t81636)])
theorem t45766_ok : checkTreeNode 12 85 10 [1,2,0,5,8,9,7,0,6,0,4] [] [] t45766 = true := by
  dsimp only [t45766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81633_ok,t81634_ok,t81635_ok,t81636_ok]
  decide +kernel
def t45765 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t45765_ok : checkTreeNode 12 85 10 [1,2,9,5,8,0,7,0,6,0,4] [] [] t45765 = true := by
  decide +kernel
def t45764 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t45764_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,7,0,6,0,4] [9] [] t45764 = true := by
  decide +kernel
def t45763 : CertTree := (.branch false t81629 [(2,t81630),(4,t81631),(6,t81632)])
theorem t45763_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,0,9,6,8,4] [] [] t45763 = true := by
  dsimp only [t45763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81629_ok,t81630_ok,t81631_ok,t81632_ok]
  decide +kernel
def t45762 : CertTree := (.branch false t81625 [(2,t81626),(4,t81627),(7,t81628)])
theorem t45762_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,9,0,6,8,4] [] [] t45762 = true := by
  dsimp only [t45762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81625_ok,t81626_ok,t81627_ok,t81628_ok]
  decide +kernel
def t45761 : CertTree := (.conflictDup 3 5 8 10)
theorem t45761_ok : checkTreeNode 12 85 10 [1,2,0,5,9,7,0,0,6,8,4] [] [] t45761 = true := by
  decide +kernel
def t45760 : CertTree := (.conflictDup 0 3 9 11)
theorem t45760_ok : checkTreeNode 12 85 10 [1,2,9,5,0,7,0,0,6,8,4] [] [] t45760 = true := by
  decide +kernel
def t45759 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t45759_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,0,0,6,8,4] [9] [] t45759 = true := by
  decide +kernel
def t45758 : CertTree := (.branch false t81621 [(2,t81622),(4,t81623),(6,t81624)])
theorem t45758_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,0,8,6,9,4] [] [] t45758 = true := by
  dsimp only [t45758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81621_ok,t81622_ok,t81623_ok,t81624_ok]
  decide +kernel
def t45757 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t45757_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,9,8,6,0,4] [] [] t45757 = true := by
  decide +kernel
def t45756 : CertTree := (.conflictDup 3 5 7 9)
theorem t45756_ok : checkTreeNode 12 85 10 [1,2,0,5,9,7,0,8,6,0,4] [] [] t45756 = true := by
  decide +kernel
def t45755 : CertTree := (.conflictDup 2 4 7 9)
theorem t45755_ok : checkTreeNode 12 85 10 [1,2,9,5,0,7,0,8,6,0,4] [] [] t45755 = true := by
  decide +kernel
def t45754 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t45754_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,0,8,6,0,4] [9] [] t45754 = true := by
  decide +kernel
def t45753 : CertTree := (.conflictDup 5 7 8 10)
theorem t45753_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,8,0,6,9,4] [] [] t45753 = true := by
  decide +kernel
def t45752 : CertTree := (.conflictDup 5 7 7 9)
theorem t45752_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,8,9,6,0,4] [] [] t45752 = true := by
  decide +kernel
def t45751 : CertTree := (.branch false t81617 [(2,t81618),(7,t81619),(9,t81620)])
theorem t45751_ok : checkTreeNode 12 85 10 [1,2,0,5,9,7,8,0,6,0,4] [] [] t45751 = true := by
  dsimp only [t45751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81617_ok,t81618_ok,t81619_ok,t81620_ok]
  decide +kernel
def t45750 : CertTree := (.dual 10000 [(833,p 0x2e5a925c941c420c3c62902946),(834,p 0x172d4926420e21061e3148),(416,p 0xb96a489420314a)] [])
theorem t45750_ok : checkTreeNode 12 85 10 [1,2,9,5,0,7,8,0,6,0,4] [] [] t45750 = true := by
  decide +kernel
def t45749 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t45749_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,8,0,6,0,4] [9] [] t45749 = true := by
  decide +kernel
def t45748 : CertTree := (.conflictDup 3 5 9 11)
theorem t45748_ok : checkTreeNode 12 85 10 [1,2,0,5,8,7,0,0,6,9,4] [] [] t45748 = true := by
  decide +kernel
def t45747 : CertTree := (.conflictDup 4 6 7 9)
theorem t45747_ok : checkTreeNode 12 85 10 [1,2,0,5,8,7,0,9,6,0,4] [] [] t45747 = true := by
  decide +kernel
def t45746 : CertTree := (.branch false t81613 [(2,t81614),(7,t81615),(9,t81616)])
theorem t45746_ok : checkTreeNode 12 85 10 [1,2,0,5,8,7,9,0,6,0,4] [] [] t45746 = true := by
  dsimp only [t45746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81613_ok,t81614_ok,t81615_ok,t81616_ok]
  decide +kernel
def t45745 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t45745_ok : checkTreeNode 12 85 10 [1,2,9,5,8,7,0,0,6,0,4] [] [] t45745 = true := by
  decide +kernel
def t45744 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t45744_ok : checkTreeNode 12 85 10 [1,2,0,5,8,7,0,0,6,0,4] [9] [] t45744 = true := by
  decide +kernel
def t45743 : CertTree := (.branch false t81609 [(2,t81610),(5,t81611),(6,t81612)])
theorem t45743_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,0,8,6,9,4] [] [] t45743 = true := by
  dsimp only [t45743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81609_ok,t81610_ok,t81611_ok,t81612_ok]
  decide +kernel
def t45742 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t45742_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,9,8,6,0,4] [] [] t45742 = true := by
  decide +kernel
def t45741 : CertTree := (.branch false t81605 [(2,t81606),(6,t81607),(9,t81608)])
theorem t45741_ok : checkTreeNode 12 85 10 [1,2,0,5,7,9,0,8,6,0,4] [] [] t45741 = true := by
  dsimp only [t45741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81605_ok,t81606_ok,t81607_ok,t81608_ok]
  decide +kernel
def t45740 : CertTree := (.conflictDup 2 4 7 9)
theorem t45740_ok : checkTreeNode 12 85 10 [1,2,9,5,7,0,0,8,6,0,4] [] [] t45740 = true := by
  decide +kernel
def t45739 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t45739_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,0,8,6,0,4] [9] [] t45739 = true := by
  decide +kernel
def t45738 : CertTree := (.branch false t81601 [(2,t81602),(5,t81603),(7,t81604)])
theorem t45738_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,8,0,6,9,4] [] [] t45738 = true := by
  dsimp only [t45738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81601_ok,t81602_ok,t81603_ok,t81604_ok]
  decide +kernel
def t45737 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t45737_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,8,9,6,0,4] [] [] t45737 = true := by
  decide +kernel
def t45736 : CertTree := (.branch false t81597 [(2,t81598),(7,t81599),(9,t81600)])
theorem t45736_ok : checkTreeNode 12 85 10 [1,2,0,5,7,9,8,0,6,0,4] [] [] t45736 = true := by
  dsimp only [t45736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81597_ok,t81598_ok,t81599_ok,t81600_ok]
  decide +kernel
def t45735 : CertTree := (.conflictDup 0 3 3 5)
theorem t45735_ok : checkTreeNode 12 85 10 [1,2,9,5,7,0,8,0,6,0,4] [] [] t45735 = true := by
  decide +kernel
def t45734 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t45734_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,8,0,6,0,4] [9] [] t45734 = true := by
  decide +kernel
def t45733 : CertTree := (.conflictDup 4 6 8 10)
theorem t45733_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,0,0,6,9,4] [] [] t45733 = true := by
  decide +kernel
def t45732 : CertTree := (.conflictDup 4 6 7 9)
theorem t45732_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,0,9,6,0,4] [] [] t45732 = true := by
  decide +kernel
def t45731 : CertTree := (.branch false t81593 [(2,t81594),(7,t81595),(9,t81596)])
theorem t45731_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,9,0,6,0,4] [] [] t45731 = true := by
  dsimp only [t45731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81593_ok,t81594_ok,t81595_ok,t81596_ok]
  decide +kernel
def t45730 : CertTree := (.conflictDup 0 3 3 5)
theorem t45730_ok : checkTreeNode 12 85 10 [1,2,9,5,7,8,0,0,6,0,4] [] [] t45730 = true := by
  decide +kernel
def t45729 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t45729_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,0,0,6,0,4] [9] [] t45729 = true := by
  decide +kernel
def t23312 : CertTree := (.branch false t45799 [(2,t45800),(4,t45801),(5,t45802),(6,t45803)])
theorem t23312_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,8,6,7,4] [] [] t23312 = true := by
  dsimp only [t23312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45799_ok,t45800_ok,t45801_ok,t45802_ok,t45803_ok]
  decide +kernel
def t23311 : CertTree := (.branch false t45794 [(2,t45795),(4,t45796),(5,t45797),(7,t45798)])
theorem t23311_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,8,0,6,7,4] [] [] t23311 = true := by
  dsimp only [t23311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45794_ok,t45795_ok,t45796_ok,t45797_ok,t45798_ok]
  decide +kernel
def t23310 : CertTree := (.branch false t45789 [(2,t45790),(4,t45791),(6,t45792),(7,t45793)])
theorem t23310_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,0,0,6,7,4] [] [] t23310 = true := by
  dsimp only [t23310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45789_ok,t45790_ok,t45791_ok,t45792_ok,t45793_ok]
  decide +kernel
def t23309 : CertTree := (.conflictDup 3 5 8 10)
theorem t23309_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,0,0,6,7,4] [] [] t23309 = true := by
  decide +kernel
def t23308 : CertTree := (.conflictDup 0 3 9 11)
theorem t23308_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,0,0,6,7,4] [] [] t23308 = true := by
  decide +kernel
def t23307 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t23307_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,0,6,7,4] [8] [] t23307 = true := by
  decide +kernel
def t23306 : CertTree := (.branch false t45784 [(2,t45785),(4,t45786),(5,t45787),(6,t45788)])
theorem t23306_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,7,6,8,4] [] [] t23306 = true := by
  dsimp only [t23306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45784_ok,t45785_ok,t45786_ok,t45787_ok,t45788_ok]
  decide +kernel
def t23305 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t23305_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,8,7,6,0,4] [] [] t23305 = true := by
  decide +kernel
def t23304 : CertTree := (.branch false t45779 [(2,t45780),(4,t45781),(6,t45782),(9,t45783)])
theorem t23304_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,0,7,6,0,4] [] [] t23304 = true := by
  dsimp only [t23304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45779_ok,t45780_ok,t45781_ok,t45782_ok,t45783_ok]
  decide +kernel
def t23303 : CertTree := (.conflictDup 3 5 7 9)
theorem t23303_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,0,7,6,0,4] [] [] t23303 = true := by
  decide +kernel
def t23302 : CertTree := (.conflictDup 2 4 7 9)
theorem t23302_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,0,7,6,0,4] [] [] t23302 = true := by
  decide +kernel
def t23301 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t23301_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,7,6,0,4] [8] [] t23301 = true := by
  decide +kernel
def t23300 : CertTree := (.branch false t45774 [(2,t45775),(4,t45776),(5,t45777),(7,t45778)])
theorem t23300_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,7,0,6,8,4] [] [] t23300 = true := by
  dsimp only [t23300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45774_ok,t45775_ok,t45776_ok,t45777_ok,t45778_ok]
  decide +kernel
def t23299 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t23299_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,7,8,6,0,4] [] [] t23299 = true := by
  decide +kernel
def t23298 : CertTree := (.branch false t45769 [(2,t45770),(4,t45771),(7,t45772),(9,t45773)])
theorem t23298_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,7,0,6,0,4] [] [] t23298 = true := by
  dsimp only [t23298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45769_ok,t45770_ok,t45771_ok,t45772_ok,t45773_ok]
  decide +kernel
def t23297 : CertTree := (.branch false t45764 [(2,t45765),(5,t45766),(7,t45767),(9,t45768)])
theorem t23297_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,7,0,6,0,4] [] [] t23297 = true := by
  dsimp only [t23297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45764_ok,t45765_ok,t45766_ok,t45767_ok,t45768_ok]
  decide +kernel
def t23296 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t23296_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,7,0,6,0,4] [] [] t23296 = true := by
  decide +kernel
def t23295 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t23295_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,7,0,6,0,4] [8] [] t23295 = true := by
  decide +kernel
def t23294 : CertTree := (.branch false t45759 [(2,t45760),(4,t45761),(6,t45762),(7,t45763)])
theorem t23294_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,0,0,6,8,4] [] [] t23294 = true := by
  dsimp only [t23294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45759_ok,t45760_ok,t45761_ok,t45762_ok,t45763_ok]
  decide +kernel
def t23293 : CertTree := (.branch false t45754 [(2,t45755),(4,t45756),(6,t45757),(9,t45758)])
theorem t23293_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,0,8,6,0,4] [] [] t23293 = true := by
  dsimp only [t23293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45754_ok,t45755_ok,t45756_ok,t45757_ok,t45758_ok]
  decide +kernel
def t23292 : CertTree := (.branch false t45749 [(2,t45750),(4,t45751),(7,t45752),(9,t45753)])
theorem t23292_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,8,0,6,0,4] [] [] t23292 = true := by
  dsimp only [t23292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45749_ok,t45750_ok,t45751_ok,t45752_ok,t45753_ok]
  decide +kernel
def t23291 : CertTree := (.branch false t45744 [(2,t45745),(6,t45746),(7,t45747),(9,t45748)])
theorem t23291_ok : checkTreeNode 12 85 9 [1,2,0,5,8,7,0,0,6,0,4] [] [] t23291 = true := by
  dsimp only [t23291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45744_ok,t45745_ok,t45746_ok,t45747_ok,t45748_ok]
  decide +kernel
def t23290 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t23290_ok : checkTreeNode 12 85 9 [1,2,8,5,0,7,0,0,6,0,4] [] [] t23290 = true := by
  decide +kernel
def t23289 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t23289_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,0,0,6,0,4] [8] [] t23289 = true := by
  decide +kernel
def t23288 : CertTree := (.conflictDup 3 5 9 11)
theorem t23288_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,0,0,6,8,4] [] [] t23288 = true := by
  decide +kernel
def t23287 : CertTree := (.branch false t45739 [(2,t45740),(5,t45741),(6,t45742),(9,t45743)])
theorem t23287_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,0,8,6,0,4] [] [] t23287 = true := by
  dsimp only [t23287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45739_ok,t45740_ok,t45741_ok,t45742_ok,t45743_ok]
  decide +kernel
def t23286 : CertTree := (.branch false t45734 [(2,t45735),(5,t45736),(7,t45737),(9,t45738)])
theorem t23286_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,8,0,6,0,4] [] [] t23286 = true := by
  dsimp only [t23286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45734_ok,t45735_ok,t45736_ok,t45737_ok,t45738_ok]
  decide +kernel
def t23285 : CertTree := (.branch false t45729 [(2,t45730),(6,t45731),(7,t45732),(9,t45733)])
theorem t23285_ok : checkTreeNode 12 85 9 [1,2,0,5,7,8,0,0,6,0,4] [] [] t23285 = true := by
  dsimp only [t23285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45729_ok,t45730_ok,t45731_ok,t45732_ok,t45733_ok]
  decide +kernel
def t23284 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t23284_ok : checkTreeNode 12 85 9 [1,2,8,5,7,0,0,0,6,0,4] [] [] t23284 = true := by
  decide +kernel
def t23283 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t23283_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,0,0,6,0,4] [8] [] t23283 = true := by
  decide +kernel
def t11245 : CertTree := (.branch false t23307 [(2,t23308),(4,t23309),(5,t23310),(6,t23311),(7,t23312)])
theorem t11245_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,0,6,7,4] [] [] t11245 = true := by
  dsimp only [t11245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23307_ok,t23308_ok,t23309_ok,t23310_ok,t23311_ok,t23312_ok]
  decide +kernel
def t11244 : CertTree := (.branch false t23301 [(2,t23302),(4,t23303),(5,t23304),(6,t23305),(9,t23306)])
theorem t11244_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,7,6,0,4] [] [] t11244 = true := by
  dsimp only [t11244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23301_ok,t23302_ok,t23303_ok,t23304_ok,t23305_ok,t23306_ok]
  decide +kernel
def t11243 : CertTree := (.branch false t23295 [(2,t23296),(4,t23297),(5,t23298),(7,t23299),(9,t23300)])
theorem t11243_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,7,0,6,0,4] [] [] t11243 = true := by
  dsimp only [t11243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23295_ok,t23296_ok,t23297_ok,t23298_ok,t23299_ok,t23300_ok]
  decide +kernel
def t11242 : CertTree := (.branch false t23289 [(2,t23290),(4,t23291),(6,t23292),(7,t23293),(9,t23294)])
theorem t11242_ok : checkTreeNode 12 85 8 [1,2,0,5,0,7,0,0,6,0,4] [] [] t11242 = true := by
  dsimp only [t11242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23289_ok,t23290_ok,t23291_ok,t23292_ok,t23293_ok,t23294_ok]
  decide +kernel
def t11241 : CertTree := (.branch false t23283 [(2,t23284),(5,t23285),(6,t23286),(7,t23287),(9,t23288)])
theorem t11241_ok : checkTreeNode 12 85 8 [1,2,0,5,7,0,0,0,6,0,4] [] [] t11241 = true := by
  dsimp only [t11241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23283_ok,t23284_ok,t23285_ok,t23286_ok,t23287_ok,t23288_ok]
  decide +kernel
def t11240 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t11240_ok : checkTreeNode 12 85 8 [1,2,7,5,0,0,0,0,6,0,4] [] [] t11240 = true := by
  decide +kernel
def t11239 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t11239_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,0,6,0,4] [7] [] t11239 = true := by
  decide +kernel
def t4557 : CertTree := (.dual 8 [(1,p 0x5d74d13c731458a41852082902),(4,p 0xaa689e318c)] [])
theorem t4557_ok : checkTreeNode 12 85 7 [1,2,6,0,5,0,0,0,0,0,4] [] [] t4557 = true := by
  decide +kernel
def t4556 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t4556_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,0,0,0,0,4] [6] [] t4556 = true := by
  decide +kernel
def t4554 : CertTree := (.branch false t11239 [(2,t11240),(4,t11241),(5,t11242),(6,t11243),(7,t11244),(9,t11245)])
theorem t4554_ok : checkTreeNode 12 85 7 [1,2,0,5,0,0,0,0,6,0,4] [] [] t4554 = true := by
  dsimp only [t4554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11239_ok,t11240_ok,t11241_ok,t11242_ok,t11243_ok,t11244_ok,t11245_ok]
  decide +kernel
end Pure12L85
