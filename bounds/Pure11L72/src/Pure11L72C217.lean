import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229536 : CertTree := (.conflictDup 0 4 7 10)
theorem t229536_ok : checkTreeNode 11 72 17 [8,1,10,3,15,5,7,16,4,2] [] [] t229536 = true := by
  decide +kernel
def t229535 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229535_ok : checkTreeNode 11 72 17 [8,1,10,3,15,5,7,0,4,2] [16] [] t229535 = true := by
  decide +kernel
def t227829 : CertTree := (.conflictDup 0 3 7 9)
theorem t227829_ok : checkTreeNode 11 72 16 [8,1,10,3,0,7,5,15,4,2] [] [] t227829 = true := by
  decide +kernel
def t227828 : CertTree := (.conflictDup 0 4 4 6)
theorem t227828_ok : checkTreeNode 11 72 16 [8,1,10,3,15,7,5,0,4,2] [] [] t227828 = true := by
  decide +kernel
def t227827 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t227827_ok : checkTreeNode 11 72 16 [8,1,10,3,0,7,5,0,4,2] [15] [] t227827 = true := by
  decide +kernel
def t227826 : CertTree := (.conflictDup 0 3 7 9)
theorem t227826_ok : checkTreeNode 11 72 16 [8,1,10,3,0,5,7,15,4,2] [] [] t227826 = true := by
  decide +kernel
def t227825 : CertTree := (.branch false t229535 [(7,t229536)])
theorem t227825_ok : checkTreeNode 11 72 16 [8,1,10,3,15,5,7,0,4,2] [] [] t227825 = true := by
  dsimp only [t227825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229535_ok,t229536_ok]
  decide +kernel
def t227824 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t227824_ok : checkTreeNode 11 72 16 [8,1,10,3,0,5,7,0,4,2] [15] [] t227824 = true := by
  decide +kernel
def t224561 : CertTree := (.branch false t227827 [(4,t227828),(7,t227829)])
theorem t224561_ok : checkTreeNode 11 72 15 [8,1,10,3,0,7,5,0,4,2] [] [] t224561 = true := by
  dsimp only [t224561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227827_ok,t227828_ok,t227829_ok]
  decide +kernel
def t224560 : CertTree := (.branch false t227824 [(4,t227825),(7,t227826)])
theorem t224560_ok : checkTreeNode 11 72 15 [8,1,10,3,0,5,7,0,4,2] [] [] t224560 = true := by
  dsimp only [t224560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227824_ok,t227825_ok,t227826_ok]
  decide +kernel
def t224559 : CertTree := (.conflictDup 2 4 7 9)
theorem t224559_ok : checkTreeNode 11 72 15 [8,1,14,3,7,5,11,13,4,2] [] [] t224559 = true := by
  decide +kernel
def t224558 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224558_ok : checkTreeNode 11 72 15 [8,1,0,3,7,5,11,13,4,2] [14] [] t224558 = true := by
  decide +kernel
def t224557 : CertTree := (.conflictDup 2 4 7 9)
theorem t224557_ok : checkTreeNode 11 72 15 [9,1,14,3,5,7,11,13,4,2] [] [] t224557 = true := by
  decide +kernel
def t224556 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224556_ok : checkTreeNode 11 72 15 [9,1,0,3,5,7,11,13,4,2] [14] [] t224556 = true := by
  decide +kernel
def t217101 : CertTree := (.advance 1 4 t224561)
theorem t217101_ok : checkTreeNode 11 72 14 [8,1,10,3,0,7,5,0,4,2] [] [] t217101 = true := by
  dsimp only [t217101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224561_ok]
  decide +kernel
def t217100 : CertTree := (.advance 1 4 t224560)
theorem t217100_ok : checkTreeNode 11 72 14 [8,1,10,3,0,5,7,0,4,2] [] [] t217100 = true := by
  dsimp only [t217100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224560_ok]
  decide +kernel
def t217099 : CertTree := (.branch false t224558 [(2,t224559)])
theorem t217099_ok : checkTreeNode 11 72 14 [8,1,0,3,7,5,11,13,4,2] [] [] t217099 = true := by
  dsimp only [t217099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224558_ok,t224559_ok]
  decide +kernel
def t217098 : CertTree := (.conflictDup 2 4 5 7)
theorem t217098_ok : checkTreeNode 11 72 14 [8,1,13,3,7,5,11,0,4,2] [] [] t217098 = true := by
  decide +kernel
def t217097 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217097_ok : checkTreeNode 11 72 14 [8,1,0,3,7,5,11,0,4,2] [13] [] t217097 = true := by
  decide +kernel
def t217096 : CertTree := (.branch false t224556 [(2,t224557)])
theorem t217096_ok : checkTreeNode 11 72 14 [9,1,0,3,5,7,11,13,4,2] [] [] t217096 = true := by
  dsimp only [t217096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224556_ok,t224557_ok]
  decide +kernel
def t217095 : CertTree := (.conflictDup 0 3 4 7)
theorem t217095_ok : checkTreeNode 11 72 14 [9,1,13,3,5,7,11,0,4,2] [] [] t217095 = true := by
  decide +kernel
def t217094 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217094_ok : checkTreeNode 11 72 14 [9,1,0,3,5,7,11,0,4,2] [13] [] t217094 = true := by
  decide +kernel
def t202043 : CertTree := (.advance 2 4 t217101)
theorem t202043_ok : checkTreeNode 11 72 13 [8,1,10,3,0,7,5,0,4,2] [] [] t202043 = true := by
  dsimp only [t202043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217101_ok]
  decide +kernel
def t202042 : CertTree := (.conflictDup 5 7 7 10)
theorem t202042_ok : checkTreeNode 11 72 13 [8,1,0,3,7,12,5,11,4,2] [] [] t202042 = true := by
  decide +kernel
def t202041 : CertTree := (.conflictDup 2 4 7 9)
theorem t202041_ok : checkTreeNode 11 72 13 [8,1,12,3,7,0,5,11,4,2] [] [] t202041 = true := by
  decide +kernel
def t202040 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202040_ok : checkTreeNode 11 72 13 [8,1,0,3,7,0,5,11,4,2] [12] [] t202040 = true := by
  decide +kernel
def t202039 : CertTree := (.conflictDup 4 6 7 10)
theorem t202039_ok : checkTreeNode 11 72 13 [8,1,0,3,7,11,5,12,4,2] [] [] t202039 = true := by
  decide +kernel
def t202038 : CertTree := (.conflictDup 1 4 5 7)
theorem t202038_ok : checkTreeNode 11 72 13 [8,1,12,3,7,11,5,0,4,2] [] [] t202038 = true := by
  decide +kernel
def t202037 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202037_ok : checkTreeNode 11 72 13 [8,1,0,3,7,11,5,0,4,2] [12] [] t202037 = true := by
  decide +kernel
def t202036 : CertTree := (.advance 2 4 t217100)
theorem t202036_ok : checkTreeNode 11 72 13 [8,1,10,3,0,5,7,0,4,2] [] [] t202036 = true := by
  dsimp only [t202036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217100_ok]
  decide +kernel
def t202035 : CertTree := (.branch false t217097 [(2,t217098),(7,t217099)])
theorem t202035_ok : checkTreeNode 11 72 13 [8,1,0,3,7,5,11,0,4,2] [] [] t202035 = true := by
  dsimp only [t202035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217097_ok,t217098_ok,t217099_ok]
  decide +kernel
def t202034 : CertTree := (.branch false t217094 [(2,t217095),(7,t217096)])
theorem t202034_ok : checkTreeNode 11 72 13 [9,1,0,3,5,7,11,0,4,2] [] [] t202034 = true := by
  dsimp only [t202034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217094_ok,t217095_ok,t217096_ok]
  decide +kernel
def t175638 : CertTree := (.conflictDup 4 6 7 10)
theorem t175638_ok : checkTreeNode 11 72 12 [8,1,0,3,10,7,5,11,4,2] [] [] t175638 = true := by
  decide +kernel
def t175637 : CertTree := (.conflictDup 1 3 5 7)
theorem t175637_ok : checkTreeNode 11 72 12 [8,1,11,3,10,7,5,0,4,2] [] [] t175637 = true := by
  decide +kernel
def t175636 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t175636_ok : checkTreeNode 11 72 12 [8,1,0,3,10,7,5,0,4,2] [11] [] t175636 = true := by
  decide +kernel
def t175635 : CertTree := (.advance 5 7 t202043)
theorem t175635_ok : checkTreeNode 11 72 12 [8,1,10,3,0,7,5,0,4,2] [] [] t175635 = true := by
  dsimp only [t175635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202043_ok]
  decide +kernel
def t175634 : CertTree := (.branch false t202040 [(2,t202041),(5,t202042)])
theorem t175634_ok : checkTreeNode 11 72 12 [8,1,0,3,7,0,5,11,4,2] [] [] t175634 = true := by
  dsimp only [t175634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202040_ok,t202041_ok,t202042_ok]
  decide +kernel
def t175633 : CertTree := (.branch false t202037 [(2,t202038),(7,t202039)])
theorem t175633_ok : checkTreeNode 11 72 12 [8,1,0,3,7,11,5,0,4,2] [] [] t175633 = true := by
  dsimp only [t175633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202037_ok,t202038_ok,t202039_ok]
  decide +kernel
def t175632 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t175632_ok : checkTreeNode 11 72 12 [8,1,11,3,7,0,5,0,4,2] [] [] t175632 = true := by
  decide +kernel
def t175631 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t175631_ok : checkTreeNode 11 72 12 [8,1,0,3,7,0,5,0,4,2] [11] [] t175631 = true := by
  decide +kernel
def t175630 : CertTree := (.conflictDup 3 6 6 10)
theorem t175630_ok : checkTreeNode 11 72 12 [7,1,0,3,10,9,5,11,4,2] [] [] t175630 = true := by
  decide +kernel
def t175629 : CertTree := (.conflictDup 2 4 5 7)
theorem t175629_ok : checkTreeNode 11 72 12 [7,1,11,3,10,9,5,0,4,2] [] [] t175629 = true := by
  decide +kernel
def t175628 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t175628_ok : checkTreeNode 11 72 12 [7,1,0,3,10,9,5,0,4,2] [11] [] t175628 = true := by
  decide +kernel
def t175627 : CertTree := (.conflictDup 5 7 7 10)
theorem t175627_ok : checkTreeNode 11 72 12 [7,1,0,3,9,11,5,10,4,2] [] [] t175627 = true := by
  decide +kernel
def t175626 : CertTree := (.conflictDup 2 4 7 9)
theorem t175626_ok : checkTreeNode 11 72 12 [7,1,11,3,9,0,5,10,4,2] [] [] t175626 = true := by
  decide +kernel
def t175625 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175625_ok : checkTreeNode 11 72 12 [7,1,0,3,9,0,5,10,4,2] [11] [] t175625 = true := by
  decide +kernel
def t175624 : CertTree := (.conflictDup 5 7 7 9)
theorem t175624_ok : checkTreeNode 11 72 12 [7,1,0,3,9,10,5,11,4,2] [] [] t175624 = true := by
  decide +kernel
def t175623 : CertTree := (.conflictDup 1 4 5 7)
theorem t175623_ok : checkTreeNode 11 72 12 [7,1,11,3,9,10,5,0,4,2] [] [] t175623 = true := by
  decide +kernel
def t175622 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t175622_ok : checkTreeNode 11 72 12 [7,1,0,3,9,10,5,0,4,2] [11] [] t175622 = true := by
  decide +kernel
def t175621 : CertTree := (.conflictDup 4 6 7 9)
theorem t175621_ok : checkTreeNode 11 72 12 [8,1,0,3,10,5,7,11,4,2] [] [] t175621 = true := by
  decide +kernel
def t175620 : CertTree := (.conflictDup 1 3 5 7)
theorem t175620_ok : checkTreeNode 11 72 12 [8,1,11,3,10,5,7,0,4,2] [] [] t175620 = true := by
  decide +kernel
def t175619 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t175619_ok : checkTreeNode 11 72 12 [8,1,0,3,10,5,7,0,4,2] [11] [] t175619 = true := by
  decide +kernel
def t175618 : CertTree := (.advance 5 7 t202036)
theorem t175618_ok : checkTreeNode 11 72 12 [8,1,10,3,0,5,7,0,4,2] [] [] t175618 = true := by
  dsimp only [t175618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202036_ok]
  decide +kernel
def t175617 : CertTree := (.conflictDup 3 6 7 9)
theorem t175617_ok : checkTreeNode 11 72 12 [8,1,0,3,7,5,0,11,4,2] [] [] t175617 = true := by
  decide +kernel
def t175616 : CertTree := (.advance 4 6 t202035)
theorem t175616_ok : checkTreeNode 11 72 12 [8,1,0,3,7,5,11,0,4,2] [] [] t175616 = true := by
  dsimp only [t175616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202035_ok]
  decide +kernel
def t175615 : CertTree := (.conflictDup 1 3 4 6)
theorem t175615_ok : checkTreeNode 11 72 12 [8,1,11,3,7,5,0,0,4,2] [] [] t175615 = true := by
  decide +kernel
def t175614 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t175614_ok : checkTreeNode 11 72 12 [8,1,0,3,7,5,0,0,4,2] [11] [] t175614 = true := by
  decide +kernel
def t175613 : CertTree := (.conflictDup 4 6 7 9)
theorem t175613_ok : checkTreeNode 11 72 12 [7,1,0,3,10,5,9,11,4,2] [] [] t175613 = true := by
  decide +kernel
def t175612 : CertTree := (.conflictDup 2 4 5 7)
theorem t175612_ok : checkTreeNode 11 72 12 [7,1,11,3,10,5,9,0,4,2] [] [] t175612 = true := by
  decide +kernel
def t175611 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t175611_ok : checkTreeNode 11 72 12 [7,1,0,3,10,5,9,0,4,2] [11] [] t175611 = true := by
  decide +kernel
def t175610 : CertTree := (.conflictDup 3 6 7 10)
theorem t175610_ok : checkTreeNode 11 72 12 [7,1,0,3,9,5,10,11,4,2] [] [] t175610 = true := by
  decide +kernel
def t175609 : CertTree := (.conflictDup 1 4 5 7)
theorem t175609_ok : checkTreeNode 11 72 12 [7,1,11,3,9,5,10,0,4,2] [] [] t175609 = true := by
  decide +kernel
def t175608 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t175608_ok : checkTreeNode 11 72 12 [7,1,0,3,9,5,10,0,4,2] [11] [] t175608 = true := by
  decide +kernel
def t175607 : CertTree := (.conflictDup 3 6 7 9)
theorem t175607_ok : checkTreeNode 11 72 12 [9,1,0,3,5,7,0,11,4,2] [] [] t175607 = true := by
  decide +kernel
def t175606 : CertTree := (.advance 4 6 t202034)
theorem t175606_ok : checkTreeNode 11 72 12 [9,1,0,3,5,7,11,0,4,2] [] [] t175606 = true := by
  dsimp only [t175606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202034_ok]
  decide +kernel
def t175605 : CertTree := (.conflictDup 1 3 4 6)
theorem t175605_ok : checkTreeNode 11 72 12 [9,1,11,3,5,7,0,0,4,2] [] [] t175605 = true := by
  decide +kernel
def t175604 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t175604_ok : checkTreeNode 11 72 12 [9,1,0,3,5,7,0,0,4,2] [11] [] t175604 = true := by
  decide +kernel
def t141089 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t141089_ok : checkTreeNode 11 72 11 [8,1,0,3,0,7,5,10,4,2] [] [] t141089 = true := by
  decide +kernel
def t141088 : CertTree := (.branch false t175636 [(2,t175637),(7,t175638)])
theorem t141088_ok : checkTreeNode 11 72 11 [8,1,0,3,10,7,5,0,4,2] [] [] t141088 = true := by
  dsimp only [t141088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175636_ok,t175637_ok,t175638_ok]
  decide +kernel
def t141087 : CertTree := (.advance 1 3 t175635)
theorem t141087_ok : checkTreeNode 11 72 11 [8,1,10,3,0,7,5,0,4,2] [] [] t141087 = true := by
  dsimp only [t141087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175635_ok]
  decide +kernel
def t141086 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t141086_ok : checkTreeNode 11 72 11 [8,1,0,3,0,7,5,0,4,2] [10] [] t141086 = true := by
  decide +kernel
def t141085 : CertTree := (.branch false t175631 [(2,t175632),(5,t175633),(7,t175634)])
theorem t141085_ok : checkTreeNode 11 72 11 [8,1,0,3,7,0,5,0,4,2] [] [] t141085 = true := by
  dsimp only [t141085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175631_ok,t175632_ok,t175633_ok,t175634_ok]
  decide +kernel
def t141084 : CertTree := (.conflictDup 5 7 7 10)
theorem t141084_ok : checkTreeNode 11 72 11 [7,1,0,3,0,10,5,9,4,2] [] [] t141084 = true := by
  decide +kernel
def t141083 : CertTree := (.conflictDup 3 5 7 9)
theorem t141083_ok : checkTreeNode 11 72 11 [7,1,0,3,10,0,5,9,4,2] [] [] t141083 = true := by
  decide +kernel
def t141082 : CertTree := (.conflictDup 2 4 7 9)
theorem t141082_ok : checkTreeNode 11 72 11 [7,1,10,3,0,0,5,9,4,2] [] [] t141082 = true := by
  decide +kernel
def t141081 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t141081_ok : checkTreeNode 11 72 11 [7,1,0,3,0,0,5,9,4,2] [10] [] t141081 = true := by
  decide +kernel
def t141080 : CertTree := (.conflictDup 5 7 7 9)
theorem t141080_ok : checkTreeNode 11 72 11 [7,1,0,3,0,9,5,10,4,2] [] [] t141080 = true := by
  decide +kernel
def t141079 : CertTree := (.branch false t175628 [(2,t175629),(7,t175630)])
theorem t141079_ok : checkTreeNode 11 72 11 [7,1,0,3,10,9,5,0,4,2] [] [] t141079 = true := by
  dsimp only [t141079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175628_ok,t175629_ok,t175630_ok]
  decide +kernel
def t141078 : CertTree := (.conflictDup 1 4 5 7)
theorem t141078_ok : checkTreeNode 11 72 11 [7,1,10,3,0,9,5,0,4,2] [] [] t141078 = true := by
  decide +kernel
def t141077 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t141077_ok : checkTreeNode 11 72 11 [7,1,0,3,0,9,5,0,4,2] [10] [] t141077 = true := by
  decide +kernel
def t141076 : CertTree := (.branch false t175625 [(2,t175626),(5,t175627)])
theorem t141076_ok : checkTreeNode 11 72 11 [7,1,0,3,9,0,5,10,4,2] [] [] t141076 = true := by
  dsimp only [t141076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175625_ok,t175626_ok,t175627_ok]
  decide +kernel
def t141075 : CertTree := (.branch false t175622 [(2,t175623),(7,t175624)])
theorem t141075_ok : checkTreeNode 11 72 11 [7,1,0,3,9,10,5,0,4,2] [] [] t141075 = true := by
  dsimp only [t141075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175622_ok,t175623_ok,t175624_ok]
  decide +kernel
def t141074 : CertTree := (.dual 8 [(1,p 0x2a520e3c73143188),(2,p 0x8420318c)] [])
theorem t141074_ok : checkTreeNode 11 72 11 [7,1,10,3,9,0,5,0,4,2] [] [] t141074 = true := by
  decide +kernel
def t141073 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t141073_ok : checkTreeNode 11 72 11 [7,1,0,3,9,0,5,0,4,2] [10] [] t141073 = true := by
  decide +kernel
def t141072 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t141072_ok : checkTreeNode 11 72 11 [8,1,0,3,0,5,10,7,4,2] [] [] t141072 = true := by
  decide +kernel
def t141071 : CertTree := (.conflictDup 3 5 7 10)
theorem t141071_ok : checkTreeNode 11 72 11 [8,1,0,3,10,5,0,7,4,2] [] [] t141071 = true := by
  decide +kernel
def t141070 : CertTree := (.conflictDup 2 4 7 10)
theorem t141070_ok : checkTreeNode 11 72 11 [8,1,10,3,0,5,0,7,4,2] [] [] t141070 = true := by
  decide +kernel
def t141069 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t141069_ok : checkTreeNode 11 72 11 [8,1,0,3,0,5,0,7,4,2] [10] [] t141069 = true := by
  decide +kernel
def t141068 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t141068_ok : checkTreeNode 11 72 11 [8,1,0,3,0,5,7,10,4,2] [] [] t141068 = true := by
  decide +kernel
def t141067 : CertTree := (.branch false t175619 [(2,t175620),(7,t175621)])
theorem t141067_ok : checkTreeNode 11 72 11 [8,1,0,3,10,5,7,0,4,2] [] [] t141067 = true := by
  dsimp only [t141067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175619_ok,t175620_ok,t175621_ok]
  decide +kernel
def t141066 : CertTree := (.advance 1 3 t175618)
theorem t141066_ok : checkTreeNode 11 72 11 [8,1,10,3,0,5,7,0,4,2] [] [] t141066 = true := by
  dsimp only [t141066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175618_ok]
  decide +kernel
def t141065 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t141065_ok : checkTreeNode 11 72 11 [8,1,0,3,0,5,7,0,4,2] [10] [] t141065 = true := by
  decide +kernel
def t141064 : CertTree := (.branch false t175614 [(2,t175615),(6,t175616),(7,t175617)])
theorem t141064_ok : checkTreeNode 11 72 11 [8,1,0,3,7,5,0,0,4,2] [] [] t141064 = true := by
  dsimp only [t141064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175614_ok,t175615_ok,t175616_ok,t175617_ok]
  decide +kernel
def t141063 : CertTree := (.conflictDup 5 7 7 10)
theorem t141063_ok : checkTreeNode 11 72 11 [7,1,0,3,0,5,10,9,4,2] [] [] t141063 = true := by
  decide +kernel
def t141062 : CertTree := (.conflictDup 4 6 7 10)
theorem t141062_ok : checkTreeNode 11 72 11 [7,1,0,3,10,5,0,9,4,2] [] [] t141062 = true := by
  decide +kernel
def t141061 : CertTree := (.conflictDup 2 4 7 9)
theorem t141061_ok : checkTreeNode 11 72 11 [7,1,10,3,0,5,0,9,4,2] [] [] t141061 = true := by
  decide +kernel
def t141060 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t141060_ok : checkTreeNode 11 72 11 [7,1,0,3,0,5,0,9,4,2] [10] [] t141060 = true := by
  decide +kernel
def t141059 : CertTree := (.conflictDup 5 7 7 9)
theorem t141059_ok : checkTreeNode 11 72 11 [7,1,0,3,0,5,9,10,4,2] [] [] t141059 = true := by
  decide +kernel
def t141058 : CertTree := (.branch false t175611 [(2,t175612),(7,t175613)])
theorem t141058_ok : checkTreeNode 11 72 11 [7,1,0,3,10,5,9,0,4,2] [] [] t141058 = true := by
  dsimp only [t141058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175611_ok,t175612_ok,t175613_ok]
  decide +kernel
def t141057 : CertTree := (.conflictDup 1 4 5 7)
theorem t141057_ok : checkTreeNode 11 72 11 [7,1,10,3,0,5,9,0,4,2] [] [] t141057 = true := by
  decide +kernel
def t141056 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t141056_ok : checkTreeNode 11 72 11 [7,1,0,3,0,5,9,0,4,2] [10] [] t141056 = true := by
  decide +kernel
def t141055 : CertTree := (.conflictDup 4 6 7 9)
theorem t141055_ok : checkTreeNode 11 72 11 [7,1,0,3,9,5,0,10,4,2] [] [] t141055 = true := by
  decide +kernel
def t141054 : CertTree := (.branch false t175608 [(2,t175609),(7,t175610)])
theorem t141054_ok : checkTreeNode 11 72 11 [7,1,0,3,9,5,10,0,4,2] [] [] t141054 = true := by
  dsimp only [t141054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175608_ok,t175609_ok,t175610_ok]
  decide +kernel
def t141053 : CertTree := (.conflictDup 1 4 4 6)
theorem t141053_ok : checkTreeNode 11 72 11 [7,1,10,3,9,5,0,0,4,2] [] [] t141053 = true := by
  decide +kernel
def t141052 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t141052_ok : checkTreeNode 11 72 11 [7,1,0,3,9,5,0,0,4,2] [10] [] t141052 = true := by
  decide +kernel
def t141051 : CertTree := (.branch false t175604 [(2,t175605),(6,t175606),(7,t175607)])
theorem t141051_ok : checkTreeNode 11 72 11 [9,1,0,3,5,7,0,0,4,2] [] [] t141051 = true := by
  dsimp only [t141051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175604_ok,t175605_ok,t175606_ok,t175607_ok]
  decide +kernel
def t101745 : CertTree := (.branch false t141086 [(2,t141087),(4,t141088),(7,t141089)])
theorem t101745_ok : checkTreeNode 11 72 10 [8,1,0,3,0,7,5,0,4,2] [] [] t101745 = true := by
  dsimp only [t101745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141086_ok,t141087_ok,t141088_ok,t141089_ok]
  decide +kernel
def t101744 : CertTree := (.advance 3 5 t141085)
theorem t101744_ok : checkTreeNode 11 72 10 [8,1,0,3,7,0,5,0,4,2] [] [] t101744 = true := by
  dsimp only [t101744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141085_ok]
  decide +kernel
def t101743 : CertTree := (.branch false t141081 [(2,t141082),(4,t141083),(5,t141084)])
theorem t101743_ok : checkTreeNode 11 72 10 [7,1,0,3,0,0,5,9,4,2] [] [] t101743 = true := by
  dsimp only [t101743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141081_ok,t141082_ok,t141083_ok,t141084_ok]
  decide +kernel
def t101742 : CertTree := (.branch false t141077 [(2,t141078),(4,t141079),(7,t141080)])
theorem t101742_ok : checkTreeNode 11 72 10 [7,1,0,3,0,9,5,0,4,2] [] [] t101742 = true := by
  dsimp only [t101742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141077_ok,t141078_ok,t141079_ok,t141080_ok]
  decide +kernel
def t101741 : CertTree := (.branch false t141073 [(2,t141074),(5,t141075),(7,t141076)])
theorem t101741_ok : checkTreeNode 11 72 10 [7,1,0,3,9,0,5,0,4,2] [] [] t101741 = true := by
  dsimp only [t101741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141073_ok,t141074_ok,t141075_ok,t141076_ok]
  decide +kernel
def t101740 : CertTree := (.dual 5 [(1,p 0x54941c79a2948),(2,p 0x1a294a)] [])
theorem t101740_ok : checkTreeNode 11 72 10 [7,1,9,3,0,0,5,0,4,2] [] [] t101740 = true := by
  decide +kernel
def t101739 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t101739_ok : checkTreeNode 11 72 10 [7,1,0,3,0,0,5,0,4,2] [9] [] t101739 = true := by
  decide +kernel
def t101738 : CertTree := (.branch false t141069 [(2,t141070),(4,t141071),(6,t141072)])
theorem t101738_ok : checkTreeNode 11 72 10 [8,1,0,3,0,5,0,7,4,2] [] [] t101738 = true := by
  dsimp only [t101738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141069_ok,t141070_ok,t141071_ok,t141072_ok]
  decide +kernel
def t101737 : CertTree := (.branch false t141065 [(2,t141066),(4,t141067),(7,t141068)])
theorem t101737_ok : checkTreeNode 11 72 10 [8,1,0,3,0,5,7,0,4,2] [] [] t101737 = true := by
  dsimp only [t101737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141065_ok,t141066_ok,t141067_ok,t141068_ok]
  decide +kernel
def t101736 : CertTree := (.advance 3 5 t141064)
theorem t101736_ok : checkTreeNode 11 72 10 [8,1,0,3,7,5,0,0,4,2] [] [] t101736 = true := by
  dsimp only [t101736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141064_ok]
  decide +kernel
def t101735 : CertTree := (.branch false t141060 [(2,t141061),(4,t141062),(6,t141063)])
theorem t101735_ok : checkTreeNode 11 72 10 [7,1,0,3,0,5,0,9,4,2] [] [] t101735 = true := by
  dsimp only [t101735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141060_ok,t141061_ok,t141062_ok,t141063_ok]
  decide +kernel
def t101734 : CertTree := (.branch false t141056 [(2,t141057),(4,t141058),(7,t141059)])
theorem t101734_ok : checkTreeNode 11 72 10 [7,1,0,3,0,5,9,0,4,2] [] [] t101734 = true := by
  dsimp only [t101734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141056_ok,t141057_ok,t141058_ok,t141059_ok]
  decide +kernel
def t101733 : CertTree := (.branch false t141052 [(2,t141053),(6,t141054),(7,t141055)])
theorem t101733_ok : checkTreeNode 11 72 10 [7,1,0,3,9,5,0,0,4,2] [] [] t101733 = true := by
  dsimp only [t101733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141052_ok,t141053_ok,t141054_ok,t141055_ok]
  decide +kernel
def t101732 : CertTree := (.dual 5 [(1,p 0x5511ce61a2948),(1,p 0x44739c294a),(1,p 0x739c294a)] [])
theorem t101732_ok : checkTreeNode 11 72 10 [7,1,9,3,0,5,0,0,4,2] [] [] t101732 = true := by
  decide +kernel
def t101731 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101731_ok : checkTreeNode 11 72 10 [7,1,0,3,0,5,0,0,4,2] [9] [] t101731 = true := by
  decide +kernel
def t101730 : CertTree := (.conflictDup 3 6 7 10)
theorem t101730_ok : checkTreeNode 11 72 10 [0,1,0,3,5,7,0,9,4,2] [] [] t101730 = true := by
  decide +kernel
def t101729 : CertTree := (.dual 10 [(1,p 0x15290714830841468a310b)] [])
theorem t101729_ok : checkTreeNode 11 72 10 [0,1,0,3,5,7,9,0,4,2] [] [] t101729 = true := by
  decide +kernel
def t101728 : CertTree := (.conflictDup 2 4 4 6)
theorem t101728_ok : checkTreeNode 11 72 10 [0,1,9,3,5,7,0,0,4,2] [] [] t101728 = true := by
  decide +kernel
def t101727 : CertTree := (.advance 0 2 t141051)
theorem t101727_ok : checkTreeNode 11 72 10 [9,1,0,3,5,7,0,0,4,2] [] [] t101727 = true := by
  dsimp only [t101727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141051_ok]
  decide +kernel
def t101726 : CertTree := (.dual 30 [(1,p 0x55528e610728739068a310b),(2,p 0x2aa9073073945883109),(2,p 0x153c73983863107),(1,p 0xe7385),(9,p 0x3)] [])
theorem t101726_ok : checkTreeNode 11 72 10 [0,1,0,3,5,7,0,0,4,2] [9] [] t101726 = true := by
  decide +kernel
def t62813 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t62813_ok : checkTreeNode 11 72 9 [0,1,0,3,0,7,8,5,4,2] [] [] t62813 = true := by
  decide +kernel
def t62812 : CertTree := (.conflictDup 3 5 7 10)
theorem t62812_ok : checkTreeNode 11 72 9 [0,1,0,3,8,7,0,5,4,2] [] [] t62812 = true := by
  decide +kernel
def t62811 : CertTree := (.conflictDup 2 4 7 10)
theorem t62811_ok : checkTreeNode 11 72 9 [0,1,8,3,0,7,0,5,4,2] [] [] t62811 = true := by
  decide +kernel
def t62810 : CertTree := (.conflictDup 0 2 7 9)
theorem t62810_ok : checkTreeNode 11 72 9 [8,1,0,3,0,7,0,5,4,2] [] [] t62810 = true := by
  decide +kernel
def t62809 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t62809_ok : checkTreeNode 11 72 9 [0,1,0,3,0,7,0,5,4,2] [8] [] t62809 = true := by
  decide +kernel
def t62808 : CertTree := (.conflictDup 5 7 7 9)
theorem t62808_ok : checkTreeNode 11 72 9 [0,1,0,3,0,7,5,8,4,2] [] [] t62808 = true := by
  decide +kernel
def t62807 : CertTree := (.dual 8 [(1,p 0xa94838941858a3109)] [])
theorem t62807_ok : checkTreeNode 11 72 9 [0,1,0,3,8,7,5,0,4,2] [] [] t62807 = true := by
  decide +kernel
def t62806 : CertTree := (.conflictDup 1 4 5 7)
theorem t62806_ok : checkTreeNode 11 72 9 [0,1,8,3,0,7,5,0,4,2] [] [] t62806 = true := by
  decide +kernel
def t62805 : CertTree := (.advance 0 2 t101745)
theorem t62805_ok : checkTreeNode 11 72 9 [8,1,0,3,0,7,5,0,4,2] [] [] t62805 = true := by
  dsimp only [t62805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101745_ok]
  decide +kernel
def t62804 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t62804_ok : checkTreeNode 11 72 9 [0,1,0,3,0,7,5,0,4,2] [8] [] t62804 = true := by
  decide +kernel
def t62803 : CertTree := (.dual 4 [(1,p 0x3c63144883105),(1,p 0xc6305)] [])
theorem t62803_ok : checkTreeNode 11 72 9 [0,1,0,3,7,0,5,8,4,2] [] [] t62803 = true := by
  decide +kernel
def t62802 : CertTree := (.dual 8 [(1,p 0xa94838941858a3109)] [])
theorem t62802_ok : checkTreeNode 11 72 9 [0,1,0,3,7,8,5,0,4,2] [] [] t62802 = true := by
  decide +kernel
def t62801 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t62801_ok : checkTreeNode 11 72 9 [0,1,8,3,7,0,5,0,4,2] [] [] t62801 = true := by
  decide +kernel
def t62800 : CertTree := (.advance 0 2 t101744)
theorem t62800_ok : checkTreeNode 11 72 9 [8,1,0,3,7,0,5,0,4,2] [] [] t62800 = true := by
  dsimp only [t62800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101744_ok]
  decide +kernel
def t62799 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t62799_ok : checkTreeNode 11 72 9 [0,1,0,3,7,0,5,0,4,2] [8] [] t62799 = true := by
  decide +kernel
def t62798 : CertTree := (.branch false t101739 [(2,t101740),(4,t101741),(5,t101742),(7,t101743)])
theorem t62798_ok : checkTreeNode 11 72 9 [7,1,0,3,0,0,5,0,4,2] [] [] t62798 = true := by
  dsimp only [t62798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101739_ok,t101740_ok,t101741_ok,t101742_ok,t101743_ok]
  decide +kernel
def t62797 : CertTree := (.conflictDup 5 7 7 10)
theorem t62797_ok : checkTreeNode 11 72 9 [0,1,0,3,0,5,8,7,4,2] [] [] t62797 = true := by
  decide +kernel
def t62796 : CertTree := (.conflictDup 4 6 7 10)
theorem t62796_ok : checkTreeNode 11 72 9 [0,1,0,3,8,5,0,7,4,2] [] [] t62796 = true := by
  decide +kernel
def t62795 : CertTree := (.conflictDup 2 4 7 9)
theorem t62795_ok : checkTreeNode 11 72 9 [0,1,8,3,0,5,0,7,4,2] [] [] t62795 = true := by
  decide +kernel
def t62794 : CertTree := (.advance 0 2 t101738)
theorem t62794_ok : checkTreeNode 11 72 9 [8,1,0,3,0,5,0,7,4,2] [] [] t62794 = true := by
  dsimp only [t62794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101738_ok]
  decide +kernel
def t62793 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t62793_ok : checkTreeNode 11 72 9 [0,1,0,3,0,5,0,7,4,2] [8] [] t62793 = true := by
  decide +kernel
def t62792 : CertTree := (.conflictDup 5 7 7 9)
theorem t62792_ok : checkTreeNode 11 72 9 [0,1,0,3,0,5,7,8,4,2] [] [] t62792 = true := by
  decide +kernel
def t62791 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t62791_ok : checkTreeNode 11 72 9 [0,1,0,3,8,5,7,0,4,2] [] [] t62791 = true := by
  decide +kernel
def t62790 : CertTree := (.conflictDup 1 4 5 7)
theorem t62790_ok : checkTreeNode 11 72 9 [0,1,8,3,0,5,7,0,4,2] [] [] t62790 = true := by
  decide +kernel
def t62789 : CertTree := (.advance 0 2 t101737)
theorem t62789_ok : checkTreeNode 11 72 9 [8,1,0,3,0,5,7,0,4,2] [] [] t62789 = true := by
  dsimp only [t62789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101737_ok]
  decide +kernel
def t62788 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t62788_ok : checkTreeNode 11 72 9 [0,1,0,3,0,5,7,0,4,2] [8] [] t62788 = true := by
  decide +kernel
def t62787 : CertTree := (.conflictDup 4 6 7 9)
theorem t62787_ok : checkTreeNode 11 72 9 [0,1,0,3,7,5,0,8,4,2] [] [] t62787 = true := by
  decide +kernel
def t62786 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t62786_ok : checkTreeNode 11 72 9 [0,1,0,3,7,5,8,0,4,2] [] [] t62786 = true := by
  decide +kernel
def t62785 : CertTree := (.conflictDup 1 4 4 6)
theorem t62785_ok : checkTreeNode 11 72 9 [0,1,8,3,7,5,0,0,4,2] [] [] t62785 = true := by
  decide +kernel
def t62784 : CertTree := (.advance 0 2 t101736)
theorem t62784_ok : checkTreeNode 11 72 9 [8,1,0,3,7,5,0,0,4,2] [] [] t62784 = true := by
  dsimp only [t62784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101736_ok]
  decide +kernel
def t62783 : CertTree := (.dual 30 [(1,p 0x55528e610728739068a310b),(2,p 0x2aa9073073945883109),(2,p 0x153c73983863107),(1,p 0xe7385),(9,p 0x3)] [])
theorem t62783_ok : checkTreeNode 11 72 9 [0,1,0,3,7,5,0,0,4,2] [8] [] t62783 = true := by
  decide +kernel
def t62782 : CertTree := (.branch false t101731 [(2,t101732),(4,t101733),(6,t101734),(7,t101735)])
theorem t62782_ok : checkTreeNode 11 72 9 [7,1,0,3,0,5,0,0,4,2] [] [] t62782 = true := by
  dsimp only [t62782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101731_ok,t101732_ok,t101733_ok,t101734_ok,t101735_ok]
  decide +kernel
def t62781 : CertTree := (.branch false t101726 [(0,t101727),(2,t101728),(6,t101729),(7,t101730)])
theorem t62781_ok : checkTreeNode 11 72 9 [0,1,0,3,5,7,0,0,4,2] [] [] t62781 = true := by
  dsimp only [t62781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101726_ok,t101727_ok,t101728_ok,t101729_ok,t101730_ok]
  decide +kernel
def t32062 : CertTree := (.dual 4 [(1,p 0x112c52904883105),(1,p 0x68a5285)] [])
theorem t32062_ok : checkTreeNode 11 72 8 [0,1,0,3,0,0,7,5,4,2] [] [] t32062 = true := by
  decide +kernel
def t32061 : CertTree := (.branch false t62809 [(0,t62810),(2,t62811),(4,t62812),(6,t62813)])
theorem t32061_ok : checkTreeNode 11 72 8 [0,1,0,3,0,7,0,5,4,2] [] [] t32061 = true := by
  dsimp only [t32061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62809_ok,t62810_ok,t62811_ok,t62812_ok,t62813_ok]
  decide +kernel
def t32060 : CertTree := (.dual 5000 [(145,p 0x2aa90628731068a310b),(507,p 0x2678c628631058a3107),(1377,p 0x78c6305)] [])
theorem t32060_ok : checkTreeNode 11 72 8 [0,1,0,3,7,0,0,5,4,2] [] [] t32060 = true := by
  decide +kernel
def t32059 : CertTree := (.conflictDup 1 4 7 10)
theorem t32059_ok : checkTreeNode 11 72 8 [0,1,7,3,0,0,0,5,4,2] [] [] t32059 = true := by
  decide +kernel
def t32058 : CertTree := (.dual 10 [(1,p 0x2a79a314824418820c2),(1,p 0xf34b14a41220c4),(4,p 0x79a294a),(1,p 0x318c)] [])
theorem t32058_ok : checkTreeNode 11 72 8 [7,1,0,3,0,0,0,5,4,2] [] [] t32058 = true := by
  decide +kernel
def t32057 : CertTree := (.dual 30 [(1,p 0x55544729068a310b),(2,p 0x5513c62905883109),(2,p 0x3cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t32057_ok : checkTreeNode 11 72 8 [0,1,0,3,0,0,0,5,4,2] [7] [] t32057 = true := by
  decide +kernel
def t32056 : CertTree := (.dual 4 [(1,p 0x112c52904883105),(1,p 0x68a5285)] [])
theorem t32056_ok : checkTreeNode 11 72 8 [0,1,0,3,0,0,5,7,4,2] [] [] t32056 = true := by
  decide +kernel
def t32055 : CertTree := (.branch false t62804 [(0,t62805),(2,t62806),(4,t62807),(7,t62808)])
theorem t32055_ok : checkTreeNode 11 72 8 [0,1,0,3,0,7,5,0,4,2] [] [] t32055 = true := by
  dsimp only [t32055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62804_ok,t62805_ok,t62806_ok,t62807_ok,t62808_ok]
  decide +kernel
def t32054 : CertTree := (.branch false t62799 [(0,t62800),(2,t62801),(5,t62802),(7,t62803)])
theorem t32054_ok : checkTreeNode 11 72 8 [0,1,0,3,7,0,5,0,4,2] [] [] t32054 = true := by
  dsimp only [t32054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62799_ok,t62800_ok,t62801_ok,t62802_ok,t62803_ok]
  decide +kernel
def t32053 : CertTree := (.dual 10001 [(882,p 0x54a41c99e314814a30a5109),(589,p 0x1525071e68a5209),(2058,p 0x68a5285)] [])
theorem t32053_ok : checkTreeNode 11 72 8 [0,1,7,3,0,0,5,0,4,2] [] [] t32053 = true := by
  decide +kernel
def t32052 : CertTree := (.advance 0 2 t62798)
theorem t32052_ok : checkTreeNode 11 72 8 [7,1,0,3,0,0,5,0,4,2] [] [] t32052 = true := by
  dsimp only [t32052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62798_ok]
  decide +kernel
def t32051 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t32051_ok : checkTreeNode 11 72 8 [0,1,0,3,0,0,5,0,4,2] [7] [] t32051 = true := by
  decide +kernel
def t32050 : CertTree := (.branch false t62793 [(0,t62794),(2,t62795),(4,t62796),(6,t62797)])
theorem t32050_ok : checkTreeNode 11 72 8 [0,1,0,3,0,5,0,7,4,2] [] [] t32050 = true := by
  dsimp only [t32050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62793_ok,t62794_ok,t62795_ok,t62796_ok,t62797_ok]
  decide +kernel
def t32049 : CertTree := (.branch false t62788 [(0,t62789),(2,t62790),(4,t62791),(7,t62792)])
theorem t32049_ok : checkTreeNode 11 72 8 [0,1,0,3,0,5,7,0,4,2] [] [] t32049 = true := by
  dsimp only [t32049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62788_ok,t62789_ok,t62790_ok,t62791_ok,t62792_ok]
  decide +kernel
def t32048 : CertTree := (.branch false t62783 [(0,t62784),(2,t62785),(6,t62786),(7,t62787)])
theorem t32048_ok : checkTreeNode 11 72 8 [0,1,0,3,7,5,0,0,4,2] [] [] t32048 = true := by
  dsimp only [t32048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62783_ok,t62784_ok,t62785_ok,t62786_ok,t62787_ok]
  decide +kernel
def t32047 : CertTree := (.dual 3 [(1,p 0x153c739868a5207)] [])
theorem t32047_ok : checkTreeNode 11 72 8 [0,1,7,3,0,5,0,0,4,2] [] [] t32047 = true := by
  decide +kernel
def t32046 : CertTree := (.advance 0 2 t62782)
theorem t32046_ok : checkTreeNode 11 72 8 [7,1,0,3,0,5,0,0,4,2] [] [] t32046 = true := by
  dsimp only [t32046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62782_ok]
  decide +kernel
def t32045 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t32045_ok : checkTreeNode 11 72 8 [0,1,0,3,0,5,0,0,4,2] [7] [] t32045 = true := by
  decide +kernel
def t32044 : CertTree := (.dual 5000 [(145,p 0x2aa90628731068a310b),(507,p 0x2678c628631058a3107),(1377,p 0x78c6305)] [])
theorem t32044_ok : checkTreeNode 11 72 8 [0,1,0,3,5,0,0,7,4,2] [] [] t32044 = true := by
  decide +kernel
def t32043 : CertTree := (.dual 8 [(1,p 0x54a41c88e628731058a3109),(1,p 0x21080c6305),(2,p 0x3)] [])
theorem t32043_ok : checkTreeNode 11 72 8 [0,1,0,3,5,0,7,0,4,2] [] [] t32043 = true := by
  decide +kernel
def t32042 : CertTree := (.advance 3 5 t62781)
theorem t32042_ok : checkTreeNode 11 72 8 [0,1,0,3,5,7,0,0,4,2] [] [] t32042 = true := by
  dsimp only [t32042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62781_ok]
  decide +kernel
def t32041 : CertTree := (.conflictDup 1 3 3 5)
theorem t32041_ok : checkTreeNode 11 72 8 [0,1,7,3,5,0,0,0,4,2] [] [] t32041 = true := by
  decide +kernel
def t32040 : CertTree := (.conflictDup 0 2 3 5)
theorem t32040_ok : checkTreeNode 11 72 8 [7,1,0,3,5,0,0,0,4,2] [] [] t32040 = true := by
  decide +kernel
def t32039 : CertTree := (.dual 30 [(1,p 0xaaaa90628731068a310b),(2,p 0xaaa88e62863105883109),(2,p 0x54f3c63143863107),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t32039_ok : checkTreeNode 11 72 8 [0,1,0,3,5,0,0,0,4,2] [7] [] t32039 = true := by
  decide +kernel
def t13479 : CertTree := (.branch false t32057 [(0,t32058),(2,t32059),(4,t32060),(5,t32061),(6,t32062)])
theorem t13479_ok : checkTreeNode 11 72 7 [0,1,0,3,0,0,0,5,4,2] [] [] t13479 = true := by
  dsimp only [t13479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32057_ok,t32058_ok,t32059_ok,t32060_ok,t32061_ok,t32062_ok]
  decide +kernel
def t13478 : CertTree := (.branch false t32051 [(0,t32052),(2,t32053),(4,t32054),(5,t32055),(7,t32056)])
theorem t13478_ok : checkTreeNode 11 72 7 [0,1,0,3,0,0,5,0,4,2] [] [] t13478 = true := by
  dsimp only [t13478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32051_ok,t32052_ok,t32053_ok,t32054_ok,t32055_ok,t32056_ok]
  decide +kernel
def t13477 : CertTree := (.branch false t32045 [(0,t32046),(2,t32047),(4,t32048),(6,t32049),(7,t32050)])
theorem t13477_ok : checkTreeNode 11 72 7 [0,1,0,3,0,5,0,0,4,2] [] [] t13477 = true := by
  dsimp only [t13477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32045_ok,t32046_ok,t32047_ok,t32048_ok,t32049_ok,t32050_ok]
  decide +kernel
def t13476 : CertTree := (.branch false t32039 [(0,t32040),(2,t32041),(5,t32042),(6,t32043),(7,t32044)])
theorem t13476_ok : checkTreeNode 11 72 7 [0,1,0,3,5,0,0,0,4,2] [] [] t13476 = true := by
  dsimp only [t13476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32039_ok,t32040_ok,t32041_ok,t32042_ok,t32043_ok,t32044_ok]
  decide +kernel
def t4367 : CertTree := (.advance 8 10 t13479)
theorem t4367_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,0,5,4,2] [] [] t4367 = true := by
  dsimp only [t4367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13479_ok]
  decide +kernel
def t4366 : CertTree := (.advance 8 10 t13478)
theorem t4366_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,5,0,4,2] [] [] t4366 = true := by
  dsimp only [t4366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13478_ok]
  decide +kernel
def t4365 : CertTree := (.advance 8 10 t13477)
theorem t4365_ok : checkTreeNode 11 72 6 [0,1,0,3,0,5,0,0,4,2] [] [] t4365 = true := by
  dsimp only [t4365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13477_ok]
  decide +kernel
def t4364 : CertTree := (.advance 8 10 t13476)
theorem t4364_ok : checkTreeNode 11 72 6 [0,1,0,3,5,0,0,0,4,2] [] [] t4364 = true := by
  dsimp only [t4364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13476_ok]
  decide +kernel
def t4363 : CertTree := (.conflictDup 1 3 8 10)
theorem t4363_ok : checkTreeNode 11 72 6 [0,1,5,3,0,0,0,0,4,2] [] [] t4363 = true := by
  decide +kernel
def t4362 : CertTree := (.conflictDup 0 2 8 10)
theorem t4362_ok : checkTreeNode 11 72 6 [5,1,0,3,0,0,0,0,4,2] [] [] t4362 = true := by
  decide +kernel
def t4361 : CertTree := (.dual 30 [(1,p 0x1555544729068a310b),(2,p 0x155513c62905883109),(2,p 0x153cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t4361_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,0,0,4,2] [5] [] t4361 = true := by
  decide +kernel
def t1096 : CertTree := (.dual 30 [(1,p 0x55555520c51e68a310b),(2,p 0x5555511cc51a5883109),(2,p 0x5553cf18c5163863107),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t1096_ok : checkTreeNode 11 72 5 [0,1,0,0,3,0,0,0,0,2] [4] [] t1096 = true := by
  decide +kernel
def t1095 : CertTree := (.branch false t4361 [(0,t4362),(2,t4363),(4,t4364),(5,t4365),(6,t4366),(7,t4367)])
theorem t1095_ok : checkTreeNode 11 72 5 [0,1,0,3,0,0,0,0,4,2] [] [] t1095 = true := by
  dsimp only [t1095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4361_ok,t4362_ok,t4363_ok,t4364_ok,t4365_ok,t4366_ok,t4367_ok]
  decide +kernel
end Pure11L72
