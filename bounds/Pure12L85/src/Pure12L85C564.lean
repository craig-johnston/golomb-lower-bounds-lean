import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t192316 : CertTree := (.conflictDup 1 3 8 11)
theorem t192316_ok : checkTreeNode 12 85 14 [1,3,13,5,12,7,11,9,6,8,2] [] [] t192316 = true := by
  decide +kernel
def t192315 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t192315_ok : checkTreeNode 12 85 14 [1,3,0,5,12,7,11,9,6,8,2] [13] [] t192315 = true := by
  decide +kernel
def t192314 : CertTree := (.conflictDup 3 6 7 11)
theorem t192314_ok : checkTreeNode 12 85 14 [1,3,0,5,7,13,11,9,6,8,2] [] [] t192314 = true := by
  decide +kernel
def t192313 : CertTree := (.conflictDup 1 3 8 11)
theorem t192313_ok : checkTreeNode 12 85 14 [1,3,13,5,7,0,11,9,6,8,2] [] [] t192313 = true := by
  decide +kernel
def t192312 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192312_ok : checkTreeNode 12 85 14 [1,3,0,5,7,0,11,9,6,8,2] [13] [] t192312 = true := by
  decide +kernel
def t192311 : CertTree := (.conflictDup 3 6 7 10)
theorem t192311_ok : checkTreeNode 12 85 14 [1,3,0,5,7,13,9,11,6,8,2] [] [] t192311 = true := by
  decide +kernel
def t192310 : CertTree := (.conflictDup 1 3 8 11)
theorem t192310_ok : checkTreeNode 12 85 14 [1,3,13,5,7,0,9,11,6,8,2] [] [] t192310 = true := by
  decide +kernel
def t192309 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192309_ok : checkTreeNode 12 85 14 [1,3,0,5,7,0,9,11,6,8,2] [13] [] t192309 = true := by
  decide +kernel
def t192308 : CertTree := (.conflictDup 4 7 7 10)
theorem t192308_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,9,13,6,8,2] [] [] t192308 = true := by
  decide +kernel
def t192307 : CertTree := (.conflictDup 1 3 8 11)
theorem t192307_ok : checkTreeNode 12 85 14 [1,3,13,5,7,11,9,0,6,8,2] [] [] t192307 = true := by
  decide +kernel
def t192306 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192306_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,9,0,6,8,2] [13] [] t192306 = true := by
  decide +kernel
def t192305 : CertTree := (.conflictDup 3 6 7 11)
theorem t192305_ok : checkTreeNode 12 85 14 [1,3,0,5,7,13,10,8,6,9,2] [] [] t192305 = true := by
  decide +kernel
def t192304 : CertTree := (.conflictDup 0 3 8 11)
theorem t192304_ok : checkTreeNode 12 85 14 [1,3,13,5,7,0,10,8,6,9,2] [] [] t192304 = true := by
  decide +kernel
def t192303 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192303_ok : checkTreeNode 12 85 14 [1,3,0,5,7,0,10,8,6,9,2] [13] [] t192303 = true := by
  decide +kernel
def t192302 : CertTree := (.conflictDup 3 6 7 10)
theorem t192302_ok : checkTreeNode 12 85 14 [1,3,0,5,7,13,8,10,6,9,2] [] [] t192302 = true := by
  decide +kernel
def t192301 : CertTree := (.conflictDup 0 3 8 11)
theorem t192301_ok : checkTreeNode 12 85 14 [1,3,13,5,7,0,8,10,6,9,2] [] [] t192301 = true := by
  decide +kernel
def t192300 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192300_ok : checkTreeNode 12 85 14 [1,3,0,5,7,0,8,10,6,9,2] [13] [] t192300 = true := by
  decide +kernel
def t168654 : CertTree := (.conflictDup 4 6 7 11)
theorem t168654_ok : checkTreeNode 12 85 13 [1,3,0,5,11,12,10,8,6,7,2] [] [] t168654 = true := by
  decide +kernel
def t168653 : CertTree := (.conflictDup 1 3 8 11)
theorem t168653_ok : checkTreeNode 12 85 13 [1,3,12,5,11,0,10,8,6,7,2] [] [] t168653 = true := by
  decide +kernel
def t168652 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168652_ok : checkTreeNode 12 85 13 [1,3,0,5,11,0,10,8,6,7,2] [12] [] t168652 = true := by
  decide +kernel
def t168651 : CertTree := (.conflictDup 4 6 7 10)
theorem t168651_ok : checkTreeNode 12 85 13 [1,3,0,5,12,11,8,10,6,7,2] [] [] t168651 = true := by
  decide +kernel
def t168650 : CertTree := (.conflictDup 1 3 8 11)
theorem t168650_ok : checkTreeNode 12 85 13 [1,3,12,5,0,11,8,10,6,7,2] [] [] t168650 = true := by
  decide +kernel
def t168649 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168649_ok : checkTreeNode 12 85 13 [1,3,0,5,0,11,8,10,6,7,2] [12] [] t168649 = true := by
  decide +kernel
def t168648 : CertTree := (.conflictDup 3 5 7 9)
theorem t168648_ok : checkTreeNode 12 85 13 [1,3,0,5,12,10,8,11,6,7,2] [] [] t168648 = true := by
  decide +kernel
def t168647 : CertTree := (.conflictDup 1 3 8 11)
theorem t168647_ok : checkTreeNode 12 85 13 [1,3,12,5,0,10,8,11,6,7,2] [] [] t168647 = true := by
  decide +kernel
def t168646 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168646_ok : checkTreeNode 12 85 13 [1,3,0,5,0,10,8,11,6,7,2] [12] [] t168646 = true := by
  decide +kernel
def t168645 : CertTree := (.conflictDup 5 7 7 9)
theorem t168645_ok : checkTreeNode 12 85 13 [1,3,0,5,11,10,8,12,6,7,2] [] [] t168645 = true := by
  decide +kernel
def t168644 : CertTree := (.conflictDup 1 3 8 11)
theorem t168644_ok : checkTreeNode 12 85 13 [1,3,12,5,11,10,8,0,6,7,2] [] [] t168644 = true := by
  decide +kernel
def t168643 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t168643_ok : checkTreeNode 12 85 13 [1,3,0,5,11,10,8,0,6,7,2] [12] [] t168643 = true := by
  decide +kernel
def t168642 : CertTree := (.conflictDup 3 6 7 11)
theorem t168642_ok : checkTreeNode 12 85 13 [1,3,0,5,12,8,11,10,6,7,2] [] [] t168642 = true := by
  decide +kernel
def t168641 : CertTree := (.conflictDup 1 3 8 11)
theorem t168641_ok : checkTreeNode 12 85 13 [1,3,12,5,0,8,11,10,6,7,2] [] [] t168641 = true := by
  decide +kernel
def t168640 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168640_ok : checkTreeNode 12 85 13 [1,3,0,5,0,8,11,10,6,7,2] [12] [] t168640 = true := by
  decide +kernel
def t168639 : CertTree := (.conflictDup 3 5 7 9)
theorem t168639_ok : checkTreeNode 12 85 13 [1,3,0,5,12,8,10,11,6,7,2] [] [] t168639 = true := by
  decide +kernel
def t168638 : CertTree := (.conflictDup 1 3 8 11)
theorem t168638_ok : checkTreeNode 12 85 13 [1,3,12,5,0,8,10,11,6,7,2] [] [] t168638 = true := by
  decide +kernel
def t168637 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168637_ok : checkTreeNode 12 85 13 [1,3,0,5,0,8,10,11,6,7,2] [12] [] t168637 = true := by
  decide +kernel
def t168636 : CertTree := (.conflictDup 5 7 7 9)
theorem t168636_ok : checkTreeNode 12 85 13 [1,3,0,5,11,8,10,12,6,7,2] [] [] t168636 = true := by
  decide +kernel
def t168635 : CertTree := (.conflictDup 1 3 8 11)
theorem t168635_ok : checkTreeNode 12 85 13 [1,3,12,5,11,8,10,0,6,7,2] [] [] t168635 = true := by
  decide +kernel
def t168634 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t168634_ok : checkTreeNode 12 85 13 [1,3,0,5,11,8,10,0,6,7,2] [12] [] t168634 = true := by
  decide +kernel
def t168633 : CertTree := (.conflictDup 4 6 7 10)
theorem t168633_ok : checkTreeNode 12 85 13 [1,3,0,5,12,9,11,7,6,8,2] [] [] t168633 = true := by
  decide +kernel
def t168632 : CertTree := (.conflictDup 0 3 8 11)
theorem t168632_ok : checkTreeNode 12 85 13 [1,3,12,5,0,9,11,7,6,8,2] [] [] t168632 = true := by
  decide +kernel
def t168631 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168631_ok : checkTreeNode 12 85 13 [1,3,0,5,0,9,11,7,6,8,2] [12] [] t168631 = true := by
  decide +kernel
def t168630 : CertTree := (.branch false t192315 [(2,t192316)])
theorem t168630_ok : checkTreeNode 12 85 13 [1,3,0,5,12,7,11,9,6,8,2] [] [] t168630 = true := by
  dsimp only [t168630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192315_ok,t192316_ok]
  decide +kernel
def t168629 : CertTree := (.conflictDup 0 3 8 11)
theorem t168629_ok : checkTreeNode 12 85 13 [1,3,12,5,0,7,11,9,6,8,2] [] [] t168629 = true := by
  decide +kernel
def t168628 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168628_ok : checkTreeNode 12 85 13 [1,3,0,5,0,7,11,9,6,8,2] [12] [] t168628 = true := by
  decide +kernel
def t168627 : CertTree := (.branch false t192312 [(2,t192313),(5,t192314)])
theorem t168627_ok : checkTreeNode 12 85 13 [1,3,0,5,7,0,11,9,6,8,2] [] [] t168627 = true := by
  dsimp only [t168627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192312_ok,t192313_ok,t192314_ok]
  decide +kernel
def t168626 : CertTree := (.branch false t192309 [(2,t192310),(5,t192311)])
theorem t168626_ok : checkTreeNode 12 85 13 [1,3,0,5,7,0,9,11,6,8,2] [] [] t168626 = true := by
  dsimp only [t168626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192309_ok,t192310_ok,t192311_ok]
  decide +kernel
def t168625 : CertTree := (.branch false t192306 [(2,t192307),(7,t192308)])
theorem t168625_ok : checkTreeNode 12 85 13 [1,3,0,5,7,11,9,0,6,8,2] [] [] t168625 = true := by
  dsimp only [t168625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192306_ok,t192307_ok,t192308_ok]
  decide +kernel
def t168624 : CertTree := (.branch false t192303 [(2,t192304),(5,t192305)])
theorem t168624_ok : checkTreeNode 12 85 13 [1,3,0,5,7,0,10,8,6,9,2] [] [] t168624 = true := by
  dsimp only [t168624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192303_ok,t192304_ok,t192305_ok]
  decide +kernel
def t168623 : CertTree := (.branch false t192300 [(2,t192301),(5,t192302)])
theorem t168623_ok : checkTreeNode 12 85 13 [1,3,0,5,7,0,8,10,6,9,2] [] [] t168623 = true := by
  dsimp only [t168623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192300_ok,t192301_ok,t192302_ok]
  decide +kernel
def t133251 : CertTree := (.conflictDup 5 7 7 10)
theorem t133251_ok : checkTreeNode 12 85 12 [1,3,0,5,0,11,10,8,6,7,2] [] [] t133251 = true := by
  decide +kernel
def t133250 : CertTree := (.branch false t168652 [(2,t168653),(5,t168654)])
theorem t133250_ok : checkTreeNode 12 85 12 [1,3,0,5,11,0,10,8,6,7,2] [] [] t133250 = true := by
  dsimp only [t133250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168652_ok,t168653_ok,t168654_ok]
  decide +kernel
def t133249 : CertTree := (.conflictDup 0 3 8 11)
theorem t133249_ok : checkTreeNode 12 85 12 [1,3,11,5,0,0,10,8,6,7,2] [] [] t133249 = true := by
  decide +kernel
def t133248 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t133248_ok : checkTreeNode 12 85 12 [1,3,0,5,0,0,10,8,6,7,2] [11] [] t133248 = true := by
  decide +kernel
def t133247 : CertTree := (.conflictDup 5 7 7 10)
theorem t133247_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,11,8,6,7,2] [] [] t133247 = true := by
  decide +kernel
def t133246 : CertTree := (.conflictDup 4 6 7 10)
theorem t133246_ok : checkTreeNode 12 85 12 [1,3,0,5,11,10,0,8,6,7,2] [] [] t133246 = true := by
  decide +kernel
def t133245 : CertTree := (.conflictDup 0 3 8 11)
theorem t133245_ok : checkTreeNode 12 85 12 [1,3,11,5,0,10,0,8,6,7,2] [] [] t133245 = true := by
  decide +kernel
def t133244 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t133244_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,0,8,6,7,2] [11] [] t133244 = true := by
  decide +kernel
def t133243 : CertTree := (.branch false t168649 [(2,t168650),(4,t168651)])
theorem t133243_ok : checkTreeNode 12 85 12 [1,3,0,5,0,11,8,10,6,7,2] [] [] t133243 = true := by
  dsimp only [t133243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168649_ok,t168650_ok,t168651_ok]
  decide +kernel
def t133242 : CertTree := (.conflictDup 3 5 7 9)
theorem t133242_ok : checkTreeNode 12 85 12 [1,3,0,5,11,0,8,10,6,7,2] [] [] t133242 = true := by
  decide +kernel
def t133241 : CertTree := (.conflictDup 0 3 8 11)
theorem t133241_ok : checkTreeNode 12 85 12 [1,3,11,5,0,0,8,10,6,7,2] [] [] t133241 = true := by
  decide +kernel
def t133240 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t133240_ok : checkTreeNode 12 85 12 [1,3,0,5,0,0,8,10,6,7,2] [11] [] t133240 = true := by
  decide +kernel
def t133239 : CertTree := (.branch false t168646 [(2,t168647),(4,t168648)])
theorem t133239_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,8,11,6,7,2] [] [] t133239 = true := by
  dsimp only [t133239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168646_ok,t168647_ok,t168648_ok]
  decide +kernel
def t133238 : CertTree := (.branch false t168643 [(2,t168644),(7,t168645)])
theorem t133238_ok : checkTreeNode 12 85 12 [1,3,0,5,11,10,8,0,6,7,2] [] [] t133238 = true := by
  dsimp only [t133238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168643_ok,t168644_ok,t168645_ok]
  decide +kernel
def t133237 : CertTree := (.conflictDup 0 3 8 11)
theorem t133237_ok : checkTreeNode 12 85 12 [1,3,11,5,0,10,8,0,6,7,2] [] [] t133237 = true := by
  decide +kernel
def t133236 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t133236_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,8,0,6,7,2] [11] [] t133236 = true := by
  decide +kernel
def t133235 : CertTree := (.branch false t168640 [(2,t168641),(4,t168642)])
theorem t133235_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,11,10,6,7,2] [] [] t133235 = true := by
  dsimp only [t133235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168640_ok,t168641_ok,t168642_ok]
  decide +kernel
def t133234 : CertTree := (.conflictDup 3 5 7 9)
theorem t133234_ok : checkTreeNode 12 85 12 [1,3,0,5,11,8,0,10,6,7,2] [] [] t133234 = true := by
  decide +kernel
def t133233 : CertTree := (.conflictDup 0 3 8 11)
theorem t133233_ok : checkTreeNode 12 85 12 [1,3,11,5,0,8,0,10,6,7,2] [] [] t133233 = true := by
  decide +kernel
def t133232 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t133232_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,0,10,6,7,2] [11] [] t133232 = true := by
  decide +kernel
def t133231 : CertTree := (.branch false t168637 [(2,t168638),(4,t168639)])
theorem t133231_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,10,11,6,7,2] [] [] t133231 = true := by
  dsimp only [t133231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168637_ok,t168638_ok,t168639_ok]
  decide +kernel
def t133230 : CertTree := (.branch false t168634 [(2,t168635),(7,t168636)])
theorem t133230_ok : checkTreeNode 12 85 12 [1,3,0,5,11,8,10,0,6,7,2] [] [] t133230 = true := by
  dsimp only [t133230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168634_ok,t168635_ok,t168636_ok]
  decide +kernel
def t133229 : CertTree := (.conflictDup 0 3 8 11)
theorem t133229_ok : checkTreeNode 12 85 12 [1,3,11,5,0,8,10,0,6,7,2] [] [] t133229 = true := by
  decide +kernel
def t133228 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t133228_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,10,0,6,7,2] [11] [] t133228 = true := by
  decide +kernel
def t133227 : CertTree := (.branch false t168631 [(2,t168632),(4,t168633)])
theorem t133227_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,11,7,6,8,2] [] [] t133227 = true := by
  dsimp only [t133227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168631_ok,t168632_ok,t168633_ok]
  decide +kernel
def t133226 : CertTree := (.conflictDup 3 5 8 11)
theorem t133226_ok : checkTreeNode 12 85 12 [1,3,0,5,11,9,0,7,6,8,2] [] [] t133226 = true := by
  decide +kernel
def t133225 : CertTree := (.conflictDup 2 4 8 11)
theorem t133225_ok : checkTreeNode 12 85 12 [1,3,11,5,0,9,0,7,6,8,2] [] [] t133225 = true := by
  decide +kernel
def t133224 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t133224_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,0,7,6,8,2] [11] [] t133224 = true := by
  decide +kernel
def t133223 : CertTree := (.conflictDup 3 6 7 11)
theorem t133223_ok : checkTreeNode 12 85 12 [1,3,0,5,9,11,8,7,6,10,2] [] [] t133223 = true := by
  decide +kernel
def t133222 : CertTree := (.conflictDup 2 4 8 10)
theorem t133222_ok : checkTreeNode 12 85 12 [1,3,11,5,9,0,8,7,6,10,2] [] [] t133222 = true := by
  decide +kernel
def t133221 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133221_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,8,7,6,10,2] [11] [] t133221 = true := by
  decide +kernel
def t133220 : CertTree := (.conflictDup 7 9 9 11)
theorem t133220_ok : checkTreeNode 12 85 12 [1,3,0,5,10,8,9,7,6,11,2] [] [] t133220 = true := by
  decide +kernel
def t133219 : CertTree := (.conflictDup 2 4 6 8)
theorem t133219_ok : checkTreeNode 12 85 12 [1,3,11,5,10,8,9,7,6,0,2] [] [] t133219 = true := by
  decide +kernel
def t133218 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t133218_ok : checkTreeNode 12 85 12 [1,3,0,5,10,8,9,7,6,0,2] [11] [] t133218 = true := by
  decide +kernel
def t133217 : CertTree := (.conflictDup 6 8 8 11)
theorem t133217_ok : checkTreeNode 12 85 12 [1,3,0,5,9,8,11,7,6,10,2] [] [] t133217 = true := by
  decide +kernel
def t133216 : CertTree := (.conflictDup 2 4 8 10)
theorem t133216_ok : checkTreeNode 12 85 12 [1,3,11,5,9,8,0,7,6,10,2] [] [] t133216 = true := by
  decide +kernel
def t133215 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133215_ok : checkTreeNode 12 85 12 [1,3,0,5,9,8,0,7,6,10,2] [11] [] t133215 = true := by
  decide +kernel
def t133214 : CertTree := (.conflictDup 6 8 8 11)
theorem t133214_ok : checkTreeNode 12 85 12 [1,3,0,5,9,8,7,11,6,10,2] [] [] t133214 = true := by
  decide +kernel
def t133213 : CertTree := (.conflictDup 2 4 8 10)
theorem t133213_ok : checkTreeNode 12 85 12 [1,3,11,5,9,8,7,0,6,10,2] [] [] t133213 = true := by
  decide +kernel
def t133212 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t133212_ok : checkTreeNode 12 85 12 [1,3,0,5,9,8,7,0,6,10,2] [11] [] t133212 = true := by
  decide +kernel
def t133211 : CertTree := (.branch false t168628 [(2,t168629),(4,t168630)])
theorem t133211_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,11,9,6,8,2] [] [] t133211 = true := by
  dsimp only [t133211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168628_ok,t168629_ok,t168630_ok]
  decide +kernel
def t133210 : CertTree := (.conflictDup 3 5 8 11)
theorem t133210_ok : checkTreeNode 12 85 12 [1,3,0,5,11,7,0,9,6,8,2] [] [] t133210 = true := by
  decide +kernel
def t133209 : CertTree := (.conflictDup 2 4 8 11)
theorem t133209_ok : checkTreeNode 12 85 12 [1,3,11,5,0,7,0,9,6,8,2] [] [] t133209 = true := by
  decide +kernel
def t133208 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t133208_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,0,9,6,8,2] [11] [] t133208 = true := by
  decide +kernel
def t133207 : CertTree := (.advance 3 5 t168627)
theorem t133207_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,11,9,6,8,2] [] [] t133207 = true := by
  dsimp only [t133207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168627_ok]
  decide +kernel
def t133206 : CertTree := (.conflictDup 3 6 7 10)
theorem t133206_ok : checkTreeNode 12 85 12 [1,3,0,5,7,11,0,9,6,8,2] [] [] t133206 = true := by
  decide +kernel
def t133205 : CertTree := (.conflictDup 2 4 8 11)
theorem t133205_ok : checkTreeNode 12 85 12 [1,3,11,5,7,0,0,9,6,8,2] [] [] t133205 = true := by
  decide +kernel
def t133204 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133204_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,0,9,6,8,2] [11] [] t133204 = true := by
  decide +kernel
def t133203 : CertTree := (.advance 3 5 t168626)
theorem t133203_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,9,11,6,8,2] [] [] t133203 = true := by
  dsimp only [t133203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168626_ok]
  decide +kernel
def t133202 : CertTree := (.advance 3 5 t168625)
theorem t133202_ok : checkTreeNode 12 85 12 [1,3,0,5,7,11,9,0,6,8,2] [] [] t133202 = true := by
  dsimp only [t133202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168625_ok]
  decide +kernel
def t133201 : CertTree := (.conflictDup 2 4 8 11)
theorem t133201_ok : checkTreeNode 12 85 12 [1,3,11,5,7,0,9,0,6,8,2] [] [] t133201 = true := by
  decide +kernel
def t133200 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t133200_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,9,0,6,8,2] [11] [] t133200 = true := by
  decide +kernel
def t133199 : CertTree := (.advance 3 5 t168624)
theorem t133199_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,10,8,6,9,2] [] [] t133199 = true := by
  dsimp only [t133199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168624_ok]
  decide +kernel
def t133198 : CertTree := (.conflictDup 5 7 8 11)
theorem t133198_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,10,8,6,11,2] [] [] t133198 = true := by
  decide +kernel
def t133197 : CertTree := (.conflictDup 1 3 7 9)
theorem t133197_ok : checkTreeNode 12 85 12 [1,3,11,5,7,9,10,8,6,0,2] [] [] t133197 = true := by
  decide +kernel
def t133196 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t133196_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,10,8,6,0,2] [11] [] t133196 = true := by
  decide +kernel
def t133195 : CertTree := (.advance 3 5 t168623)
theorem t133195_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,8,10,6,9,2] [] [] t133195 = true := by
  dsimp only [t133195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168623_ok]
  decide +kernel
def t133194 : CertTree := (.conflictDup 6 8 8 11)
theorem t133194_ok : checkTreeNode 12 85 12 [1,3,0,5,7,8,9,10,6,11,2] [] [] t133194 = true := by
  decide +kernel
def t133193 : CertTree := (.conflictDup 2 4 7 9)
theorem t133193_ok : checkTreeNode 12 85 12 [1,3,11,5,7,8,9,10,6,0,2] [] [] t133193 = true := by
  decide +kernel
def t133192 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t133192_ok : checkTreeNode 12 85 12 [1,3,0,5,7,8,9,10,6,0,2] [11] [] t133192 = true := by
  decide +kernel
def t94836 : CertTree := (.branch false t133248 [(2,t133249),(4,t133250),(5,t133251)])
theorem t94836_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,10,8,6,7,2] [] [] t94836 = true := by
  dsimp only [t94836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133248_ok,t133249_ok,t133250_ok,t133251_ok]
  decide +kernel
def t94835 : CertTree := (.branch false t133244 [(2,t133245),(4,t133246),(6,t133247)])
theorem t94835_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,0,8,6,7,2] [] [] t94835 = true := by
  dsimp only [t94835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133244_ok,t133245_ok,t133246_ok,t133247_ok]
  decide +kernel
def t94834 : CertTree := (.conflictDup 3 5 8 11)
theorem t94834_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,0,8,6,7,2] [] [] t94834 = true := by
  decide +kernel
def t94833 : CertTree := (.conflictDup 2 4 8 11)
theorem t94833_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,0,8,6,7,2] [] [] t94833 = true := by
  decide +kernel
def t94832 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t94832_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,0,8,6,7,2] [10] [] t94832 = true := by
  decide +kernel
def t94831 : CertTree := (.branch false t133240 [(2,t133241),(4,t133242),(5,t133243)])
theorem t94831_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,8,10,6,7,2] [] [] t94831 = true := by
  dsimp only [t94831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133240_ok,t133241_ok,t133242_ok,t133243_ok]
  decide +kernel
def t94830 : CertTree := (.branch false t133236 [(2,t133237),(4,t133238),(7,t133239)])
theorem t94830_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,8,0,6,7,2] [] [] t94830 = true := by
  dsimp only [t94830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133236_ok,t133237_ok,t133238_ok,t133239_ok]
  decide +kernel
def t94829 : CertTree := (.conflictDup 3 5 8 11)
theorem t94829_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,8,0,6,7,2] [] [] t94829 = true := by
  decide +kernel
def t94828 : CertTree := (.conflictDup 2 4 8 11)
theorem t94828_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,8,0,6,7,2] [] [] t94828 = true := by
  decide +kernel
def t94827 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t94827_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,8,0,6,7,2] [10] [] t94827 = true := by
  decide +kernel
def t94826 : CertTree := (.branch false t133232 [(2,t133233),(4,t133234),(6,t133235)])
theorem t94826_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,0,10,6,7,2] [] [] t94826 = true := by
  dsimp only [t94826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133232_ok,t133233_ok,t133234_ok,t133235_ok]
  decide +kernel
def t94825 : CertTree := (.branch false t133228 [(2,t133229),(4,t133230),(7,t133231)])
theorem t94825_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,10,0,6,7,2] [] [] t94825 = true := by
  dsimp only [t94825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133228_ok,t133229_ok,t133230_ok,t133231_ok]
  decide +kernel
def t94824 : CertTree := (.conflictDup 3 5 8 11)
theorem t94824_ok : checkTreeNode 12 85 11 [1,3,0,5,10,8,0,0,6,7,2] [] [] t94824 = true := by
  decide +kernel
def t94823 : CertTree := (.conflictDup 2 4 8 11)
theorem t94823_ok : checkTreeNode 12 85 11 [1,3,10,5,0,8,0,0,6,7,2] [] [] t94823 = true := by
  decide +kernel
def t94822 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t94822_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,0,0,6,7,2] [10] [] t94822 = true := by
  decide +kernel
def t94821 : CertTree := (.branch false t133224 [(2,t133225),(4,t133226),(6,t133227)])
theorem t94821_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,0,7,6,8,2] [] [] t94821 = true := by
  dsimp only [t94821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133224_ok,t133225_ok,t133226_ok,t133227_ok]
  decide +kernel
def t94820 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t94820_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,8,7,6,10,2] [] [] t94820 = true := by
  decide +kernel
def t94819 : CertTree := (.conflictDup 3 5 6 8)
theorem t94819_ok : checkTreeNode 12 85 11 [1,3,0,5,10,9,8,7,6,0,2] [] [] t94819 = true := by
  decide +kernel
def t94818 : CertTree := (.conflictDup 1 3 7 9)
theorem t94818_ok : checkTreeNode 12 85 11 [1,3,10,5,0,9,8,7,6,0,2] [] [] t94818 = true := by
  decide +kernel
def t94817 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t94817_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,8,7,6,0,2] [10] [] t94817 = true := by
  decide +kernel
def t94816 : CertTree := (.branch false t133221 [(2,t133222),(5,t133223)])
theorem t94816_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,8,7,6,10,2] [] [] t94816 = true := by
  dsimp only [t94816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133221_ok,t133222_ok,t133223_ok]
  decide +kernel
def t94815 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t94815_ok : checkTreeNode 12 85 11 [1,3,0,5,9,10,8,7,6,0,2] [] [] t94815 = true := by
  decide +kernel
def t94814 : CertTree := (.conflictDup 1 3 7 9)
theorem t94814_ok : checkTreeNode 12 85 11 [1,3,10,5,9,0,8,7,6,0,2] [] [] t94814 = true := by
  decide +kernel
def t94813 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94813_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,8,7,6,0,2] [10] [] t94813 = true := by
  decide +kernel
def t94812 : CertTree := (.conflictDup 6 8 8 11)
theorem t94812_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,10,7,6,9,2] [] [] t94812 = true := by
  decide +kernel
def t94811 : CertTree := (.conflictDup 3 5 8 10)
theorem t94811_ok : checkTreeNode 12 85 11 [1,3,0,5,10,8,0,7,6,9,2] [] [] t94811 = true := by
  decide +kernel
def t94810 : CertTree := (.conflictDup 2 4 8 10)
theorem t94810_ok : checkTreeNode 12 85 11 [1,3,10,5,0,8,0,7,6,9,2] [] [] t94810 = true := by
  decide +kernel
def t94809 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94809_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,0,7,6,9,2] [10] [] t94809 = true := by
  decide +kernel
def t94808 : CertTree := (.conflictDup 6 8 8 10)
theorem t94808_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,9,7,6,10,2] [] [] t94808 = true := by
  decide +kernel
def t94807 : CertTree := (.branch false t133218 [(2,t133219),(9,t133220)])
theorem t94807_ok : checkTreeNode 12 85 11 [1,3,0,5,10,8,9,7,6,0,2] [] [] t94807 = true := by
  dsimp only [t94807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133218_ok,t133219_ok,t133220_ok]
  decide +kernel
def t94806 : CertTree := (.conflictDup 1 3 7 9)
theorem t94806_ok : checkTreeNode 12 85 11 [1,3,10,5,0,8,9,7,6,0,2] [] [] t94806 = true := by
  decide +kernel
def t94805 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t94805_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,9,7,6,0,2] [10] [] t94805 = true := by
  decide +kernel
def t94804 : CertTree := (.branch false t133215 [(2,t133216),(6,t133217)])
theorem t94804_ok : checkTreeNode 12 85 11 [1,3,0,5,9,8,0,7,6,10,2] [] [] t94804 = true := by
  dsimp only [t94804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133215_ok,t133216_ok,t133217_ok]
  decide +kernel
def t94803 : CertTree := (.conflictDup 4 6 6 8)
theorem t94803_ok : checkTreeNode 12 85 11 [1,3,0,5,9,8,10,7,6,0,2] [] [] t94803 = true := by
  decide +kernel
def t94802 : CertTree := (.conflictDup 1 3 7 9)
theorem t94802_ok : checkTreeNode 12 85 11 [1,3,10,5,9,8,0,7,6,0,2] [] [] t94802 = true := by
  decide +kernel
def t94801 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t94801_ok : checkTreeNode 12 85 11 [1,3,0,5,9,8,0,7,6,0,2] [10] [] t94801 = true := by
  decide +kernel
def t94800 : CertTree := (.conflictDup 5 7 8 10)
theorem t94800_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,7,8,6,10,2] [] [] t94800 = true := by
  decide +kernel
def t94799 : CertTree := (.conflictDup 3 5 6 8)
theorem t94799_ok : checkTreeNode 12 85 11 [1,3,0,5,10,9,7,8,6,0,2] [] [] t94799 = true := by
  decide +kernel
def t94798 : CertTree := (.conflictDup 0 3 7 9)
theorem t94798_ok : checkTreeNode 12 85 11 [1,3,10,5,0,9,7,8,6,0,2] [] [] t94798 = true := by
  decide +kernel
def t94797 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t94797_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,7,8,6,0,2] [10] [] t94797 = true := by
  decide +kernel
def t94796 : CertTree := (.branch false t133212 [(2,t133213),(7,t133214)])
theorem t94796_ok : checkTreeNode 12 85 11 [1,3,0,5,9,8,7,0,6,10,2] [] [] t94796 = true := by
  dsimp only [t94796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133212_ok,t133213_ok,t133214_ok]
  decide +kernel
def t94795 : CertTree := (.conflictDup 4 6 6 8)
theorem t94795_ok : checkTreeNode 12 85 11 [1,3,0,5,9,8,7,10,6,0,2] [] [] t94795 = true := by
  decide +kernel
def t94794 : CertTree := (.conflictDup 2 4 5 7)
theorem t94794_ok : checkTreeNode 12 85 11 [1,3,10,5,9,8,7,0,6,0,2] [] [] t94794 = true := by
  decide +kernel
def t94793 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94793_ok : checkTreeNode 12 85 11 [1,3,0,5,9,8,7,0,6,0,2] [10] [] t94793 = true := by
  decide +kernel
def t94792 : CertTree := (.conflictDup 6 8 8 11)
theorem t94792_ok : checkTreeNode 12 85 11 [1,3,0,5,8,0,7,10,6,9,2] [] [] t94792 = true := by
  decide +kernel
def t94791 : CertTree := (.conflictDup 5 7 8 11)
theorem t94791_ok : checkTreeNode 12 85 11 [1,3,0,5,8,10,7,0,6,9,2] [] [] t94791 = true := by
  decide +kernel
def t94790 : CertTree := (.conflictDup 2 4 8 10)
theorem t94790_ok : checkTreeNode 12 85 11 [1,3,10,5,8,0,7,0,6,9,2] [] [] t94790 = true := by
  decide +kernel
def t94789 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t94789_ok : checkTreeNode 12 85 11 [1,3,0,5,8,0,7,0,6,9,2] [10] [] t94789 = true := by
  decide +kernel
def t94788 : CertTree := (.conflictDup 6 8 8 10)
theorem t94788_ok : checkTreeNode 12 85 11 [1,3,0,5,8,0,7,9,6,10,2] [] [] t94788 = true := by
  decide +kernel
def t94787 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t94787_ok : checkTreeNode 12 85 11 [1,3,0,5,8,10,7,9,6,0,2] [] [] t94787 = true := by
  decide +kernel
def t94786 : CertTree := (.conflictDup 2 4 7 9)
theorem t94786_ok : checkTreeNode 12 85 11 [1,3,10,5,8,0,7,9,6,0,2] [] [] t94786 = true := by
  decide +kernel
def t94785 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94785_ok : checkTreeNode 12 85 11 [1,3,0,5,8,0,7,9,6,0,2] [10] [] t94785 = true := by
  decide +kernel
def t94784 : CertTree := (.conflictDup 5 7 8 10)
theorem t94784_ok : checkTreeNode 12 85 11 [1,3,0,5,8,9,7,0,6,10,2] [] [] t94784 = true := by
  decide +kernel
def t94783 : CertTree := (.conflictDup 5 7 7 9)
theorem t94783_ok : checkTreeNode 12 85 11 [1,3,0,5,8,9,7,10,6,0,2] [] [] t94783 = true := by
  decide +kernel
def t94782 : CertTree := (.conflictDup 1 3 3 5)
theorem t94782_ok : checkTreeNode 12 85 11 [1,3,10,5,8,9,7,0,6,0,2] [] [] t94782 = true := by
  decide +kernel
def t94781 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94781_ok : checkTreeNode 12 85 11 [1,3,0,5,8,9,7,0,6,0,2] [10] [] t94781 = true := by
  decide +kernel
def t94780 : CertTree := (.branch false t133208 [(2,t133209),(4,t133210),(6,t133211)])
theorem t94780_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,0,9,6,8,2] [] [] t94780 = true := by
  dsimp only [t94780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133208_ok,t133209_ok,t133210_ok,t133211_ok]
  decide +kernel
def t94779 : CertTree := (.conflictDup 5 7 8 11)
theorem t94779_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,10,8,6,9,2] [] [] t94779 = true := by
  decide +kernel
def t94778 : CertTree := (.conflictDup 4 6 8 11)
theorem t94778_ok : checkTreeNode 12 85 11 [1,3,0,5,10,7,0,8,6,9,2] [] [] t94778 = true := by
  decide +kernel
def t94777 : CertTree := (.conflictDup 2 4 8 10)
theorem t94777_ok : checkTreeNode 12 85 11 [1,3,10,5,0,7,0,8,6,9,2] [] [] t94777 = true := by
  decide +kernel
def t94776 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94776_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,0,8,6,9,2] [10] [] t94776 = true := by
  decide +kernel
def t94775 : CertTree := (.conflictDup 5 7 8 10)
theorem t94775_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,9,8,6,10,2] [] [] t94775 = true := by
  decide +kernel
def t94774 : CertTree := (.conflictDup 4 6 6 8)
theorem t94774_ok : checkTreeNode 12 85 11 [1,3,0,5,10,7,9,8,6,0,2] [] [] t94774 = true := by
  decide +kernel
def t94773 : CertTree := (.conflictDup 0 3 7 9)
theorem t94773_ok : checkTreeNode 12 85 11 [1,3,10,5,0,7,9,8,6,0,2] [] [] t94773 = true := by
  decide +kernel
def t94772 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t94772_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,9,8,6,0,2] [10] [] t94772 = true := by
  decide +kernel
def t94771 : CertTree := (.conflictDup 4 6 8 10)
theorem t94771_ok : checkTreeNode 12 85 11 [1,3,0,5,9,7,8,0,6,10,2] [] [] t94771 = true := by
  decide +kernel
def t94770 : CertTree := (.conflictDup 4 6 7 9)
theorem t94770_ok : checkTreeNode 12 85 11 [1,3,0,5,9,7,8,10,6,0,2] [] [] t94770 = true := by
  decide +kernel
def t94769 : CertTree := (.conflictDup 2 4 5 7)
theorem t94769_ok : checkTreeNode 12 85 11 [1,3,10,5,9,7,8,0,6,0,2] [] [] t94769 = true := by
  decide +kernel
def t94768 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94768_ok : checkTreeNode 12 85 11 [1,3,0,5,9,7,8,0,6,0,2] [10] [] t94768 = true := by
  decide +kernel
def t94767 : CertTree := (.conflictDup 5 7 8 10)
theorem t94767_ok : checkTreeNode 12 85 11 [1,3,0,5,8,7,9,0,6,10,2] [] [] t94767 = true := by
  decide +kernel
def t94766 : CertTree := (.conflictDup 5 7 7 9)
theorem t94766_ok : checkTreeNode 12 85 11 [1,3,0,5,8,7,9,10,6,0,2] [] [] t94766 = true := by
  decide +kernel
def t94765 : CertTree := (.conflictDup 2 4 4 6)
theorem t94765_ok : checkTreeNode 12 85 11 [1,3,10,5,8,7,9,0,6,0,2] [] [] t94765 = true := by
  decide +kernel
def t94764 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94764_ok : checkTreeNode 12 85 11 [1,3,0,5,8,7,9,0,6,0,2] [10] [] t94764 = true := by
  decide +kernel
def t94763 : CertTree := (.branch false t133204 [(2,t133205),(5,t133206),(6,t133207)])
theorem t94763_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,0,9,6,8,2] [] [] t94763 = true := by
  dsimp only [t94763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133204_ok,t133205_ok,t133206_ok,t133207_ok]
  decide +kernel
def t94762 : CertTree := (.branch false t133200 [(2,t133201),(5,t133202),(7,t133203)])
theorem t94762_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,9,0,6,8,2] [] [] t94762 = true := by
  dsimp only [t94762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133200_ok,t133201_ok,t133202_ok,t133203_ok]
  decide +kernel
def t94761 : CertTree := (.advance 9 11 t133199)
theorem t94761_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,10,8,6,9,2] [] [] t94761 = true := by
  dsimp only [t94761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133199_ok]
  decide +kernel
def t94760 : CertTree := (.conflictDup 4 6 8 11)
theorem t94760_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,0,8,6,9,2] [] [] t94760 = true := by
  decide +kernel
def t94759 : CertTree := (.conflictDup 2 4 8 10)
theorem t94759_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,0,8,6,9,2] [] [] t94759 = true := by
  decide +kernel
def t94758 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t94758_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,0,8,6,9,2] [10] [] t94758 = true := by
  decide +kernel
def t94757 : CertTree := (.conflictDup 3 5 9 11)
theorem t94757_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,9,8,6,10,2] [] [] t94757 = true := by
  decide +kernel
def t94756 : CertTree := (.conflictDup 4 6 6 8)
theorem t94756_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,9,8,6,0,2] [] [] t94756 = true := by
  decide +kernel
def t94755 : CertTree := (.conflictDup 0 3 7 9)
theorem t94755_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,9,8,6,0,2] [] [] t94755 = true := by
  decide +kernel
def t94754 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94754_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,9,8,6,0,2] [10] [] t94754 = true := by
  decide +kernel
def t94753 : CertTree := (.conflictDup 3 5 9 11)
theorem t94753_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,0,8,6,10,2] [] [] t94753 = true := by
  decide +kernel
def t94752 : CertTree := (.branch false t133196 [(2,t133197),(9,t133198)])
theorem t94752_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,10,8,6,0,2] [] [] t94752 = true := by
  dsimp only [t94752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133196_ok,t133197_ok,t133198_ok]
  decide +kernel
def t94751 : CertTree := (.conflictDup 0 3 7 9)
theorem t94751_ok : checkTreeNode 12 85 11 [1,3,10,5,7,9,0,8,6,0,2] [] [] t94751 = true := by
  decide +kernel
def t94750 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t94750_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,0,8,6,0,2] [10] [] t94750 = true := by
  decide +kernel
def t94749 : CertTree := (.advance 9 11 t133195)
theorem t94749_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,8,10,6,9,2] [] [] t94749 = true := by
  dsimp only [t94749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133195_ok]
  decide +kernel
def t94748 : CertTree := (.conflictDup 4 6 8 11)
theorem t94748_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,8,0,6,9,2] [] [] t94748 = true := by
  decide +kernel
def t94747 : CertTree := (.conflictDup 2 4 8 10)
theorem t94747_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,8,0,6,9,2] [] [] t94747 = true := by
  decide +kernel
def t94746 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t94746_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,8,0,6,9,2] [10] [] t94746 = true := by
  decide +kernel
def t94745 : CertTree := (.conflictDup 3 5 9 11)
theorem t94745_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,8,9,6,10,2] [] [] t94745 = true := by
  decide +kernel
def t94744 : CertTree := (.conflictDup 4 6 6 8)
theorem t94744_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,8,9,6,0,2] [] [] t94744 = true := by
  decide +kernel
def t94743 : CertTree := (.conflictDup 2 4 7 9)
theorem t94743_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,8,9,6,0,2] [] [] t94743 = true := by
  decide +kernel
def t94742 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94742_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,8,9,6,0,2] [10] [] t94742 = true := by
  decide +kernel
def t94741 : CertTree := (.conflictDup 3 5 9 11)
theorem t94741_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,8,0,6,10,2] [] [] t94741 = true := by
  decide +kernel
def t94740 : CertTree := (.conflictDup 4 6 7 9)
theorem t94740_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,8,10,6,0,2] [] [] t94740 = true := by
  decide +kernel
def t94739 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t94739_ok : checkTreeNode 12 85 11 [1,3,10,5,7,9,8,0,6,0,2] [] [] t94739 = true := by
  decide +kernel
def t94738 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94738_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,8,0,6,0,2] [10] [] t94738 = true := by
  decide +kernel
def t94737 : CertTree := (.conflictDup 3 5 9 11)
theorem t94737_ok : checkTreeNode 12 85 11 [1,3,0,5,7,8,9,0,6,10,2] [] [] t94737 = true := by
  decide +kernel
def t94736 : CertTree := (.branch false t133192 [(2,t133193),(9,t133194)])
theorem t94736_ok : checkTreeNode 12 85 11 [1,3,0,5,7,8,9,10,6,0,2] [] [] t94736 = true := by
  dsimp only [t94736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133192_ok,t133193_ok,t133194_ok]
  decide +kernel
def t94735 : CertTree := (.conflictDup 2 4 4 6)
theorem t94735_ok : checkTreeNode 12 85 11 [1,3,10,5,7,8,9,0,6,0,2] [] [] t94735 = true := by
  decide +kernel
def t94734 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94734_ok : checkTreeNode 12 85 11 [1,3,0,5,7,8,9,0,6,0,2] [10] [] t94734 = true := by
  decide +kernel
def t57833 : CertTree := (.branch false t94832 [(2,t94833),(4,t94834),(5,t94835),(6,t94836)])
theorem t57833_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,0,8,6,7,2] [] [] t57833 = true := by
  dsimp only [t57833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94832_ok,t94833_ok,t94834_ok,t94835_ok,t94836_ok]
  decide +kernel
def t57832 : CertTree := (.branch false t94827 [(2,t94828),(4,t94829),(5,t94830),(7,t94831)])
theorem t57832_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,8,0,6,7,2] [] [] t57832 = true := by
  dsimp only [t57832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94827_ok,t94828_ok,t94829_ok,t94830_ok,t94831_ok]
  decide +kernel
def t57831 : CertTree := (.branch false t94822 [(2,t94823),(4,t94824),(6,t94825),(7,t94826)])
theorem t57831_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,0,0,6,7,2] [] [] t57831 = true := by
  dsimp only [t57831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94822_ok,t94823_ok,t94824_ok,t94825_ok,t94826_ok]
  decide +kernel
def t57830 : CertTree := (.conflictDup 6 8 8 11)
theorem t57830_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,9,7,6,8,2] [] [] t57830 = true := by
  decide +kernel
def t57829 : CertTree := (.advance 9 11 t94821)
theorem t57829_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,0,7,6,8,2] [] [] t57829 = true := by
  dsimp only [t57829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94821_ok]
  decide +kernel
def t57828 : CertTree := (.conflictDup 3 5 8 10)
theorem t57828_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,0,7,6,8,2] [] [] t57828 = true := by
  decide +kernel
def t57827 : CertTree := (.conflictDup 2 4 8 10)
theorem t57827_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,0,7,6,8,2] [] [] t57827 = true := by
  decide +kernel
def t57826 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t57826_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,0,7,6,8,2] [9] [] t57826 = true := by
  decide +kernel
def t57825 : CertTree := (.conflictDup 6 8 8 10)
theorem t57825_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,8,7,6,9,2] [] [] t57825 = true := by
  decide +kernel
def t57824 : CertTree := (.branch false t94817 [(2,t94818),(4,t94819),(9,t94820)])
theorem t57824_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,8,7,6,0,2] [] [] t57824 = true := by
  dsimp only [t57824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94817_ok,t94818_ok,t94819_ok,t94820_ok]
  decide +kernel
def t57823 : CertTree := (.branch false t94813 [(2,t94814),(5,t94815),(9,t94816)])
theorem t57823_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,8,7,6,0,2] [] [] t57823 = true := by
  dsimp only [t57823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94813_ok,t94814_ok,t94815_ok,t94816_ok]
  decide +kernel
def t57822 : CertTree := (.conflictDup 0 3 7 9)
theorem t57822_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,8,7,6,0,2] [] [] t57822 = true := by
  decide +kernel
def t57821 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t57821_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,8,7,6,0,2] [9] [] t57821 = true := by
  decide +kernel
def t57820 : CertTree := (.branch false t94809 [(2,t94810),(4,t94811),(6,t94812)])
theorem t57820_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,0,7,6,9,2] [] [] t57820 = true := by
  dsimp only [t57820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94809_ok,t94810_ok,t94811_ok,t94812_ok]
  decide +kernel
def t57819 : CertTree := (.branch false t94805 [(2,t94806),(4,t94807),(9,t94808)])
theorem t57819_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,9,7,6,0,2] [] [] t57819 = true := by
  dsimp only [t57819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94805_ok,t94806_ok,t94807_ok,t94808_ok]
  decide +kernel
def t57818 : CertTree := (.branch false t94801 [(2,t94802),(6,t94803),(9,t94804)])
theorem t57818_ok : checkTreeNode 12 85 10 [1,3,0,5,9,8,0,7,6,0,2] [] [] t57818 = true := by
  dsimp only [t57818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94801_ok,t94802_ok,t94803_ok,t94804_ok]
  decide +kernel
def t57817 : CertTree := (.conflictDup 0 3 7 9)
theorem t57817_ok : checkTreeNode 12 85 10 [1,3,9,5,0,8,0,7,6,0,2] [] [] t57817 = true := by
  decide +kernel
def t57816 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t57816_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,0,7,6,0,2] [9] [] t57816 = true := by
  decide +kernel
def t57815 : CertTree := (.conflictDup 6 8 8 11)
theorem t57815_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,7,9,6,8,2] [] [] t57815 = true := by
  decide +kernel
def t57814 : CertTree := (.conflictDup 5 7 8 11)
theorem t57814_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,7,0,6,8,2] [] [] t57814 = true := by
  decide +kernel
def t57813 : CertTree := (.conflictDup 3 5 8 10)
theorem t57813_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,7,0,6,8,2] [] [] t57813 = true := by
  decide +kernel
def t57812 : CertTree := (.conflictDup 2 4 8 10)
theorem t57812_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,7,0,6,8,2] [] [] t57812 = true := by
  decide +kernel
def t57811 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t57811_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,7,0,6,8,2] [9] [] t57811 = true := by
  decide +kernel
def t57810 : CertTree := (.conflictDup 6 8 8 10)
theorem t57810_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,7,8,6,9,2] [] [] t57810 = true := by
  decide +kernel
def t57809 : CertTree := (.branch false t94797 [(2,t94798),(4,t94799),(9,t94800)])
theorem t57809_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,7,8,6,0,2] [] [] t57809 = true := by
  dsimp only [t57809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94797_ok,t94798_ok,t94799_ok,t94800_ok]
  decide +kernel
def t57808 : CertTree := (.conflictDup 3 5 7 9)
theorem t57808_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,7,8,6,0,2] [] [] t57808 = true := by
  decide +kernel
def t57807 : CertTree := (.conflictDup 2 4 7 9)
theorem t57807_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,7,8,6,0,2] [] [] t57807 = true := by
  decide +kernel
def t57806 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t57806_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,7,8,6,0,2] [9] [] t57806 = true := by
  decide +kernel
def t57805 : CertTree := (.conflictDup 5 7 8 10)
theorem t57805_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,7,0,6,9,2] [] [] t57805 = true := by
  decide +kernel
def t57804 : CertTree := (.conflictDup 5 7 7 9)
theorem t57804_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,7,9,6,0,2] [] [] t57804 = true := by
  decide +kernel
def t57803 : CertTree := (.branch false t94793 [(2,t94794),(7,t94795),(9,t94796)])
theorem t57803_ok : checkTreeNode 12 85 10 [1,3,0,5,9,8,7,0,6,0,2] [] [] t57803 = true := by
  dsimp only [t57803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94793_ok,t94794_ok,t94795_ok,t94796_ok]
  decide +kernel
def t57802 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(833,p 0xb96a489420314a)] [])
theorem t57802_ok : checkTreeNode 12 85 10 [1,3,9,5,0,8,7,0,6,0,2] [] [] t57802 = true := by
  decide +kernel
def t57801 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t57801_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,7,0,6,0,2] [9] [] t57801 = true := by
  decide +kernel
def t57800 : CertTree := (.branch false t94789 [(2,t94790),(5,t94791),(7,t94792)])
theorem t57800_ok : checkTreeNode 12 85 10 [1,3,0,5,8,0,7,0,6,9,2] [] [] t57800 = true := by
  dsimp only [t57800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94789_ok,t94790_ok,t94791_ok,t94792_ok]
  decide +kernel
def t57799 : CertTree := (.branch false t94785 [(2,t94786),(5,t94787),(9,t94788)])
theorem t57799_ok : checkTreeNode 12 85 10 [1,3,0,5,8,0,7,9,6,0,2] [] [] t57799 = true := by
  dsimp only [t57799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94785_ok,t94786_ok,t94787_ok,t94788_ok]
  decide +kernel
def t57798 : CertTree := (.branch false t94781 [(2,t94782),(7,t94783),(9,t94784)])
theorem t57798_ok : checkTreeNode 12 85 10 [1,3,0,5,8,9,7,0,6,0,2] [] [] t57798 = true := by
  dsimp only [t57798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94781_ok,t94782_ok,t94783_ok,t94784_ok]
  decide +kernel
def t57797 : CertTree := (.conflictDup 0 3 3 5)
theorem t57797_ok : checkTreeNode 12 85 10 [1,3,9,5,8,0,7,0,6,0,2] [] [] t57797 = true := by
  decide +kernel
def t57796 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t57796_ok : checkTreeNode 12 85 10 [1,3,0,5,8,0,7,0,6,0,2] [9] [] t57796 = true := by
  decide +kernel
def t57795 : CertTree := (.advance 9 11 t94780)
theorem t57795_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,0,9,6,8,2] [] [] t57795 = true := by
  dsimp only [t57795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94780_ok]
  decide +kernel
def t57794 : CertTree := (.conflictDup 5 7 8 11)
theorem t57794_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,9,0,6,8,2] [] [] t57794 = true := by
  decide +kernel
def t57793 : CertTree := (.conflictDup 4 6 8 11)
theorem t57793_ok : checkTreeNode 12 85 10 [1,3,0,5,9,7,0,0,6,8,2] [] [] t57793 = true := by
  decide +kernel
def t57792 : CertTree := (.conflictDup 2 4 8 10)
theorem t57792_ok : checkTreeNode 12 85 10 [1,3,9,5,0,7,0,0,6,8,2] [] [] t57792 = true := by
  decide +kernel
def t57791 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t57791_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,0,0,6,8,2] [9] [] t57791 = true := by
  decide +kernel
def t57790 : CertTree := (.branch false t94776 [(2,t94777),(4,t94778),(6,t94779)])
theorem t57790_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,0,8,6,9,2] [] [] t57790 = true := by
  dsimp only [t57790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94776_ok,t94777_ok,t94778_ok,t94779_ok]
  decide +kernel
def t57789 : CertTree := (.branch false t94772 [(2,t94773),(4,t94774),(9,t94775)])
theorem t57789_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,9,8,6,0,2] [] [] t57789 = true := by
  dsimp only [t57789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94772_ok,t94773_ok,t94774_ok,t94775_ok]
  decide +kernel
def t57788 : CertTree := (.conflictDup 3 5 7 9)
theorem t57788_ok : checkTreeNode 12 85 10 [1,3,0,5,9,7,0,8,6,0,2] [] [] t57788 = true := by
  decide +kernel
def t57787 : CertTree := (.conflictDup 2 4 7 9)
theorem t57787_ok : checkTreeNode 12 85 10 [1,3,9,5,0,7,0,8,6,0,2] [] [] t57787 = true := by
  decide +kernel
def t57786 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t57786_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,0,8,6,0,2] [9] [] t57786 = true := by
  decide +kernel
def t57785 : CertTree := (.conflictDup 5 7 8 10)
theorem t57785_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,8,0,6,9,2] [] [] t57785 = true := by
  decide +kernel
def t57784 : CertTree := (.conflictDup 5 7 7 9)
theorem t57784_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,8,9,6,0,2] [] [] t57784 = true := by
  decide +kernel
def t57783 : CertTree := (.branch false t94768 [(2,t94769),(7,t94770),(9,t94771)])
theorem t57783_ok : checkTreeNode 12 85 10 [1,3,0,5,9,7,8,0,6,0,2] [] [] t57783 = true := by
  dsimp only [t57783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94768_ok,t94769_ok,t94770_ok,t94771_ok]
  decide +kernel
def t57782 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(833,p 0xb96a489420314a)] [])
theorem t57782_ok : checkTreeNode 12 85 10 [1,3,9,5,0,7,8,0,6,0,2] [] [] t57782 = true := by
  decide +kernel
def t57781 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t57781_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,8,0,6,0,2] [9] [] t57781 = true := by
  decide +kernel
def t57780 : CertTree := (.conflictDup 4 6 8 10)
theorem t57780_ok : checkTreeNode 12 85 10 [1,3,0,5,8,7,0,0,6,9,2] [] [] t57780 = true := by
  decide +kernel
def t57779 : CertTree := (.conflictDup 4 6 7 9)
theorem t57779_ok : checkTreeNode 12 85 10 [1,3,0,5,8,7,0,9,6,0,2] [] [] t57779 = true := by
  decide +kernel
def t57778 : CertTree := (.branch false t94764 [(2,t94765),(7,t94766),(9,t94767)])
theorem t57778_ok : checkTreeNode 12 85 10 [1,3,0,5,8,7,9,0,6,0,2] [] [] t57778 = true := by
  dsimp only [t57778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94764_ok,t94765_ok,t94766_ok,t94767_ok]
  decide +kernel
def t57777 : CertTree := (.conflictDup 0 3 3 5)
theorem t57777_ok : checkTreeNode 12 85 10 [1,3,9,5,8,7,0,0,6,0,2] [] [] t57777 = true := by
  decide +kernel
def t57776 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t57776_ok : checkTreeNode 12 85 10 [1,3,0,5,8,7,0,0,6,0,2] [9] [] t57776 = true := by
  decide +kernel
def t57775 : CertTree := (.advance 9 11 t94763)
theorem t57775_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,0,9,6,8,2] [] [] t57775 = true := by
  dsimp only [t57775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94763_ok]
  decide +kernel
def t57774 : CertTree := (.advance 9 11 t94762)
theorem t57774_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,9,0,6,8,2] [] [] t57774 = true := by
  dsimp only [t57774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94762_ok]
  decide +kernel
def t57773 : CertTree := (.conflictDup 4 6 8 11)
theorem t57773_ok : checkTreeNode 12 85 10 [1,3,0,5,7,9,0,0,6,8,2] [] [] t57773 = true := by
  decide +kernel
def t57772 : CertTree := (.conflictDup 2 4 8 10)
theorem t57772_ok : checkTreeNode 12 85 10 [1,3,9,5,7,0,0,0,6,8,2] [] [] t57772 = true := by
  decide +kernel
def t57771 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t57771_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,0,0,6,8,2] [9] [] t57771 = true := by
  decide +kernel
def t57770 : CertTree := (.branch false t94758 [(2,t94759),(5,t94760),(6,t94761)])
theorem t57770_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,0,8,6,9,2] [] [] t57770 = true := by
  dsimp only [t57770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94758_ok,t94759_ok,t94760_ok,t94761_ok]
  decide +kernel
def t57769 : CertTree := (.branch false t94754 [(2,t94755),(5,t94756),(9,t94757)])
theorem t57769_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,9,8,6,0,2] [] [] t57769 = true := by
  dsimp only [t57769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94754_ok,t94755_ok,t94756_ok,t94757_ok]
  decide +kernel
def t57768 : CertTree := (.branch false t94750 [(2,t94751),(6,t94752),(9,t94753)])
theorem t57768_ok : checkTreeNode 12 85 10 [1,3,0,5,7,9,0,8,6,0,2] [] [] t57768 = true := by
  dsimp only [t57768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94750_ok,t94751_ok,t94752_ok,t94753_ok]
  decide +kernel
def t57767 : CertTree := (.conflictDup 2 4 7 9)
theorem t57767_ok : checkTreeNode 12 85 10 [1,3,9,5,7,0,0,8,6,0,2] [] [] t57767 = true := by
  decide +kernel
def t57766 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t57766_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,0,8,6,0,2] [9] [] t57766 = true := by
  decide +kernel
def t57765 : CertTree := (.branch false t94746 [(2,t94747),(5,t94748),(7,t94749)])
theorem t57765_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,8,0,6,9,2] [] [] t57765 = true := by
  dsimp only [t57765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94746_ok,t94747_ok,t94748_ok,t94749_ok]
  decide +kernel
def t57764 : CertTree := (.branch false t94742 [(2,t94743),(5,t94744),(9,t94745)])
theorem t57764_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,8,9,6,0,2] [] [] t57764 = true := by
  dsimp only [t57764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94742_ok,t94743_ok,t94744_ok,t94745_ok]
  decide +kernel
def t57763 : CertTree := (.branch false t94738 [(2,t94739),(7,t94740),(9,t94741)])
theorem t57763_ok : checkTreeNode 12 85 10 [1,3,0,5,7,9,8,0,6,0,2] [] [] t57763 = true := by
  dsimp only [t57763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94738_ok,t94739_ok,t94740_ok,t94741_ok]
  decide +kernel
def t57762 : CertTree := (.conflictDup 1 3 3 5)
theorem t57762_ok : checkTreeNode 12 85 10 [1,3,9,5,7,0,8,0,6,0,2] [] [] t57762 = true := by
  decide +kernel
def t57761 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t57761_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,8,0,6,0,2] [9] [] t57761 = true := by
  decide +kernel
def t57760 : CertTree := (.conflictDup 4 6 8 10)
theorem t57760_ok : checkTreeNode 12 85 10 [1,3,0,5,7,8,0,0,6,9,2] [] [] t57760 = true := by
  decide +kernel
def t57759 : CertTree := (.conflictDup 4 6 7 9)
theorem t57759_ok : checkTreeNode 12 85 10 [1,3,0,5,7,8,0,9,6,0,2] [] [] t57759 = true := by
  decide +kernel
def t57758 : CertTree := (.branch false t94734 [(2,t94735),(7,t94736),(9,t94737)])
theorem t57758_ok : checkTreeNode 12 85 10 [1,3,0,5,7,8,9,0,6,0,2] [] [] t57758 = true := by
  dsimp only [t57758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94734_ok,t94735_ok,t94736_ok,t94737_ok]
  decide +kernel
def t57757 : CertTree := (.conflictDup 1 3 3 5)
theorem t57757_ok : checkTreeNode 12 85 10 [1,3,9,5,7,8,0,0,6,0,2] [] [] t57757 = true := by
  decide +kernel
def t57756 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t57756_ok : checkTreeNode 12 85 10 [1,3,0,5,7,8,0,0,6,0,2] [9] [] t57756 = true := by
  decide +kernel
def t30796 : CertTree := (.advance 9 11 t57833)
theorem t30796_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,0,8,6,7,2] [] [] t30796 = true := by
  dsimp only [t30796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57833_ok]
  decide +kernel
def t30795 : CertTree := (.advance 9 11 t57832)
theorem t30795_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,8,0,6,7,2] [] [] t30795 = true := by
  dsimp only [t30795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57832_ok]
  decide +kernel
def t30794 : CertTree := (.advance 9 11 t57831)
theorem t30794_ok : checkTreeNode 12 85 9 [1,3,0,5,0,8,0,0,6,7,2] [] [] t30794 = true := by
  dsimp only [t30794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57831_ok]
  decide +kernel
def t30793 : CertTree := (.conflictDup 3 5 8 10)
theorem t30793_ok : checkTreeNode 12 85 9 [1,3,0,5,8,0,0,0,6,7,2] [] [] t30793 = true := by
  decide +kernel
def t30792 : CertTree := (.conflictDup 2 4 8 10)
theorem t30792_ok : checkTreeNode 12 85 9 [1,3,8,5,0,0,0,0,6,7,2] [] [] t30792 = true := by
  decide +kernel
def t30791 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t30791_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,0,0,6,7,2] [8] [] t30791 = true := by
  decide +kernel
def t30790 : CertTree := (.branch false t57826 [(2,t57827),(4,t57828),(5,t57829),(6,t57830)])
theorem t30790_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,0,7,6,8,2] [] [] t30790 = true := by
  dsimp only [t30790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57826_ok,t57827_ok,t57828_ok,t57829_ok,t57830_ok]
  decide +kernel
def t30789 : CertTree := (.branch false t57821 [(2,t57822),(4,t57823),(5,t57824),(9,t57825)])
theorem t30789_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,8,7,6,0,2] [] [] t30789 = true := by
  dsimp only [t30789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57821_ok,t57822_ok,t57823_ok,t57824_ok,t57825_ok]
  decide +kernel
def t30788 : CertTree := (.branch false t57816 [(2,t57817),(4,t57818),(6,t57819),(9,t57820)])
theorem t30788_ok : checkTreeNode 12 85 9 [1,3,0,5,0,8,0,7,6,0,2] [] [] t30788 = true := by
  dsimp only [t30788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57816_ok,t57817_ok,t57818_ok,t57819_ok,t57820_ok]
  decide +kernel
def t30787 : CertTree := (.conflictDup 3 5 7 9)
theorem t30787_ok : checkTreeNode 12 85 9 [1,3,0,5,8,0,0,7,6,0,2] [] [] t30787 = true := by
  decide +kernel
def t30786 : CertTree := (.conflictDup 2 4 7 9)
theorem t30786_ok : checkTreeNode 12 85 9 [1,3,8,5,0,0,0,7,6,0,2] [] [] t30786 = true := by
  decide +kernel
def t30785 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t30785_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,0,7,6,0,2] [8] [] t30785 = true := by
  decide +kernel
def t30784 : CertTree := (.branch false t57811 [(2,t57812),(4,t57813),(5,t57814),(7,t57815)])
theorem t30784_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,7,0,6,8,2] [] [] t30784 = true := by
  dsimp only [t30784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57811_ok,t57812_ok,t57813_ok,t57814_ok,t57815_ok]
  decide +kernel
def t30783 : CertTree := (.branch false t57806 [(2,t57807),(4,t57808),(5,t57809),(9,t57810)])
theorem t30783_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,7,8,6,0,2] [] [] t30783 = true := by
  dsimp only [t30783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57806_ok,t57807_ok,t57808_ok,t57809_ok,t57810_ok]
  decide +kernel
def t30782 : CertTree := (.branch false t57801 [(2,t57802),(4,t57803),(7,t57804),(9,t57805)])
theorem t30782_ok : checkTreeNode 12 85 9 [1,3,0,5,0,8,7,0,6,0,2] [] [] t30782 = true := by
  dsimp only [t30782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57801_ok,t57802_ok,t57803_ok,t57804_ok,t57805_ok]
  decide +kernel
def t30781 : CertTree := (.branch false t57796 [(2,t57797),(5,t57798),(7,t57799),(9,t57800)])
theorem t30781_ok : checkTreeNode 12 85 9 [1,3,0,5,8,0,7,0,6,0,2] [] [] t30781 = true := by
  dsimp only [t30781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57796_ok,t57797_ok,t57798_ok,t57799_ok,t57800_ok]
  decide +kernel
def t30780 : CertTree := (.dual 10000 [(294,p 0x172d49264a0e44f18a40a51852882942),(1177,p 0x2e5a924c841c79a2948),(882,p 0x5a944c841c7962948),(1176,p 0x5a9444841c7962948)] [])
theorem t30780_ok : checkTreeNode 12 85 9 [1,3,8,5,0,0,7,0,6,0,2] [] [] t30780 = true := by
  decide +kernel
def t30779 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t30779_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,7,0,6,0,2] [8] [] t30779 = true := by
  decide +kernel
def t30778 : CertTree := (.branch false t57791 [(2,t57792),(4,t57793),(6,t57794),(7,t57795)])
theorem t30778_ok : checkTreeNode 12 85 9 [1,3,0,5,0,7,0,0,6,8,2] [] [] t30778 = true := by
  dsimp only [t30778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57791_ok,t57792_ok,t57793_ok,t57794_ok,t57795_ok]
  decide +kernel
def t30777 : CertTree := (.branch false t57786 [(2,t57787),(4,t57788),(6,t57789),(9,t57790)])
theorem t30777_ok : checkTreeNode 12 85 9 [1,3,0,5,0,7,0,8,6,0,2] [] [] t30777 = true := by
  dsimp only [t30777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57786_ok,t57787_ok,t57788_ok,t57789_ok,t57790_ok]
  decide +kernel
def t30776 : CertTree := (.branch false t57781 [(2,t57782),(4,t57783),(7,t57784),(9,t57785)])
theorem t30776_ok : checkTreeNode 12 85 9 [1,3,0,5,0,7,8,0,6,0,2] [] [] t30776 = true := by
  dsimp only [t30776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57781_ok,t57782_ok,t57783_ok,t57784_ok,t57785_ok]
  decide +kernel
def t30775 : CertTree := (.branch false t57776 [(2,t57777),(6,t57778),(7,t57779),(9,t57780)])
theorem t30775_ok : checkTreeNode 12 85 9 [1,3,0,5,8,7,0,0,6,0,2] [] [] t30775 = true := by
  dsimp only [t30775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57776_ok,t57777_ok,t57778_ok,t57779_ok,t57780_ok]
  decide +kernel
def t30774 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t30774_ok : checkTreeNode 12 85 9 [1,3,8,5,0,7,0,0,6,0,2] [] [] t30774 = true := by
  decide +kernel
def t30773 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t30773_ok : checkTreeNode 12 85 9 [1,3,0,5,0,7,0,0,6,0,2] [8] [] t30773 = true := by
  decide +kernel
def t30772 : CertTree := (.branch false t57771 [(2,t57772),(5,t57773),(6,t57774),(7,t57775)])
theorem t30772_ok : checkTreeNode 12 85 9 [1,3,0,5,7,0,0,0,6,8,2] [] [] t30772 = true := by
  dsimp only [t30772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57771_ok,t57772_ok,t57773_ok,t57774_ok,t57775_ok]
  decide +kernel
def t30771 : CertTree := (.branch false t57766 [(2,t57767),(5,t57768),(6,t57769),(9,t57770)])
theorem t30771_ok : checkTreeNode 12 85 9 [1,3,0,5,7,0,0,8,6,0,2] [] [] t30771 = true := by
  dsimp only [t30771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57766_ok,t57767_ok,t57768_ok,t57769_ok,t57770_ok]
  decide +kernel
def t30770 : CertTree := (.branch false t57761 [(2,t57762),(5,t57763),(7,t57764),(9,t57765)])
theorem t30770_ok : checkTreeNode 12 85 9 [1,3,0,5,7,0,8,0,6,0,2] [] [] t30770 = true := by
  dsimp only [t30770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57761_ok,t57762_ok,t57763_ok,t57764_ok,t57765_ok]
  decide +kernel
def t30769 : CertTree := (.branch false t57756 [(2,t57757),(6,t57758),(7,t57759),(9,t57760)])
theorem t30769_ok : checkTreeNode 12 85 9 [1,3,0,5,7,8,0,0,6,0,2] [] [] t30769 = true := by
  dsimp only [t30769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57756_ok,t57757_ok,t57758_ok,t57759_ok,t57760_ok]
  decide +kernel
def t30768 : CertTree := (.conflictDup 0 3 3 5)
theorem t30768_ok : checkTreeNode 12 85 9 [1,3,8,5,7,0,0,0,6,0,2] [] [] t30768 = true := by
  decide +kernel
def t30767 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t30767_ok : checkTreeNode 12 85 9 [1,3,0,5,7,0,0,0,6,0,2] [8] [] t30767 = true := by
  decide +kernel
def t15469 : CertTree := (.branch false t30791 [(2,t30792),(4,t30793),(5,t30794),(6,t30795),(7,t30796)])
theorem t15469_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,0,0,6,7,2] [] [] t15469 = true := by
  dsimp only [t15469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30791_ok,t30792_ok,t30793_ok,t30794_ok,t30795_ok,t30796_ok]
  decide +kernel
def t15468 : CertTree := (.branch false t30785 [(2,t30786),(4,t30787),(5,t30788),(6,t30789),(9,t30790)])
theorem t15468_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,0,7,6,0,2] [] [] t15468 = true := by
  dsimp only [t15468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30785_ok,t30786_ok,t30787_ok,t30788_ok,t30789_ok,t30790_ok]
  decide +kernel
def t15467 : CertTree := (.branch false t30779 [(2,t30780),(4,t30781),(5,t30782),(7,t30783),(9,t30784)])
theorem t15467_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,7,0,6,0,2] [] [] t15467 = true := by
  dsimp only [t15467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30779_ok,t30780_ok,t30781_ok,t30782_ok,t30783_ok,t30784_ok]
  decide +kernel
def t15466 : CertTree := (.branch false t30773 [(2,t30774),(4,t30775),(6,t30776),(7,t30777),(9,t30778)])
theorem t15466_ok : checkTreeNode 12 85 8 [1,3,0,5,0,7,0,0,6,0,2] [] [] t15466 = true := by
  dsimp only [t15466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30773_ok,t30774_ok,t30775_ok,t30776_ok,t30777_ok,t30778_ok]
  decide +kernel
def t15465 : CertTree := (.branch false t30767 [(2,t30768),(5,t30769),(6,t30770),(7,t30771),(9,t30772)])
theorem t15465_ok : checkTreeNode 12 85 8 [1,3,0,5,7,0,0,0,6,0,2] [] [] t15465 = true := by
  dsimp only [t15465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30767_ok,t30768_ok,t30769_ok,t30770_ok,t30771_ok,t30772_ok]
  decide +kernel
def t15464 : CertTree := (.dual 10001 [(263,p 0x2e5a925d74d11ca40c51852882942),(790,p 0xb96a4974d13c62902946),(789,p 0x5cb5248a279a2948)] [])
theorem t15464_ok : checkTreeNode 12 85 8 [1,3,7,5,0,0,0,0,6,0,2] [] [] t15464 = true := by
  decide +kernel
def t15463 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t15463_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,0,0,6,0,2] [7] [] t15463 = true := by
  decide +kernel
def t7209 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t7209_ok : checkTreeNode 12 85 7 [1,3,0,0,5,0,0,0,0,0,2] [6] [] t7209 = true := by
  decide +kernel
def t7207 : CertTree := (.branch false t15463 [(2,t15464),(4,t15465),(5,t15466),(6,t15467),(7,t15468),(9,t15469)])
theorem t7207_ok : checkTreeNode 12 85 7 [1,3,0,5,0,0,0,0,6,0,2] [] [] t7207 = true := by
  dsimp only [t7207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15463_ok,t15464_ok,t15465_ok,t15466_ok,t15467_ok,t15468_ok,t15469_ok]
  decide +kernel
end Pure12L85
