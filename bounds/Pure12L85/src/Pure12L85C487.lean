import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t187610 : CertTree := (.conflictDup 4 7 8 11)
theorem t187610_ok : checkTreeNode 12 85 14 [1,4,0,2,9,8,6,12,13,7,3] [] [] t187610 = true := by
  decide +kernel
def t187609 : CertTree := (.conflictDup 0 3 6 8)
theorem t187609_ok : checkTreeNode 12 85 14 [1,4,13,2,9,8,6,12,0,7,3] [] [] t187609 = true := by
  decide +kernel
def t187608 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187608_ok : checkTreeNode 12 85 14 [1,4,0,2,9,8,6,12,0,7,3] [13] [] t187608 = true := by
  decide +kernel
def t160112 : CertTree := (.conflictDup 6 8 8 11)
theorem t160112_ok : checkTreeNode 12 85 13 [1,4,0,2,9,0,6,12,8,7,3] [] [] t160112 = true := by
  decide +kernel
def t160111 : CertTree := (.conflictDup 5 7 8 11)
theorem t160111_ok : checkTreeNode 12 85 13 [1,4,0,2,9,12,6,0,8,7,3] [] [] t160111 = true := by
  decide +kernel
def t160110 : CertTree := (.conflictDup 1 4 8 11)
theorem t160110_ok : checkTreeNode 12 85 13 [1,4,12,2,9,0,6,0,8,7,3] [] [] t160110 = true := by
  decide +kernel
def t160109 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160109_ok : checkTreeNode 12 85 13 [1,4,0,2,9,0,6,0,8,7,3] [12] [] t160109 = true := by
  decide +kernel
def t160108 : CertTree := (.conflictDup 4 6 8 11)
theorem t160108_ok : checkTreeNode 12 85 13 [1,4,0,2,12,9,6,8,11,7,3] [] [] t160108 = true := by
  decide +kernel
def t160107 : CertTree := (.conflictDup 1 4 8 10)
theorem t160107_ok : checkTreeNode 12 85 13 [1,4,12,2,0,9,6,8,11,7,3] [] [] t160107 = true := by
  decide +kernel
def t160106 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160106_ok : checkTreeNode 12 85 13 [1,4,0,2,0,9,6,8,11,7,3] [12] [] t160106 = true := by
  decide +kernel
def t160105 : CertTree := (.conflictDup 3 6 8 11)
theorem t160105_ok : checkTreeNode 12 85 13 [1,4,0,2,11,9,6,8,12,7,3] [] [] t160105 = true := by
  decide +kernel
def t160104 : CertTree := (.conflictDup 2 4 6 8)
theorem t160104_ok : checkTreeNode 12 85 13 [1,4,12,2,11,9,6,8,0,7,3] [] [] t160104 = true := by
  decide +kernel
def t160103 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160103_ok : checkTreeNode 12 85 13 [1,4,0,2,11,9,6,8,0,7,3] [12] [] t160103 = true := by
  decide +kernel
def t160102 : CertTree := (.conflictDup 4 6 7 9)
theorem t160102_ok : checkTreeNode 12 85 13 [1,4,0,2,12,8,6,11,9,7,3] [] [] t160102 = true := by
  decide +kernel
def t160101 : CertTree := (.conflictDup 0 4 8 11)
theorem t160101_ok : checkTreeNode 12 85 13 [1,4,12,2,0,8,6,11,9,7,3] [] [] t160101 = true := by
  decide +kernel
def t160100 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160100_ok : checkTreeNode 12 85 13 [1,4,0,2,0,8,6,11,9,7,3] [12] [] t160100 = true := by
  decide +kernel
def t160099 : CertTree := (.conflictDup 4 6 7 9)
theorem t160099_ok : checkTreeNode 12 85 13 [1,4,0,2,12,8,6,9,11,7,3] [] [] t160099 = true := by
  decide +kernel
def t160098 : CertTree := (.conflictDup 1 4 8 10)
theorem t160098_ok : checkTreeNode 12 85 13 [1,4,12,2,0,8,6,9,11,7,3] [] [] t160098 = true := by
  decide +kernel
def t160097 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160097_ok : checkTreeNode 12 85 13 [1,4,0,2,0,8,6,9,11,7,3] [12] [] t160097 = true := by
  decide +kernel
def t160096 : CertTree := (.conflictDup 4 6 8 10)
theorem t160096_ok : checkTreeNode 12 85 13 [1,4,0,2,11,8,6,9,12,7,3] [] [] t160096 = true := by
  decide +kernel
def t160095 : CertTree := (.conflictDup 2 4 5 7)
theorem t160095_ok : checkTreeNode 12 85 13 [1,4,12,2,11,8,6,9,0,7,3] [] [] t160095 = true := by
  decide +kernel
def t160094 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160094_ok : checkTreeNode 12 85 13 [1,4,0,2,11,8,6,9,0,7,3] [12] [] t160094 = true := by
  decide +kernel
def t160093 : CertTree := (.conflictDup 3 6 8 10)
theorem t160093_ok : checkTreeNode 12 85 13 [1,4,0,2,9,8,6,0,12,7,3] [] [] t160093 = true := by
  decide +kernel
def t160092 : CertTree := (.branch false t187608 [(2,t187609),(8,t187610)])
theorem t160092_ok : checkTreeNode 12 85 13 [1,4,0,2,9,8,6,12,0,7,3] [] [] t160092 = true := by
  dsimp only [t160092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187608_ok,t187609_ok,t187610_ok]
  decide +kernel
def t160091 : CertTree := (.conflictDup 2 4 5 7)
theorem t160091_ok : checkTreeNode 12 85 13 [1,4,12,2,9,8,6,0,0,7,3] [] [] t160091 = true := by
  decide +kernel
def t160090 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t160090_ok : checkTreeNode 12 85 13 [1,4,0,2,9,8,6,0,0,7,3] [12] [] t160090 = true := by
  decide +kernel
def t160089 : CertTree := (.conflictDup 3 7 7 10)
theorem t160089_ok : checkTreeNode 12 85 13 [1,4,0,2,12,7,6,10,9,8,3] [] [] t160089 = true := by
  decide +kernel
def t160088 : CertTree := (.conflictDup 0 3 8 10)
theorem t160088_ok : checkTreeNode 12 85 13 [1,4,12,2,0,7,6,10,9,8,3] [] [] t160088 = true := by
  decide +kernel
def t160087 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160087_ok : checkTreeNode 12 85 13 [1,4,0,2,0,7,6,10,9,8,3] [12] [] t160087 = true := by
  decide +kernel
def t160086 : CertTree := (.conflictDup 3 6 8 11)
theorem t160086_ok : checkTreeNode 12 85 13 [1,4,0,2,12,7,6,9,10,8,3] [] [] t160086 = true := by
  decide +kernel
def t160085 : CertTree := (.conflictDup 1 4 8 10)
theorem t160085_ok : checkTreeNode 12 85 13 [1,4,12,2,0,7,6,9,10,8,3] [] [] t160085 = true := by
  decide +kernel
def t160084 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160084_ok : checkTreeNode 12 85 13 [1,4,0,2,0,7,6,9,10,8,3] [12] [] t160084 = true := by
  decide +kernel
def t121548 : CertTree := (.branch false t160109 [(2,t160110),(5,t160111),(7,t160112)])
theorem t121548_ok : checkTreeNode 12 85 12 [1,4,0,2,9,0,6,0,8,7,3] [] [] t121548 = true := by
  dsimp only [t121548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160109_ok,t160110_ok,t160111_ok,t160112_ok]
  decide +kernel
def t121547 : CertTree := (.conflictDup 5 7 7 9)
theorem t121547_ok : checkTreeNode 12 85 12 [1,4,0,2,0,11,6,8,9,7,3] [] [] t121547 = true := by
  decide +kernel
def t121546 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t121546_ok : checkTreeNode 12 85 12 [1,4,0,2,11,0,6,8,9,7,3] [] [] t121546 = true := by
  decide +kernel
def t121545 : CertTree := (.conflictDup 0 3 8 10)
theorem t121545_ok : checkTreeNode 12 85 12 [1,4,11,2,0,0,6,8,9,7,3] [] [] t121545 = true := by
  decide +kernel
def t121544 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121544_ok : checkTreeNode 12 85 12 [1,4,0,2,0,0,6,8,9,7,3] [11] [] t121544 = true := by
  decide +kernel
def t121543 : CertTree := (.branch false t160106 [(2,t160107),(4,t160108)])
theorem t121543_ok : checkTreeNode 12 85 12 [1,4,0,2,0,9,6,8,11,7,3] [] [] t121543 = true := by
  dsimp only [t121543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160106_ok,t160107_ok,t160108_ok]
  decide +kernel
def t121542 : CertTree := (.branch false t160103 [(2,t160104),(8,t160105)])
theorem t121542_ok : checkTreeNode 12 85 12 [1,4,0,2,11,9,6,8,0,7,3] [] [] t121542 = true := by
  dsimp only [t121542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160103_ok,t160104_ok,t160105_ok]
  decide +kernel
def t121541 : CertTree := (.conflictDup 1 3 5 7)
theorem t121541_ok : checkTreeNode 12 85 12 [1,4,11,2,0,9,6,8,0,7,3] [] [] t121541 = true := by
  decide +kernel
def t121540 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121540_ok : checkTreeNode 12 85 12 [1,4,0,2,0,9,6,8,0,7,3] [11] [] t121540 = true := by
  decide +kernel
def t121539 : CertTree := (.branch false t160100 [(2,t160101),(4,t160102)])
theorem t121539_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,6,11,9,7,3] [] [] t121539 = true := by
  dsimp only [t121539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160100_ok,t160101_ok,t160102_ok]
  decide +kernel
def t121538 : CertTree := (.conflictDup 4 6 8 11)
theorem t121538_ok : checkTreeNode 12 85 12 [1,4,0,2,11,8,6,0,9,7,3] [] [] t121538 = true := by
  decide +kernel
def t121537 : CertTree := (.conflictDup 0 3 8 10)
theorem t121537_ok : checkTreeNode 12 85 12 [1,4,11,2,0,8,6,0,9,7,3] [] [] t121537 = true := by
  decide +kernel
def t121536 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121536_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,6,0,9,7,3] [11] [] t121536 = true := by
  decide +kernel
def t121535 : CertTree := (.branch false t160097 [(2,t160098),(4,t160099)])
theorem t121535_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,6,9,11,7,3] [] [] t121535 = true := by
  dsimp only [t121535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160097_ok,t160098_ok,t160099_ok]
  decide +kernel
def t121534 : CertTree := (.branch false t160094 [(2,t160095),(8,t160096)])
theorem t121534_ok : checkTreeNode 12 85 12 [1,4,0,2,11,8,6,9,0,7,3] [] [] t121534 = true := by
  dsimp only [t121534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160094_ok,t160095_ok,t160096_ok]
  decide +kernel
def t121533 : CertTree := (.conflictDup 1 3 6 8)
theorem t121533_ok : checkTreeNode 12 85 12 [1,4,11,2,0,8,6,9,0,7,3] [] [] t121533 = true := by
  decide +kernel
def t121532 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121532_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,6,9,0,7,3] [11] [] t121532 = true := by
  decide +kernel
def t121531 : CertTree := (.branch false t160090 [(2,t160091),(7,t160092),(8,t160093)])
theorem t121531_ok : checkTreeNode 12 85 12 [1,4,0,2,9,8,6,0,0,7,3] [] [] t121531 = true := by
  dsimp only [t121531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160090_ok,t160091_ok,t160092_ok,t160093_ok]
  decide +kernel
def t121530 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t121530_ok : checkTreeNode 12 85 12 [1,4,0,2,8,0,6,11,7,9,3] [] [] t121530 = true := by
  decide +kernel
def t121529 : CertTree := (.conflictDup 4 6 8 11)
theorem t121529_ok : checkTreeNode 12 85 12 [1,4,0,2,8,11,6,0,7,9,3] [] [] t121529 = true := by
  decide +kernel
def t121528 : CertTree := (.conflictDup 0 3 8 10)
theorem t121528_ok : checkTreeNode 12 85 12 [1,4,11,2,8,0,6,0,7,9,3] [] [] t121528 = true := by
  decide +kernel
def t121527 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t121527_ok : checkTreeNode 12 85 12 [1,4,0,2,8,0,6,0,7,9,3] [11] [] t121527 = true := by
  decide +kernel
def t121526 : CertTree := (.branch false t160087 [(2,t160088),(4,t160089)])
theorem t121526_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,6,10,9,8,3] [] [] t121526 = true := by
  dsimp only [t121526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160087_ok,t160088_ok,t160089_ok]
  decide +kernel
def t121525 : CertTree := (.branch false t160084 [(2,t160085),(4,t160086)])
theorem t121525_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,6,9,10,8,3] [] [] t121525 = true := by
  dsimp only [t121525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160084_ok,t160085_ok,t160086_ok]
  decide +kernel
def t84579 : CertTree := (.advance 3 5 t121548)
theorem t84579_ok : checkTreeNode 12 85 11 [1,4,0,2,9,0,6,0,8,7,3] [] [] t84579 = true := by
  dsimp only [t84579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121548_ok]
  decide +kernel
def t84578 : CertTree := (.branch false t121544 [(2,t121545),(4,t121546),(5,t121547)])
theorem t84578_ok : checkTreeNode 12 85 11 [1,4,0,2,0,0,6,8,9,7,3] [] [] t84578 = true := by
  dsimp only [t84578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121544_ok,t121545_ok,t121546_ok,t121547_ok]
  decide +kernel
def t84577 : CertTree := (.branch false t121540 [(2,t121541),(4,t121542),(8,t121543)])
theorem t84577_ok : checkTreeNode 12 85 11 [1,4,0,2,0,9,6,8,0,7,3] [] [] t84577 = true := by
  dsimp only [t84577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121540_ok,t121541_ok,t121542_ok,t121543_ok]
  decide +kernel
def t84576 : CertTree := (.branch false t121536 [(2,t121537),(4,t121538),(7,t121539)])
theorem t84576_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,6,0,9,7,3] [] [] t84576 = true := by
  dsimp only [t84576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121536_ok,t121537_ok,t121538_ok,t121539_ok]
  decide +kernel
def t84575 : CertTree := (.branch false t121532 [(2,t121533),(4,t121534),(8,t121535)])
theorem t84575_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,6,9,0,7,3] [] [] t84575 = true := by
  dsimp only [t84575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121532_ok,t121533_ok,t121534_ok,t121535_ok]
  decide +kernel
def t84574 : CertTree := (.advance 3 5 t121531)
theorem t84574_ok : checkTreeNode 12 85 11 [1,4,0,2,9,8,6,0,0,7,3] [] [] t84574 = true := by
  dsimp only [t84574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121531_ok]
  decide +kernel
def t84573 : CertTree := (.conflictDup 6 8 8 10)
theorem t84573_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,6,10,7,9,3] [] [] t84573 = true := by
  decide +kernel
def t84572 : CertTree := (.conflictDup 3 5 9 11)
theorem t84572_ok : checkTreeNode 12 85 11 [1,4,0,2,10,8,6,0,7,9,3] [] [] t84572 = true := by
  decide +kernel
def t84571 : CertTree := (.conflictDup 2 4 9 11)
theorem t84571_ok : checkTreeNode 12 85 11 [1,4,10,2,0,8,6,0,7,9,3] [] [] t84571 = true := by
  decide +kernel
def t84570 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84570_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,6,0,7,9,3] [10] [] t84570 = true := by
  decide +kernel
def t84569 : CertTree := (.conflictDup 4 6 8 10)
theorem t84569_ok : checkTreeNode 12 85 11 [1,4,0,2,9,8,6,0,7,10,3] [] [] t84569 = true := by
  decide +kernel
def t84568 : CertTree := (.conflictDup 4 6 7 9)
theorem t84568_ok : checkTreeNode 12 85 11 [1,4,0,2,9,8,6,10,7,0,3] [] [] t84568 = true := by
  decide +kernel
def t84567 : CertTree := (.conflictDup 1 3 5 7)
theorem t84567_ok : checkTreeNode 12 85 11 [1,4,10,2,9,8,6,0,7,0,3] [] [] t84567 = true := by
  decide +kernel
def t84566 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t84566_ok : checkTreeNode 12 85 11 [1,4,0,2,9,8,6,0,7,0,3] [10] [] t84566 = true := by
  decide +kernel
def t84565 : CertTree := (.branch false t121527 [(2,t121528),(5,t121529),(7,t121530)])
theorem t84565_ok : checkTreeNode 12 85 11 [1,4,0,2,8,0,6,0,7,9,3] [] [] t84565 = true := by
  dsimp only [t84565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121527_ok,t121528_ok,t121529_ok,t121530_ok]
  decide +kernel
def t84564 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84564_ok : checkTreeNode 12 85 11 [1,4,0,2,0,9,6,7,10,8,3] [] [] t84564 = true := by
  decide +kernel
def t84563 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t84563_ok : checkTreeNode 12 85 11 [1,4,0,2,10,9,6,7,0,8,3] [] [] t84563 = true := by
  decide +kernel
def t84562 : CertTree := (.conflictDup 0 3 5 7)
theorem t84562_ok : checkTreeNode 12 85 11 [1,4,10,2,0,9,6,7,0,8,3] [] [] t84562 = true := by
  decide +kernel
def t84561 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84561_ok : checkTreeNode 12 85 11 [1,4,0,2,0,9,6,7,0,8,3] [10] [] t84561 = true := by
  decide +kernel
def t84560 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84560_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,6,7,10,9,3] [] [] t84560 = true := by
  decide +kernel
def t84559 : CertTree := (.conflictDup 3 5 9 11)
theorem t84559_ok : checkTreeNode 12 85 11 [1,4,0,2,10,8,6,7,0,9,3] [] [] t84559 = true := by
  decide +kernel
def t84558 : CertTree := (.conflictDup 2 4 9 11)
theorem t84558_ok : checkTreeNode 12 85 11 [1,4,10,2,0,8,6,7,0,9,3] [] [] t84558 = true := by
  decide +kernel
def t84557 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84557_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,6,7,0,9,3] [10] [] t84557 = true := by
  decide +kernel
def t84556 : CertTree := (.advance 9 11 t121526)
theorem t84556_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,6,10,9,8,3] [] [] t84556 = true := by
  dsimp only [t84556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121526_ok]
  decide +kernel
def t84555 : CertTree := (.conflictDup 4 6 8 10)
theorem t84555_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,6,0,9,8,3] [] [] t84555 = true := by
  decide +kernel
def t84554 : CertTree := (.conflictDup 0 4 8 10)
theorem t84554_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,6,0,9,8,3] [] [] t84554 = true := by
  decide +kernel
def t84553 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84553_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,6,0,9,8,3] [10] [] t84553 = true := by
  decide +kernel
def t84552 : CertTree := (.advance 9 11 t121525)
theorem t84552_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,6,9,10,8,3] [] [] t84552 = true := by
  dsimp only [t84552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121525_ok]
  decide +kernel
def t84551 : CertTree := (.dual 9998 [(769,p 0xb96940b49c524c3c618830c2),(1539,p 0x4a52)] [])
theorem t84551_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,6,9,0,8,3] [] [] t84551 = true := by
  decide +kernel
def t84550 : CertTree := (.conflictDup 0 3 6 8)
theorem t84550_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,6,9,0,8,3] [] [] t84550 = true := by
  decide +kernel
def t84549 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84549_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,6,9,0,8,3] [10] [] t84549 = true := by
  decide +kernel
def t84548 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84548_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,6,10,8,9,3] [] [] t84548 = true := by
  decide +kernel
def t84547 : CertTree := (.conflictDup 3 5 9 11)
theorem t84547_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,6,0,8,9,3] [] [] t84547 = true := by
  decide +kernel
def t84546 : CertTree := (.conflictDup 2 4 9 11)
theorem t84546_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,6,0,8,9,3] [] [] t84546 = true := by
  decide +kernel
def t84545 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84545_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,6,0,8,9,3] [10] [] t84545 = true := by
  decide +kernel
def t84544 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84544_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,6,8,10,9,3] [] [] t84544 = true := by
  decide +kernel
def t84543 : CertTree := (.conflictDup 3 5 9 11)
theorem t84543_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,6,8,0,9,3] [] [] t84543 = true := by
  decide +kernel
def t84542 : CertTree := (.conflictDup 2 4 9 11)
theorem t84542_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,6,8,0,9,3] [] [] t84542 = true := by
  decide +kernel
def t84541 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84541_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,6,8,0,9,3] [10] [] t84541 = true := by
  decide +kernel
def t48599 : CertTree := (.conflictDup 6 8 8 10)
theorem t48599_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,6,9,8,7,3] [] [] t48599 = true := by
  decide +kernel
def t48598 : CertTree := (.conflictDup 5 7 8 10)
theorem t48598_ok : checkTreeNode 12 85 10 [1,4,0,2,0,9,6,0,8,7,3] [] [] t48598 = true := by
  decide +kernel
def t48597 : CertTree := (.advance 9 11 t84579)
theorem t48597_ok : checkTreeNode 12 85 10 [1,4,0,2,9,0,6,0,8,7,3] [] [] t48597 = true := by
  dsimp only [t48597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84579_ok]
  decide +kernel
def t48596 : CertTree := (.conflictDup 1 4 8 10)
theorem t48596_ok : checkTreeNode 12 85 10 [1,4,9,2,0,0,6,0,8,7,3] [] [] t48596 = true := by
  decide +kernel
def t48595 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48595_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,6,0,8,7,3] [9] [] t48595 = true := by
  decide +kernel
def t48594 : CertTree := (.advance 9 11 t84578)
theorem t48594_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,6,8,9,7,3] [] [] t48594 = true := by
  dsimp only [t48594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84578_ok]
  decide +kernel
def t48593 : CertTree := (.advance 9 11 t84577)
theorem t48593_ok : checkTreeNode 12 85 10 [1,4,0,2,0,9,6,8,0,7,3] [] [] t48593 = true := by
  dsimp only [t48593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84577_ok]
  decide +kernel
def t48592 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t48592_ok : checkTreeNode 12 85 10 [1,4,0,2,9,0,6,8,0,7,3] [] [] t48592 = true := by
  decide +kernel
def t48591 : CertTree := (.conflictDup 0 3 6 8)
theorem t48591_ok : checkTreeNode 12 85 10 [1,4,9,2,0,0,6,8,0,7,3] [] [] t48591 = true := by
  decide +kernel
def t48590 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48590_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,6,8,0,7,3] [9] [] t48590 = true := by
  decide +kernel
def t48589 : CertTree := (.advance 9 11 t84576)
theorem t48589_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,6,0,9,7,3] [] [] t48589 = true := by
  dsimp only [t48589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84576_ok]
  decide +kernel
def t48588 : CertTree := (.advance 9 11 t84575)
theorem t48588_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,6,9,0,7,3] [] [] t48588 = true := by
  dsimp only [t48588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84575_ok]
  decide +kernel
def t48587 : CertTree := (.advance 9 11 t84574)
theorem t48587_ok : checkTreeNode 12 85 10 [1,4,0,2,9,8,6,0,0,7,3] [] [] t48587 = true := by
  dsimp only [t48587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84574_ok]
  decide +kernel
def t48586 : CertTree := (.conflictDup 0 3 5 7)
theorem t48586_ok : checkTreeNode 12 85 10 [1,4,9,2,0,8,6,0,0,7,3] [] [] t48586 = true := by
  decide +kernel
def t48585 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t48585_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,6,0,0,7,3] [9] [] t48585 = true := by
  decide +kernel
def t48584 : CertTree := (.conflictDup 6 8 8 10)
theorem t48584_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,6,9,7,8,3] [] [] t48584 = true := by
  decide +kernel
def t48583 : CertTree := (.conflictDup 5 7 8 10)
theorem t48583_ok : checkTreeNode 12 85 10 [1,4,0,2,0,9,6,0,7,8,3] [] [] t48583 = true := by
  decide +kernel
def t48582 : CertTree := (.conflictDup 3 5 9 11)
theorem t48582_ok : checkTreeNode 12 85 10 [1,4,0,2,9,0,6,0,7,8,3] [] [] t48582 = true := by
  decide +kernel
def t48581 : CertTree := (.conflictDup 2 4 9 11)
theorem t48581_ok : checkTreeNode 12 85 10 [1,4,9,2,0,0,6,0,7,8,3] [] [] t48581 = true := by
  decide +kernel
def t48580 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48580_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,6,0,7,8,3] [9] [] t48580 = true := by
  decide +kernel
def t48579 : CertTree := (.branch false t84570 [(2,t84571),(4,t84572),(7,t84573)])
theorem t48579_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,6,0,7,9,3] [] [] t48579 = true := by
  dsimp only [t48579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84570_ok,t84571_ok,t84572_ok,t84573_ok]
  decide +kernel
def t48578 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48578_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,6,9,7,0,3] [] [] t48578 = true := by
  decide +kernel
def t48577 : CertTree := (.branch false t84566 [(2,t84567),(7,t84568),(9,t84569)])
theorem t48577_ok : checkTreeNode 12 85 10 [1,4,0,2,9,8,6,0,7,0,3] [] [] t48577 = true := by
  dsimp only [t48577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84566_ok,t84567_ok,t84568_ok,t84569_ok]
  decide +kernel
def t48576 : CertTree := (.conflictDup 0 3 5 7)
theorem t48576_ok : checkTreeNode 12 85 10 [1,4,9,2,0,8,6,0,7,0,3] [] [] t48576 = true := by
  decide +kernel
def t48575 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48575_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,6,0,7,0,3] [9] [] t48575 = true := by
  decide +kernel
def t48574 : CertTree := (.advance 3 5 t84565)
theorem t48574_ok : checkTreeNode 12 85 10 [1,4,0,2,8,0,6,0,7,9,3] [] [] t48574 = true := by
  dsimp only [t48574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84565_ok]
  decide +kernel
def t48573 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t48573_ok : checkTreeNode 12 85 10 [1,4,0,2,8,0,6,9,7,0,3] [] [] t48573 = true := by
  decide +kernel
def t48572 : CertTree := (.dual 10005 [(667,p 0xb96a4972d071483094144a083c718838c2),(4000,p 0x5294)] [])
theorem t48572_ok : checkTreeNode 12 85 10 [1,4,0,2,8,9,6,0,7,0,3] [] [] t48572 = true := by
  decide +kernel
def t48571 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t48571_ok : checkTreeNode 12 85 10 [1,4,9,2,8,0,6,0,7,0,3] [] [] t48571 = true := by
  decide +kernel
def t48570 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t48570_ok : checkTreeNode 12 85 10 [1,4,0,2,8,0,6,0,7,0,3] [9] [] t48570 = true := by
  decide +kernel
def t48569 : CertTree := (.dual 9999 [(435,p 0x9a239482c518828c2),(435,p 0x99e39482c418820c2),(434,p 0x89e31482c418820c2)] [])
theorem t48569_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,6,7,9,8,3] [] [] t48569 = true := by
  decide +kernel
def t48568 : CertTree := (.branch false t84561 [(2,t84562),(4,t84563),(8,t84564)])
theorem t48568_ok : checkTreeNode 12 85 10 [1,4,0,2,0,9,6,7,0,8,3] [] [] t48568 = true := by
  dsimp only [t48568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84561_ok,t84562_ok,t84563_ok,t84564_ok]
  decide +kernel
def t48567 : CertTree := (.conflictDup 3 5 9 11)
theorem t48567_ok : checkTreeNode 12 85 10 [1,4,0,2,9,0,6,7,0,8,3] [] [] t48567 = true := by
  decide +kernel
def t48566 : CertTree := (.conflictDup 2 4 9 11)
theorem t48566_ok : checkTreeNode 12 85 10 [1,4,9,2,0,0,6,7,0,8,3] [] [] t48566 = true := by
  decide +kernel
def t48565 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48565_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,6,7,0,8,3] [9] [] t48565 = true := by
  decide +kernel
def t48564 : CertTree := (.branch false t84557 [(2,t84558),(4,t84559),(8,t84560)])
theorem t48564_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,6,7,0,9,3] [] [] t48564 = true := by
  dsimp only [t48564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84557_ok,t84558_ok,t84559_ok,t84560_ok]
  decide +kernel
def t48563 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48563_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,6,7,9,0,3] [] [] t48563 = true := by
  decide +kernel
def t48562 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t48562_ok : checkTreeNode 12 85 10 [1,4,0,2,9,8,6,7,0,0,3] [] [] t48562 = true := by
  decide +kernel
def t48561 : CertTree := (.conflictDup 1 3 6 8)
theorem t48561_ok : checkTreeNode 12 85 10 [1,4,9,2,0,8,6,7,0,0,3] [] [] t48561 = true := by
  decide +kernel
def t48560 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t48560_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,6,7,0,0,3] [9] [] t48560 = true := by
  decide +kernel
def t48559 : CertTree := (.branch false t84553 [(2,t84554),(4,t84555),(7,t84556)])
theorem t48559_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,6,0,9,8,3] [] [] t48559 = true := by
  dsimp only [t48559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84553_ok,t84554_ok,t84555_ok,t84556_ok]
  decide +kernel
def t48558 : CertTree := (.branch false t84549 [(2,t84550),(4,t84551),(8,t84552)])
theorem t48558_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,6,9,0,8,3] [] [] t48558 = true := by
  dsimp only [t48558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84549_ok,t84550_ok,t84551_ok,t84552_ok]
  decide +kernel
def t48557 : CertTree := (.conflictDup 3 5 9 11)
theorem t48557_ok : checkTreeNode 12 85 10 [1,4,0,2,9,7,6,0,0,8,3] [] [] t48557 = true := by
  decide +kernel
def t48556 : CertTree := (.conflictDup 2 4 9 11)
theorem t48556_ok : checkTreeNode 12 85 10 [1,4,9,2,0,7,6,0,0,8,3] [] [] t48556 = true := by
  decide +kernel
def t48555 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t48555_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,6,0,0,8,3] [9] [] t48555 = true := by
  decide +kernel
def t48554 : CertTree := (.branch false t84545 [(2,t84546),(4,t84547),(7,t84548)])
theorem t48554_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,6,0,8,9,3] [] [] t48554 = true := by
  dsimp only [t48554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84545_ok,t84546_ok,t84547_ok,t84548_ok]
  decide +kernel
def t48553 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48553_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,6,9,8,0,3] [] [] t48553 = true := by
  decide +kernel
def t48552 : CertTree := (.dual 13 [(1,p 0xb96a4972d0712830941442083c618830c2)] [])
theorem t48552_ok : checkTreeNode 12 85 10 [1,4,0,2,9,7,6,0,8,0,3] [] [] t48552 = true := by
  decide +kernel
def t48551 : CertTree := (.conflictDup 1 3 5 7)
theorem t48551_ok : checkTreeNode 12 85 10 [1,4,9,2,0,7,6,0,8,0,3] [] [] t48551 = true := by
  decide +kernel
def t48550 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48550_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,6,0,8,0,3] [9] [] t48550 = true := by
  decide +kernel
def t48549 : CertTree := (.branch false t84541 [(2,t84542),(4,t84543),(8,t84544)])
theorem t48549_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,6,8,0,9,3] [] [] t48549 = true := by
  dsimp only [t48549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84541_ok,t84542_ok,t84543_ok,t84544_ok]
  decide +kernel
def t48548 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48548_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,6,8,9,0,3] [] [] t48548 = true := by
  decide +kernel
def t48547 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t48547_ok : checkTreeNode 12 85 10 [1,4,0,2,9,7,6,8,0,0,3] [] [] t48547 = true := by
  decide +kernel
def t48546 : CertTree := (.conflictDup 0 3 6 8)
theorem t48546_ok : checkTreeNode 12 85 10 [1,4,9,2,0,7,6,8,0,0,3] [] [] t48546 = true := by
  decide +kernel
def t48545 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t48545_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,6,8,0,0,3] [9] [] t48545 = true := by
  decide +kernel
def t24959 : CertTree := (.branch false t48595 [(2,t48596),(4,t48597),(5,t48598),(7,t48599)])
theorem t24959_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,6,0,8,7,3] [] [] t24959 = true := by
  dsimp only [t24959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48595_ok,t48596_ok,t48597_ok,t48598_ok,t48599_ok]
  decide +kernel
def t24958 : CertTree := (.branch false t48590 [(2,t48591),(4,t48592),(5,t48593),(8,t48594)])
theorem t24958_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,6,8,0,7,3] [] [] t24958 = true := by
  dsimp only [t24958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48590_ok,t48591_ok,t48592_ok,t48593_ok,t48594_ok]
  decide +kernel
def t24957 : CertTree := (.branch false t48585 [(2,t48586),(4,t48587),(7,t48588),(8,t48589)])
theorem t24957_ok : checkTreeNode 12 85 9 [1,4,0,2,0,8,6,0,0,7,3] [] [] t24957 = true := by
  dsimp only [t24957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48585_ok,t48586_ok,t48587_ok,t48588_ok,t48589_ok]
  decide +kernel
def t24956 : CertTree := (.conflictDup 3 5 9 11)
theorem t24956_ok : checkTreeNode 12 85 9 [1,4,0,2,8,0,6,0,0,7,3] [] [] t24956 = true := by
  decide +kernel
def t24955 : CertTree := (.conflictDup 2 4 9 11)
theorem t24955_ok : checkTreeNode 12 85 9 [1,4,8,2,0,0,6,0,0,7,3] [] [] t24955 = true := by
  decide +kernel
def t24954 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t24954_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,6,0,0,7,3] [8] [] t24954 = true := by
  decide +kernel
def t24953 : CertTree := (.branch false t48580 [(2,t48581),(4,t48582),(5,t48583),(7,t48584)])
theorem t24953_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,6,0,7,8,3] [] [] t24953 = true := by
  dsimp only [t24953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48580_ok,t48581_ok,t48582_ok,t48583_ok,t48584_ok]
  decide +kernel
def t24952 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t24952_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,6,8,7,0,3] [] [] t24952 = true := by
  decide +kernel
def t24951 : CertTree := (.branch false t48575 [(2,t48576),(4,t48577),(7,t48578),(9,t48579)])
theorem t24951_ok : checkTreeNode 12 85 9 [1,4,0,2,0,8,6,0,7,0,3] [] [] t24951 = true := by
  dsimp only [t24951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48575_ok,t48576_ok,t48577_ok,t48578_ok,t48579_ok]
  decide +kernel
def t24950 : CertTree := (.branch false t48570 [(2,t48571),(5,t48572),(7,t48573),(9,t48574)])
theorem t24950_ok : checkTreeNode 12 85 9 [1,4,0,2,8,0,6,0,7,0,3] [] [] t24950 = true := by
  dsimp only [t24950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48570_ok,t48571_ok,t48572_ok,t48573_ok,t48574_ok]
  decide +kernel
def t24949 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t24949_ok : checkTreeNode 12 85 9 [1,4,8,2,0,0,6,0,7,0,3] [] [] t24949 = true := by
  decide +kernel
def t24948 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t24948_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,6,0,7,0,3] [8] [] t24948 = true := by
  decide +kernel
def t24947 : CertTree := (.branch false t48565 [(2,t48566),(4,t48567),(5,t48568),(8,t48569)])
theorem t24947_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,6,7,0,8,3] [] [] t24947 = true := by
  dsimp only [t24947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48565_ok,t48566_ok,t48567_ok,t48568_ok,t48569_ok]
  decide +kernel
def t24946 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t24946_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,6,7,8,0,3] [] [] t24946 = true := by
  decide +kernel
def t24945 : CertTree := (.branch false t48560 [(2,t48561),(4,t48562),(8,t48563),(9,t48564)])
theorem t24945_ok : checkTreeNode 12 85 9 [1,4,0,2,0,8,6,7,0,0,3] [] [] t24945 = true := by
  dsimp only [t24945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48560_ok,t48561_ok,t48562_ok,t48563_ok,t48564_ok]
  decide +kernel
def t24944 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t24944_ok : checkTreeNode 12 85 9 [1,4,0,2,8,0,6,7,0,0,3] [] [] t24944 = true := by
  decide +kernel
def t24943 : CertTree := (.conflictDup 0 3 6 8)
theorem t24943_ok : checkTreeNode 12 85 9 [1,4,8,2,0,0,6,7,0,0,3] [] [] t24943 = true := by
  decide +kernel
def t24942 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t24942_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,6,7,0,0,3] [8] [] t24942 = true := by
  decide +kernel
def t24941 : CertTree := (.branch false t48555 [(2,t48556),(4,t48557),(7,t48558),(8,t48559)])
theorem t24941_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,6,0,0,8,3] [] [] t24941 = true := by
  dsimp only [t24941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48555_ok,t48556_ok,t48557_ok,t48558_ok,t48559_ok]
  decide +kernel
def t24940 : CertTree := (.branch false t48550 [(2,t48551),(4,t48552),(7,t48553),(9,t48554)])
theorem t24940_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,6,0,8,0,3] [] [] t24940 = true := by
  dsimp only [t24940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48550_ok,t48551_ok,t48552_ok,t48553_ok,t48554_ok]
  decide +kernel
def t24939 : CertTree := (.branch false t48545 [(2,t48546),(4,t48547),(8,t48548),(9,t48549)])
theorem t24939_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,6,8,0,0,3] [] [] t24939 = true := by
  dsimp only [t24939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48545_ok,t48546_ok,t48547_ok,t48548_ok,t48549_ok]
  decide +kernel
def t24938 : CertTree := (.dual 10005 [(222,p 0x175d72d0716830a4144a083c718838c2),(445,p 0x175d72d0714830941442083c718838c2),(1333,p 0x2a4a52)] [])
theorem t24938_ok : checkTreeNode 12 85 9 [1,4,0,2,8,7,6,0,0,0,3] [] [] t24938 = true := by
  decide +kernel
def t24937 : CertTree := (.conflictDup 0 3 5 7)
theorem t24937_ok : checkTreeNode 12 85 9 [1,4,8,2,0,7,6,0,0,0,3] [] [] t24937 = true := by
  decide +kernel
def t24936 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t24936_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,6,0,0,0,3] [8] [] t24936 = true := by
  decide +kernel
def t24935 : CertTree := (.dual 9 [(1,p 0xbae4a0e44731439882c518828c2),(2,p 0x4c8420318c)] [])
theorem t24935_ok : checkTreeNode 12 85 9 [1,4,0,2,7,0,6,0,0,8,3] [] [] t24935 = true := by
  decide +kernel
def t24934 : CertTree := (.dual 4999 [(345,p 0x172d492e5a0e4c8314398834518828c2),(172,p 0x172d492e4a0e44731439882c518828c2),(345,p 0xa528318c),(862,p 0x5294)] [])
theorem t24934_ok : checkTreeNode 12 85 9 [1,4,0,2,7,0,6,0,8,0,3] [] [] t24934 = true := by
  decide +kernel
def t24933 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t24933_ok : checkTreeNode 12 85 9 [1,4,0,2,7,0,6,8,0,0,3] [] [] t24933 = true := by
  decide +kernel
def t24932 : CertTree := (.dual 10005 [(222,p 0x175d72d0716830a4144a083c718838c2),(445,p 0x175d72d0714830941442083c718838c2),(1333,p 0x2a4a52)] [])
theorem t24932_ok : checkTreeNode 12 85 9 [1,4,0,2,7,8,6,0,0,0,3] [] [] t24932 = true := by
  decide +kernel
def t24931 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t24931_ok : checkTreeNode 12 85 9 [1,4,8,2,7,0,6,0,0,0,3] [] [] t24931 = true := by
  decide +kernel
def t24930 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t24930_ok : checkTreeNode 12 85 9 [1,4,0,2,7,0,6,0,0,0,3] [8] [] t24930 = true := by
  decide +kernel
def t12139 : CertTree := (.branch false t24954 [(2,t24955),(4,t24956),(5,t24957),(7,t24958),(8,t24959)])
theorem t12139_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,6,0,0,7,3] [] [] t12139 = true := by
  dsimp only [t12139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24954_ok,t24955_ok,t24956_ok,t24957_ok,t24958_ok,t24959_ok]
  decide +kernel
def t12138 : CertTree := (.branch false t24948 [(2,t24949),(4,t24950),(5,t24951),(7,t24952),(9,t24953)])
theorem t12138_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,6,0,7,0,3] [] [] t12138 = true := by
  dsimp only [t12138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24948_ok,t24949_ok,t24950_ok,t24951_ok,t24952_ok,t24953_ok]
  decide +kernel
def t12137 : CertTree := (.branch false t24942 [(2,t24943),(4,t24944),(5,t24945),(8,t24946),(9,t24947)])
theorem t12137_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,6,7,0,0,3] [] [] t12137 = true := by
  dsimp only [t12137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24942_ok,t24943_ok,t24944_ok,t24945_ok,t24946_ok,t24947_ok]
  decide +kernel
def t12136 : CertTree := (.branch false t24936 [(2,t24937),(4,t24938),(7,t24939),(8,t24940),(9,t24941)])
theorem t12136_ok : checkTreeNode 12 85 8 [1,4,0,2,0,7,6,0,0,0,3] [] [] t12136 = true := by
  dsimp only [t12136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24936_ok,t24937_ok,t24938_ok,t24939_ok,t24940_ok,t24941_ok]
  decide +kernel
def t12135 : CertTree := (.branch false t24930 [(2,t24931),(5,t24932),(7,t24933),(8,t24934),(9,t24935)])
theorem t12135_ok : checkTreeNode 12 85 8 [1,4,0,2,7,0,6,0,0,0,3] [] [] t12135 = true := by
  dsimp only [t12135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24930_ok,t24931_ok,t24932_ok,t24933_ok,t24934_ok,t24935_ok]
  decide +kernel
def t12134 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t12134_ok : checkTreeNode 12 85 8 [1,4,7,2,0,0,6,0,0,0,3] [] [] t12134 = true := by
  decide +kernel
def t12133 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t12133_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,6,0,0,0,3] [7] [] t12133 = true := by
  decide +kernel
def t5105 : CertTree := (.branch false t12133 [(2,t12134),(4,t12135),(5,t12136),(7,t12137),(8,t12138),(9,t12139)])
theorem t5105_ok : checkTreeNode 12 85 7 [1,4,0,2,0,0,6,0,0,0,3] [] [] t5105 = true := by
  dsimp only [t5105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12133_ok,t12134_ok,t12135_ok,t12136_ok,t12137_ok,t12138_ok,t12139_ok]
  decide +kernel
end Pure12L85
