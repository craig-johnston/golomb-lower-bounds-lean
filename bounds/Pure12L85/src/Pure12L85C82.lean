import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208761 : CertTree := (.conflictDup 0 3 8 11)
theorem t208761_ok : checkTreeNode 12 85 16 [1,4,15,3,10,9,7,11,12,2,6] [] [] t208761 = true := by
  decide +kernel
def t208760 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208760_ok : checkTreeNode 12 85 16 [1,4,0,3,10,9,7,11,12,2,6] [15] [] t208760 = true := by
  decide +kernel
def t203300 : CertTree := (.branch false t208760 [(2,t208761)])
theorem t203300_ok : checkTreeNode 12 85 15 [1,4,0,3,10,9,7,11,12,2,6] [] [] t203300 = true := by
  dsimp only [t203300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208760_ok,t208761_ok]
  decide +kernel
def t190538 : CertTree := (.conflictDup 5 7 8 11)
theorem t190538_ok : checkTreeNode 12 85 14 [1,4,0,3,9,10,11,7,13,2,6] [] [] t190538 = true := by
  decide +kernel
def t190537 : CertTree := (.conflictDup 0 3 6 8)
theorem t190537_ok : checkTreeNode 12 85 14 [1,4,13,3,9,10,11,7,0,2,6] [] [] t190537 = true := by
  decide +kernel
def t190536 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190536_ok : checkTreeNode 12 85 14 [1,4,0,3,9,10,11,7,0,2,6] [13] [] t190536 = true := by
  decide +kernel
def t190535 : CertTree := (.conflictDup 3 6 7 9)
theorem t190535_ok : checkTreeNode 12 85 14 [1,4,0,3,11,9,7,13,10,2,6] [] [] t190535 = true := by
  decide +kernel
def t190534 : CertTree := (.conflictDup 0 3 8 11)
theorem t190534_ok : checkTreeNode 12 85 14 [1,4,13,3,11,9,7,0,10,2,6] [] [] t190534 = true := by
  decide +kernel
def t190533 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190533_ok : checkTreeNode 12 85 14 [1,4,0,3,11,9,7,0,10,2,6] [13] [] t190533 = true := by
  decide +kernel
def t190532 : CertTree := (.advance 8 10 t203300)
theorem t190532_ok : checkTreeNode 12 85 14 [1,4,0,3,10,9,7,11,12,2,6] [] [] t190532 = true := by
  dsimp only [t190532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203300_ok]
  decide +kernel
def t190531 : CertTree := (.conflictDup 4 7 7 10)
theorem t190531_ok : checkTreeNode 12 85 14 [1,4,0,3,9,10,7,11,13,2,6] [] [] t190531 = true := by
  decide +kernel
def t190530 : CertTree := (.conflictDup 0 3 6 8)
theorem t190530_ok : checkTreeNode 12 85 14 [1,4,13,3,9,10,7,11,0,2,6] [] [] t190530 = true := by
  decide +kernel
def t190529 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190529_ok : checkTreeNode 12 85 14 [1,4,0,3,9,10,7,11,0,2,6] [13] [] t190529 = true := by
  decide +kernel
def t190528 : CertTree := (.conflictDup 4 7 7 11)
theorem t190528_ok : checkTreeNode 12 85 14 [1,4,0,3,13,7,9,11,10,2,6] [] [] t190528 = true := by
  decide +kernel
def t190527 : CertTree := (.conflictDup 0 3 8 11)
theorem t190527_ok : checkTreeNode 12 85 14 [1,4,13,3,0,7,9,11,10,2,6] [] [] t190527 = true := by
  decide +kernel
def t190526 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190526_ok : checkTreeNode 12 85 14 [1,4,0,3,0,7,9,11,10,2,6] [13] [] t190526 = true := by
  decide +kernel
def t190525 : CertTree := (.conflictDup 6 8 8 11)
theorem t190525_ok : checkTreeNode 12 85 14 [1,4,0,3,9,7,11,10,13,2,6] [] [] t190525 = true := by
  decide +kernel
def t190524 : CertTree := (.conflictDup 0 4 6 8)
theorem t190524_ok : checkTreeNode 12 85 14 [1,4,13,3,9,7,11,10,0,2,6] [] [] t190524 = true := by
  decide +kernel
def t190523 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190523_ok : checkTreeNode 12 85 14 [1,4,0,3,9,7,11,10,0,2,6] [13] [] t190523 = true := by
  decide +kernel
def t190522 : CertTree := (.conflictDup 6 8 8 11)
theorem t190522_ok : checkTreeNode 12 85 14 [1,4,0,3,9,7,10,11,13,2,6] [] [] t190522 = true := by
  decide +kernel
def t190521 : CertTree := (.conflictDup 0 4 6 8)
theorem t190521_ok : checkTreeNode 12 85 14 [1,4,13,3,9,7,10,11,0,2,6] [] [] t190521 = true := by
  decide +kernel
def t190520 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190520_ok : checkTreeNode 12 85 14 [1,4,0,3,9,7,10,11,0,2,6] [13] [] t190520 = true := by
  decide +kernel
def t165207 : CertTree := (.conflictDup 3 5 8 10)
theorem t165207_ok : checkTreeNode 12 85 13 [1,4,0,3,11,10,9,7,12,2,6] [] [] t165207 = true := by
  decide +kernel
def t165206 : CertTree := (.conflictDup 1 3 6 8)
theorem t165206_ok : checkTreeNode 12 85 13 [1,4,12,3,11,10,9,7,0,2,6] [] [] t165206 = true := by
  decide +kernel
def t165205 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165205_ok : checkTreeNode 12 85 13 [1,4,0,3,11,10,9,7,0,2,6] [12] [] t165205 = true := by
  decide +kernel
def t165204 : CertTree := (.conflictDup 4 6 8 11)
theorem t165204_ok : checkTreeNode 12 85 13 [1,4,0,3,11,9,10,7,12,2,6] [] [] t165204 = true := by
  decide +kernel
def t165203 : CertTree := (.conflictDup 0 3 6 8)
theorem t165203_ok : checkTreeNode 12 85 13 [1,4,12,3,11,9,10,7,0,2,6] [] [] t165203 = true := by
  decide +kernel
def t165202 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165202_ok : checkTreeNode 12 85 13 [1,4,0,3,11,9,10,7,0,2,6] [12] [] t165202 = true := by
  decide +kernel
def t165201 : CertTree := (.conflictDup 5 7 8 11)
theorem t165201_ok : checkTreeNode 12 85 13 [1,4,0,3,10,9,11,7,12,2,6] [] [] t165201 = true := by
  decide +kernel
def t165200 : CertTree := (.conflictDup 0 4 5 7)
theorem t165200_ok : checkTreeNode 12 85 13 [1,4,12,3,10,9,11,7,0,2,6] [] [] t165200 = true := by
  decide +kernel
def t165199 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165199_ok : checkTreeNode 12 85 13 [1,4,0,3,10,9,11,7,0,2,6] [12] [] t165199 = true := by
  decide +kernel
def t165198 : CertTree := (.branch false t190536 [(2,t190537),(8,t190538)])
theorem t165198_ok : checkTreeNode 12 85 13 [1,4,0,3,9,10,11,7,0,2,6] [] [] t165198 = true := by
  dsimp only [t165198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190536_ok,t190537_ok,t190538_ok]
  decide +kernel
def t165197 : CertTree := (.conflictDup 3 5 8 10)
theorem t165197_ok : checkTreeNode 12 85 13 [1,4,0,3,11,10,7,9,12,2,6] [] [] t165197 = true := by
  decide +kernel
def t165196 : CertTree := (.conflictDup 1 3 6 8)
theorem t165196_ok : checkTreeNode 12 85 13 [1,4,12,3,11,10,7,9,0,2,6] [] [] t165196 = true := by
  decide +kernel
def t165195 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165195_ok : checkTreeNode 12 85 13 [1,4,0,3,11,10,7,9,0,2,6] [12] [] t165195 = true := by
  decide +kernel
def t165194 : CertTree := (.branch false t190533 [(2,t190534),(7,t190535)])
theorem t165194_ok : checkTreeNode 12 85 13 [1,4,0,3,11,9,7,0,10,2,6] [] [] t165194 = true := by
  dsimp only [t165194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190533_ok,t190534_ok,t190535_ok]
  decide +kernel
def t165193 : CertTree := (.conflictDup 4 6 8 11)
theorem t165193_ok : checkTreeNode 12 85 13 [1,4,0,3,11,9,7,10,12,2,6] [] [] t165193 = true := by
  decide +kernel
def t165192 : CertTree := (.conflictDup 0 3 6 8)
theorem t165192_ok : checkTreeNode 12 85 13 [1,4,12,3,11,9,7,10,0,2,6] [] [] t165192 = true := by
  decide +kernel
def t165191 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165191_ok : checkTreeNode 12 85 13 [1,4,0,3,11,9,7,10,0,2,6] [12] [] t165191 = true := by
  decide +kernel
def t165190 : CertTree := (.advance 3 5 t190532)
theorem t165190_ok : checkTreeNode 12 85 13 [1,4,0,3,10,9,7,11,12,2,6] [] [] t165190 = true := by
  dsimp only [t165190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190532_ok]
  decide +kernel
def t165189 : CertTree := (.conflictDup 1 3 5 7)
theorem t165189_ok : checkTreeNode 12 85 13 [1,4,12,3,10,9,7,11,0,2,6] [] [] t165189 = true := by
  decide +kernel
def t165188 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165188_ok : checkTreeNode 12 85 13 [1,4,0,3,10,9,7,11,0,2,6] [12] [] t165188 = true := by
  decide +kernel
def t165187 : CertTree := (.branch false t190529 [(2,t190530),(8,t190531)])
theorem t165187_ok : checkTreeNode 12 85 13 [1,4,0,3,9,10,7,11,0,2,6] [] [] t165187 = true := by
  dsimp only [t165187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190529_ok,t190530_ok,t190531_ok]
  decide +kernel
def t165186 : CertTree := (.conflictDup 3 5 8 10)
theorem t165186_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,10,9,12,2,6] [] [] t165186 = true := by
  decide +kernel
def t165185 : CertTree := (.conflictDup 1 4 6 8)
theorem t165185_ok : checkTreeNode 12 85 13 [1,4,12,3,11,7,10,9,0,2,6] [] [] t165185 = true := by
  decide +kernel
def t165184 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165184_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,10,9,0,2,6] [12] [] t165184 = true := by
  decide +kernel
def t165183 : CertTree := (.branch false t190526 [(2,t190527),(4,t190528)])
theorem t165183_ok : checkTreeNode 12 85 13 [1,4,0,3,0,7,9,11,10,2,6] [] [] t165183 = true := by
  dsimp only [t165183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190526_ok,t190527_ok,t190528_ok]
  decide +kernel
def t165182 : CertTree := (.conflictDup 3 5 8 10)
theorem t165182_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,9,10,12,2,6] [] [] t165182 = true := by
  decide +kernel
def t165181 : CertTree := (.conflictDup 1 4 6 8)
theorem t165181_ok : checkTreeNode 12 85 13 [1,4,12,3,11,7,9,10,0,2,6] [] [] t165181 = true := by
  decide +kernel
def t165180 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165180_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,9,10,0,2,6] [12] [] t165180 = true := by
  decide +kernel
def t165179 : CertTree := (.branch false t190523 [(2,t190524),(8,t190525)])
theorem t165179_ok : checkTreeNode 12 85 13 [1,4,0,3,9,7,11,10,0,2,6] [] [] t165179 = true := by
  dsimp only [t165179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190523_ok,t190524_ok,t190525_ok]
  decide +kernel
def t165178 : CertTree := (.branch false t190520 [(2,t190521),(8,t190522)])
theorem t165178_ok : checkTreeNode 12 85 13 [1,4,0,3,9,7,10,11,0,2,6] [] [] t165178 = true := by
  dsimp only [t165178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190520_ok,t190521_ok,t190522_ok]
  decide +kernel
def t128464 : CertTree := (.conflictDup 5 7 8 11)
theorem t128464_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,9,7,11,2,6] [] [] t128464 = true := by
  decide +kernel
def t128463 : CertTree := (.branch false t165205 [(2,t165206),(8,t165207)])
theorem t128463_ok : checkTreeNode 12 85 12 [1,4,0,3,11,10,9,7,0,2,6] [] [] t128463 = true := by
  dsimp only [t128463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165205_ok,t165206_ok,t165207_ok]
  decide +kernel
def t128462 : CertTree := (.conflictDup 0 3 6 8)
theorem t128462_ok : checkTreeNode 12 85 12 [1,4,11,3,0,10,9,7,0,2,6] [] [] t128462 = true := by
  decide +kernel
def t128461 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128461_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,9,7,0,2,6] [11] [] t128461 = true := by
  decide +kernel
def t128460 : CertTree := (.conflictDup 5 7 8 11)
theorem t128460_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,10,7,11,2,6] [] [] t128460 = true := by
  decide +kernel
def t128459 : CertTree := (.branch false t165202 [(2,t165203),(8,t165204)])
theorem t128459_ok : checkTreeNode 12 85 12 [1,4,0,3,11,9,10,7,0,2,6] [] [] t128459 = true := by
  dsimp only [t128459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165202_ok,t165203_ok,t165204_ok]
  decide +kernel
def t128458 : CertTree := (.conflictDup 0 4 5 7)
theorem t128458_ok : checkTreeNode 12 85 12 [1,4,11,3,0,9,10,7,0,2,6] [] [] t128458 = true := by
  decide +kernel
def t128457 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128457_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,10,7,0,2,6] [11] [] t128457 = true := by
  decide +kernel
def t128456 : CertTree := (.conflictDup 4 6 8 11)
theorem t128456_ok : checkTreeNode 12 85 12 [1,4,0,3,10,9,0,7,11,2,6] [] [] t128456 = true := by
  decide +kernel
def t128455 : CertTree := (.branch false t165199 [(2,t165200),(8,t165201)])
theorem t128455_ok : checkTreeNode 12 85 12 [1,4,0,3,10,9,11,7,0,2,6] [] [] t128455 = true := by
  dsimp only [t128455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165199_ok,t165200_ok,t165201_ok]
  decide +kernel
def t128454 : CertTree := (.conflictDup 0 4 4 6)
theorem t128454_ok : checkTreeNode 12 85 12 [1,4,11,3,10,9,0,7,0,2,6] [] [] t128454 = true := by
  decide +kernel
def t128453 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128453_ok : checkTreeNode 12 85 12 [1,4,0,3,10,9,0,7,0,2,6] [11] [] t128453 = true := by
  decide +kernel
def t128452 : CertTree := (.conflictDup 4 6 8 11)
theorem t128452_ok : checkTreeNode 12 85 12 [1,4,0,3,9,10,0,7,11,2,6] [] [] t128452 = true := by
  decide +kernel
def t128451 : CertTree := (.advance 3 5 t165198)
theorem t128451_ok : checkTreeNode 12 85 12 [1,4,0,3,9,10,11,7,0,2,6] [] [] t128451 = true := by
  dsimp only [t128451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165198_ok]
  decide +kernel
def t128450 : CertTree := (.conflictDup 0 4 4 6)
theorem t128450_ok : checkTreeNode 12 85 12 [1,4,11,3,9,10,0,7,0,2,6] [] [] t128450 = true := by
  decide +kernel
def t128449 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128449_ok : checkTreeNode 12 85 12 [1,4,0,3,9,10,0,7,0,2,6] [11] [] t128449 = true := by
  decide +kernel
def t128448 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t128448_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,7,9,11,2,6] [] [] t128448 = true := by
  decide +kernel
def t128447 : CertTree := (.branch false t165195 [(2,t165196),(8,t165197)])
theorem t128447_ok : checkTreeNode 12 85 12 [1,4,0,3,11,10,7,9,0,2,6] [] [] t128447 = true := by
  dsimp only [t128447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165195_ok,t165196_ok,t165197_ok]
  decide +kernel
def t128446 : CertTree := (.conflictDup 0 3 6 8)
theorem t128446_ok : checkTreeNode 12 85 12 [1,4,11,3,0,10,7,9,0,2,6] [] [] t128446 = true := by
  decide +kernel
def t128445 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128445_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,7,9,0,2,6] [11] [] t128445 = true := by
  decide +kernel
def t128444 : CertTree := (.conflictDup 6 8 8 11)
theorem t128444_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,7,11,10,2,6] [] [] t128444 = true := by
  decide +kernel
def t128443 : CertTree := (.advance 8 10 t165194)
theorem t128443_ok : checkTreeNode 12 85 12 [1,4,0,3,11,9,7,0,10,2,6] [] [] t128443 = true := by
  dsimp only [t128443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165194_ok]
  decide +kernel
def t128442 : CertTree := (.conflictDup 1 4 8 11)
theorem t128442_ok : checkTreeNode 12 85 12 [1,4,11,3,0,9,7,0,10,2,6] [] [] t128442 = true := by
  decide +kernel
def t128441 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t128441_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,7,0,10,2,6] [11] [] t128441 = true := by
  decide +kernel
def t128440 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t128440_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,7,10,11,2,6] [] [] t128440 = true := by
  decide +kernel
def t128439 : CertTree := (.branch false t165191 [(2,t165192),(8,t165193)])
theorem t128439_ok : checkTreeNode 12 85 12 [1,4,0,3,11,9,7,10,0,2,6] [] [] t128439 = true := by
  dsimp only [t128439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165191_ok,t165192_ok,t165193_ok]
  decide +kernel
def t128438 : CertTree := (.conflictDup 0 3 5 7)
theorem t128438_ok : checkTreeNode 12 85 12 [1,4,11,3,0,9,7,10,0,2,6] [] [] t128438 = true := by
  decide +kernel
def t128437 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128437_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,7,10,0,2,6] [11] [] t128437 = true := by
  decide +kernel
def t128436 : CertTree := (.conflictDup 4 6 8 11)
theorem t128436_ok : checkTreeNode 12 85 12 [1,4,0,3,10,9,7,0,11,2,6] [] [] t128436 = true := by
  decide +kernel
def t128435 : CertTree := (.branch false t165188 [(2,t165189),(8,t165190)])
theorem t128435_ok : checkTreeNode 12 85 12 [1,4,0,3,10,9,7,11,0,2,6] [] [] t128435 = true := by
  dsimp only [t128435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165188_ok,t165189_ok,t165190_ok]
  decide +kernel
def t128434 : CertTree := (.conflictDup 0 3 5 7)
theorem t128434_ok : checkTreeNode 12 85 12 [1,4,11,3,10,9,7,0,0,2,6] [] [] t128434 = true := by
  decide +kernel
def t128433 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128433_ok : checkTreeNode 12 85 12 [1,4,0,3,10,9,7,0,0,2,6] [11] [] t128433 = true := by
  decide +kernel
def t128432 : CertTree := (.conflictDup 4 6 8 11)
theorem t128432_ok : checkTreeNode 12 85 12 [1,4,0,3,9,10,7,0,11,2,6] [] [] t128432 = true := by
  decide +kernel
def t128431 : CertTree := (.advance 3 5 t165187)
theorem t128431_ok : checkTreeNode 12 85 12 [1,4,0,3,9,10,7,11,0,2,6] [] [] t128431 = true := by
  dsimp only [t128431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165187_ok]
  decide +kernel
def t128430 : CertTree := (.conflictDup 0 4 4 6)
theorem t128430_ok : checkTreeNode 12 85 12 [1,4,11,3,9,10,7,0,0,2,6] [] [] t128430 = true := by
  decide +kernel
def t128429 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128429_ok : checkTreeNode 12 85 12 [1,4,0,3,9,10,7,0,0,2,6] [11] [] t128429 = true := by
  decide +kernel
def t128428 : CertTree := (.conflictDup 5 7 8 11)
theorem t128428_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,11,9,10,2,6] [] [] t128428 = true := by
  decide +kernel
def t128427 : CertTree := (.conflictDup 4 6 8 11)
theorem t128427_ok : checkTreeNode 12 85 12 [1,4,0,3,11,7,0,9,10,2,6] [] [] t128427 = true := by
  decide +kernel
def t128426 : CertTree := (.conflictDup 1 4 8 11)
theorem t128426_ok : checkTreeNode 12 85 12 [1,4,11,3,0,7,0,9,10,2,6] [] [] t128426 = true := by
  decide +kernel
def t128425 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t128425_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,0,9,10,2,6] [11] [] t128425 = true := by
  decide +kernel
def t128424 : CertTree := (.conflictDup 6 8 8 11)
theorem t128424_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,10,9,11,2,6] [] [] t128424 = true := by
  decide +kernel
def t128423 : CertTree := (.branch false t165184 [(2,t165185),(8,t165186)])
theorem t128423_ok : checkTreeNode 12 85 12 [1,4,0,3,11,7,10,9,0,2,6] [] [] t128423 = true := by
  dsimp only [t128423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165184_ok,t165185_ok,t165186_ok]
  decide +kernel
def t128422 : CertTree := (.conflictDup 0 4 6 8)
theorem t128422_ok : checkTreeNode 12 85 12 [1,4,11,3,0,7,10,9,0,2,6] [] [] t128422 = true := by
  decide +kernel
def t128421 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128421_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,10,9,0,2,6] [11] [] t128421 = true := by
  decide +kernel
def t128420 : CertTree := (.conflictDup 3 5 8 10)
theorem t128420_ok : checkTreeNode 12 85 12 [1,4,0,3,10,7,0,9,11,2,6] [] [] t128420 = true := by
  decide +kernel
def t128419 : CertTree := (.conflictDup 3 6 6 8)
theorem t128419_ok : checkTreeNode 12 85 12 [1,4,0,3,10,7,11,9,0,2,6] [] [] t128419 = true := by
  decide +kernel
def t128418 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t128418_ok : checkTreeNode 12 85 12 [1,4,11,3,10,7,0,9,0,2,6] [] [] t128418 = true := by
  decide +kernel
def t128417 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128417_ok : checkTreeNode 12 85 12 [1,4,0,3,10,7,0,9,0,2,6] [11] [] t128417 = true := by
  decide +kernel
def t128416 : CertTree := (.advance 8 10 t165183)
theorem t128416_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,9,11,10,2,6] [] [] t128416 = true := by
  dsimp only [t128416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165183_ok]
  decide +kernel
def t128415 : CertTree := (.conflictDup 4 6 8 11)
theorem t128415_ok : checkTreeNode 12 85 12 [1,4,0,3,11,7,9,0,10,2,6] [] [] t128415 = true := by
  decide +kernel
def t128414 : CertTree := (.conflictDup 1 4 8 11)
theorem t128414_ok : checkTreeNode 12 85 12 [1,4,11,3,0,7,9,0,10,2,6] [] [] t128414 = true := by
  decide +kernel
def t128413 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t128413_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,9,0,10,2,6] [11] [] t128413 = true := by
  decide +kernel
def t128412 : CertTree := (.conflictDup 6 8 8 11)
theorem t128412_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,9,10,11,2,6] [] [] t128412 = true := by
  decide +kernel
def t128411 : CertTree := (.branch false t165180 [(2,t165181),(8,t165182)])
theorem t128411_ok : checkTreeNode 12 85 12 [1,4,0,3,11,7,9,10,0,2,6] [] [] t128411 = true := by
  dsimp only [t128411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165180_ok,t165181_ok,t165182_ok]
  decide +kernel
def t128410 : CertTree := (.conflictDup 0 4 6 8)
theorem t128410_ok : checkTreeNode 12 85 12 [1,4,11,3,0,7,9,10,0,2,6] [] [] t128410 = true := by
  decide +kernel
def t128409 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128409_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,9,10,0,2,6] [11] [] t128409 = true := by
  decide +kernel
def t128408 : CertTree := (.conflictDup 3 5 8 10)
theorem t128408_ok : checkTreeNode 12 85 12 [1,4,0,3,10,7,9,0,11,2,6] [] [] t128408 = true := by
  decide +kernel
def t128407 : CertTree := (.conflictDup 3 6 6 8)
theorem t128407_ok : checkTreeNode 12 85 12 [1,4,0,3,10,7,9,11,0,2,6] [] [] t128407 = true := by
  decide +kernel
def t128406 : CertTree := (.conflictDup 0 3 5 7)
theorem t128406_ok : checkTreeNode 12 85 12 [1,4,11,3,10,7,9,0,0,2,6] [] [] t128406 = true := by
  decide +kernel
def t128405 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128405_ok : checkTreeNode 12 85 12 [1,4,0,3,10,7,9,0,0,2,6] [11] [] t128405 = true := by
  decide +kernel
def t128404 : CertTree := (.conflictDup 3 6 8 11)
theorem t128404_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,0,10,11,2,6] [] [] t128404 = true := by
  decide +kernel
def t128403 : CertTree := (.advance 3 5 t165179)
theorem t128403_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,11,10,0,2,6] [] [] t128403 = true := by
  dsimp only [t128403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165179_ok]
  decide +kernel
def t128402 : CertTree := (.conflictDup 0 3 4 6)
theorem t128402_ok : checkTreeNode 12 85 12 [1,4,11,3,9,7,0,10,0,2,6] [] [] t128402 = true := by
  decide +kernel
def t128401 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128401_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,0,10,0,2,6] [11] [] t128401 = true := by
  decide +kernel
def t128400 : CertTree := (.conflictDup 3 6 8 11)
theorem t128400_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,10,0,11,2,6] [] [] t128400 = true := by
  decide +kernel
def t128399 : CertTree := (.advance 3 5 t165178)
theorem t128399_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,10,11,0,2,6] [] [] t128399 = true := by
  dsimp only [t128399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165178_ok]
  decide +kernel
def t128398 : CertTree := (.conflictDup 0 3 4 6)
theorem t128398_ok : checkTreeNode 12 85 12 [1,4,11,3,9,7,10,0,0,2,6] [] [] t128398 = true := by
  decide +kernel
def t128397 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128397_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,10,0,0,2,6] [11] [] t128397 = true := by
  decide +kernel
def t91166 : CertTree := (.dual 8 [(1,p 0x89e39482c518820c2),(1,p 0x318c)] [])
theorem t91166_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,9,7,10,2,6] [] [] t91166 = true := by
  decide +kernel
def t91165 : CertTree := (.branch false t128461 [(2,t128462),(4,t128463),(8,t128464)])
theorem t91165_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,9,7,0,2,6] [] [] t91165 = true := by
  dsimp only [t91165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128461_ok,t128462_ok,t128463_ok,t128464_ok]
  decide +kernel
def t91164 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91164_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,9,7,0,2,6] [] [] t91164 = true := by
  decide +kernel
def t91163 : CertTree := (.dual 10002 [(417,p 0x5cb4a05a4e4511ca40a51852882942),(833,p 0xb92940949c8962948),(2083,p 0x94a47962948)] [])
theorem t91163_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,9,7,0,2,6] [] [] t91163 = true := by
  decide +kernel
def t91162 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t91162_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,9,7,0,2,6] [10] [] t91162 = true := by
  decide +kernel
def t91161 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t91161_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,0,7,10,2,6] [] [] t91161 = true := by
  decide +kernel
def t91160 : CertTree := (.branch false t128457 [(2,t128458),(4,t128459),(8,t128460)])
theorem t91160_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,10,7,0,2,6] [] [] t91160 = true := by
  dsimp only [t91160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128457_ok,t128458_ok,t128459_ok,t128460_ok]
  decide +kernel
def t91159 : CertTree := (.branch false t128453 [(2,t128454),(6,t128455),(8,t128456)])
theorem t91159_ok : checkTreeNode 12 85 11 [1,4,0,3,10,9,0,7,0,2,6] [] [] t91159 = true := by
  dsimp only [t91159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128453_ok,t128454_ok,t128455_ok,t128456_ok]
  decide +kernel
def t91158 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a2948),(2,p 0x739c294a)] [])
theorem t91158_ok : checkTreeNode 12 85 11 [1,4,10,3,0,9,0,7,0,2,6] [] [] t91158 = true := by
  decide +kernel
def t91157 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91157_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,0,7,0,2,6] [10] [] t91157 = true := by
  decide +kernel
def t91156 : CertTree := (.conflictDup 3 5 8 10)
theorem t91156_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,0,7,10,2,6] [] [] t91156 = true := by
  decide +kernel
def t91155 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91155_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,10,7,0,2,6] [] [] t91155 = true := by
  decide +kernel
def t91154 : CertTree := (.branch false t128449 [(2,t128450),(6,t128451),(8,t128452)])
theorem t91154_ok : checkTreeNode 12 85 11 [1,4,0,3,9,10,0,7,0,2,6] [] [] t91154 = true := by
  dsimp only [t91154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128449_ok,t128450_ok,t128451_ok,t128452_ok]
  decide +kernel
def t91153 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t91153_ok : checkTreeNode 12 85 11 [1,4,10,3,9,0,0,7,0,2,6] [] [] t91153 = true := by
  decide +kernel
def t91152 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t91152_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,0,7,0,2,6] [10] [] t91152 = true := by
  decide +kernel
def t91151 : CertTree := (.conflictDup 6 8 8 11)
theorem t91151_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,7,10,9,2,6] [] [] t91151 = true := by
  decide +kernel
def t91150 : CertTree := (.conflictDup 5 7 8 11)
theorem t91150_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,7,0,9,2,6] [] [] t91150 = true := by
  decide +kernel
def t91149 : CertTree := (.dual 8 [(1,p 0x2e520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t91149_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,7,0,9,2,6] [] [] t91149 = true := by
  decide +kernel
def t91148 : CertTree := (.conflictDup 1 4 8 11)
theorem t91148_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,7,0,9,2,6] [] [] t91148 = true := by
  decide +kernel
def t91147 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t91147_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,7,0,9,2,6] [10] [] t91147 = true := by
  decide +kernel
def t91146 : CertTree := (.dual 8 [(1,p 0x89e39482c518820c2),(1,p 0x318c)] [])
theorem t91146_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,7,9,10,2,6] [] [] t91146 = true := by
  decide +kernel
def t91145 : CertTree := (.branch false t128445 [(2,t128446),(4,t128447),(8,t128448)])
theorem t91145_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,7,9,0,2,6] [] [] t91145 = true := by
  dsimp only [t91145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128445_ok,t128446_ok,t128447_ok,t128448_ok]
  decide +kernel
def t91144 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91144_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,7,9,0,2,6] [] [] t91144 = true := by
  decide +kernel
def t91143 : CertTree := (.dual 10002 [(417,p 0x5cb4a05a4e4511ca40a51852882942),(833,p 0xb92940949c8962948),(2083,p 0x94a47962948)] [])
theorem t91143_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,7,9,0,2,6] [] [] t91143 = true := by
  decide +kernel
def t91142 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t91142_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,7,9,0,2,6] [10] [] t91142 = true := by
  decide +kernel
def t91141 : CertTree := (.branch false t128441 [(2,t128442),(4,t128443),(7,t128444)])
theorem t91141_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,7,0,10,2,6] [] [] t91141 = true := by
  dsimp only [t91141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128441_ok,t128442_ok,t128443_ok,t128444_ok]
  decide +kernel
def t91140 : CertTree := (.branch false t128437 [(2,t128438),(4,t128439),(8,t128440)])
theorem t91140_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,7,10,0,2,6] [] [] t91140 = true := by
  dsimp only [t91140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128437_ok,t128438_ok,t128439_ok,t128440_ok]
  decide +kernel
def t91139 : CertTree := (.branch false t128433 [(2,t128434),(7,t128435),(8,t128436)])
theorem t91139_ok : checkTreeNode 12 85 11 [1,4,0,3,10,9,7,0,0,2,6] [] [] t91139 = true := by
  dsimp only [t91139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128433_ok,t128434_ok,t128435_ok,t128436_ok]
  decide +kernel
def t91138 : CertTree := (.dual 5 [(1,p 0xba2420e21061e2948),(1,p 0x1544841c294a)] [])
theorem t91138_ok : checkTreeNode 12 85 11 [1,4,10,3,0,9,7,0,0,2,6] [] [] t91138 = true := by
  decide +kernel
def t91137 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t91137_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,7,0,0,2,6] [10] [] t91137 = true := by
  decide +kernel
def t91136 : CertTree := (.conflictDup 3 5 8 10)
theorem t91136_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,7,0,10,2,6] [] [] t91136 = true := by
  decide +kernel
def t91135 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91135_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,7,10,0,2,6] [] [] t91135 = true := by
  decide +kernel
def t91134 : CertTree := (.branch false t128429 [(2,t128430),(7,t128431),(8,t128432)])
theorem t91134_ok : checkTreeNode 12 85 11 [1,4,0,3,9,10,7,0,0,2,6] [] [] t91134 = true := by
  dsimp only [t91134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128429_ok,t128430_ok,t128431_ok,t128432_ok]
  decide +kernel
def t91133 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t91133_ok : checkTreeNode 12 85 11 [1,4,10,3,9,0,7,0,0,2,6] [] [] t91133 = true := by
  decide +kernel
def t91132 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t91132_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,7,0,0,2,6] [10] [] t91132 = true := by
  decide +kernel
def t91131 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t91131_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,0,10,9,2,6] [] [] t91131 = true := by
  decide +kernel
def t91130 : CertTree := (.conflictDup 5 7 8 11)
theorem t91130_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,10,0,9,2,6] [] [] t91130 = true := by
  decide +kernel
def t91129 : CertTree := (.conflictDup 4 6 8 11)
theorem t91129_ok : checkTreeNode 12 85 11 [1,4,0,3,10,7,0,0,9,2,6] [] [] t91129 = true := by
  decide +kernel
def t91128 : CertTree := (.conflictDup 1 4 8 11)
theorem t91128_ok : checkTreeNode 12 85 11 [1,4,10,3,0,7,0,0,9,2,6] [] [] t91128 = true := by
  decide +kernel
def t91127 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t91127_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,0,0,9,2,6] [10] [] t91127 = true := by
  decide +kernel
def t91126 : CertTree := (.branch false t128425 [(2,t128426),(4,t128427),(6,t128428)])
theorem t91126_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,0,9,10,2,6] [] [] t91126 = true := by
  dsimp only [t91126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128425_ok,t128426_ok,t128427_ok,t128428_ok]
  decide +kernel
def t91125 : CertTree := (.branch false t128421 [(2,t128422),(4,t128423),(8,t128424)])
theorem t91125_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,10,9,0,2,6] [] [] t91125 = true := by
  dsimp only [t91125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128421_ok,t128422_ok,t128423_ok,t128424_ok]
  decide +kernel
def t91124 : CertTree := (.branch false t128417 [(2,t128418),(6,t128419),(8,t128420)])
theorem t91124_ok : checkTreeNode 12 85 11 [1,4,0,3,10,7,0,9,0,2,6] [] [] t91124 = true := by
  dsimp only [t91124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128417_ok,t128418_ok,t128419_ok,t128420_ok]
  decide +kernel
def t91123 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t91123_ok : checkTreeNode 12 85 11 [1,4,10,3,0,7,0,9,0,2,6] [] [] t91123 = true := by
  decide +kernel
def t91122 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91122_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,0,9,0,2,6] [10] [] t91122 = true := by
  decide +kernel
def t91121 : CertTree := (.branch false t128413 [(2,t128414),(4,t128415),(7,t128416)])
theorem t91121_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,9,0,10,2,6] [] [] t91121 = true := by
  dsimp only [t91121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128413_ok,t128414_ok,t128415_ok,t128416_ok]
  decide +kernel
def t91120 : CertTree := (.branch false t128409 [(2,t128410),(4,t128411),(8,t128412)])
theorem t91120_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,9,10,0,2,6] [] [] t91120 = true := by
  dsimp only [t91120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128409_ok,t128410_ok,t128411_ok,t128412_ok]
  decide +kernel
def t91119 : CertTree := (.branch false t128405 [(2,t128406),(7,t128407),(8,t128408)])
theorem t91119_ok : checkTreeNode 12 85 11 [1,4,0,3,10,7,9,0,0,2,6] [] [] t91119 = true := by
  dsimp only [t91119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128405_ok,t128406_ok,t128407_ok,t128408_ok]
  decide +kernel
def t91118 : CertTree := (.dual 5 [(1,p 0xba2420e21061e2948),(1,p 0x1544841c294a)] [])
theorem t91118_ok : checkTreeNode 12 85 11 [1,4,10,3,0,7,9,0,0,2,6] [] [] t91118 = true := by
  decide +kernel
def t91117 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t91117_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,9,0,0,2,6] [10] [] t91117 = true := by
  decide +kernel
def t91116 : CertTree := (.conflictDup 3 5 8 10)
theorem t91116_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,0,0,10,2,6] [] [] t91116 = true := by
  decide +kernel
def t91115 : CertTree := (.branch false t128401 [(2,t128402),(6,t128403),(8,t128404)])
theorem t91115_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,0,10,0,2,6] [] [] t91115 = true := by
  dsimp only [t91115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128401_ok,t128402_ok,t128403_ok,t128404_ok]
  decide +kernel
def t91114 : CertTree := (.branch false t128397 [(2,t128398),(7,t128399),(8,t128400)])
theorem t91114_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,10,0,0,2,6] [] [] t91114 = true := by
  dsimp only [t91114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128397_ok,t128398_ok,t128399_ok,t128400_ok]
  decide +kernel
def t91113 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t91113_ok : checkTreeNode 12 85 11 [1,4,10,3,9,7,0,0,0,2,6] [] [] t91113 = true := by
  decide +kernel
def t91112 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t91112_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,0,0,0,2,6] [10] [] t91112 = true := by
  decide +kernel
def t54835 : CertTree := (.dual 10003 [(1429,p 0x2689e31482c418820c2),(1428,p 0x79a294a)] [])
theorem t54835_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,0,7,9,2,6] [] [] t54835 = true := by
  decide +kernel
def t54834 : CertTree := (.branch false t91162 [(2,t91163),(4,t91164),(5,t91165),(8,t91166)])
theorem t54834_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,9,7,0,2,6] [] [] t54834 = true := by
  dsimp only [t54834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91162_ok,t91163_ok,t91164_ok,t91165_ok,t91166_ok]
  decide +kernel
def t54833 : CertTree := (.branch false t91157 [(2,t91158),(4,t91159),(6,t91160),(8,t91161)])
theorem t54833_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,0,7,0,2,6] [] [] t54833 = true := by
  dsimp only [t54833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91157_ok,t91158_ok,t91159_ok,t91160_ok,t91161_ok]
  decide +kernel
def t54832 : CertTree := (.branch false t91152 [(2,t91153),(5,t91154),(6,t91155),(8,t91156)])
theorem t54832_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,0,7,0,2,6] [] [] t54832 = true := by
  dsimp only [t54832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91152_ok,t91153_ok,t91154_ok,t91155_ok,t91156_ok]
  decide +kernel
def t54831 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t54831_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,0,7,0,2,6] [] [] t54831 = true := by
  decide +kernel
def t54830 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t54830_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,0,7,0,2,6] [9] [] t54830 = true := by
  decide +kernel
def t54829 : CertTree := (.branch false t91147 [(2,t91148),(4,t91149),(5,t91150),(7,t91151)])
theorem t54829_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,7,0,9,2,6] [] [] t54829 = true := by
  dsimp only [t54829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91147_ok,t91148_ok,t91149_ok,t91150_ok,t91151_ok]
  decide +kernel
def t54828 : CertTree := (.branch false t91142 [(2,t91143),(4,t91144),(5,t91145),(8,t91146)])
theorem t54828_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,7,9,0,2,6] [] [] t54828 = true := by
  dsimp only [t54828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91142_ok,t91143_ok,t91144_ok,t91145_ok,t91146_ok]
  decide +kernel
def t54827 : CertTree := (.branch false t91137 [(2,t91138),(4,t91139),(7,t91140),(8,t91141)])
theorem t54827_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,7,0,0,2,6] [] [] t54827 = true := by
  dsimp only [t54827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91137_ok,t91138_ok,t91139_ok,t91140_ok,t91141_ok]
  decide +kernel
def t54826 : CertTree := (.branch false t91132 [(2,t91133),(5,t91134),(7,t91135),(8,t91136)])
theorem t54826_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,7,0,0,2,6] [] [] t54826 = true := by
  dsimp only [t54826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91132_ok,t91133_ok,t91134_ok,t91135_ok,t91136_ok]
  decide +kernel
def t54825 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t54825_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,7,0,0,2,6] [] [] t54825 = true := by
  decide +kernel
def t54824 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t54824_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,7,0,0,2,6] [9] [] t54824 = true := by
  decide +kernel
def t54823 : CertTree := (.branch false t91127 [(2,t91128),(4,t91129),(6,t91130),(7,t91131)])
theorem t54823_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,0,0,9,2,6] [] [] t54823 = true := by
  dsimp only [t54823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91127_ok,t91128_ok,t91129_ok,t91130_ok,t91131_ok]
  decide +kernel
def t54822 : CertTree := (.branch false t91122 [(2,t91123),(4,t91124),(6,t91125),(8,t91126)])
theorem t54822_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,0,9,0,2,6] [] [] t54822 = true := by
  dsimp only [t54822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91122_ok,t91123_ok,t91124_ok,t91125_ok,t91126_ok]
  decide +kernel
def t54821 : CertTree := (.branch false t91117 [(2,t91118),(4,t91119),(7,t91120),(8,t91121)])
theorem t54821_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,9,0,0,2,6] [] [] t54821 = true := by
  dsimp only [t54821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91117_ok,t91118_ok,t91119_ok,t91120_ok,t91121_ok]
  decide +kernel
def t54820 : CertTree := (.branch false t91112 [(2,t91113),(6,t91114),(7,t91115),(8,t91116)])
theorem t54820_ok : checkTreeNode 12 85 10 [1,4,0,3,9,7,0,0,0,2,6] [] [] t54820 = true := by
  dsimp only [t54820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91112_ok,t91113_ok,t91114_ok,t91115_ok,t91116_ok]
  decide +kernel
def t54819 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t54819_ok : checkTreeNode 12 85 10 [1,4,9,3,0,7,0,0,0,2,6] [] [] t54819 = true := by
  decide +kernel
def t54818 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t54818_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,0,0,0,2,6] [9] [] t54818 = true := by
  decide +kernel
def t29240 : CertTree := (.branch false t54830 [(2,t54831),(4,t54832),(5,t54833),(6,t54834),(8,t54835)])
theorem t29240_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,0,7,0,2,6] [] [] t29240 = true := by
  dsimp only [t29240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54830_ok,t54831_ok,t54832_ok,t54833_ok,t54834_ok,t54835_ok]
  decide +kernel
def t29239 : CertTree := (.branch false t54824 [(2,t54825),(4,t54826),(5,t54827),(7,t54828),(8,t54829)])
theorem t29239_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,7,0,0,2,6] [] [] t29239 = true := by
  dsimp only [t29239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54824_ok,t54825_ok,t54826_ok,t54827_ok,t54828_ok,t54829_ok]
  decide +kernel
def t29238 : CertTree := (.branch false t54818 [(2,t54819),(4,t54820),(6,t54821),(7,t54822),(8,t54823)])
theorem t29238_ok : checkTreeNode 12 85 9 [1,4,0,3,0,7,0,0,0,2,6] [] [] t29238 = true := by
  dsimp only [t29238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54818_ok,t54819_ok,t54820_ok,t54821_ok,t54822_ok,t54823_ok]
  decide +kernel
def t29237 : CertTree := (.dual 10002 [(833,p 0x5d120e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a),(834,p 0x39ce)] [])
theorem t29237_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,0,0,8,2,7] [] [] t29237 = true := by
  decide +kernel
def t29236 : CertTree := (.dual 10001 [(323,p 0xb96941728e622414834618830c2),(322,p 0xb96941520e61e39482c418820c2),(645,p 0xb96941120e61e314824418820c2)] [])
theorem t29236_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,0,8,0,2,7] [] [] t29236 = true := by
  decide +kernel
def t29235 : CertTree := (.dual 13 [(1,p 0xbae520e21061e39482c418820c2),(1,p 0xbaa420e21061e394824418820c2)] [])
theorem t29235_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,8,0,0,2,7] [] [] t29235 = true := by
  decide +kernel
def t29234 : CertTree := (.dual 9998 [(417,p 0xbaea94730839441c834618830c2),(416,p 0xbaea90730839439c834618830c2),(1250,p 0xaa239ce)] [])
theorem t29234_ok : checkTreeNode 12 85 9 [1,4,0,3,8,6,0,0,0,2,7] [] [] t29234 = true := by
  decide +kernel
def t29233 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t29233_ok : checkTreeNode 12 85 9 [1,4,8,3,0,6,0,0,0,2,7] [] [] t29233 = true := by
  decide +kernel
def t29232 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t29232_ok : checkTreeNode 12 85 9 [1,4,0,3,0,6,0,0,0,2,7] [8] [] t29232 = true := by
  decide +kernel
def t14867 : CertTree := (.dual 10002 [(1667,p 0xaa279a294824418820c2),(3333,p 0x2279a294a),(1667,p 0x79a294a)] [])
theorem t14867_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,0,0,7,2,6] [] [] t14867 = true := by
  decide +kernel
def t14866 : CertTree := (.advance 9 11 t29240)
theorem t14866_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,0,7,0,2,6] [] [] t14866 = true := by
  dsimp only [t14866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29240_ok]
  decide +kernel
def t14865 : CertTree := (.advance 9 11 t29239)
theorem t14865_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,7,0,0,2,6] [] [] t14865 = true := by
  dsimp only [t14865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29239_ok]
  decide +kernel
def t14864 : CertTree := (.advance 9 11 t29238)
theorem t14864_ok : checkTreeNode 12 85 8 [1,4,0,3,0,7,0,0,0,2,6] [] [] t14864 = true := by
  dsimp only [t14864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29238_ok]
  decide +kernel
def t14863 : CertTree := (.dual 9 [(1,p 0x175d344731439882c518828c2),(1,p 0x2a89e318c),(1,p 0x89e318c)] [])
theorem t14863_ok : checkTreeNode 12 85 8 [1,4,0,3,7,0,0,0,0,2,6] [] [] t14863 = true := by
  decide +kernel
def t14862 : CertTree := (.dual 48 [(2,p 0x175d74d11ca40c51852882942),(1,p 0x5d74d13c62902946),(2,p 0x2eba289e3148),(3,p 0x2e8a279a2948),(1,p 0x2279a294a)] [])
theorem t14862_ok : checkTreeNode 12 85 8 [1,4,7,3,0,0,0,0,0,2,6] [] [] t14862 = true := by
  decide +kernel
def t14861 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t14861_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,0,0,0,2,6] [7] [] t14861 = true := by
  decide +kernel
def t14860 : CertTree := (.branch false t29232 [(2,t29233),(4,t29234),(6,t29235),(7,t29236),(8,t29237)])
theorem t14860_ok : checkTreeNode 12 85 8 [1,4,0,3,0,6,0,0,0,2,7] [] [] t14860 = true := by
  dsimp only [t14860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29232_ok,t29233_ok,t29234_ok,t29235_ok,t29236_ok,t29237_ok]
  decide +kernel
def t14859 : CertTree := (.dual 10002 [(1667,p 0x5cb5a85ad25d120e61e314824418820c2),(1666,p 0xb96b50739c294a)] [])
theorem t14859_ok : checkTreeNode 12 85 8 [1,4,0,3,0,6,0,0,7,2,0] [] [] t14859 = true := by
  decide +kernel
def t14858 : CertTree := (.dual 10004 [(146,p 0x5cb5a8b9694172ce62241483c718830c2),(631,p 0x5cb5a8b96941520e61e39482c518820c2),(485,p 0x5cb5a8b96941120e61e314824418820c2),(49,p 0x172d6a14948f1ce6162948),(48,p 0x5cb5a852521ce7162948),(49,p 0xb96b50a4a439ce),(4369,p 0x5ad6)] [])
theorem t14858_ok : checkTreeNode 12 85 8 [1,4,0,3,0,6,0,7,0,2,0] [] [] t14858 = true := by
  decide +kernel
def t14857 : CertTree := (.dual 10003 [(556,p 0x5cb5a8bae520e21061e394824418820c2),(1111,p 0x5cb5a8baa420e21061e394824418820c2)] [])
theorem t14857_ok : checkTreeNode 12 85 8 [1,4,0,3,0,6,7,0,0,2,0] [] [] t14857 = true := by
  decide +kernel
def t14856 : CertTree := (.dual 10 [(1,p 0x5cb5a8baea90730839439c834518828c2),(1,p 0x5cb5a8aa239ce)] [])
theorem t14856_ok : checkTreeNode 12 85 8 [1,4,0,3,7,6,0,0,0,2,0] [] [] t14856 = true := by
  decide +kernel
def t14855 : CertTree := (.dual 48 [(2,p 0x5cb5a8baeb9273111ca40c51852882942),(1,p 0x172d6a2eba641cc3c62902946),(2,p 0xb96b5175d120e61e3148),(3,p 0xb96b5174511ce61a2948),(1,p 0x2e5ad444739c294a),(15,p 0x5ad6)] [])
theorem t14855_ok : checkTreeNode 12 85 8 [1,4,7,3,0,6,0,0,0,2,0] [] [] t14855 = true := by
  decide +kernel
def t14854 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e622394834518828c2),(1,p 0xb96b5175d320e61e31482c418820c2),(2,p 0xb96b5175d120e61e314824418820c2),(3,p 0xb96b5174511ce61a29481c318818c2),(1,p 0x2e5ad444739c294a),(15,p 0x5ad6)] [])
theorem t14854_ok : checkTreeNode 12 85 8 [1,4,0,3,0,6,0,0,0,2,0] [7] [] t14854 = true := by
  decide +kernel
def t6945 : CertTree := (.branch false t14861 [(2,t14862),(4,t14863),(5,t14864),(6,t14865),(7,t14866),(8,t14867)])
theorem t6945_ok : checkTreeNode 12 85 7 [1,4,0,3,0,0,0,0,0,2,6] [] [] t6945 = true := by
  dsimp only [t6945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14861_ok,t14862_ok,t14863_ok,t14864_ok,t14865_ok,t14866_ok,t14867_ok]
  decide +kernel
def t6944 : CertTree := (.dual 10001 [(127,p 0xb96b50b5a4baa89e39482c518828c2),(379,p 0xb96b50b5a4baa89e39482c418820c2),(127,p 0xb96b50b5a4baa79e39482c418820c2),(886,p 0xb96b50b5a4aa279a314824418820c2),(1519,p 0x172d6a2279a294a),(253,p 0x5cb5a879a294a),(380,p 0x172d6a1e318c),(253,p 0x5cb5a839ce)] [])
theorem t6944_ok : checkTreeNode 12 85 7 [1,4,0,3,0,0,0,0,6,2,0] [] [] t6944 = true := by
  decide +kernel
def t6943 : CertTree := (.dual 8 [(1,p 0xb96b5172d282a89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t6943_ok : checkTreeNode 12 85 7 [1,4,0,3,0,0,0,6,0,2,0] [] [] t6943 = true := by
  decide +kernel
def t6942 : CertTree := (.dual 8 [(1,p 0xb96b5175ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t6942_ok : checkTreeNode 12 85 7 [1,4,0,3,0,0,6,0,0,2,0] [] [] t6942 = true := by
  decide +kernel
def t6941 : CertTree := (.branch false t14854 [(2,t14855),(4,t14856),(6,t14857),(7,t14858),(8,t14859),(10,t14860)])
theorem t6941_ok : checkTreeNode 12 85 7 [1,4,0,3,0,6,0,0,0,2,0] [] [] t6941 = true := by
  dsimp only [t6941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14854_ok,t14855_ok,t14856_ok,t14857_ok,t14858_ok,t14859_ok,t14860_ok]
  decide +kernel
def t6940 : CertTree := (.dual 9998 [(345,p 0xb96b5175d7448314398834518828c2),(345,p 0xb96b5175d5448314398834518828c2),(344,p 0xb96b5175d544731439882c518828c2),(690,p 0x5cb5a8aa279a318a)] [])
theorem t6940_ok : checkTreeNode 12 85 7 [1,4,0,3,6,0,0,0,0,2,0] [] [] t6940 = true := by
  decide +kernel
def t6939 : CertTree := (.dual 48 [(2,p 0xb96b5175d74d11ca40c51852882942),(1,p 0x2e5ad45d74d13c62902946),(2,p 0x172d6a2eba289e3148),(3,p 0x172d6a2e8a279a2948),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t6939_ok : checkTreeNode 12 85 7 [1,4,6,3,0,0,0,0,0,2,0] [] [] t6939 = true := by
  decide +kernel
def t6938 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae9a2394834518828c2),(1,p 0x172d6a2eba689e31482c418820c2),(2,p 0x172d6a2eba289e314824418820c2),(3,p 0x172d6a2e8a279a29481c318818c2),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t6938_ok : checkTreeNode 12 85 7 [1,4,0,3,0,0,0,0,0,2,0] [6] [] t6938 = true := by
  decide +kernel
def t2620 : CertTree := (.branch false t6938 [(2,t6939),(4,t6940),(5,t6941),(6,t6942),(7,t6943),(8,t6944),(10,t6945)])
theorem t2620_ok : checkTreeNode 12 85 6 [1,4,0,3,0,0,0,0,0,2,0] [] [] t2620 = true := by
  dsimp only [t2620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6938_ok,t6939_ok,t6940_ok,t6941_ok,t6942_ok,t6943_ok,t6944_ok,t6945_ok]
  decide +kernel
def t805 : CertTree := (.dual 10002 [(531,p 0x172d6a2ebae99062873106962882),(439,p 0x172d6a2eba688e62873106962882),(151,p 0x172d6a2ea9e68c628631048a1082),(19,p 0x5cb5a8ba679a318a18c40a1082),(15,p 0x5cb5a8aa679a318a18c40a1082),(19,p 0x5cb5a8aa279a318a18c40a1082),(351,p 0xb96b51544f18c60a1082),(195,p 0x2e5ad444f18c60a1082),(20,p 0xb96b50f18c60a1082),(317,p 0x2e5ad41ce70a1082),(34,p 0x172d6a0a1082)] [])
theorem t805_ok : checkTreeNode 12 85 5 [1,0,0,3,4,0,0,0,0,2,0] [] [] t805 = true := by
  decide +kernel
def t804 : CertTree := (.dual 10001 [(60,p 0x172d6a2eba689e39481ca3162882),(181,p 0x172d6a2eba689e39481ca3122082),(964,p 0x172d6a2eba689e314814a3122082),(60,p 0x172d6a2eaa689e314814a3122082),(181,p 0x172d6a2e9a289e314814a3122082),(120,p 0xb96b5174513cd14a4122082),(121,p 0x2e5ad44d144f14a50e1882)] [])
theorem t804_ok : checkTreeNode 12 85 5 [1,0,4,3,0,0,0,0,0,2,0] [] [] t804 = true := by
  decide +kernel
def t803 : CertTree := (.advance 0 2 t2620)
theorem t803_ok : checkTreeNode 12 85 5 [1,4,0,3,0,0,0,0,0,2,0] [] [] t803 = true := by
  dsimp only [t803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2620_ok]
  decide +kernel
end Pure12L85
