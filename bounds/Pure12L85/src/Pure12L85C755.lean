import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210231 : CertTree := (.conflictDup 0 3 8 11)
theorem t210231_ok : checkTreeNode 12 85 17 [1,2,16,11,7,6,8,12,10,5,4] [] [] t210231 = true := by
  decide +kernel
def t210230 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210230_ok : checkTreeNode 12 85 17 [1,2,0,11,7,6,8,12,10,5,4] [16] [] t210230 = true := by
  decide +kernel
def t208218 : CertTree := (.conflictDup 0 4 7 10)
theorem t208218_ok : checkTreeNode 12 85 16 [1,2,15,10,8,6,7,12,11,5,4] [] [] t208218 = true := by
  decide +kernel
def t208217 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208217_ok : checkTreeNode 12 85 16 [1,2,0,10,8,6,7,12,11,5,4] [15] [] t208217 = true := by
  decide +kernel
def t208216 : CertTree := (.branch false t210230 [(2,t210231)])
theorem t208216_ok : checkTreeNode 12 85 16 [1,2,0,11,7,6,8,12,10,5,4] [] [] t208216 = true := by
  dsimp only [t208216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210230_ok,t210231_ok]
  decide +kernel
def t208215 : CertTree := (.conflictDup 0 4 7 11)
theorem t208215_ok : checkTreeNode 12 85 16 [1,2,15,8,6,13,11,10,7,5,4] [] [] t208215 = true := by
  decide +kernel
def t208214 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208214_ok : checkTreeNode 12 85 16 [1,2,0,8,6,13,11,10,7,5,4] [15] [] t208214 = true := by
  decide +kernel
def t201843 : CertTree := (.branch false t208217 [(2,t208218)])
theorem t201843_ok : checkTreeNode 12 85 15 [1,2,0,10,8,6,7,12,11,5,4] [] [] t201843 = true := by
  dsimp only [t201843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208217_ok,t208218_ok]
  decide +kernel
def t201842 : CertTree := (.advance 8 10 t208216)
theorem t201842_ok : checkTreeNode 12 85 15 [1,2,0,11,7,6,8,12,10,5,4] [] [] t201842 = true := by
  dsimp only [t201842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208216_ok]
  decide +kernel
def t201841 : CertTree := (.branch false t208214 [(2,t208215)])
theorem t201841_ok : checkTreeNode 12 85 15 [1,2,0,8,6,13,11,10,7,5,4] [] [] t201841 = true := by
  dsimp only [t201841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208214_ok,t208215_ok]
  decide +kernel
def t187282 : CertTree := (.advance 4 6 t201843)
theorem t187282_ok : checkTreeNode 12 85 14 [1,2,0,10,8,6,7,12,11,5,4] [] [] t187282 = true := by
  dsimp only [t187282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201843_ok]
  decide +kernel
def t187281 : CertTree := (.advance 5 7 t201842)
theorem t187281_ok : checkTreeNode 12 85 14 [1,2,0,11,7,6,8,12,10,5,4] [] [] t187281 = true := by
  dsimp only [t187281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201842_ok]
  decide +kernel
def t187280 : CertTree := (.conflictDup 1 3 8 10)
theorem t187280_ok : checkTreeNode 12 85 14 [1,2,13,7,11,6,8,12,10,5,4] [] [] t187280 = true := by
  decide +kernel
def t187279 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t187279_ok : checkTreeNode 12 85 14 [1,2,0,7,11,6,8,12,10,5,4] [13] [] t187279 = true := by
  decide +kernel
def t187278 : CertTree := (.conflictDup 3 6 7 10)
theorem t187278_ok : checkTreeNode 12 85 14 [1,2,0,11,6,8,10,13,7,5,4] [] [] t187278 = true := by
  decide +kernel
def t187277 : CertTree := (.conflictDup 0 3 8 11)
theorem t187277_ok : checkTreeNode 12 85 14 [1,2,13,11,6,8,10,0,7,5,4] [] [] t187277 = true := by
  decide +kernel
def t187276 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187276_ok : checkTreeNode 12 85 14 [1,2,0,11,6,8,10,0,7,5,4] [13] [] t187276 = true := by
  decide +kernel
def t187275 : CertTree := (.advance 3 5 t201841)
theorem t187275_ok : checkTreeNode 12 85 14 [1,2,0,8,6,13,11,10,7,5,4] [] [] t187275 = true := by
  dsimp only [t187275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201841_ok]
  decide +kernel
def t187274 : CertTree := (.conflictDup 0 3 8 11)
theorem t187274_ok : checkTreeNode 12 85 14 [1,2,13,8,6,0,11,10,7,5,4] [] [] t187274 = true := by
  decide +kernel
def t187273 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187273_ok : checkTreeNode 12 85 14 [1,2,0,8,6,0,11,10,7,5,4] [13] [] t187273 = true := by
  decide +kernel
def t187272 : CertTree := (.conflictDup 3 6 7 11)
theorem t187272_ok : checkTreeNode 12 85 14 [1,2,0,8,6,13,10,11,7,5,4] [] [] t187272 = true := by
  decide +kernel
def t187271 : CertTree := (.conflictDup 0 3 8 11)
theorem t187271_ok : checkTreeNode 12 85 14 [1,2,13,8,6,0,10,11,7,5,4] [] [] t187271 = true := by
  decide +kernel
def t187270 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187270_ok : checkTreeNode 12 85 14 [1,2,0,8,6,0,10,11,7,5,4] [13] [] t187270 = true := by
  decide +kernel
def t187269 : CertTree := (.conflictDup 3 6 7 10)
theorem t187269_ok : checkTreeNode 12 85 14 [1,2,0,8,6,11,10,13,7,5,4] [] [] t187269 = true := by
  decide +kernel
def t187268 : CertTree := (.conflictDup 0 3 8 11)
theorem t187268_ok : checkTreeNode 12 85 14 [1,2,13,8,6,11,10,0,7,5,4] [] [] t187268 = true := by
  decide +kernel
def t187267 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187267_ok : checkTreeNode 12 85 14 [1,2,0,8,6,11,10,0,7,5,4] [13] [] t187267 = true := by
  decide +kernel
def t159556 : CertTree := (.conflictDup 3 6 7 11)
theorem t159556_ok : checkTreeNode 12 85 13 [1,2,0,10,12,6,7,8,11,5,4] [] [] t159556 = true := by
  decide +kernel
def t159555 : CertTree := (.conflictDup 1 4 7 10)
theorem t159555_ok : checkTreeNode 12 85 13 [1,2,12,10,0,6,7,8,11,5,4] [] [] t159555 = true := by
  decide +kernel
def t159554 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159554_ok : checkTreeNode 12 85 13 [1,2,0,10,0,6,7,8,11,5,4] [12] [] t159554 = true := by
  decide +kernel
def t159553 : CertTree := (.conflictDup 4 7 8 11)
theorem t159553_ok : checkTreeNode 12 85 13 [1,2,0,11,8,6,7,10,12,5,4] [] [] t159553 = true := by
  decide +kernel
def t159552 : CertTree := (.conflictDup 2 4 5 8)
theorem t159552_ok : checkTreeNode 12 85 13 [1,2,12,11,8,6,7,10,0,5,4] [] [] t159552 = true := by
  decide +kernel
def t159551 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159551_ok : checkTreeNode 12 85 13 [1,2,0,11,8,6,7,10,0,5,4] [12] [] t159551 = true := by
  decide +kernel
def t159550 : CertTree := (.advance 5 7 t187282)
theorem t159550_ok : checkTreeNode 12 85 13 [1,2,0,10,8,6,7,12,11,5,4] [] [] t159550 = true := by
  dsimp only [t159550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187282_ok]
  decide +kernel
def t159549 : CertTree := (.conflictDup 1 3 4 6)
theorem t159549_ok : checkTreeNode 12 85 13 [1,2,12,10,8,6,7,0,11,5,4] [] [] t159549 = true := by
  decide +kernel
def t159548 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159548_ok : checkTreeNode 12 85 13 [1,2,0,10,8,6,7,0,11,5,4] [12] [] t159548 = true := by
  decide +kernel
def t159547 : CertTree := (.conflictDup 3 6 7 10)
theorem t159547_ok : checkTreeNode 12 85 13 [1,2,0,8,12,6,7,11,10,5,4] [] [] t159547 = true := by
  decide +kernel
def t159546 : CertTree := (.conflictDup 0 3 8 10)
theorem t159546_ok : checkTreeNode 12 85 13 [1,2,12,8,0,6,7,11,10,5,4] [] [] t159546 = true := by
  decide +kernel
def t159545 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159545_ok : checkTreeNode 12 85 13 [1,2,0,8,0,6,7,11,10,5,4] [12] [] t159545 = true := by
  decide +kernel
def t159544 : CertTree := (.conflictDup 3 5 8 11)
theorem t159544_ok : checkTreeNode 12 85 13 [1,2,0,8,12,6,7,10,11,5,4] [] [] t159544 = true := by
  decide +kernel
def t159543 : CertTree := (.conflictDup 2 4 8 11)
theorem t159543_ok : checkTreeNode 12 85 13 [1,2,12,8,0,6,7,10,11,5,4] [] [] t159543 = true := by
  decide +kernel
def t159542 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159542_ok : checkTreeNode 12 85 13 [1,2,0,8,0,6,7,10,11,5,4] [12] [] t159542 = true := by
  decide +kernel
def t159541 : CertTree := (.conflictDup 6 8 8 11)
theorem t159541_ok : checkTreeNode 12 85 13 [1,2,0,10,7,6,12,8,11,5,4] [] [] t159541 = true := by
  decide +kernel
def t159540 : CertTree := (.conflictDup 1 4 7 10)
theorem t159540_ok : checkTreeNode 12 85 13 [1,2,12,10,7,6,0,8,11,5,4] [] [] t159540 = true := by
  decide +kernel
def t159539 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159539_ok : checkTreeNode 12 85 13 [1,2,0,10,7,6,0,8,11,5,4] [12] [] t159539 = true := by
  decide +kernel
def t159538 : CertTree := (.advance 4 6 t187281)
theorem t159538_ok : checkTreeNode 12 85 13 [1,2,0,11,7,6,8,12,10,5,4] [] [] t159538 = true := by
  dsimp only [t159538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187281_ok]
  decide +kernel
def t159537 : CertTree := (.conflictDup 0 3 8 10)
theorem t159537_ok : checkTreeNode 12 85 13 [1,2,12,11,7,6,8,0,10,5,4] [] [] t159537 = true := by
  decide +kernel
def t159536 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159536_ok : checkTreeNode 12 85 13 [1,2,0,11,7,6,8,0,10,5,4] [12] [] t159536 = true := by
  decide +kernel
def t159535 : CertTree := (.conflictDup 6 8 8 11)
theorem t159535_ok : checkTreeNode 12 85 13 [1,2,0,10,7,6,8,12,11,5,4] [] [] t159535 = true := by
  decide +kernel
def t159534 : CertTree := (.conflictDup 1 3 5 7)
theorem t159534_ok : checkTreeNode 12 85 13 [1,2,12,10,7,6,8,0,11,5,4] [] [] t159534 = true := by
  decide +kernel
def t159533 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159533_ok : checkTreeNode 12 85 13 [1,2,0,10,7,6,8,0,11,5,4] [12] [] t159533 = true := by
  decide +kernel
def t159532 : CertTree := (.conflictDup 4 7 8 11)
theorem t159532_ok : checkTreeNode 12 85 13 [1,2,0,10,7,6,8,11,12,5,4] [] [] t159532 = true := by
  decide +kernel
def t159531 : CertTree := (.conflictDup 0 4 5 8)
theorem t159531_ok : checkTreeNode 12 85 13 [1,2,12,10,7,6,8,11,0,5,4] [] [] t159531 = true := by
  decide +kernel
def t159530 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159530_ok : checkTreeNode 12 85 13 [1,2,0,10,7,6,8,11,0,5,4] [12] [] t159530 = true := by
  decide +kernel
def t159529 : CertTree := (.conflictDup 4 7 7 11)
theorem t159529_ok : checkTreeNode 12 85 13 [1,2,0,7,12,6,10,11,8,5,4] [] [] t159529 = true := by
  decide +kernel
def t159528 : CertTree := (.conflictDup 2 4 7 9)
theorem t159528_ok : checkTreeNode 12 85 13 [1,2,12,7,0,6,10,11,8,5,4] [] [] t159528 = true := by
  decide +kernel
def t159527 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159527_ok : checkTreeNode 12 85 13 [1,2,0,7,0,6,10,11,8,5,4] [12] [] t159527 = true := by
  decide +kernel
def t159526 : CertTree := (.branch false t187279 [(2,t187280)])
theorem t159526_ok : checkTreeNode 12 85 13 [1,2,0,7,11,6,8,12,10,5,4] [] [] t159526 = true := by
  dsimp only [t159526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187279_ok,t187280_ok]
  decide +kernel
def t159525 : CertTree := (.conflictDup 2 4 8 11)
theorem t159525_ok : checkTreeNode 12 85 13 [1,2,12,7,11,6,8,0,10,5,4] [] [] t159525 = true := by
  decide +kernel
def t159524 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159524_ok : checkTreeNode 12 85 13 [1,2,0,7,11,6,8,0,10,5,4] [12] [] t159524 = true := by
  decide +kernel
def t159523 : CertTree := (.conflictDup 4 7 7 10)
theorem t159523_ok : checkTreeNode 12 85 13 [1,2,0,7,12,6,8,10,11,5,4] [] [] t159523 = true := by
  decide +kernel
def t159522 : CertTree := (.conflictDup 1 4 7 9)
theorem t159522_ok : checkTreeNode 12 85 13 [1,2,12,7,0,6,8,10,11,5,4] [] [] t159522 = true := by
  decide +kernel
def t159521 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159521_ok : checkTreeNode 12 85 13 [1,2,0,7,0,6,8,10,11,5,4] [12] [] t159521 = true := by
  decide +kernel
def t159520 : CertTree := (.conflictDup 3 5 8 10)
theorem t159520_ok : checkTreeNode 12 85 13 [1,2,0,7,10,6,8,11,12,5,4] [] [] t159520 = true := by
  decide +kernel
def t159519 : CertTree := (.conflictDup 2 4 6 8)
theorem t159519_ok : checkTreeNode 12 85 13 [1,2,12,7,10,6,8,11,0,5,4] [] [] t159519 = true := by
  decide +kernel
def t159518 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159518_ok : checkTreeNode 12 85 13 [1,2,0,7,10,6,8,11,0,5,4] [12] [] t159518 = true := by
  decide +kernel
def t159517 : CertTree := (.branch false t187276 [(2,t187277),(7,t187278)])
theorem t159517_ok : checkTreeNode 12 85 13 [1,2,0,11,6,8,10,0,7,5,4] [] [] t159517 = true := by
  dsimp only [t159517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187276_ok,t187277_ok,t187278_ok]
  decide +kernel
def t159516 : CertTree := (.branch false t187273 [(2,t187274),(5,t187275)])
theorem t159516_ok : checkTreeNode 12 85 13 [1,2,0,8,6,0,11,10,7,5,4] [] [] t159516 = true := by
  dsimp only [t159516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187273_ok,t187274_ok,t187275_ok]
  decide +kernel
def t159515 : CertTree := (.branch false t187270 [(2,t187271),(5,t187272)])
theorem t159515_ok : checkTreeNode 12 85 13 [1,2,0,8,6,0,10,11,7,5,4] [] [] t159515 = true := by
  dsimp only [t159515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187270_ok,t187271_ok,t187272_ok]
  decide +kernel
def t159514 : CertTree := (.branch false t187267 [(2,t187268),(7,t187269)])
theorem t159514_ok : checkTreeNode 12 85 13 [1,2,0,8,6,11,10,0,7,5,4] [] [] t159514 = true := by
  dsimp only [t159514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187267_ok,t187268_ok,t187269_ok]
  decide +kernel
def t120770 : CertTree := (.conflictDup 4 6 8 10)
theorem t120770_ok : checkTreeNode 12 85 12 [1,2,0,0,10,6,7,8,11,5,4] [] [] t120770 = true := by
  decide +kernel
def t120769 : CertTree := (.conflictDup 3 5 5 8)
theorem t120769_ok : checkTreeNode 12 85 12 [1,2,0,11,10,6,7,8,0,5,4] [] [] t120769 = true := by
  decide +kernel
def t120768 : CertTree := (.conflictDup 1 3 5 7)
theorem t120768_ok : checkTreeNode 12 85 12 [1,2,11,0,10,6,7,8,0,5,4] [] [] t120768 = true := by
  decide +kernel
def t120767 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120767_ok : checkTreeNode 12 85 12 [1,2,0,0,10,6,7,8,0,5,4] [11] [] t120767 = true := by
  decide +kernel
def t120766 : CertTree := (.branch false t159554 [(2,t159555),(4,t159556)])
theorem t120766_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,7,8,11,5,4] [] [] t120766 = true := by
  dsimp only [t120766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159554_ok,t159555_ok,t159556_ok]
  decide +kernel
def t120765 : CertTree := (.conflictDup 3 5 5 8)
theorem t120765_ok : checkTreeNode 12 85 12 [1,2,0,10,11,6,7,8,0,5,4] [] [] t120765 = true := by
  decide +kernel
def t120764 : CertTree := (.conflictDup 2 4 5 8)
theorem t120764_ok : checkTreeNode 12 85 12 [1,2,11,10,0,6,7,8,0,5,4] [] [] t120764 = true := by
  decide +kernel
def t120763 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120763_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,7,8,0,5,4] [11] [] t120763 = true := by
  decide +kernel
def t120762 : CertTree := (.conflictDup 4 7 7 9)
theorem t120762_ok : checkTreeNode 12 85 12 [1,2,0,0,8,6,7,11,10,5,4] [] [] t120762 = true := by
  decide +kernel
def t120761 : CertTree := (.conflictDup 3 5 8 11)
theorem t120761_ok : checkTreeNode 12 85 12 [1,2,0,11,8,6,7,0,10,5,4] [] [] t120761 = true := by
  decide +kernel
def t120760 : CertTree := (.conflictDup 1 3 5 7)
theorem t120760_ok : checkTreeNode 12 85 12 [1,2,11,0,8,6,7,0,10,5,4] [] [] t120760 = true := by
  decide +kernel
def t120759 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t120759_ok : checkTreeNode 12 85 12 [1,2,0,0,8,6,7,0,10,5,4] [11] [] t120759 = true := by
  decide +kernel
def t120758 : CertTree := (.conflictDup 4 7 7 9)
theorem t120758_ok : checkTreeNode 12 85 12 [1,2,0,0,8,6,7,10,11,5,4] [] [] t120758 = true := by
  decide +kernel
def t120757 : CertTree := (.branch false t159551 [(2,t159552),(8,t159553)])
theorem t120757_ok : checkTreeNode 12 85 12 [1,2,0,11,8,6,7,10,0,5,4] [] [] t120757 = true := by
  dsimp only [t120757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159551_ok,t159552_ok,t159553_ok]
  decide +kernel
def t120756 : CertTree := (.conflictDup 1 3 5 7)
theorem t120756_ok : checkTreeNode 12 85 12 [1,2,11,0,8,6,7,10,0,5,4] [] [] t120756 = true := by
  decide +kernel
def t120755 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120755_ok : checkTreeNode 12 85 12 [1,2,0,0,8,6,7,10,0,5,4] [11] [] t120755 = true := by
  decide +kernel
def t120754 : CertTree := (.branch false t159548 [(2,t159549),(7,t159550)])
theorem t120754_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,7,0,11,5,4] [] [] t120754 = true := by
  dsimp only [t120754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159548_ok,t159549_ok,t159550_ok]
  decide +kernel
def t120753 : CertTree := (.conflictDup 3 5 6 8)
theorem t120753_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,7,11,0,5,4] [] [] t120753 = true := by
  decide +kernel
def t120752 : CertTree := (.conflictDup 1 3 5 7)
theorem t120752_ok : checkTreeNode 12 85 12 [1,2,11,10,8,6,7,0,0,5,4] [] [] t120752 = true := by
  decide +kernel
def t120751 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120751_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,7,0,0,5,4] [11] [] t120751 = true := by
  decide +kernel
def t120750 : CertTree := (.branch false t159545 [(2,t159546),(4,t159547)])
theorem t120750_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,7,11,10,5,4] [] [] t120750 = true := by
  dsimp only [t120750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159545_ok,t159546_ok,t159547_ok]
  decide +kernel
def t120749 : CertTree := (.conflictDup 3 5 8 11)
theorem t120749_ok : checkTreeNode 12 85 12 [1,2,0,8,11,6,7,0,10,5,4] [] [] t120749 = true := by
  decide +kernel
def t120748 : CertTree := (.conflictDup 2 4 8 11)
theorem t120748_ok : checkTreeNode 12 85 12 [1,2,11,8,0,6,7,0,10,5,4] [] [] t120748 = true := by
  decide +kernel
def t120747 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t120747_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,7,0,10,5,4] [11] [] t120747 = true := by
  decide +kernel
def t120746 : CertTree := (.branch false t159542 [(2,t159543),(4,t159544)])
theorem t120746_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,7,10,11,5,4] [] [] t120746 = true := by
  dsimp only [t120746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159542_ok,t159543_ok,t159544_ok]
  decide +kernel
def t120745 : CertTree := (.conflictDup 4 6 6 8)
theorem t120745_ok : checkTreeNode 12 85 12 [1,2,0,8,11,6,7,10,0,5,4] [] [] t120745 = true := by
  decide +kernel
def t120744 : CertTree := (.conflictDup 1 3 5 7)
theorem t120744_ok : checkTreeNode 12 85 12 [1,2,11,8,0,6,7,10,0,5,4] [] [] t120744 = true := by
  decide +kernel
def t120743 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120743_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,7,10,0,5,4] [11] [] t120743 = true := by
  decide +kernel
def t120742 : CertTree := (.conflictDup 4 6 8 10)
theorem t120742_ok : checkTreeNode 12 85 12 [1,2,0,8,10,6,7,0,11,5,4] [] [] t120742 = true := by
  decide +kernel
def t120741 : CertTree := (.conflictDup 3 5 6 8)
theorem t120741_ok : checkTreeNode 12 85 12 [1,2,0,8,10,6,7,11,0,5,4] [] [] t120741 = true := by
  decide +kernel
def t120740 : CertTree := (.conflictDup 1 3 5 7)
theorem t120740_ok : checkTreeNode 12 85 12 [1,2,11,8,10,6,7,0,0,5,4] [] [] t120740 = true := by
  decide +kernel
def t120739 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120739_ok : checkTreeNode 12 85 12 [1,2,0,8,10,6,7,0,0,5,4] [11] [] t120739 = true := by
  decide +kernel
def t120738 : CertTree := (.conflictDup 6 8 8 11)
theorem t120738_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,11,8,10,5,4] [] [] t120738 = true := by
  decide +kernel
def t120737 : CertTree := (.conflictDup 3 5 7 9)
theorem t120737_ok : checkTreeNode 12 85 12 [1,2,0,11,7,6,0,8,10,5,4] [] [] t120737 = true := by
  decide +kernel
def t120736 : CertTree := (.conflictDup 1 3 4 6)
theorem t120736_ok : checkTreeNode 12 85 12 [1,2,11,0,7,6,0,8,10,5,4] [] [] t120736 = true := by
  decide +kernel
def t120735 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t120735_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,0,8,10,5,4] [11] [] t120735 = true := by
  decide +kernel
def t120734 : CertTree := (.conflictDup 5 7 8 10)
theorem t120734_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,10,8,11,5,4] [] [] t120734 = true := by
  decide +kernel
def t120733 : CertTree := (.conflictDup 3 5 6 8)
theorem t120733_ok : checkTreeNode 12 85 12 [1,2,0,11,7,6,10,8,0,5,4] [] [] t120733 = true := by
  decide +kernel
def t120732 : CertTree := (.conflictDup 1 3 4 6)
theorem t120732_ok : checkTreeNode 12 85 12 [1,2,11,0,7,6,10,8,0,5,4] [] [] t120732 = true := by
  decide +kernel
def t120731 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120731_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,10,8,0,5,4] [11] [] t120731 = true := by
  decide +kernel
def t120730 : CertTree := (.branch false t159539 [(2,t159540),(6,t159541)])
theorem t120730_ok : checkTreeNode 12 85 12 [1,2,0,10,7,6,0,8,11,5,4] [] [] t120730 = true := by
  dsimp only [t120730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159539_ok,t159540_ok,t159541_ok]
  decide +kernel
def t120729 : CertTree := (.conflictDup 3 5 5 7)
theorem t120729_ok : checkTreeNode 12 85 12 [1,2,0,10,7,6,11,8,0,5,4] [] [] t120729 = true := by
  decide +kernel
def t120728 : CertTree := (.conflictDup 1 3 4 6)
theorem t120728_ok : checkTreeNode 12 85 12 [1,2,11,10,7,6,0,8,0,5,4] [] [] t120728 = true := by
  decide +kernel
def t120727 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120727_ok : checkTreeNode 12 85 12 [1,2,0,10,7,6,0,8,0,5,4] [11] [] t120727 = true := by
  decide +kernel
def t120726 : CertTree := (.conflictDup 6 8 8 11)
theorem t120726_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,8,11,10,5,4] [] [] t120726 = true := by
  decide +kernel
def t120725 : CertTree := (.branch false t159536 [(2,t159537),(7,t159538)])
theorem t120725_ok : checkTreeNode 12 85 12 [1,2,0,11,7,6,8,0,10,5,4] [] [] t120725 = true := by
  dsimp only [t120725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159536_ok,t159537_ok,t159538_ok]
  decide +kernel
def t120724 : CertTree := (.conflictDup 0 3 5 7)
theorem t120724_ok : checkTreeNode 12 85 12 [1,2,11,0,7,6,8,0,10,5,4] [] [] t120724 = true := by
  decide +kernel
def t120723 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t120723_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,8,0,10,5,4] [11] [] t120723 = true := by
  decide +kernel
def t120722 : CertTree := (.conflictDup 4 7 7 9)
theorem t120722_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,8,10,11,5,4] [] [] t120722 = true := by
  decide +kernel
def t120721 : CertTree := (.conflictDup 3 5 6 8)
theorem t120721_ok : checkTreeNode 12 85 12 [1,2,0,11,7,6,8,10,0,5,4] [] [] t120721 = true := by
  decide +kernel
def t120720 : CertTree := (.conflictDup 0 3 5 7)
theorem t120720_ok : checkTreeNode 12 85 12 [1,2,11,0,7,6,8,10,0,5,4] [] [] t120720 = true := by
  decide +kernel
def t120719 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120719_ok : checkTreeNode 12 85 12 [1,2,0,0,7,6,8,10,0,5,4] [11] [] t120719 = true := by
  decide +kernel
def t120718 : CertTree := (.branch false t159533 [(2,t159534),(7,t159535)])
theorem t120718_ok : checkTreeNode 12 85 12 [1,2,0,10,7,6,8,0,11,5,4] [] [] t120718 = true := by
  dsimp only [t120718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159533_ok,t159534_ok,t159535_ok]
  decide +kernel
def t120717 : CertTree := (.branch false t159530 [(2,t159531),(8,t159532)])
theorem t120717_ok : checkTreeNode 12 85 12 [1,2,0,10,7,6,8,11,0,5,4] [] [] t120717 = true := by
  dsimp only [t120717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159530_ok,t159531_ok,t159532_ok]
  decide +kernel
def t120716 : CertTree := (.conflictDup 0 3 5 7)
theorem t120716_ok : checkTreeNode 12 85 12 [1,2,11,10,7,6,8,0,0,5,4] [] [] t120716 = true := by
  decide +kernel
def t120715 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120715_ok : checkTreeNode 12 85 12 [1,2,0,10,7,6,8,0,0,5,4] [11] [] t120715 = true := by
  decide +kernel
def t120714 : CertTree := (.conflictDup 3 6 7 9)
theorem t120714_ok : checkTreeNode 12 85 12 [1,2,0,8,7,6,0,10,11,5,4] [] [] t120714 = true := by
  decide +kernel
def t120713 : CertTree := (.conflictDup 3 6 6 8)
theorem t120713_ok : checkTreeNode 12 85 12 [1,2,0,8,7,6,11,10,0,5,4] [] [] t120713 = true := by
  decide +kernel
def t120712 : CertTree := (.conflictDup 1 3 4 6)
theorem t120712_ok : checkTreeNode 12 85 12 [1,2,11,8,7,6,0,10,0,5,4] [] [] t120712 = true := by
  decide +kernel
def t120711 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120711_ok : checkTreeNode 12 85 12 [1,2,0,8,7,6,0,10,0,5,4] [11] [] t120711 = true := by
  decide +kernel
def t120710 : CertTree := (.conflictDup 5 7 8 10)
theorem t120710_ok : checkTreeNode 12 85 12 [1,2,0,8,7,6,10,0,11,5,4] [] [] t120710 = true := by
  decide +kernel
def t120709 : CertTree := (.conflictDup 3 6 6 8)
theorem t120709_ok : checkTreeNode 12 85 12 [1,2,0,8,7,6,10,11,0,5,4] [] [] t120709 = true := by
  decide +kernel
def t120708 : CertTree := (.conflictDup 1 3 4 6)
theorem t120708_ok : checkTreeNode 12 85 12 [1,2,11,8,7,6,10,0,0,5,4] [] [] t120708 = true := by
  decide +kernel
def t120707 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120707_ok : checkTreeNode 12 85 12 [1,2,0,8,7,6,10,0,0,5,4] [11] [] t120707 = true := by
  decide +kernel
def t120706 : CertTree := (.conflictDup 5 7 8 11)
theorem t120706_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,11,10,8,5,4] [] [] t120706 = true := by
  decide +kernel
def t120705 : CertTree := (.conflictDup 4 6 8 11)
theorem t120705_ok : checkTreeNode 12 85 12 [1,2,0,7,11,6,0,10,8,5,4] [] [] t120705 = true := by
  decide +kernel
def t120704 : CertTree := (.conflictDup 1 3 8 10)
theorem t120704_ok : checkTreeNode 12 85 12 [1,2,11,7,0,6,0,10,8,5,4] [] [] t120704 = true := by
  decide +kernel
def t120703 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t120703_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,0,10,8,5,4] [11] [] t120703 = true := by
  decide +kernel
def t120702 : CertTree := (.branch false t159527 [(2,t159528),(4,t159529)])
theorem t120702_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,10,11,8,5,4] [] [] t120702 = true := by
  dsimp only [t120702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159527_ok,t159528_ok,t159529_ok]
  decide +kernel
def t120701 : CertTree := (.conflictDup 4 6 8 11)
theorem t120701_ok : checkTreeNode 12 85 12 [1,2,0,7,11,6,10,0,8,5,4] [] [] t120701 = true := by
  decide +kernel
def t120700 : CertTree := (.conflictDup 1 3 8 10)
theorem t120700_ok : checkTreeNode 12 85 12 [1,2,11,7,0,6,10,0,8,5,4] [] [] t120700 = true := by
  decide +kernel
def t120699 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t120699_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,10,0,8,5,4] [11] [] t120699 = true := by
  decide +kernel
def t120698 : CertTree := (.conflictDup 6 8 8 11)
theorem t120698_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,11,8,10,5,4] [] [] t120698 = true := by
  decide +kernel
def t120697 : CertTree := (.conflictDup 3 5 7 9)
theorem t120697_ok : checkTreeNode 12 85 12 [1,2,0,7,11,6,0,8,10,5,4] [] [] t120697 = true := by
  decide +kernel
def t120696 : CertTree := (.conflictDup 2 4 7 9)
theorem t120696_ok : checkTreeNode 12 85 12 [1,2,11,7,0,6,0,8,10,5,4] [] [] t120696 = true := by
  decide +kernel
def t120695 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t120695_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,0,8,10,5,4] [11] [] t120695 = true := by
  decide +kernel
def t120694 : CertTree := (.conflictDup 5 7 8 10)
theorem t120694_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,10,8,11,5,4] [] [] t120694 = true := by
  decide +kernel
def t120693 : CertTree := (.conflictDup 3 5 6 8)
theorem t120693_ok : checkTreeNode 12 85 12 [1,2,0,7,11,6,10,8,0,5,4] [] [] t120693 = true := by
  decide +kernel
def t120692 : CertTree := (.conflictDup 2 4 6 8)
theorem t120692_ok : checkTreeNode 12 85 12 [1,2,11,7,0,6,10,8,0,5,4] [] [] t120692 = true := by
  decide +kernel
def t120691 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120691_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,10,8,0,5,4] [11] [] t120691 = true := by
  decide +kernel
def t120690 : CertTree := (.conflictDup 4 6 8 10)
theorem t120690_ok : checkTreeNode 12 85 12 [1,2,0,7,10,6,0,8,11,5,4] [] [] t120690 = true := by
  decide +kernel
def t120689 : CertTree := (.conflictDup 3 5 5 7)
theorem t120689_ok : checkTreeNode 12 85 12 [1,2,0,7,10,6,11,8,0,5,4] [] [] t120689 = true := by
  decide +kernel
def t120688 : CertTree := (.dual 13 [(1,p 0x5cb4a0990730839439c8),(1,p 0x2e5a5044839839ca)] [])
theorem t120688_ok : checkTreeNode 12 85 12 [1,2,11,7,10,6,0,8,0,5,4] [] [] t120688 = true := by
  decide +kernel
def t120687 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120687_ok : checkTreeNode 12 85 12 [1,2,0,7,10,6,0,8,0,5,4] [11] [] t120687 = true := by
  decide +kernel
def t120686 : CertTree := (.conflictDup 6 8 8 11)
theorem t120686_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,8,11,10,5,4] [] [] t120686 = true := by
  decide +kernel
def t120685 : CertTree := (.branch false t159524 [(2,t159525),(7,t159526)])
theorem t120685_ok : checkTreeNode 12 85 12 [1,2,0,7,11,6,8,0,10,5,4] [] [] t120685 = true := by
  dsimp only [t120685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159524_ok,t159525_ok,t159526_ok]
  decide +kernel
def t120684 : CertTree := (.conflictDup 0 3 5 7)
theorem t120684_ok : checkTreeNode 12 85 12 [1,2,11,7,0,6,8,0,10,5,4] [] [] t120684 = true := by
  decide +kernel
def t120683 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t120683_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,8,0,10,5,4] [11] [] t120683 = true := by
  decide +kernel
def t120682 : CertTree := (.branch false t159521 [(2,t159522),(4,t159523)])
theorem t120682_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,8,10,11,5,4] [] [] t120682 = true := by
  dsimp only [t120682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159521_ok,t159522_ok,t159523_ok]
  decide +kernel
def t120681 : CertTree := (.conflictDup 3 5 6 8)
theorem t120681_ok : checkTreeNode 12 85 12 [1,2,0,7,11,6,8,10,0,5,4] [] [] t120681 = true := by
  decide +kernel
def t120680 : CertTree := (.conflictDup 2 4 6 8)
theorem t120680_ok : checkTreeNode 12 85 12 [1,2,11,7,0,6,8,10,0,5,4] [] [] t120680 = true := by
  decide +kernel
def t120679 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120679_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,8,10,0,5,4] [11] [] t120679 = true := by
  decide +kernel
def t120678 : CertTree := (.conflictDup 4 6 8 10)
theorem t120678_ok : checkTreeNode 12 85 12 [1,2,0,7,10,6,8,0,11,5,4] [] [] t120678 = true := by
  decide +kernel
def t120677 : CertTree := (.branch false t159518 [(2,t159519),(8,t159520)])
theorem t120677_ok : checkTreeNode 12 85 12 [1,2,0,7,10,6,8,11,0,5,4] [] [] t120677 = true := by
  dsimp only [t120677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159518_ok,t159519_ok,t159520_ok]
  decide +kernel
def t120676 : CertTree := (.conflictDup 0 3 5 7)
theorem t120676_ok : checkTreeNode 12 85 12 [1,2,11,7,10,6,8,0,0,5,4] [] [] t120676 = true := by
  decide +kernel
def t120675 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120675_ok : checkTreeNode 12 85 12 [1,2,0,7,10,6,8,0,0,5,4] [11] [] t120675 = true := by
  decide +kernel
def t120674 : CertTree := (.conflictDup 3 6 7 9)
theorem t120674_ok : checkTreeNode 12 85 12 [1,2,0,7,8,6,0,10,11,5,4] [] [] t120674 = true := by
  decide +kernel
def t120673 : CertTree := (.conflictDup 3 6 6 8)
theorem t120673_ok : checkTreeNode 12 85 12 [1,2,0,7,8,6,11,10,0,5,4] [] [] t120673 = true := by
  decide +kernel
def t120672 : CertTree := (.conflictDup 0 3 4 6)
theorem t120672_ok : checkTreeNode 12 85 12 [1,2,11,7,8,6,0,10,0,5,4] [] [] t120672 = true := by
  decide +kernel
def t120671 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120671_ok : checkTreeNode 12 85 12 [1,2,0,7,8,6,0,10,0,5,4] [11] [] t120671 = true := by
  decide +kernel
def t120670 : CertTree := (.conflictDup 5 7 8 10)
theorem t120670_ok : checkTreeNode 12 85 12 [1,2,0,7,8,6,10,0,11,5,4] [] [] t120670 = true := by
  decide +kernel
def t120669 : CertTree := (.conflictDup 3 6 6 8)
theorem t120669_ok : checkTreeNode 12 85 12 [1,2,0,7,8,6,10,11,0,5,4] [] [] t120669 = true := by
  decide +kernel
def t120668 : CertTree := (.conflictDup 0 3 4 6)
theorem t120668_ok : checkTreeNode 12 85 12 [1,2,11,7,8,6,10,0,0,5,4] [] [] t120668 = true := by
  decide +kernel
def t120667 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120667_ok : checkTreeNode 12 85 12 [1,2,0,7,8,6,10,0,0,5,4] [11] [] t120667 = true := by
  decide +kernel
def t120666 : CertTree := (.conflictDup 4 6 7 9)
theorem t120666_ok : checkTreeNode 12 85 12 [1,2,0,0,6,11,8,10,7,5,4] [] [] t120666 = true := by
  decide +kernel
def t120665 : CertTree := (.conflictDup 3 5 7 9)
theorem t120665_ok : checkTreeNode 12 85 12 [1,2,0,11,6,0,8,10,7,5,4] [] [] t120665 = true := by
  decide +kernel
def t120664 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t120664_ok : checkTreeNode 12 85 12 [1,2,11,0,6,0,8,10,7,5,4] [] [] t120664 = true := by
  decide +kernel
def t120663 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120663_ok : checkTreeNode 12 85 12 [1,2,0,0,6,0,8,10,7,5,4] [11] [] t120663 = true := by
  decide +kernel
def t120662 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t120662_ok : checkTreeNode 12 85 12 [1,2,0,0,6,8,11,10,7,5,4] [] [] t120662 = true := by
  decide +kernel
def t120661 : CertTree := (.conflictDup 3 5 7 9)
theorem t120661_ok : checkTreeNode 12 85 12 [1,2,0,11,6,8,0,10,7,5,4] [] [] t120661 = true := by
  decide +kernel
def t120660 : CertTree := (.conflictDup 0 3 4 6)
theorem t120660_ok : checkTreeNode 12 85 12 [1,2,11,0,6,8,0,10,7,5,4] [] [] t120660 = true := by
  decide +kernel
def t120659 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t120659_ok : checkTreeNode 12 85 12 [1,2,0,0,6,8,0,10,7,5,4] [11] [] t120659 = true := by
  decide +kernel
def t120658 : CertTree := (.conflictDup 5 7 7 9)
theorem t120658_ok : checkTreeNode 12 85 12 [1,2,0,0,6,8,10,11,7,5,4] [] [] t120658 = true := by
  decide +kernel
def t120657 : CertTree := (.advance 8 10 t159517)
theorem t120657_ok : checkTreeNode 12 85 12 [1,2,0,11,6,8,10,0,7,5,4] [] [] t120657 = true := by
  dsimp only [t120657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159517_ok]
  decide +kernel
def t120656 : CertTree := (.conflictDup 0 3 4 6)
theorem t120656_ok : checkTreeNode 12 85 12 [1,2,11,0,6,8,10,0,7,5,4] [] [] t120656 = true := by
  decide +kernel
def t120655 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t120655_ok : checkTreeNode 12 85 12 [1,2,0,0,6,8,10,0,7,5,4] [11] [] t120655 = true := by
  decide +kernel
def t120654 : CertTree := (.advance 8 10 t159516)
theorem t120654_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,11,10,7,5,4] [] [] t120654 = true := by
  dsimp only [t120654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159516_ok]
  decide +kernel
def t120653 : CertTree := (.conflictDup 4 6 7 9)
theorem t120653_ok : checkTreeNode 12 85 12 [1,2,0,8,6,11,0,10,7,5,4] [] [] t120653 = true := by
  decide +kernel
def t120652 : CertTree := (.conflictDup 0 4 7 10)
theorem t120652_ok : checkTreeNode 12 85 12 [1,2,11,8,6,0,0,10,7,5,4] [] [] t120652 = true := by
  decide +kernel
def t120651 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t120651_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,0,10,7,5,4] [11] [] t120651 = true := by
  decide +kernel
def t120650 : CertTree := (.advance 8 10 t159515)
theorem t120650_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,10,11,7,5,4] [] [] t120650 = true := by
  dsimp only [t120650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159515_ok]
  decide +kernel
def t120649 : CertTree := (.advance 8 10 t159514)
theorem t120649_ok : checkTreeNode 12 85 12 [1,2,0,8,6,11,10,0,7,5,4] [] [] t120649 = true := by
  dsimp only [t120649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159514_ok]
  decide +kernel
def t120648 : CertTree := (.conflictDup 0 3 3 5)
theorem t120648_ok : checkTreeNode 12 85 12 [1,2,11,8,6,0,10,0,7,5,4] [] [] t120648 = true := by
  decide +kernel
def t120647 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t120647_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,10,0,7,5,4] [11] [] t120647 = true := by
  decide +kernel
def t83585 : CertTree := (.conflictDup 6 8 8 10)
theorem t83585_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,7,8,10,5,4] [] [] t83585 = true := by
  decide +kernel
def t83584 : CertTree := (.branch false t120767 [(2,t120768),(3,t120769),(8,t120770)])
theorem t83584_ok : checkTreeNode 12 85 11 [1,2,0,0,10,6,7,8,0,5,4] [] [] t83584 = true := by
  dsimp only [t83584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120767_ok,t120768_ok,t120769_ok,t120770_ok]
  decide +kernel
def t83583 : CertTree := (.branch false t120763 [(2,t120764),(4,t120765),(8,t120766)])
theorem t83583_ok : checkTreeNode 12 85 11 [1,2,0,10,0,6,7,8,0,5,4] [] [] t83583 = true := by
  dsimp only [t83583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120763_ok,t120764_ok,t120765_ok,t120766_ok]
  decide +kernel
def t83582 : CertTree := (.conflictDup 0 3 5 7)
theorem t83582_ok : checkTreeNode 12 85 11 [1,2,10,0,0,6,7,8,0,5,4] [] [] t83582 = true := by
  decide +kernel
def t83581 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t83581_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,7,8,0,5,4] [10] [] t83581 = true := by
  decide +kernel
def t83580 : CertTree := (.branch false t120759 [(2,t120760),(3,t120761),(7,t120762)])
theorem t83580_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,7,0,10,5,4] [] [] t83580 = true := by
  dsimp only [t83580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120759_ok,t120760_ok,t120761_ok,t120762_ok]
  decide +kernel
def t83579 : CertTree := (.branch false t120755 [(2,t120756),(3,t120757),(8,t120758)])
theorem t83579_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,7,10,0,5,4] [] [] t83579 = true := by
  dsimp only [t83579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120755_ok,t120756_ok,t120757_ok,t120758_ok]
  decide +kernel
def t83578 : CertTree := (.branch false t120751 [(2,t120752),(7,t120753),(8,t120754)])
theorem t83578_ok : checkTreeNode 12 85 11 [1,2,0,10,8,6,7,0,0,5,4] [] [] t83578 = true := by
  dsimp only [t83578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120751_ok,t120752_ok,t120753_ok,t120754_ok]
  decide +kernel
def t83577 : CertTree := (.conflictDup 0 3 5 7)
theorem t83577_ok : checkTreeNode 12 85 11 [1,2,10,0,8,6,7,0,0,5,4] [] [] t83577 = true := by
  decide +kernel
def t83576 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t83576_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,7,0,0,5,4] [10] [] t83576 = true := by
  decide +kernel
def t83575 : CertTree := (.branch false t120747 [(2,t120748),(4,t120749),(7,t120750)])
theorem t83575_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,7,0,10,5,4] [] [] t83575 = true := by
  dsimp only [t83575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120747_ok,t120748_ok,t120749_ok,t120750_ok]
  decide +kernel
def t83574 : CertTree := (.branch false t120743 [(2,t120744),(4,t120745),(8,t120746)])
theorem t83574_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,7,10,0,5,4] [] [] t83574 = true := by
  dsimp only [t83574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120743_ok,t120744_ok,t120745_ok,t120746_ok]
  decide +kernel
def t83573 : CertTree := (.branch false t120739 [(2,t120740),(7,t120741),(8,t120742)])
theorem t83573_ok : checkTreeNode 12 85 11 [1,2,0,8,10,6,7,0,0,5,4] [] [] t83573 = true := by
  dsimp only [t83573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120739_ok,t120740_ok,t120741_ok,t120742_ok]
  decide +kernel
def t83572 : CertTree := (.conflictDup 0 3 5 7)
theorem t83572_ok : checkTreeNode 12 85 11 [1,2,10,8,0,6,7,0,0,5,4] [] [] t83572 = true := by
  decide +kernel
def t83571 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83571_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,7,0,0,5,4] [10] [] t83571 = true := by
  decide +kernel
def t83570 : CertTree := (.branch false t120735 [(2,t120736),(3,t120737),(6,t120738)])
theorem t83570_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,0,8,10,5,4] [] [] t83570 = true := by
  dsimp only [t83570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120735_ok,t120736_ok,t120737_ok,t120738_ok]
  decide +kernel
def t83569 : CertTree := (.branch false t120731 [(2,t120732),(3,t120733),(8,t120734)])
theorem t83569_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,10,8,0,5,4] [] [] t83569 = true := by
  dsimp only [t83569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120731_ok,t120732_ok,t120733_ok,t120734_ok]
  decide +kernel
def t83568 : CertTree := (.branch false t120727 [(2,t120728),(6,t120729),(8,t120730)])
theorem t83568_ok : checkTreeNode 12 85 11 [1,2,0,10,7,6,0,8,0,5,4] [] [] t83568 = true := by
  dsimp only [t83568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120727_ok,t120728_ok,t120729_ok,t120730_ok]
  decide +kernel
def t83567 : CertTree := (.conflictDup 0 3 4 6)
theorem t83567_ok : checkTreeNode 12 85 11 [1,2,10,0,7,6,0,8,0,5,4] [] [] t83567 = true := by
  decide +kernel
def t83566 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t83566_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,0,8,0,5,4] [10] [] t83566 = true := by
  decide +kernel
def t83565 : CertTree := (.branch false t120723 [(2,t120724),(3,t120725),(7,t120726)])
theorem t83565_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,8,0,10,5,4] [] [] t83565 = true := by
  dsimp only [t83565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120723_ok,t120724_ok,t120725_ok,t120726_ok]
  decide +kernel
def t83564 : CertTree := (.branch false t120719 [(2,t120720),(3,t120721),(8,t120722)])
theorem t83564_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,8,10,0,5,4] [] [] t83564 = true := by
  dsimp only [t83564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120719_ok,t120720_ok,t120721_ok,t120722_ok]
  decide +kernel
def t83563 : CertTree := (.branch false t120715 [(2,t120716),(7,t120717),(8,t120718)])
theorem t83563_ok : checkTreeNode 12 85 11 [1,2,0,10,7,6,8,0,0,5,4] [] [] t83563 = true := by
  dsimp only [t83563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120715_ok,t120716_ok,t120717_ok,t120718_ok]
  decide +kernel
def t83562 : CertTree := (.conflictDup 0 3 4 6)
theorem t83562_ok : checkTreeNode 12 85 11 [1,2,10,0,7,6,8,0,0,5,4] [] [] t83562 = true := by
  decide +kernel
def t83561 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t83561_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,8,0,0,5,4] [10] [] t83561 = true := by
  decide +kernel
def t83560 : CertTree := (.conflictDup 3 5 8 10)
theorem t83560_ok : checkTreeNode 12 85 11 [1,2,0,8,7,6,0,0,10,5,4] [] [] t83560 = true := by
  decide +kernel
def t83559 : CertTree := (.branch false t120711 [(2,t120712),(6,t120713),(8,t120714)])
theorem t83559_ok : checkTreeNode 12 85 11 [1,2,0,8,7,6,0,10,0,5,4] [] [] t83559 = true := by
  dsimp only [t83559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120711_ok,t120712_ok,t120713_ok,t120714_ok]
  decide +kernel
def t83558 : CertTree := (.branch false t120707 [(2,t120708),(7,t120709),(8,t120710)])
theorem t83558_ok : checkTreeNode 12 85 11 [1,2,0,8,7,6,10,0,0,5,4] [] [] t83558 = true := by
  dsimp only [t83558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120707_ok,t120708_ok,t120709_ok,t120710_ok]
  decide +kernel
def t83557 : CertTree := (.conflictDup 0 3 4 6)
theorem t83557_ok : checkTreeNode 12 85 11 [1,2,10,8,7,6,0,0,0,5,4] [] [] t83557 = true := by
  decide +kernel
def t83556 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t83556_ok : checkTreeNode 12 85 11 [1,2,0,8,7,6,0,0,0,5,4] [10] [] t83556 = true := by
  decide +kernel
def t83555 : CertTree := (.branch false t120703 [(2,t120704),(4,t120705),(6,t120706)])
theorem t83555_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,0,10,8,5,4] [] [] t83555 = true := by
  dsimp only [t83555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120703_ok,t120704_ok,t120705_ok,t120706_ok]
  decide +kernel
def t83554 : CertTree := (.branch false t120699 [(2,t120700),(4,t120701),(7,t120702)])
theorem t83554_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,10,0,8,5,4] [] [] t83554 = true := by
  dsimp only [t83554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120699_ok,t120700_ok,t120701_ok,t120702_ok]
  decide +kernel
def t83553 : CertTree := (.conflictDup 3 5 8 11)
theorem t83553_ok : checkTreeNode 12 85 11 [1,2,0,7,10,6,0,0,8,5,4] [] [] t83553 = true := by
  decide +kernel
def t83552 : CertTree := (.conflictDup 2 4 8 11)
theorem t83552_ok : checkTreeNode 12 85 11 [1,2,10,7,0,6,0,0,8,5,4] [] [] t83552 = true := by
  decide +kernel
def t83551 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t83551_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,0,0,8,5,4] [10] [] t83551 = true := by
  decide +kernel
def t83550 : CertTree := (.branch false t120695 [(2,t120696),(4,t120697),(6,t120698)])
theorem t83550_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,0,8,10,5,4] [] [] t83550 = true := by
  dsimp only [t83550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120695_ok,t120696_ok,t120697_ok,t120698_ok]
  decide +kernel
def t83549 : CertTree := (.branch false t120691 [(2,t120692),(4,t120693),(8,t120694)])
theorem t83549_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,10,8,0,5,4] [] [] t83549 = true := by
  dsimp only [t83549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120691_ok,t120692_ok,t120693_ok,t120694_ok]
  decide +kernel
def t83548 : CertTree := (.branch false t120687 [(2,t120688),(6,t120689),(8,t120690)])
theorem t83548_ok : checkTreeNode 12 85 11 [1,2,0,7,10,6,0,8,0,5,4] [] [] t83548 = true := by
  dsimp only [t83548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120687_ok,t120688_ok,t120689_ok,t120690_ok]
  decide +kernel
def t83547 : CertTree := (.dual 5 [(1,p 0xb94941120e61a3148),(1,p 0x739c294a)] [])
theorem t83547_ok : checkTreeNode 12 85 11 [1,2,10,7,0,6,0,8,0,5,4] [] [] t83547 = true := by
  decide +kernel
def t83546 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83546_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,0,8,0,5,4] [10] [] t83546 = true := by
  decide +kernel
def t83545 : CertTree := (.branch false t120683 [(2,t120684),(4,t120685),(7,t120686)])
theorem t83545_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,8,0,10,5,4] [] [] t83545 = true := by
  dsimp only [t83545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120683_ok,t120684_ok,t120685_ok,t120686_ok]
  decide +kernel
def t83544 : CertTree := (.branch false t120679 [(2,t120680),(4,t120681),(8,t120682)])
theorem t83544_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,8,10,0,5,4] [] [] t83544 = true := by
  dsimp only [t83544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120679_ok,t120680_ok,t120681_ok,t120682_ok]
  decide +kernel
def t83543 : CertTree := (.branch false t120675 [(2,t120676),(7,t120677),(8,t120678)])
theorem t83543_ok : checkTreeNode 12 85 11 [1,2,0,7,10,6,8,0,0,5,4] [] [] t83543 = true := by
  dsimp only [t83543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120675_ok,t120676_ok,t120677_ok,t120678_ok]
  decide +kernel
def t83542 : CertTree := (.dual 10000 [(3333,p 0x548420314a),(3334,p 0x4c8420294a),(3333,p 0x4210)] [])
theorem t83542_ok : checkTreeNode 12 85 11 [1,2,10,7,0,6,8,0,0,5,4] [] [] t83542 = true := by
  decide +kernel
def t83541 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83541_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,8,0,0,5,4] [10] [] t83541 = true := by
  decide +kernel
def t83540 : CertTree := (.conflictDup 3 5 8 10)
theorem t83540_ok : checkTreeNode 12 85 11 [1,2,0,7,8,6,0,0,10,5,4] [] [] t83540 = true := by
  decide +kernel
def t83539 : CertTree := (.branch false t120671 [(2,t120672),(6,t120673),(8,t120674)])
theorem t83539_ok : checkTreeNode 12 85 11 [1,2,0,7,8,6,0,10,0,5,4] [] [] t83539 = true := by
  dsimp only [t83539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120671_ok,t120672_ok,t120673_ok,t120674_ok]
  decide +kernel
def t83538 : CertTree := (.branch false t120667 [(2,t120668),(7,t120669),(8,t120670)])
theorem t83538_ok : checkTreeNode 12 85 11 [1,2,0,7,8,6,10,0,0,5,4] [] [] t83538 = true := by
  dsimp only [t83538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120667_ok,t120668_ok,t120669_ok,t120670_ok]
  decide +kernel
def t83537 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t83537_ok : checkTreeNode 12 85 11 [1,2,10,7,8,6,0,0,0,5,4] [] [] t83537 = true := by
  decide +kernel
def t83536 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t83536_ok : checkTreeNode 12 85 11 [1,2,0,7,8,6,0,0,0,5,4] [10] [] t83536 = true := by
  decide +kernel
def t83535 : CertTree := (.branch false t120663 [(2,t120664),(3,t120665),(5,t120666)])
theorem t83535_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,8,10,7,5,4] [] [] t83535 = true := by
  dsimp only [t83535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120663_ok,t120664_ok,t120665_ok,t120666_ok]
  decide +kernel
def t83534 : CertTree := (.conflictDup 4 6 8 11)
theorem t83534_ok : checkTreeNode 12 85 11 [1,2,0,0,6,10,8,0,7,5,4] [] [] t83534 = true := by
  decide +kernel
def t83533 : CertTree := (.conflictDup 3 5 8 11)
theorem t83533_ok : checkTreeNode 12 85 11 [1,2,0,10,6,0,8,0,7,5,4] [] [] t83533 = true := by
  decide +kernel
def t83532 : CertTree := (.conflictDup 1 3 8 10)
theorem t83532_ok : checkTreeNode 12 85 11 [1,2,10,0,6,0,8,0,7,5,4] [] [] t83532 = true := by
  decide +kernel
def t83531 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t83531_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,8,0,7,5,4] [10] [] t83531 = true := by
  decide +kernel
def t83530 : CertTree := (.branch false t120659 [(2,t120660),(3,t120661),(6,t120662)])
theorem t83530_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,0,10,7,5,4] [] [] t83530 = true := by
  dsimp only [t83530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120659_ok,t120660_ok,t120661_ok,t120662_ok]
  decide +kernel
def t83529 : CertTree := (.branch false t120655 [(2,t120656),(3,t120657),(7,t120658)])
theorem t83529_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,10,0,7,5,4] [] [] t83529 = true := by
  dsimp only [t83529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120655_ok,t120656_ok,t120657_ok,t120658_ok]
  decide +kernel
def t83528 : CertTree := (.conflictDup 3 5 8 11)
theorem t83528_ok : checkTreeNode 12 85 11 [1,2,0,10,6,8,0,0,7,5,4] [] [] t83528 = true := by
  decide +kernel
def t83527 : CertTree := (.conflictDup 1 3 8 10)
theorem t83527_ok : checkTreeNode 12 85 11 [1,2,10,0,6,8,0,0,7,5,4] [] [] t83527 = true := by
  decide +kernel
def t83526 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t83526_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,0,0,7,5,4] [10] [] t83526 = true := by
  decide +kernel
def t83525 : CertTree := (.branch false t120651 [(2,t120652),(5,t120653),(6,t120654)])
theorem t83525_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,0,10,7,5,4] [] [] t83525 = true := by
  dsimp only [t83525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120651_ok,t120652_ok,t120653_ok,t120654_ok]
  decide +kernel
def t83524 : CertTree := (.branch false t120647 [(2,t120648),(5,t120649),(7,t120650)])
theorem t83524_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,10,0,7,5,4] [] [] t83524 = true := by
  dsimp only [t83524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120647_ok,t120648_ok,t120649_ok,t120650_ok]
  decide +kernel
def t83523 : CertTree := (.conflictDup 4 6 8 11)
theorem t83523_ok : checkTreeNode 12 85 11 [1,2,0,8,6,10,0,0,7,5,4] [] [] t83523 = true := by
  decide +kernel
def t83522 : CertTree := (.conflictDup 1 3 8 10)
theorem t83522_ok : checkTreeNode 12 85 11 [1,2,10,8,6,0,0,0,7,5,4] [] [] t83522 = true := by
  decide +kernel
def t83521 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t83521_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,0,0,7,5,4] [10] [] t83521 = true := by
  decide +kernel
def t47698 : CertTree := (.branch false t83581 [(2,t83582),(3,t83583),(4,t83584),(8,t83585)])
theorem t47698_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,7,8,0,5,4] [] [] t47698 = true := by
  dsimp only [t47698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83581_ok,t83582_ok,t83583_ok,t83584_ok,t83585_ok]
  decide +kernel
def t47697 : CertTree := (.branch false t83576 [(2,t83577),(3,t83578),(7,t83579),(8,t83580)])
theorem t47697_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,7,0,0,5,4] [] [] t47697 = true := by
  dsimp only [t47697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83576_ok,t83577_ok,t83578_ok,t83579_ok,t83580_ok]
  decide +kernel
def t47696 : CertTree := (.branch false t83571 [(2,t83572),(4,t83573),(7,t83574),(8,t83575)])
theorem t47696_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,7,0,0,5,4] [] [] t47696 = true := by
  dsimp only [t47696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83571_ok,t83572_ok,t83573_ok,t83574_ok,t83575_ok]
  decide +kernel
def t47695 : CertTree := (.branch false t83566 [(2,t83567),(3,t83568),(6,t83569),(8,t83570)])
theorem t47695_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,0,8,0,5,4] [] [] t47695 = true := by
  dsimp only [t47695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83566_ok,t83567_ok,t83568_ok,t83569_ok,t83570_ok]
  decide +kernel
def t47694 : CertTree := (.branch false t83561 [(2,t83562),(3,t83563),(7,t83564),(8,t83565)])
theorem t47694_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,8,0,0,5,4] [] [] t47694 = true := by
  dsimp only [t47694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83561_ok,t83562_ok,t83563_ok,t83564_ok,t83565_ok]
  decide +kernel
def t47693 : CertTree := (.branch false t83556 [(2,t83557),(6,t83558),(7,t83559),(8,t83560)])
theorem t47693_ok : checkTreeNode 12 85 10 [1,2,0,8,7,6,0,0,0,5,4] [] [] t47693 = true := by
  dsimp only [t47693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83556_ok,t83557_ok,t83558_ok,t83559_ok,t83560_ok]
  decide +kernel
def t47692 : CertTree := (.branch false t83551 [(2,t83552),(4,t83553),(6,t83554),(7,t83555)])
theorem t47692_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,0,0,8,5,4] [] [] t47692 = true := by
  dsimp only [t47692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83551_ok,t83552_ok,t83553_ok,t83554_ok,t83555_ok]
  decide +kernel
def t47691 : CertTree := (.branch false t83546 [(2,t83547),(4,t83548),(6,t83549),(8,t83550)])
theorem t47691_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,0,8,0,5,4] [] [] t47691 = true := by
  dsimp only [t47691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83546_ok,t83547_ok,t83548_ok,t83549_ok,t83550_ok]
  decide +kernel
def t47690 : CertTree := (.branch false t83541 [(2,t83542),(4,t83543),(7,t83544),(8,t83545)])
theorem t47690_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,8,0,0,5,4] [] [] t47690 = true := by
  dsimp only [t47690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83541_ok,t83542_ok,t83543_ok,t83544_ok,t83545_ok]
  decide +kernel
def t47689 : CertTree := (.branch false t83536 [(2,t83537),(6,t83538),(7,t83539),(8,t83540)])
theorem t47689_ok : checkTreeNode 12 85 10 [1,2,0,7,8,6,0,0,0,5,4] [] [] t47689 = true := by
  dsimp only [t47689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83536_ok,t83537_ok,t83538_ok,t83539_ok,t83540_ok]
  decide +kernel
def t47688 : CertTree := (.branch false t83531 [(2,t83532),(3,t83533),(5,t83534),(7,t83535)])
theorem t47688_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,8,0,7,5,4] [] [] t47688 = true := by
  dsimp only [t47688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83531_ok,t83532_ok,t83533_ok,t83534_ok,t83535_ok]
  decide +kernel
def t47687 : CertTree := (.branch false t83526 [(2,t83527),(3,t83528),(6,t83529),(7,t83530)])
theorem t47687_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,0,7,5,4] [] [] t47687 = true := by
  dsimp only [t47687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83526_ok,t83527_ok,t83528_ok,t83529_ok,t83530_ok]
  decide +kernel
def t47686 : CertTree := (.branch false t83521 [(2,t83522),(5,t83523),(6,t83524),(7,t83525)])
theorem t47686_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,0,7,5,4] [] [] t47686 = true := by
  dsimp only [t47686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83521_ok,t83522_ok,t83523_ok,t83524_ok,t83525_ok]
  decide +kernel
def t24254 : CertTree := (.conflictDup 5 7 8 10)
theorem t24254_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,0,8,5,4] [] [] t24254 = true := by
  decide +kernel
def t24253 : CertTree := (.advance 9 11 t47698)
theorem t24253_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,8,0,5,4] [] [] t24253 = true := by
  dsimp only [t24253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47698_ok]
  decide +kernel
def t24252 : CertTree := (.advance 9 11 t47697)
theorem t24252_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,7,0,0,5,4] [] [] t24252 = true := by
  dsimp only [t24252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47697_ok]
  decide +kernel
def t24251 : CertTree := (.advance 9 11 t47696)
theorem t24251_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,7,0,0,5,4] [] [] t24251 = true := by
  dsimp only [t24251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47696_ok]
  decide +kernel
def t24250 : CertTree := (.dual 10000 [(909,p 0x5d321071a2908),(909,p 0x5d121071a2108),(1818,p 0x152108162108),(3637,p 0x2108162108),(1818,p 0x2108)] [])
theorem t24250_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,7,0,0,5,4] [] [] t24250 = true := by
  decide +kernel
def t24249 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t24249_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,0,0,5,4] [8] [] t24249 = true := by
  decide +kernel
def t24248 : CertTree := (.conflictDup 4 6 8 10)
theorem t24248_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,0,8,5,4] [] [] t24248 = true := by
  decide +kernel
def t24247 : CertTree := (.advance 9 11 t47695)
theorem t24247_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,8,0,5,4] [] [] t24247 = true := by
  dsimp only [t24247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47695_ok]
  decide +kernel
def t24246 : CertTree := (.advance 9 11 t47694)
theorem t24246_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,8,0,0,5,4] [] [] t24246 = true := by
  dsimp only [t24246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47694_ok]
  decide +kernel
def t24245 : CertTree := (.advance 9 11 t47693)
theorem t24245_ok : checkTreeNode 12 85 9 [1,2,0,8,7,6,0,0,0,5,4] [] [] t24245 = true := by
  dsimp only [t24245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47693_ok]
  decide +kernel
def t24244 : CertTree := (.dual 2 [(1,p 0x1544739c2108),(1,p 0x44739c2108)] [])
theorem t24244_ok : checkTreeNode 12 85 9 [1,2,8,0,7,6,0,0,0,5,4] [] [] t24244 = true := by
  decide +kernel
def t24243 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t24243_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,0,0,5,4] [8] [] t24243 = true := by
  decide +kernel
def t24242 : CertTree := (.advance 9 11 t47692)
theorem t24242_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,0,8,5,4] [] [] t24242 = true := by
  dsimp only [t24242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47692_ok]
  decide +kernel
def t24241 : CertTree := (.advance 9 11 t47691)
theorem t24241_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,8,0,5,4] [] [] t24241 = true := by
  dsimp only [t24241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47691_ok]
  decide +kernel
def t24240 : CertTree := (.advance 9 11 t47690)
theorem t24240_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,8,0,0,5,4] [] [] t24240 = true := by
  dsimp only [t24240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47690_ok]
  decide +kernel
def t24239 : CertTree := (.advance 9 11 t47689)
theorem t24239_ok : checkTreeNode 12 85 9 [1,2,0,7,8,6,0,0,0,5,4] [] [] t24239 = true := by
  dsimp only [t24239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47689_ok]
  decide +kernel
def t24238 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t24238_ok : checkTreeNode 12 85 9 [1,2,8,7,0,6,0,0,0,5,4] [] [] t24238 = true := by
  decide +kernel
def t24237 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t24237_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,0,0,5,4] [8] [] t24237 = true := by
  decide +kernel
def t24236 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t24236_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,8,7,5,4] [] [] t24236 = true := by
  decide +kernel
def t24235 : CertTree := (.advance 9 11 t47688)
theorem t24235_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,8,0,7,5,4] [] [] t24235 = true := by
  dsimp only [t24235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47688_ok]
  decide +kernel
def t24234 : CertTree := (.advance 9 11 t47687)
theorem t24234_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,0,0,7,5,4] [] [] t24234 = true := by
  dsimp only [t24234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47687_ok]
  decide +kernel
def t24233 : CertTree := (.advance 9 11 t47686)
theorem t24233_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,0,0,7,5,4] [] [] t24233 = true := by
  dsimp only [t24233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47686_ok]
  decide +kernel
def t24232 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t24232_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,0,0,7,5,4] [] [] t24232 = true := by
  decide +kernel
def t24231 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t24231_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,0,7,5,4] [8] [] t24231 = true := by
  decide +kernel
def t11481 : CertTree := (.branch false t24249 [(2,t24250),(3,t24251),(4,t24252),(7,t24253),(8,t24254)])
theorem t11481_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,7,0,0,5,4] [] [] t11481 = true := by
  dsimp only [t11481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24249_ok,t24250_ok,t24251_ok,t24252_ok,t24253_ok,t24254_ok]
  decide +kernel
def t11480 : CertTree := (.branch false t24243 [(2,t24244),(3,t24245),(6,t24246),(7,t24247),(8,t24248)])
theorem t11480_ok : checkTreeNode 12 85 8 [1,2,0,0,7,6,0,0,0,5,4] [] [] t11480 = true := by
  dsimp only [t11480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24243_ok,t24244_ok,t24245_ok,t24246_ok,t24247_ok,t24248_ok]
  decide +kernel
def t11479 : CertTree := (.branch false t24237 [(2,t24238),(4,t24239),(6,t24240),(7,t24241),(8,t24242)])
theorem t11479_ok : checkTreeNode 12 85 8 [1,2,0,7,0,6,0,0,0,5,4] [] [] t11479 = true := by
  dsimp only [t11479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24237_ok,t24238_ok,t24239_ok,t24240_ok,t24241_ok,t24242_ok]
  decide +kernel
def t11478 : CertTree := (.conflictDup 1 3 9 11)
theorem t11478_ok : checkTreeNode 12 85 8 [1,2,7,0,0,6,0,0,0,5,4] [] [] t11478 = true := by
  decide +kernel
def t11477 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t11477_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,0,0,5,4] [7] [] t11477 = true := by
  decide +kernel
def t11476 : CertTree := (.branch false t24231 [(2,t24232),(3,t24233),(5,t24234),(6,t24235),(7,t24236)])
theorem t11476_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,0,7,5,4] [] [] t11476 = true := by
  dsimp only [t11476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24231_ok,t24232_ok,t24233_ok,t24234_ok,t24235_ok,t24236_ok]
  decide +kernel
end Pure12L85
