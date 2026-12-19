import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207229 : CertTree := (.conflictDup 1 3 8 10)
theorem t207229_ok : checkTreeNode 12 85 15 [3,1,14,6,5,13,10,12,8,7,2] [] [] t207229 = true := by
  decide +kernel
def t207228 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207228_ok : checkTreeNode 12 85 15 [3,1,0,6,5,13,10,12,8,7,2] [14] [] t207228 = true := by
  decide +kernel
def t207227 : CertTree := (.conflictDup 0 5 7 10)
theorem t207227_ok : checkTreeNode 12 85 15 [3,1,14,6,5,13,8,12,10,7,2] [] [] t207227 = true := by
  decide +kernel
def t207226 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207226_ok : checkTreeNode 12 85 15 [3,1,0,6,5,13,8,12,10,7,2] [14] [] t207226 = true := by
  decide +kernel
def t199555 : CertTree := (.conflictDup 5 7 7 10)
theorem t199555_ok : checkTreeNode 12 85 14 [3,1,0,6,5,13,12,10,8,7,2] [] [] t199555 = true := by
  decide +kernel
def t199554 : CertTree := (.conflictDup 0 3 8 11)
theorem t199554_ok : checkTreeNode 12 85 14 [3,1,13,6,5,0,12,10,8,7,2] [] [] t199554 = true := by
  decide +kernel
def t199553 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199553_ok : checkTreeNode 12 85 14 [3,1,0,6,5,0,12,10,8,7,2] [13] [] t199553 = true := by
  decide +kernel
def t199552 : CertTree := (.branch false t207228 [(2,t207229)])
theorem t199552_ok : checkTreeNode 12 85 14 [3,1,0,6,5,13,10,12,8,7,2] [] [] t199552 = true := by
  dsimp only [t199552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207228_ok,t207229_ok]
  decide +kernel
def t199551 : CertTree := (.conflictDup 0 3 8 11)
theorem t199551_ok : checkTreeNode 12 85 14 [3,1,13,6,5,0,10,12,8,7,2] [] [] t199551 = true := by
  decide +kernel
def t199550 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199550_ok : checkTreeNode 12 85 14 [3,1,0,6,5,0,10,12,8,7,2] [13] [] t199550 = true := by
  decide +kernel
def t199549 : CertTree := (.conflictDup 5 7 7 10)
theorem t199549_ok : checkTreeNode 12 85 14 [3,1,0,6,5,13,12,8,10,7,2] [] [] t199549 = true := by
  decide +kernel
def t199548 : CertTree := (.conflictDup 2 4 8 11)
theorem t199548_ok : checkTreeNode 12 85 14 [3,1,13,6,5,0,12,8,10,7,2] [] [] t199548 = true := by
  decide +kernel
def t199547 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199547_ok : checkTreeNode 12 85 14 [3,1,0,6,5,0,12,8,10,7,2] [13] [] t199547 = true := by
  decide +kernel
def t199546 : CertTree := (.conflictDup 4 6 6 8)
theorem t199546_ok : checkTreeNode 12 85 14 [3,1,0,6,5,13,10,8,12,7,2] [] [] t199546 = true := by
  decide +kernel
def t199545 : CertTree := (.conflictDup 2 4 8 10)
theorem t199545_ok : checkTreeNode 12 85 14 [3,1,13,6,5,0,10,8,12,7,2] [] [] t199545 = true := by
  decide +kernel
def t199544 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199544_ok : checkTreeNode 12 85 14 [3,1,0,6,5,0,10,8,12,7,2] [13] [] t199544 = true := by
  decide +kernel
def t199543 : CertTree := (.conflictDup 5 7 8 11)
theorem t199543_ok : checkTreeNode 12 85 14 [3,1,0,6,5,12,10,8,13,7,2] [] [] t199543 = true := by
  decide +kernel
def t199542 : CertTree := (.conflictDup 0 3 4 6)
theorem t199542_ok : checkTreeNode 12 85 14 [3,1,13,6,5,12,10,8,0,7,2] [] [] t199542 = true := by
  decide +kernel
def t199541 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199541_ok : checkTreeNode 12 85 14 [3,1,0,6,5,12,10,8,0,7,2] [13] [] t199541 = true := by
  decide +kernel
def t199540 : CertTree := (.conflictDup 5 7 8 11)
theorem t199540_ok : checkTreeNode 12 85 14 [3,1,0,6,5,10,12,8,13,7,2] [] [] t199540 = true := by
  decide +kernel
def t199539 : CertTree := (.conflictDup 1 4 6 8)
theorem t199539_ok : checkTreeNode 12 85 14 [3,1,13,6,5,10,12,8,0,7,2] [] [] t199539 = true := by
  decide +kernel
def t199538 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199538_ok : checkTreeNode 12 85 14 [3,1,0,6,5,10,12,8,0,7,2] [13] [] t199538 = true := by
  decide +kernel
def t199537 : CertTree := (.branch false t207226 [(2,t207227)])
theorem t199537_ok : checkTreeNode 12 85 14 [3,1,0,6,5,13,8,12,10,7,2] [] [] t199537 = true := by
  dsimp only [t199537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207226_ok,t207227_ok]
  decide +kernel
def t199536 : CertTree := (.conflictDup 2 4 8 11)
theorem t199536_ok : checkTreeNode 12 85 14 [3,1,13,6,5,0,8,12,10,7,2] [] [] t199536 = true := by
  decide +kernel
def t199535 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199535_ok : checkTreeNode 12 85 14 [3,1,0,6,5,0,8,12,10,7,2] [13] [] t199535 = true := by
  decide +kernel
def t199534 : CertTree := (.conflictDup 5 7 8 11)
theorem t199534_ok : checkTreeNode 12 85 14 [3,1,0,6,5,13,8,10,12,7,2] [] [] t199534 = true := by
  decide +kernel
def t199533 : CertTree := (.conflictDup 2 4 8 10)
theorem t199533_ok : checkTreeNode 12 85 14 [3,1,13,6,5,0,8,10,12,7,2] [] [] t199533 = true := by
  decide +kernel
def t199532 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199532_ok : checkTreeNode 12 85 14 [3,1,0,6,5,0,8,10,12,7,2] [13] [] t199532 = true := by
  decide +kernel
def t199531 : CertTree := (.conflictDup 5 7 8 10)
theorem t199531_ok : checkTreeNode 12 85 14 [3,1,0,6,5,12,8,10,13,7,2] [] [] t199531 = true := by
  decide +kernel
def t199530 : CertTree := (.conflictDup 1 4 5 7)
theorem t199530_ok : checkTreeNode 12 85 14 [3,1,13,6,5,12,8,10,0,7,2] [] [] t199530 = true := by
  decide +kernel
def t199529 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199529_ok : checkTreeNode 12 85 14 [3,1,0,6,5,12,8,10,0,7,2] [13] [] t199529 = true := by
  decide +kernel
def t199528 : CertTree := (.conflictDup 6 8 8 10)
theorem t199528_ok : checkTreeNode 12 85 14 [3,1,0,6,5,10,8,12,13,7,2] [] [] t199528 = true := by
  decide +kernel
def t199527 : CertTree := (.conflictDup 1 4 6 8)
theorem t199527_ok : checkTreeNode 12 85 14 [3,1,13,6,5,10,8,12,0,7,2] [] [] t199527 = true := by
  decide +kernel
def t199526 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199526_ok : checkTreeNode 12 85 14 [3,1,0,6,5,10,8,12,0,7,2] [13] [] t199526 = true := by
  decide +kernel
def t199525 : CertTree := (.conflictDup 3 6 7 10)
theorem t199525_ok : checkTreeNode 12 85 14 [3,1,0,6,5,13,12,9,7,8,2] [] [] t199525 = true := by
  decide +kernel
def t199524 : CertTree := (.conflictDup 0 3 8 11)
theorem t199524_ok : checkTreeNode 12 85 14 [3,1,13,6,5,0,12,9,7,8,2] [] [] t199524 = true := by
  decide +kernel
def t199523 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199523_ok : checkTreeNode 12 85 14 [3,1,0,6,5,0,12,9,7,8,2] [13] [] t199523 = true := by
  decide +kernel
def t199522 : CertTree := (.conflictDup 4 7 7 10)
theorem t199522_ok : checkTreeNode 12 85 14 [3,1,0,6,5,13,9,12,7,8,2] [] [] t199522 = true := by
  decide +kernel
def t199521 : CertTree := (.conflictDup 0 3 8 11)
theorem t199521_ok : checkTreeNode 12 85 14 [3,1,13,6,5,0,9,12,7,8,2] [] [] t199521 = true := by
  decide +kernel
def t199520 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199520_ok : checkTreeNode 12 85 14 [3,1,0,6,5,0,9,12,7,8,2] [13] [] t199520 = true := by
  decide +kernel
def t199519 : CertTree := (.conflictDup 4 7 7 10)
theorem t199519_ok : checkTreeNode 12 85 14 [3,1,0,6,5,9,13,12,7,8,2] [] [] t199519 = true := by
  decide +kernel
def t199518 : CertTree := (.conflictDup 0 3 8 11)
theorem t199518_ok : checkTreeNode 12 85 14 [3,1,13,6,5,9,0,12,7,8,2] [] [] t199518 = true := by
  decide +kernel
def t199517 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199517_ok : checkTreeNode 12 85 14 [3,1,0,6,5,9,0,12,7,8,2] [13] [] t199517 = true := by
  decide +kernel
def t199516 : CertTree := (.conflictDup 3 6 7 9)
theorem t199516_ok : checkTreeNode 12 85 14 [3,1,0,6,5,9,12,13,7,8,2] [] [] t199516 = true := by
  decide +kernel
def t199515 : CertTree := (.conflictDup 0 3 8 11)
theorem t199515_ok : checkTreeNode 12 85 14 [3,1,13,6,5,9,12,0,7,8,2] [] [] t199515 = true := by
  decide +kernel
def t199514 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199514_ok : checkTreeNode 12 85 14 [3,1,0,6,5,9,12,0,7,8,2] [13] [] t199514 = true := by
  decide +kernel
def t199513 : CertTree := (.conflictDup 4 7 7 11)
theorem t199513_ok : checkTreeNode 12 85 14 [3,1,0,6,5,9,13,8,7,10,2] [] [] t199513 = true := by
  decide +kernel
def t199512 : CertTree := (.conflictDup 2 4 8 11)
theorem t199512_ok : checkTreeNode 12 85 14 [3,1,13,6,5,9,0,8,7,10,2] [] [] t199512 = true := by
  decide +kernel
def t199511 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199511_ok : checkTreeNode 12 85 14 [3,1,0,6,5,9,0,8,7,10,2] [13] [] t199511 = true := by
  decide +kernel
def t199510 : CertTree := (.conflictDup 5 7 8 11)
theorem t199510_ok : checkTreeNode 12 85 14 [3,1,0,6,5,13,9,7,12,8,2] [] [] t199510 = true := by
  decide +kernel
def t199509 : CertTree := (.conflictDup 1 4 8 10)
theorem t199509_ok : checkTreeNode 12 85 14 [3,1,13,6,5,0,9,7,12,8,2] [] [] t199509 = true := by
  decide +kernel
def t199508 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199508_ok : checkTreeNode 12 85 14 [3,1,0,6,5,0,9,7,12,8,2] [13] [] t199508 = true := by
  decide +kernel
def t199507 : CertTree := (.conflictDup 3 6 8 11)
theorem t199507_ok : checkTreeNode 12 85 14 [3,1,0,6,5,12,9,7,13,8,2] [] [] t199507 = true := by
  decide +kernel
def t199506 : CertTree := (.conflictDup 0 5 5 8)
theorem t199506_ok : checkTreeNode 12 85 14 [3,1,13,6,5,12,9,7,0,8,2] [] [] t199506 = true := by
  decide +kernel
def t199505 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199505_ok : checkTreeNode 12 85 14 [3,1,0,6,5,12,9,7,0,8,2] [13] [] t199505 = true := by
  decide +kernel
def t199504 : CertTree := (.conflictDup 5 7 8 10)
theorem t199504_ok : checkTreeNode 12 85 14 [3,1,0,6,5,9,12,7,13,8,2] [] [] t199504 = true := by
  decide +kernel
def t199503 : CertTree := (.conflictDup 2 4 6 8)
theorem t199503_ok : checkTreeNode 12 85 14 [3,1,13,6,5,9,12,7,0,8,2] [] [] t199503 = true := by
  decide +kernel
def t199502 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199502_ok : checkTreeNode 12 85 14 [3,1,0,6,5,9,12,7,0,8,2] [13] [] t199502 = true := by
  decide +kernel
def t199501 : CertTree := (.conflictDup 5 7 8 10)
theorem t199501_ok : checkTreeNode 12 85 14 [3,1,0,6,5,13,7,9,12,8,2] [] [] t199501 = true := by
  decide +kernel
def t199500 : CertTree := (.conflictDup 1 4 8 10)
theorem t199500_ok : checkTreeNode 12 85 14 [3,1,13,6,5,0,7,9,12,8,2] [] [] t199500 = true := by
  decide +kernel
def t199499 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199499_ok : checkTreeNode 12 85 14 [3,1,0,6,5,0,7,9,12,8,2] [13] [] t199499 = true := by
  decide +kernel
def t199498 : CertTree := (.conflictDup 3 6 8 11)
theorem t199498_ok : checkTreeNode 12 85 14 [3,1,0,6,5,12,7,9,13,8,2] [] [] t199498 = true := by
  decide +kernel
def t199497 : CertTree := (.conflictDup 0 5 5 8)
theorem t199497_ok : checkTreeNode 12 85 14 [3,1,13,6,5,12,7,9,0,8,2] [] [] t199497 = true := by
  decide +kernel
def t199496 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199496_ok : checkTreeNode 12 85 14 [3,1,0,6,5,12,7,9,0,8,2] [13] [] t199496 = true := by
  decide +kernel
def t199495 : CertTree := (.conflictDup 4 7 8 10)
theorem t199495_ok : checkTreeNode 12 85 14 [3,1,0,6,5,9,7,12,13,8,2] [] [] t199495 = true := by
  decide +kernel
def t199494 : CertTree := (.conflictDup 2 4 6 8)
theorem t199494_ok : checkTreeNode 12 85 14 [3,1,13,6,5,9,7,12,0,8,2] [] [] t199494 = true := by
  decide +kernel
def t199493 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199493_ok : checkTreeNode 12 85 14 [3,1,0,6,5,9,7,12,0,8,2] [13] [] t199493 = true := by
  decide +kernel
def t182202 : CertTree := (.branch false t199553 [(2,t199554),(5,t199555)])
theorem t182202_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,12,10,8,7,2] [] [] t182202 = true := by
  dsimp only [t182202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199553_ok,t199554_ok,t199555_ok]
  decide +kernel
def t182201 : CertTree := (.conflictDup 4 6 8 11)
theorem t182201_ok : checkTreeNode 12 85 13 [3,1,0,6,5,12,0,10,8,7,2] [] [] t182201 = true := by
  decide +kernel
def t182200 : CertTree := (.conflictDup 0 5 7 11)
theorem t182200_ok : checkTreeNode 12 85 13 [3,1,12,6,5,0,0,10,8,7,2] [] [] t182200 = true := by
  decide +kernel
def t182199 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t182199_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,0,10,8,7,2] [12] [] t182199 = true := by
  decide +kernel
def t182198 : CertTree := (.branch false t199550 [(2,t199551),(5,t199552)])
theorem t182198_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,10,12,8,7,2] [] [] t182198 = true := by
  dsimp only [t182198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199550_ok,t199551_ok,t199552_ok]
  decide +kernel
def t182197 : CertTree := (.conflictDup 4 6 8 11)
theorem t182197_ok : checkTreeNode 12 85 13 [3,1,0,6,5,12,10,0,8,7,2] [] [] t182197 = true := by
  decide +kernel
def t182196 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t182196_ok : checkTreeNode 12 85 13 [3,1,12,6,5,0,10,0,8,7,2] [] [] t182196 = true := by
  decide +kernel
def t182195 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t182195_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,10,0,8,7,2] [12] [] t182195 = true := by
  decide +kernel
def t182194 : CertTree := (.branch false t199547 [(2,t199548),(5,t199549)])
theorem t182194_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,12,8,10,7,2] [] [] t182194 = true := by
  dsimp only [t182194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199547_ok,t199548_ok,t199549_ok]
  decide +kernel
def t182193 : CertTree := (.conflictDup 4 6 8 10)
theorem t182193_ok : checkTreeNode 12 85 13 [3,1,0,6,5,12,0,8,10,7,2] [] [] t182193 = true := by
  decide +kernel
def t182192 : CertTree := (.conflictDup 1 4 8 11)
theorem t182192_ok : checkTreeNode 12 85 13 [3,1,12,6,5,0,0,8,10,7,2] [] [] t182192 = true := by
  decide +kernel
def t182191 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t182191_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,0,8,10,7,2] [12] [] t182191 = true := by
  decide +kernel
def t182190 : CertTree := (.branch false t199544 [(2,t199545),(5,t199546)])
theorem t182190_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,10,8,12,7,2] [] [] t182190 = true := by
  dsimp only [t182190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199544_ok,t199545_ok,t199546_ok]
  decide +kernel
def t182189 : CertTree := (.branch false t199541 [(2,t199542),(8,t199543)])
theorem t182189_ok : checkTreeNode 12 85 13 [3,1,0,6,5,12,10,8,0,7,2] [] [] t182189 = true := by
  dsimp only [t182189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199541_ok,t199542_ok,t199543_ok]
  decide +kernel
def t182188 : CertTree := (.conflictDup 2 4 6 8)
theorem t182188_ok : checkTreeNode 12 85 13 [3,1,12,6,5,0,10,8,0,7,2] [] [] t182188 = true := by
  decide +kernel
def t182187 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t182187_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,10,8,0,7,2] [12] [] t182187 = true := by
  decide +kernel
def t182186 : CertTree := (.conflictDup 3 6 8 11)
theorem t182186_ok : checkTreeNode 12 85 13 [3,1,0,6,5,10,0,8,12,7,2] [] [] t182186 = true := by
  decide +kernel
def t182185 : CertTree := (.branch false t199538 [(2,t199539),(8,t199540)])
theorem t182185_ok : checkTreeNode 12 85 13 [3,1,0,6,5,10,12,8,0,7,2] [] [] t182185 = true := by
  dsimp only [t182185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199538_ok,t199539_ok,t199540_ok]
  decide +kernel
def t182184 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t182184_ok : checkTreeNode 12 85 13 [3,1,12,6,5,10,0,8,0,7,2] [] [] t182184 = true := by
  decide +kernel
def t182183 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182183_ok : checkTreeNode 12 85 13 [3,1,0,6,5,10,0,8,0,7,2] [12] [] t182183 = true := by
  decide +kernel
def t182182 : CertTree := (.branch false t199535 [(2,t199536),(5,t199537)])
theorem t182182_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,8,12,10,7,2] [] [] t182182 = true := by
  dsimp only [t182182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199535_ok,t199536_ok,t199537_ok]
  decide +kernel
def t182181 : CertTree := (.conflictDup 4 6 8 10)
theorem t182181_ok : checkTreeNode 12 85 13 [3,1,0,6,5,12,8,0,10,7,2] [] [] t182181 = true := by
  decide +kernel
def t182180 : CertTree := (.conflictDup 1 4 8 11)
theorem t182180_ok : checkTreeNode 12 85 13 [3,1,12,6,5,0,8,0,10,7,2] [] [] t182180 = true := by
  decide +kernel
def t182179 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t182179_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,8,0,10,7,2] [12] [] t182179 = true := by
  decide +kernel
def t182178 : CertTree := (.branch false t199532 [(2,t199533),(5,t199534)])
theorem t182178_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,8,10,12,7,2] [] [] t182178 = true := by
  dsimp only [t182178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199532_ok,t199533_ok,t199534_ok]
  decide +kernel
def t182177 : CertTree := (.branch false t199529 [(2,t199530),(8,t199531)])
theorem t182177_ok : checkTreeNode 12 85 13 [3,1,0,6,5,12,8,10,0,7,2] [] [] t182177 = true := by
  dsimp only [t182177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199529_ok,t199530_ok,t199531_ok]
  decide +kernel
def t182176 : CertTree := (.conflictDup 2 4 6 8)
theorem t182176_ok : checkTreeNode 12 85 13 [3,1,12,6,5,0,8,10,0,7,2] [] [] t182176 = true := by
  decide +kernel
def t182175 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t182175_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,8,10,0,7,2] [12] [] t182175 = true := by
  decide +kernel
def t182174 : CertTree := (.conflictDup 3 6 8 11)
theorem t182174_ok : checkTreeNode 12 85 13 [3,1,0,6,5,10,8,0,12,7,2] [] [] t182174 = true := by
  decide +kernel
def t182173 : CertTree := (.branch false t199526 [(2,t199527),(8,t199528)])
theorem t182173_ok : checkTreeNode 12 85 13 [3,1,0,6,5,10,8,12,0,7,2] [] [] t182173 = true := by
  dsimp only [t182173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199526_ok,t199527_ok,t199528_ok]
  decide +kernel
def t182172 : CertTree := (.conflictDup 2 4 5 7)
theorem t182172_ok : checkTreeNode 12 85 13 [3,1,12,6,5,10,8,0,0,7,2] [] [] t182172 = true := by
  decide +kernel
def t182171 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t182171_ok : checkTreeNode 12 85 13 [3,1,0,6,5,10,8,0,0,7,2] [12] [] t182171 = true := by
  decide +kernel
def t182170 : CertTree := (.branch false t199523 [(2,t199524),(5,t199525)])
theorem t182170_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,12,9,7,8,2] [] [] t182170 = true := by
  dsimp only [t182170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199523_ok,t199524_ok,t199525_ok]
  decide +kernel
def t182169 : CertTree := (.conflictDup 4 6 8 11)
theorem t182169_ok : checkTreeNode 12 85 13 [3,1,0,6,5,12,0,9,7,8,2] [] [] t182169 = true := by
  decide +kernel
def t182168 : CertTree := (.conflictDup 1 5 7 10)
theorem t182168_ok : checkTreeNode 12 85 13 [3,1,12,6,5,0,0,9,7,8,2] [] [] t182168 = true := by
  decide +kernel
def t182167 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t182167_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,0,9,7,8,2] [12] [] t182167 = true := by
  decide +kernel
def t182166 : CertTree := (.branch false t199520 [(2,t199521),(5,t199522)])
theorem t182166_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,9,12,7,8,2] [] [] t182166 = true := by
  dsimp only [t182166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199520_ok,t199521_ok,t199522_ok]
  decide +kernel
def t182165 : CertTree := (.conflictDup 4 6 8 11)
theorem t182165_ok : checkTreeNode 12 85 13 [3,1,0,6,5,12,9,0,7,8,2] [] [] t182165 = true := by
  decide +kernel
def t182164 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t182164_ok : checkTreeNode 12 85 13 [3,1,12,6,5,0,9,0,7,8,2] [] [] t182164 = true := by
  decide +kernel
def t182163 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t182163_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,9,0,7,8,2] [12] [] t182163 = true := by
  decide +kernel
def t182162 : CertTree := (.branch false t199517 [(2,t199518),(6,t199519)])
theorem t182162_ok : checkTreeNode 12 85 13 [3,1,0,6,5,9,0,12,7,8,2] [] [] t182162 = true := by
  dsimp only [t182162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199517_ok,t199518_ok,t199519_ok]
  decide +kernel
def t182161 : CertTree := (.branch false t199514 [(2,t199515),(7,t199516)])
theorem t182161_ok : checkTreeNode 12 85 13 [3,1,0,6,5,9,12,0,7,8,2] [] [] t182161 = true := by
  dsimp only [t182161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199514_ok,t199515_ok,t199516_ok]
  decide +kernel
def t182160 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c8),(1,p 0x174c839839ca),(2,p 0x1744839839ca),(3,p 0x8a239cc),(1,p 0x2239ce)] [])
theorem t182160_ok : checkTreeNode 12 85 13 [3,1,12,6,5,9,0,0,7,8,2] [] [] t182160 = true := by
  decide +kernel
def t182159 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t182159_ok : checkTreeNode 12 85 13 [3,1,0,6,5,9,0,0,7,8,2] [12] [] t182159 = true := by
  decide +kernel
def t182158 : CertTree := (.branch false t199511 [(2,t199512),(6,t199513)])
theorem t182158_ok : checkTreeNode 12 85 13 [3,1,0,6,5,9,0,8,7,10,2] [] [] t182158 = true := by
  dsimp only [t182158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199511_ok,t199512_ok,t199513_ok]
  decide +kernel
def t182157 : CertTree := (.conflictDup 6 8 8 11)
theorem t182157_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,12,7,9,8,2] [] [] t182157 = true := by
  decide +kernel
def t182156 : CertTree := (.conflictDup 4 6 8 10)
theorem t182156_ok : checkTreeNode 12 85 13 [3,1,0,6,5,12,0,7,9,8,2] [] [] t182156 = true := by
  decide +kernel
def t182155 : CertTree := (.conflictDup 1 4 8 11)
theorem t182155_ok : checkTreeNode 12 85 13 [3,1,12,6,5,0,0,7,9,8,2] [] [] t182155 = true := by
  decide +kernel
def t182154 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t182154_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,0,7,9,8,2] [12] [] t182154 = true := by
  decide +kernel
def t182153 : CertTree := (.branch false t199508 [(2,t199509),(5,t199510)])
theorem t182153_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,9,7,12,8,2] [] [] t182153 = true := by
  dsimp only [t182153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199508_ok,t199509_ok,t199510_ok]
  decide +kernel
def t182152 : CertTree := (.branch false t199505 [(2,t199506),(8,t199507)])
theorem t182152_ok : checkTreeNode 12 85 13 [3,1,0,6,5,12,9,7,0,8,2] [] [] t182152 = true := by
  dsimp only [t182152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199505_ok,t199506_ok,t199507_ok]
  decide +kernel
def t182151 : CertTree := (.conflictDup 0 3 6 8)
theorem t182151_ok : checkTreeNode 12 85 13 [3,1,12,6,5,0,9,7,0,8,2] [] [] t182151 = true := by
  decide +kernel
def t182150 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t182150_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,9,7,0,8,2] [12] [] t182150 = true := by
  decide +kernel
def t182149 : CertTree := (.conflictDup 3 6 8 10)
theorem t182149_ok : checkTreeNode 12 85 13 [3,1,0,6,5,9,0,7,12,8,2] [] [] t182149 = true := by
  decide +kernel
def t182148 : CertTree := (.branch false t199502 [(2,t199503),(8,t199504)])
theorem t182148_ok : checkTreeNode 12 85 13 [3,1,0,6,5,9,12,7,0,8,2] [] [] t182148 = true := by
  dsimp only [t182148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199502_ok,t199503_ok,t199504_ok]
  decide +kernel
def t182147 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t182147_ok : checkTreeNode 12 85 13 [3,1,12,6,5,9,0,7,0,8,2] [] [] t182147 = true := by
  decide +kernel
def t182146 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182146_ok : checkTreeNode 12 85 13 [3,1,0,6,5,9,0,7,0,8,2] [12] [] t182146 = true := by
  decide +kernel
def t182145 : CertTree := (.conflictDup 6 8 8 11)
theorem t182145_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,7,12,9,8,2] [] [] t182145 = true := by
  decide +kernel
def t182144 : CertTree := (.conflictDup 5 7 8 11)
theorem t182144_ok : checkTreeNode 12 85 13 [3,1,0,6,5,12,7,0,9,8,2] [] [] t182144 = true := by
  decide +kernel
def t182143 : CertTree := (.conflictDup 1 4 8 11)
theorem t182143_ok : checkTreeNode 12 85 13 [3,1,12,6,5,0,7,0,9,8,2] [] [] t182143 = true := by
  decide +kernel
def t182142 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t182142_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,7,0,9,8,2] [12] [] t182142 = true := by
  decide +kernel
def t182141 : CertTree := (.branch false t199499 [(2,t199500),(5,t199501)])
theorem t182141_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,7,9,12,8,2] [] [] t182141 = true := by
  dsimp only [t182141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199499_ok,t199500_ok,t199501_ok]
  decide +kernel
def t182140 : CertTree := (.branch false t199496 [(2,t199497),(8,t199498)])
theorem t182140_ok : checkTreeNode 12 85 13 [3,1,0,6,5,12,7,9,0,8,2] [] [] t182140 = true := by
  dsimp only [t182140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199496_ok,t199497_ok,t199498_ok]
  decide +kernel
def t182139 : CertTree := (.conflictDup 0 3 6 8)
theorem t182139_ok : checkTreeNode 12 85 13 [3,1,12,6,5,0,7,9,0,8,2] [] [] t182139 = true := by
  decide +kernel
def t182138 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t182138_ok : checkTreeNode 12 85 13 [3,1,0,6,5,0,7,9,0,8,2] [12] [] t182138 = true := by
  decide +kernel
def t182137 : CertTree := (.conflictDup 3 6 8 10)
theorem t182137_ok : checkTreeNode 12 85 13 [3,1,0,6,5,9,7,0,12,8,2] [] [] t182137 = true := by
  decide +kernel
def t182136 : CertTree := (.branch false t199493 [(2,t199494),(8,t199495)])
theorem t182136_ok : checkTreeNode 12 85 13 [3,1,0,6,5,9,7,12,0,8,2] [] [] t182136 = true := by
  dsimp only [t182136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199493_ok,t199494_ok,t199495_ok]
  decide +kernel
def t182135 : CertTree := (.conflictDup 0 3 5 7)
theorem t182135_ok : checkTreeNode 12 85 13 [3,1,12,6,5,9,7,0,0,8,2] [] [] t182135 = true := by
  decide +kernel
def t182134 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t182134_ok : checkTreeNode 12 85 13 [3,1,0,6,5,9,7,0,0,8,2] [12] [] t182134 = true := by
  decide +kernel
def t151793 : CertTree := (.branch false t182199 [(2,t182200),(5,t182201),(6,t182202)])
theorem t151793_ok : checkTreeNode 12 85 12 [3,1,0,6,5,0,0,10,8,7,2] [] [] t151793 = true := by
  dsimp only [t151793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182199_ok,t182200_ok,t182201_ok,t182202_ok]
  decide +kernel
def t151792 : CertTree := (.branch false t182195 [(2,t182196),(5,t182197),(7,t182198)])
theorem t151792_ok : checkTreeNode 12 85 12 [3,1,0,6,5,0,10,0,8,7,2] [] [] t151792 = true := by
  dsimp only [t151792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182195_ok,t182196_ok,t182197_ok,t182198_ok]
  decide +kernel
def t151791 : CertTree := (.branch false t182191 [(2,t182192),(5,t182193),(6,t182194)])
theorem t151791_ok : checkTreeNode 12 85 12 [3,1,0,6,5,0,0,8,10,7,2] [] [] t151791 = true := by
  dsimp only [t151791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182191_ok,t182192_ok,t182193_ok,t182194_ok]
  decide +kernel
def t151790 : CertTree := (.branch false t182187 [(2,t182188),(5,t182189),(8,t182190)])
theorem t151790_ok : checkTreeNode 12 85 12 [3,1,0,6,5,0,10,8,0,7,2] [] [] t151790 = true := by
  dsimp only [t151790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182187_ok,t182188_ok,t182189_ok,t182190_ok]
  decide +kernel
def t151789 : CertTree := (.branch false t182183 [(2,t182184),(6,t182185),(8,t182186)])
theorem t151789_ok : checkTreeNode 12 85 12 [3,1,0,6,5,10,0,8,0,7,2] [] [] t151789 = true := by
  dsimp only [t151789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182183_ok,t182184_ok,t182185_ok,t182186_ok]
  decide +kernel
def t151788 : CertTree := (.branch false t182179 [(2,t182180),(5,t182181),(7,t182182)])
theorem t151788_ok : checkTreeNode 12 85 12 [3,1,0,6,5,0,8,0,10,7,2] [] [] t151788 = true := by
  dsimp only [t151788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182179_ok,t182180_ok,t182181_ok,t182182_ok]
  decide +kernel
def t151787 : CertTree := (.branch false t182175 [(2,t182176),(5,t182177),(8,t182178)])
theorem t151787_ok : checkTreeNode 12 85 12 [3,1,0,6,5,0,8,10,0,7,2] [] [] t151787 = true := by
  dsimp only [t151787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182175_ok,t182176_ok,t182177_ok,t182178_ok]
  decide +kernel
def t151786 : CertTree := (.branch false t182171 [(2,t182172),(7,t182173),(8,t182174)])
theorem t151786_ok : checkTreeNode 12 85 12 [3,1,0,6,5,10,8,0,0,7,2] [] [] t151786 = true := by
  dsimp only [t151786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182171_ok,t182172_ok,t182173_ok,t182174_ok]
  decide +kernel
def t151785 : CertTree := (.branch false t182167 [(2,t182168),(5,t182169),(6,t182170)])
theorem t151785_ok : checkTreeNode 12 85 12 [3,1,0,6,5,0,0,9,7,8,2] [] [] t151785 = true := by
  dsimp only [t151785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182167_ok,t182168_ok,t182169_ok,t182170_ok]
  decide +kernel
def t151784 : CertTree := (.branch false t182163 [(2,t182164),(5,t182165),(7,t182166)])
theorem t151784_ok : checkTreeNode 12 85 12 [3,1,0,6,5,0,9,0,7,8,2] [] [] t151784 = true := by
  dsimp only [t151784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182163_ok,t182164_ok,t182165_ok,t182166_ok]
  decide +kernel
def t151783 : CertTree := (.branch false t182159 [(2,t182160),(6,t182161),(7,t182162)])
theorem t151783_ok : checkTreeNode 12 85 12 [3,1,0,6,5,9,0,0,7,8,2] [] [] t151783 = true := by
  dsimp only [t151783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182159_ok,t182160_ok,t182161_ok,t182162_ok]
  decide +kernel
def t151782 : CertTree := (.advance 9 11 t182158)
theorem t151782_ok : checkTreeNode 12 85 12 [3,1,0,6,5,9,0,8,7,10,2] [] [] t151782 = true := by
  dsimp only [t151782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182158_ok]
  decide +kernel
def t151781 : CertTree := (.branch false t182154 [(2,t182155),(5,t182156),(6,t182157)])
theorem t151781_ok : checkTreeNode 12 85 12 [3,1,0,6,5,0,0,7,9,8,2] [] [] t151781 = true := by
  dsimp only [t151781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182154_ok,t182155_ok,t182156_ok,t182157_ok]
  decide +kernel
def t151780 : CertTree := (.branch false t182150 [(2,t182151),(5,t182152),(8,t182153)])
theorem t151780_ok : checkTreeNode 12 85 12 [3,1,0,6,5,0,9,7,0,8,2] [] [] t151780 = true := by
  dsimp only [t151780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182150_ok,t182151_ok,t182152_ok,t182153_ok]
  decide +kernel
def t151779 : CertTree := (.branch false t182146 [(2,t182147),(6,t182148),(8,t182149)])
theorem t151779_ok : checkTreeNode 12 85 12 [3,1,0,6,5,9,0,7,0,8,2] [] [] t151779 = true := by
  dsimp only [t151779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182146_ok,t182147_ok,t182148_ok,t182149_ok]
  decide +kernel
def t151778 : CertTree := (.branch false t182142 [(2,t182143),(5,t182144),(7,t182145)])
theorem t151778_ok : checkTreeNode 12 85 12 [3,1,0,6,5,0,7,0,9,8,2] [] [] t151778 = true := by
  dsimp only [t151778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182142_ok,t182143_ok,t182144_ok,t182145_ok]
  decide +kernel
def t151777 : CertTree := (.branch false t182138 [(2,t182139),(5,t182140),(8,t182141)])
theorem t151777_ok : checkTreeNode 12 85 12 [3,1,0,6,5,0,7,9,0,8,2] [] [] t151777 = true := by
  dsimp only [t151777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182138_ok,t182139_ok,t182140_ok,t182141_ok]
  decide +kernel
def t151776 : CertTree := (.branch false t182134 [(2,t182135),(7,t182136),(8,t182137)])
theorem t151776_ok : checkTreeNode 12 85 12 [3,1,0,6,5,9,7,0,0,8,2] [] [] t151776 = true := by
  dsimp only [t151776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182134_ok,t182135_ok,t182136_ok,t182137_ok]
  decide +kernel
def t112079 : CertTree := (.advance 3 5 t151793)
theorem t112079_ok : checkTreeNode 12 85 11 [3,1,0,6,5,0,0,10,8,7,2] [] [] t112079 = true := by
  dsimp only [t112079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151793_ok]
  decide +kernel
def t112078 : CertTree := (.advance 3 5 t151792)
theorem t112078_ok : checkTreeNode 12 85 11 [3,1,0,6,5,0,10,0,8,7,2] [] [] t112078 = true := by
  dsimp only [t112078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151792_ok]
  decide +kernel
def t112077 : CertTree := (.conflictDup 4 6 8 10)
theorem t112077_ok : checkTreeNode 12 85 11 [3,1,0,6,5,10,0,0,8,7,2] [] [] t112077 = true := by
  decide +kernel
def t112076 : CertTree := (.conflictDup 1 4 8 11)
theorem t112076_ok : checkTreeNode 12 85 11 [3,1,10,6,5,0,0,0,8,7,2] [] [] t112076 = true := by
  decide +kernel
def t112075 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t112075_ok : checkTreeNode 12 85 11 [3,1,0,6,5,0,0,0,8,7,2] [10] [] t112075 = true := by
  decide +kernel
def t112074 : CertTree := (.advance 3 5 t151791)
theorem t112074_ok : checkTreeNode 12 85 11 [3,1,0,6,5,0,0,8,10,7,2] [] [] t112074 = true := by
  dsimp only [t112074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151791_ok]
  decide +kernel
def t112073 : CertTree := (.advance 3 5 t151790)
theorem t112073_ok : checkTreeNode 12 85 11 [3,1,0,6,5,0,10,8,0,7,2] [] [] t112073 = true := by
  dsimp only [t112073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151790_ok]
  decide +kernel
def t112072 : CertTree := (.advance 3 5 t151789)
theorem t112072_ok : checkTreeNode 12 85 11 [3,1,0,6,5,10,0,8,0,7,2] [] [] t112072 = true := by
  dsimp only [t112072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151789_ok]
  decide +kernel
def t112071 : CertTree := (.conflictDup 1 3 3 5)
theorem t112071_ok : checkTreeNode 12 85 11 [3,1,10,6,5,0,0,8,0,7,2] [] [] t112071 = true := by
  decide +kernel
def t112070 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t112070_ok : checkTreeNode 12 85 11 [3,1,0,6,5,0,0,8,0,7,2] [10] [] t112070 = true := by
  decide +kernel
def t112069 : CertTree := (.advance 3 5 t151788)
theorem t112069_ok : checkTreeNode 12 85 11 [3,1,0,6,5,0,8,0,10,7,2] [] [] t112069 = true := by
  dsimp only [t112069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151788_ok]
  decide +kernel
def t112068 : CertTree := (.advance 3 5 t151787)
theorem t112068_ok : checkTreeNode 12 85 11 [3,1,0,6,5,0,8,10,0,7,2] [] [] t112068 = true := by
  dsimp only [t112068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151787_ok]
  decide +kernel
def t112067 : CertTree := (.advance 3 5 t151786)
theorem t112067_ok : checkTreeNode 12 85 11 [3,1,0,6,5,10,8,0,0,7,2] [] [] t112067 = true := by
  dsimp only [t112067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151786_ok]
  decide +kernel
def t112066 : CertTree := (.conflictDup 1 3 3 5)
theorem t112066_ok : checkTreeNode 12 85 11 [3,1,10,6,5,0,8,0,0,7,2] [] [] t112066 = true := by
  decide +kernel
def t112065 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t112065_ok : checkTreeNode 12 85 11 [3,1,0,6,5,0,8,0,0,7,2] [10] [] t112065 = true := by
  decide +kernel
def t112064 : CertTree := (.advance 3 5 t151785)
theorem t112064_ok : checkTreeNode 12 85 11 [3,1,0,6,5,0,0,9,7,8,2] [] [] t112064 = true := by
  dsimp only [t112064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151785_ok]
  decide +kernel
def t112063 : CertTree := (.advance 3 5 t151784)
theorem t112063_ok : checkTreeNode 12 85 11 [3,1,0,6,5,0,9,0,7,8,2] [] [] t112063 = true := by
  dsimp only [t112063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151784_ok]
  decide +kernel
def t112062 : CertTree := (.advance 3 5 t151783)
theorem t112062_ok : checkTreeNode 12 85 11 [3,1,0,6,5,9,0,0,7,8,2] [] [] t112062 = true := by
  dsimp only [t112062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151783_ok]
  decide +kernel
def t112061 : CertTree := (.advance 3 5 t151782)
theorem t112061_ok : checkTreeNode 12 85 11 [3,1,0,6,5,9,0,8,7,10,2] [] [] t112061 = true := by
  dsimp only [t112061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151782_ok]
  decide +kernel
def t112060 : CertTree := (.dual 9998 [(769,p 0xb96a48b5205a8e34618830c2),(769,p 0xb52818c6),(2308,p 0x5294)] [])
theorem t112060_ok : checkTreeNode 12 85 11 [3,1,0,6,5,9,10,8,7,0,2] [] [] t112060 = true := by
  decide +kernel
def t112059 : CertTree := (.conflictDup 0 3 4 6)
theorem t112059_ok : checkTreeNode 12 85 11 [3,1,10,6,5,9,0,8,7,0,2] [] [] t112059 = true := by
  decide +kernel
def t112058 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112058_ok : checkTreeNode 12 85 11 [3,1,0,6,5,9,0,8,7,0,2] [10] [] t112058 = true := by
  decide +kernel
def t112057 : CertTree := (.conflictDup 5 7 8 10)
theorem t112057_ok : checkTreeNode 12 85 11 [3,1,0,6,5,9,8,0,7,10,2] [] [] t112057 = true := by
  decide +kernel
def t112056 : CertTree := (.conflictDup 5 7 7 9)
theorem t112056_ok : checkTreeNode 12 85 11 [3,1,0,6,5,9,8,10,7,0,2] [] [] t112056 = true := by
  decide +kernel
def t112055 : CertTree := (.conflictDup 1 4 5 7)
theorem t112055_ok : checkTreeNode 12 85 11 [3,1,10,6,5,9,8,0,7,0,2] [] [] t112055 = true := by
  decide +kernel
def t112054 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112054_ok : checkTreeNode 12 85 11 [3,1,0,6,5,9,8,0,7,0,2] [10] [] t112054 = true := by
  decide +kernel
def t112053 : CertTree := (.conflictDup 3 6 8 11)
theorem t112053_ok : checkTreeNode 12 85 11 [3,1,0,6,5,8,0,9,7,10,2] [] [] t112053 = true := by
  decide +kernel
def t112052 : CertTree := (.conflictDup 3 6 6 8)
theorem t112052_ok : checkTreeNode 12 85 11 [3,1,0,6,5,8,10,9,7,0,2] [] [] t112052 = true := by
  decide +kernel
def t112051 : CertTree := (.conflictDup 2 4 7 9)
theorem t112051_ok : checkTreeNode 12 85 11 [3,1,10,6,5,8,0,9,7,0,2] [] [] t112051 = true := by
  decide +kernel
def t112050 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112050_ok : checkTreeNode 12 85 11 [3,1,0,6,5,8,0,9,7,0,2] [10] [] t112050 = true := by
  decide +kernel
def t112049 : CertTree := (.conflictDup 3 6 8 11)
theorem t112049_ok : checkTreeNode 12 85 11 [3,1,0,6,5,8,9,0,7,10,2] [] [] t112049 = true := by
  decide +kernel
def t112048 : CertTree := (.conflictDup 5 7 7 9)
theorem t112048_ok : checkTreeNode 12 85 11 [3,1,0,6,5,8,9,10,7,0,2] [] [] t112048 = true := by
  decide +kernel
def t112047 : CertTree := (.conflictDup 1 4 5 7)
theorem t112047_ok : checkTreeNode 12 85 11 [3,1,10,6,5,8,9,0,7,0,2] [] [] t112047 = true := by
  decide +kernel
def t112046 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112046_ok : checkTreeNode 12 85 11 [3,1,0,6,5,8,9,0,7,0,2] [10] [] t112046 = true := by
  decide +kernel
def t112045 : CertTree := (.advance 3 5 t151781)
theorem t112045_ok : checkTreeNode 12 85 11 [3,1,0,6,5,0,0,7,9,8,2] [] [] t112045 = true := by
  dsimp only [t112045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151781_ok]
  decide +kernel
def t112044 : CertTree := (.advance 3 5 t151780)
theorem t112044_ok : checkTreeNode 12 85 11 [3,1,0,6,5,0,9,7,0,8,2] [] [] t112044 = true := by
  dsimp only [t112044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151780_ok]
  decide +kernel
def t112043 : CertTree := (.advance 3 5 t151779)
theorem t112043_ok : checkTreeNode 12 85 11 [3,1,0,6,5,9,0,7,0,8,2] [] [] t112043 = true := by
  dsimp only [t112043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151779_ok]
  decide +kernel
def t112042 : CertTree := (.conflictDup 3 6 8 11)
theorem t112042_ok : checkTreeNode 12 85 11 [3,1,0,6,5,9,0,7,8,10,2] [] [] t112042 = true := by
  decide +kernel
def t112041 : CertTree := (.dual 9998 [(769,p 0xb96a48b5205a8e34618830c2),(769,p 0xb52818c6),(2308,p 0x5294)] [])
theorem t112041_ok : checkTreeNode 12 85 11 [3,1,0,6,5,9,10,7,8,0,2] [] [] t112041 = true := by
  decide +kernel
def t112040 : CertTree := (.conflictDup 0 3 4 6)
theorem t112040_ok : checkTreeNode 12 85 11 [3,1,10,6,5,9,0,7,8,0,2] [] [] t112040 = true := by
  decide +kernel
def t112039 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112039_ok : checkTreeNode 12 85 11 [3,1,0,6,5,9,0,7,8,0,2] [10] [] t112039 = true := by
  decide +kernel
def t112038 : CertTree := (.conflictDup 3 6 8 10)
theorem t112038_ok : checkTreeNode 12 85 11 [3,1,0,6,5,8,0,7,9,10,2] [] [] t112038 = true := by
  decide +kernel
def t112037 : CertTree := (.dual 9998 [(769,p 0xb96a48b5205a8e34618830c2),(769,p 0xb52818c6),(2308,p 0x5294)] [])
theorem t112037_ok : checkTreeNode 12 85 11 [3,1,0,6,5,8,10,7,9,0,2] [] [] t112037 = true := by
  decide +kernel
def t112036 : CertTree := (.conflictDup 2 4 7 9)
theorem t112036_ok : checkTreeNode 12 85 11 [3,1,10,6,5,8,0,7,9,0,2] [] [] t112036 = true := by
  decide +kernel
def t112035 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112035_ok : checkTreeNode 12 85 11 [3,1,0,6,5,8,0,7,9,0,2] [10] [] t112035 = true := by
  decide +kernel
def t112034 : CertTree := (.advance 3 5 t151778)
theorem t112034_ok : checkTreeNode 12 85 11 [3,1,0,6,5,0,7,0,9,8,2] [] [] t112034 = true := by
  dsimp only [t112034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151778_ok]
  decide +kernel
def t112033 : CertTree := (.advance 3 5 t151777)
theorem t112033_ok : checkTreeNode 12 85 11 [3,1,0,6,5,0,7,9,0,8,2] [] [] t112033 = true := by
  dsimp only [t112033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151777_ok]
  decide +kernel
def t112032 : CertTree := (.advance 3 5 t151776)
theorem t112032_ok : checkTreeNode 12 85 11 [3,1,0,6,5,9,7,0,0,8,2] [] [] t112032 = true := by
  dsimp only [t112032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151776_ok]
  decide +kernel
def t112031 : CertTree := (.conflictDup 3 6 8 11)
theorem t112031_ok : checkTreeNode 12 85 11 [3,1,0,6,5,9,7,0,8,10,2] [] [] t112031 = true := by
  decide +kernel
def t112030 : CertTree := (.dual 9998 [(769,p 0xb96a48b5205a8e34618830c2),(769,p 0xb52818c6),(2308,p 0x5294)] [])
theorem t112030_ok : checkTreeNode 12 85 11 [3,1,0,6,5,9,7,10,8,0,2] [] [] t112030 = true := by
  decide +kernel
def t112029 : CertTree := (.conflictDup 2 4 5 7)
theorem t112029_ok : checkTreeNode 12 85 11 [3,1,10,6,5,9,7,0,8,0,2] [] [] t112029 = true := by
  decide +kernel
def t112028 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112028_ok : checkTreeNode 12 85 11 [3,1,0,6,5,9,7,0,8,0,2] [10] [] t112028 = true := by
  decide +kernel
def t73561 : CertTree := (.branch false t112075 [(2,t112076),(5,t112077),(6,t112078),(7,t112079)])
theorem t73561_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,0,0,8,7,2] [] [] t73561 = true := by
  dsimp only [t73561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112075_ok,t112076_ok,t112077_ok,t112078_ok,t112079_ok]
  decide +kernel
def t73560 : CertTree := (.branch false t112070 [(2,t112071),(5,t112072),(6,t112073),(8,t112074)])
theorem t73560_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,0,8,0,7,2] [] [] t73560 = true := by
  dsimp only [t73560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112070_ok,t112071_ok,t112072_ok,t112073_ok,t112074_ok]
  decide +kernel
def t73559 : CertTree := (.branch false t112065 [(2,t112066),(5,t112067),(7,t112068),(8,t112069)])
theorem t73559_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,8,0,0,7,2] [] [] t73559 = true := by
  dsimp only [t73559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112065_ok,t112066_ok,t112067_ok,t112068_ok,t112069_ok]
  decide +kernel
def t73558 : CertTree := (.advance 9 11 t112064)
theorem t73558_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,0,9,7,8,2] [] [] t73558 = true := by
  dsimp only [t73558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112064_ok]
  decide +kernel
def t73557 : CertTree := (.advance 9 11 t112063)
theorem t73557_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,9,0,7,8,2] [] [] t73557 = true := by
  dsimp only [t73557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112063_ok]
  decide +kernel
def t73556 : CertTree := (.advance 9 11 t112062)
theorem t73556_ok : checkTreeNode 12 85 10 [3,1,0,6,5,9,0,0,7,8,2] [] [] t73556 = true := by
  dsimp only [t73556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112062_ok]
  decide +kernel
def t73555 : CertTree := (.conflictDup 1 3 9 11)
theorem t73555_ok : checkTreeNode 12 85 10 [3,1,9,6,5,0,0,0,7,8,2] [] [] t73555 = true := by
  decide +kernel
def t73554 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t73554_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,0,0,7,8,2] [9] [] t73554 = true := by
  decide +kernel
def t73553 : CertTree := (.conflictDup 3 5 9 11)
theorem t73553_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,0,8,7,9,2] [] [] t73553 = true := by
  decide +kernel
def t73552 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t73552_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,9,8,7,0,2] [] [] t73552 = true := by
  decide +kernel
def t73551 : CertTree := (.branch false t112058 [(2,t112059),(6,t112060),(9,t112061)])
theorem t73551_ok : checkTreeNode 12 85 10 [3,1,0,6,5,9,0,8,7,0,2] [] [] t73551 = true := by
  dsimp only [t73551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112058_ok,t112059_ok,t112060_ok,t112061_ok]
  decide +kernel
def t73550 : CertTree := (.conflictDup 2 4 7 9)
theorem t73550_ok : checkTreeNode 12 85 10 [3,1,9,6,5,0,0,8,7,0,2] [] [] t73550 = true := by
  decide +kernel
def t73549 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t73549_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,0,8,7,0,2] [9] [] t73549 = true := by
  decide +kernel
def t73548 : CertTree := (.conflictDup 3 5 9 11)
theorem t73548_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,8,0,7,9,2] [] [] t73548 = true := by
  decide +kernel
def t73547 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t73547_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,8,9,7,0,2] [] [] t73547 = true := by
  decide +kernel
def t73546 : CertTree := (.branch false t112054 [(2,t112055),(7,t112056),(9,t112057)])
theorem t73546_ok : checkTreeNode 12 85 10 [3,1,0,6,5,9,8,0,7,0,2] [] [] t73546 = true := by
  dsimp only [t73546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112054_ok,t112055_ok,t112056_ok,t112057_ok]
  decide +kernel
def t73545 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t73545_ok : checkTreeNode 12 85 10 [3,1,9,6,5,0,8,0,7,0,2] [] [] t73545 = true := by
  decide +kernel
def t73544 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t73544_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,8,0,7,0,2] [9] [] t73544 = true := by
  decide +kernel
def t73543 : CertTree := (.conflictDup 3 5 9 11)
theorem t73543_ok : checkTreeNode 12 85 10 [3,1,0,6,5,8,0,0,7,9,2] [] [] t73543 = true := by
  decide +kernel
def t73542 : CertTree := (.branch false t112050 [(2,t112051),(6,t112052),(9,t112053)])
theorem t73542_ok : checkTreeNode 12 85 10 [3,1,0,6,5,8,0,9,7,0,2] [] [] t73542 = true := by
  dsimp only [t73542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112050_ok,t112051_ok,t112052_ok,t112053_ok]
  decide +kernel
def t73541 : CertTree := (.branch false t112046 [(2,t112047),(7,t112048),(9,t112049)])
theorem t73541_ok : checkTreeNode 12 85 10 [3,1,0,6,5,8,9,0,7,0,2] [] [] t73541 = true := by
  dsimp only [t73541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112046_ok,t112047_ok,t112048_ok,t112049_ok]
  decide +kernel
def t73540 : CertTree := (.conflictDup 0 3 4 6)
theorem t73540_ok : checkTreeNode 12 85 10 [3,1,9,6,5,8,0,0,7,0,2] [] [] t73540 = true := by
  decide +kernel
def t73539 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t73539_ok : checkTreeNode 12 85 10 [3,1,0,6,5,8,0,0,7,0,2] [9] [] t73539 = true := by
  decide +kernel
def t73538 : CertTree := (.advance 9 11 t112045)
theorem t73538_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,0,7,9,8,2] [] [] t73538 = true := by
  dsimp only [t73538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112045_ok]
  decide +kernel
def t73537 : CertTree := (.advance 9 11 t112044)
theorem t73537_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,9,7,0,8,2] [] [] t73537 = true := by
  dsimp only [t73537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112044_ok]
  decide +kernel
def t73536 : CertTree := (.advance 9 11 t112043)
theorem t73536_ok : checkTreeNode 12 85 10 [3,1,0,6,5,9,0,7,0,8,2] [] [] t73536 = true := by
  dsimp only [t73536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112043_ok]
  decide +kernel
def t73535 : CertTree := (.conflictDup 1 3 9 11)
theorem t73535_ok : checkTreeNode 12 85 10 [3,1,9,6,5,0,0,7,0,8,2] [] [] t73535 = true := by
  decide +kernel
def t73534 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t73534_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,0,7,0,8,2] [9] [] t73534 = true := by
  decide +kernel
def t73533 : CertTree := (.conflictDup 3 5 9 11)
theorem t73533_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,0,7,8,9,2] [] [] t73533 = true := by
  decide +kernel
def t73532 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t73532_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,9,7,8,0,2] [] [] t73532 = true := by
  decide +kernel
def t73531 : CertTree := (.branch false t112039 [(2,t112040),(6,t112041),(9,t112042)])
theorem t73531_ok : checkTreeNode 12 85 10 [3,1,0,6,5,9,0,7,8,0,2] [] [] t73531 = true := by
  dsimp only [t73531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112039_ok,t112040_ok,t112041_ok,t112042_ok]
  decide +kernel
def t73530 : CertTree := (.conflictDup 2 4 7 9)
theorem t73530_ok : checkTreeNode 12 85 10 [3,1,9,6,5,0,0,7,8,0,2] [] [] t73530 = true := by
  decide +kernel
def t73529 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t73529_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,0,7,8,0,2] [9] [] t73529 = true := by
  decide +kernel
def t73528 : CertTree := (.conflictDup 3 5 9 11)
theorem t73528_ok : checkTreeNode 12 85 10 [3,1,0,6,5,8,0,7,0,9,2] [] [] t73528 = true := by
  decide +kernel
def t73527 : CertTree := (.branch false t112035 [(2,t112036),(6,t112037),(9,t112038)])
theorem t73527_ok : checkTreeNode 12 85 10 [3,1,0,6,5,8,0,7,9,0,2] [] [] t73527 = true := by
  dsimp only [t73527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112035_ok,t112036_ok,t112037_ok,t112038_ok]
  decide +kernel
def t73526 : CertTree := (.dual 10000 [(81,p 0x2eb96940b49c4a4c34618830c2),(651,p 0x2eb96940b49c4a4c34518828c2),(81,p 0x175cb4a04a4e34518828c2),(163,p 0x175cb4a04a4e2c418820c2),(81,p 0xbae52502c418820c2),(163,p 0x2e5a52)] [])
theorem t73526_ok : checkTreeNode 12 85 10 [3,1,0,6,5,8,9,7,0,0,2] [] [] t73526 = true := by
  decide +kernel
def t73525 : CertTree := (.conflictDup 0 3 4 6)
theorem t73525_ok : checkTreeNode 12 85 10 [3,1,9,6,5,8,0,7,0,0,2] [] [] t73525 = true := by
  decide +kernel
def t73524 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t73524_ok : checkTreeNode 12 85 10 [3,1,0,6,5,8,0,7,0,0,2] [9] [] t73524 = true := by
  decide +kernel
def t73523 : CertTree := (.advance 9 11 t112034)
theorem t73523_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,7,0,9,8,2] [] [] t73523 = true := by
  dsimp only [t73523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112034_ok]
  decide +kernel
def t73522 : CertTree := (.advance 9 11 t112033)
theorem t73522_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,7,9,0,8,2] [] [] t73522 = true := by
  dsimp only [t73522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112033_ok]
  decide +kernel
def t73521 : CertTree := (.advance 9 11 t112032)
theorem t73521_ok : checkTreeNode 12 85 10 [3,1,0,6,5,9,7,0,0,8,2] [] [] t73521 = true := by
  dsimp only [t73521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112032_ok]
  decide +kernel
def t73520 : CertTree := (.conflictDup 1 3 9 11)
theorem t73520_ok : checkTreeNode 12 85 10 [3,1,9,6,5,0,7,0,0,8,2] [] [] t73520 = true := by
  decide +kernel
def t73519 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t73519_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,7,0,0,8,2] [9] [] t73519 = true := by
  decide +kernel
def t73518 : CertTree := (.conflictDup 3 5 9 11)
theorem t73518_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,7,0,8,9,2] [] [] t73518 = true := by
  decide +kernel
def t73517 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t73517_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,7,9,8,0,2] [] [] t73517 = true := by
  decide +kernel
def t73516 : CertTree := (.branch false t112028 [(2,t112029),(7,t112030),(9,t112031)])
theorem t73516_ok : checkTreeNode 12 85 10 [3,1,0,6,5,9,7,0,8,0,2] [] [] t73516 = true := by
  dsimp only [t73516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112028_ok,t112029_ok,t112030_ok,t112031_ok]
  decide +kernel
def t73515 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t73515_ok : checkTreeNode 12 85 10 [3,1,9,6,5,0,7,0,8,0,2] [] [] t73515 = true := by
  decide +kernel
def t73514 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t73514_ok : checkTreeNode 12 85 10 [3,1,0,6,5,0,7,0,8,0,2] [9] [] t73514 = true := by
  decide +kernel
def t39673 : CertTree := (.advance 9 11 t73561)
theorem t39673_ok : checkTreeNode 12 85 9 [3,1,0,6,5,0,0,0,8,7,2] [] [] t39673 = true := by
  dsimp only [t39673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73561_ok]
  decide +kernel
def t39672 : CertTree := (.advance 9 11 t73560)
theorem t39672_ok : checkTreeNode 12 85 9 [3,1,0,6,5,0,0,8,0,7,2] [] [] t39672 = true := by
  dsimp only [t39672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73560_ok]
  decide +kernel
def t39671 : CertTree := (.advance 9 11 t73559)
theorem t39671_ok : checkTreeNode 12 85 9 [3,1,0,6,5,0,8,0,0,7,2] [] [] t39671 = true := by
  dsimp only [t39671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73559_ok]
  decide +kernel
def t39670 : CertTree := (.dual 11 [(1,p 0xbae990730839439c834618828c2),(3,p 0x9a239ce),(1,p 0x4a52)] [])
theorem t39670_ok : checkTreeNode 12 85 9 [3,1,0,6,5,8,0,0,0,7,2] [] [] t39670 = true := by
  decide +kernel
def t39669 : CertTree := (.conflictDup 1 3 9 11)
theorem t39669_ok : checkTreeNode 12 85 9 [3,1,8,6,5,0,0,0,0,7,2] [] [] t39669 = true := by
  decide +kernel
def t39668 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t39668_ok : checkTreeNode 12 85 9 [3,1,0,6,5,0,0,0,0,7,2] [8] [] t39668 = true := by
  decide +kernel
def t39667 : CertTree := (.branch false t73554 [(2,t73555),(5,t73556),(6,t73557),(7,t73558)])
theorem t39667_ok : checkTreeNode 12 85 9 [3,1,0,6,5,0,0,0,7,8,2] [] [] t39667 = true := by
  dsimp only [t39667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73554_ok,t73555_ok,t73556_ok,t73557_ok,t73558_ok]
  decide +kernel
def t39666 : CertTree := (.branch false t73549 [(2,t73550),(5,t73551),(6,t73552),(9,t73553)])
theorem t39666_ok : checkTreeNode 12 85 9 [3,1,0,6,5,0,0,8,7,0,2] [] [] t39666 = true := by
  dsimp only [t39666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73549_ok,t73550_ok,t73551_ok,t73552_ok,t73553_ok]
  decide +kernel
def t39665 : CertTree := (.branch false t73544 [(2,t73545),(5,t73546),(7,t73547),(9,t73548)])
theorem t39665_ok : checkTreeNode 12 85 9 [3,1,0,6,5,0,8,0,7,0,2] [] [] t39665 = true := by
  dsimp only [t39665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73544_ok,t73545_ok,t73546_ok,t73547_ok,t73548_ok]
  decide +kernel
def t39664 : CertTree := (.branch false t73539 [(2,t73540),(6,t73541),(7,t73542),(9,t73543)])
theorem t39664_ok : checkTreeNode 12 85 9 [3,1,0,6,5,8,0,0,7,0,2] [] [] t39664 = true := by
  dsimp only [t39664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73539_ok,t73540_ok,t73541_ok,t73542_ok,t73543_ok]
  decide +kernel
def t39663 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t39663_ok : checkTreeNode 12 85 9 [3,1,8,6,5,0,0,0,7,0,2] [] [] t39663 = true := by
  decide +kernel
def t39662 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t39662_ok : checkTreeNode 12 85 9 [3,1,0,6,5,0,0,0,7,0,2] [8] [] t39662 = true := by
  decide +kernel
def t39661 : CertTree := (.branch false t73534 [(2,t73535),(5,t73536),(6,t73537),(8,t73538)])
theorem t39661_ok : checkTreeNode 12 85 9 [3,1,0,6,5,0,0,7,0,8,2] [] [] t39661 = true := by
  dsimp only [t39661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73534_ok,t73535_ok,t73536_ok,t73537_ok,t73538_ok]
  decide +kernel
def t39660 : CertTree := (.branch false t73529 [(2,t73530),(5,t73531),(6,t73532),(9,t73533)])
theorem t39660_ok : checkTreeNode 12 85 9 [3,1,0,6,5,0,0,7,8,0,2] [] [] t39660 = true := by
  dsimp only [t39660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73529_ok,t73530_ok,t73531_ok,t73532_ok,t73533_ok]
  decide +kernel
def t39659 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t39659_ok : checkTreeNode 12 85 9 [3,1,0,6,5,0,8,7,0,0,2] [] [] t39659 = true := by
  decide +kernel
def t39658 : CertTree := (.branch false t73524 [(2,t73525),(6,t73526),(8,t73527),(9,t73528)])
theorem t39658_ok : checkTreeNode 12 85 9 [3,1,0,6,5,8,0,7,0,0,2] [] [] t39658 = true := by
  dsimp only [t39658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73524_ok,t73525_ok,t73526_ok,t73527_ok,t73528_ok]
  decide +kernel
def t39657 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t39657_ok : checkTreeNode 12 85 9 [3,1,8,6,5,0,0,7,0,0,2] [] [] t39657 = true := by
  decide +kernel
def t39656 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t39656_ok : checkTreeNode 12 85 9 [3,1,0,6,5,0,0,7,0,0,2] [8] [] t39656 = true := by
  decide +kernel
def t39655 : CertTree := (.branch false t73519 [(2,t73520),(5,t73521),(7,t73522),(8,t73523)])
theorem t39655_ok : checkTreeNode 12 85 9 [3,1,0,6,5,0,7,0,0,8,2] [] [] t39655 = true := by
  dsimp only [t39655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73519_ok,t73520_ok,t73521_ok,t73522_ok,t73523_ok]
  decide +kernel
def t39654 : CertTree := (.branch false t73514 [(2,t73515),(5,t73516),(7,t73517),(9,t73518)])
theorem t39654_ok : checkTreeNode 12 85 9 [3,1,0,6,5,0,7,0,8,0,2] [] [] t39654 = true := by
  dsimp only [t39654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73514_ok,t73515_ok,t73516_ok,t73517_ok,t73518_ok]
  decide +kernel
def t39653 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t39653_ok : checkTreeNode 12 85 9 [3,1,0,6,5,0,7,8,0,0,2] [] [] t39653 = true := by
  decide +kernel
def t39652 : CertTree := (.dual 9998 [(714,p 0x175d72d0712830941442083c718830c2),(715,p 0xba64210),(1428,p 0x2e4a52)] [])
theorem t39652_ok : checkTreeNode 12 85 9 [3,1,0,6,5,8,7,0,0,0,2] [] [] t39652 = true := by
  decide +kernel
def t39651 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t39651_ok : checkTreeNode 12 85 9 [3,1,8,6,5,0,7,0,0,0,2] [] [] t39651 = true := by
  decide +kernel
def t39650 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t39650_ok : checkTreeNode 12 85 9 [3,1,0,6,5,0,7,0,0,0,2] [8] [] t39650 = true := by
  decide +kernel
def t19657 : CertTree := (.branch false t39668 [(2,t39669),(5,t39670),(6,t39671),(7,t39672),(8,t39673)])
theorem t19657_ok : checkTreeNode 12 85 8 [3,1,0,6,5,0,0,0,0,7,2] [] [] t19657 = true := by
  dsimp only [t19657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39668_ok,t39669_ok,t39670_ok,t39671_ok,t39672_ok,t39673_ok]
  decide +kernel
def t19656 : CertTree := (.branch false t39662 [(2,t39663),(5,t39664),(6,t39665),(7,t39666),(9,t39667)])
theorem t19656_ok : checkTreeNode 12 85 8 [3,1,0,6,5,0,0,0,7,0,2] [] [] t19656 = true := by
  dsimp only [t19656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39662_ok,t39663_ok,t39664_ok,t39665_ok,t39666_ok,t39667_ok]
  decide +kernel
def t19655 : CertTree := (.branch false t39656 [(2,t39657),(5,t39658),(6,t39659),(8,t39660),(9,t39661)])
theorem t19655_ok : checkTreeNode 12 85 8 [3,1,0,6,5,0,0,7,0,0,2] [] [] t19655 = true := by
  dsimp only [t19655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39656_ok,t39657_ok,t39658_ok,t39659_ok,t39660_ok,t39661_ok]
  decide +kernel
def t19654 : CertTree := (.branch false t39650 [(2,t39651),(5,t39652),(7,t39653),(8,t39654),(9,t39655)])
theorem t19654_ok : checkTreeNode 12 85 8 [3,1,0,6,5,0,7,0,0,0,2] [] [] t19654 = true := by
  dsimp only [t19654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39650_ok,t39651_ok,t39652_ok,t39653_ok,t39654_ok,t39655_ok]
  decide +kernel
def t19653 : CertTree := (.dual 10003 [(179,p 0x2ebaeb92730839441c834618830c2),(714,p 0x2ebae990730839439c834618828c2),(2143,p 0x2e9a239ce)] [])
theorem t19653_ok : checkTreeNode 12 85 8 [3,1,0,6,5,7,0,0,0,0,2] [] [] t19653 = true := by
  decide +kernel
def t19652 : CertTree := (.conflictDup 0 3 3 5)
theorem t19652_ok : checkTreeNode 12 85 8 [3,1,7,6,5,0,0,0,0,0,2] [] [] t19652 = true := by
  decide +kernel
def t19651 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398834518828c2),(1,p 0x5d75d344731431882c418820c2),(2,p 0x5d75d1447314318824418820c2),(3,p 0x2eba289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t19651_ok : checkTreeNode 12 85 8 [3,1,0,6,5,0,0,0,0,0,2] [7] [] t19651 = true := by
  decide +kernel
def t9059 : CertTree := (.branch false t19651 [(2,t19652),(5,t19653),(6,t19654),(7,t19655),(8,t19656),(9,t19657)])
theorem t9059_ok : checkTreeNode 12 85 7 [3,1,0,6,5,0,0,0,0,0,2] [] [] t9059 = true := by
  dsimp only [t9059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19651_ok,t19652_ok,t19653_ok,t19654_ok,t19655_ok,t19656_ok,t19657_ok]
  decide +kernel
end Pure12L85
