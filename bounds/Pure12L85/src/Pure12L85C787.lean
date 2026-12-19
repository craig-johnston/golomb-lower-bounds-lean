import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208922 : CertTree := (.conflictDup 2 4 8 11)
theorem t208922_ok : checkTreeNode 12 85 16 [1,3,15,5,9,7,6,11,8,10,2] [] [] t208922 = true := by
  decide +kernel
def t208921 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208921_ok : checkTreeNode 12 85 16 [1,3,0,5,9,7,6,11,8,10,2] [15] [] t208921 = true := by
  decide +kernel
def t204040 : CertTree := (.branch false t208921 [(2,t208922)])
theorem t204040_ok : checkTreeNode 12 85 15 [1,3,0,5,9,7,6,11,8,10,2] [] [] t204040 = true := by
  dsimp only [t204040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208921_ok,t208922_ok]
  decide +kernel
def t192275 : CertTree := (.advance 3 5 t204040)
theorem t192275_ok : checkTreeNode 12 85 14 [1,3,0,5,9,7,6,11,8,10,2] [] [] t192275 = true := by
  dsimp only [t192275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204040_ok]
  decide +kernel
def t168554 : CertTree := (.conflictDup 5 7 7 9)
theorem t168554_ok : checkTreeNode 12 85 13 [1,3,0,5,11,12,6,8,10,7,2] [] [] t168554 = true := by
  decide +kernel
def t168553 : CertTree := (.conflictDup 2 4 8 10)
theorem t168553_ok : checkTreeNode 12 85 13 [1,3,12,5,11,0,6,8,10,7,2] [] [] t168553 = true := by
  decide +kernel
def t168552 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168552_ok : checkTreeNode 12 85 13 [1,3,0,5,11,0,6,8,10,7,2] [12] [] t168552 = true := by
  decide +kernel
def t168551 : CertTree := (.conflictDup 4 7 7 11)
theorem t168551_ok : checkTreeNode 12 85 13 [1,3,0,5,12,10,6,8,11,7,2] [] [] t168551 = true := by
  decide +kernel
def t168550 : CertTree := (.conflictDup 1 4 8 11)
theorem t168550_ok : checkTreeNode 12 85 13 [1,3,12,5,0,10,6,8,11,7,2] [] [] t168550 = true := by
  decide +kernel
def t168549 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168549_ok : checkTreeNode 12 85 13 [1,3,0,5,0,10,6,8,11,7,2] [12] [] t168549 = true := by
  decide +kernel
def t168548 : CertTree := (.conflictDup 5 7 8 10)
theorem t168548_ok : checkTreeNode 12 85 13 [1,3,0,5,10,12,6,8,11,7,2] [] [] t168548 = true := by
  decide +kernel
def t168547 : CertTree := (.conflictDup 1 4 8 11)
theorem t168547_ok : checkTreeNode 12 85 13 [1,3,12,5,10,0,6,8,11,7,2] [] [] t168547 = true := by
  decide +kernel
def t168546 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168546_ok : checkTreeNode 12 85 13 [1,3,0,5,10,0,6,8,11,7,2] [12] [] t168546 = true := by
  decide +kernel
def t168545 : CertTree := (.conflictDup 4 6 8 11)
theorem t168545_ok : checkTreeNode 12 85 13 [1,3,0,5,10,11,6,8,12,7,2] [] [] t168545 = true := by
  decide +kernel
def t168544 : CertTree := (.conflictDup 2 4 5 7)
theorem t168544_ok : checkTreeNode 12 85 13 [1,3,12,5,10,11,6,8,0,7,2] [] [] t168544 = true := by
  decide +kernel
def t168543 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168543_ok : checkTreeNode 12 85 13 [1,3,0,5,10,11,6,8,0,7,2] [12] [] t168543 = true := by
  decide +kernel
def t168542 : CertTree := (.conflictDup 4 6 8 11)
theorem t168542_ok : checkTreeNode 12 85 13 [1,3,0,5,12,8,6,10,11,7,2] [] [] t168542 = true := by
  decide +kernel
def t168541 : CertTree := (.conflictDup 1 4 8 11)
theorem t168541_ok : checkTreeNode 12 85 13 [1,3,12,5,0,8,6,10,11,7,2] [] [] t168541 = true := by
  decide +kernel
def t168540 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168540_ok : checkTreeNode 12 85 13 [1,3,0,5,0,8,6,10,11,7,2] [12] [] t168540 = true := by
  decide +kernel
def t168539 : CertTree := (.conflictDup 3 6 7 9)
theorem t168539_ok : checkTreeNode 12 85 13 [1,3,0,5,10,8,6,11,12,7,2] [] [] t168539 = true := by
  decide +kernel
def t168538 : CertTree := (.conflictDup 2 4 6 8)
theorem t168538_ok : checkTreeNode 12 85 13 [1,3,12,5,10,8,6,11,0,7,2] [] [] t168538 = true := by
  decide +kernel
def t168537 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168537_ok : checkTreeNode 12 85 13 [1,3,0,5,10,8,6,11,0,7,2] [12] [] t168537 = true := by
  decide +kernel
def t168536 : CertTree := (.conflictDup 4 6 8 11)
theorem t168536_ok : checkTreeNode 12 85 13 [1,3,0,5,8,12,6,10,11,7,2] [] [] t168536 = true := by
  decide +kernel
def t168535 : CertTree := (.conflictDup 1 4 8 11)
theorem t168535_ok : checkTreeNode 12 85 13 [1,3,12,5,8,0,6,10,11,7,2] [] [] t168535 = true := by
  decide +kernel
def t168534 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168534_ok : checkTreeNode 12 85 13 [1,3,0,5,8,0,6,10,11,7,2] [12] [] t168534 = true := by
  decide +kernel
def t168533 : CertTree := (.conflictDup 4 6 8 10)
theorem t168533_ok : checkTreeNode 12 85 13 [1,3,0,5,8,11,6,10,12,7,2] [] [] t168533 = true := by
  decide +kernel
def t168532 : CertTree := (.conflictDup 0 3 6 8)
theorem t168532_ok : checkTreeNode 12 85 13 [1,3,12,5,8,11,6,10,0,7,2] [] [] t168532 = true := by
  decide +kernel
def t168531 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168531_ok : checkTreeNode 12 85 13 [1,3,0,5,8,11,6,10,0,7,2] [12] [] t168531 = true := by
  decide +kernel
def t168530 : CertTree := (.conflictDup 3 6 7 9)
theorem t168530_ok : checkTreeNode 12 85 13 [1,3,0,5,8,10,6,11,12,7,2] [] [] t168530 = true := by
  decide +kernel
def t168529 : CertTree := (.conflictDup 2 4 6 8)
theorem t168529_ok : checkTreeNode 12 85 13 [1,3,12,5,8,10,6,11,0,7,2] [] [] t168529 = true := by
  decide +kernel
def t168528 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168528_ok : checkTreeNode 12 85 13 [1,3,0,5,8,10,6,11,0,7,2] [12] [] t168528 = true := by
  decide +kernel
def t168527 : CertTree := (.conflictDup 4 6 8 11)
theorem t168527_ok : checkTreeNode 12 85 13 [1,3,0,5,12,9,6,7,11,8,2] [] [] t168527 = true := by
  decide +kernel
def t168526 : CertTree := (.conflictDup 0 4 8 11)
theorem t168526_ok : checkTreeNode 12 85 13 [1,3,12,5,0,9,6,7,11,8,2] [] [] t168526 = true := by
  decide +kernel
def t168525 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168525_ok : checkTreeNode 12 85 13 [1,3,0,5,0,9,6,7,11,8,2] [12] [] t168525 = true := by
  decide +kernel
def t168524 : CertTree := (.conflictDup 5 8 8 11)
theorem t168524_ok : checkTreeNode 12 85 13 [1,3,0,5,11,9,6,7,12,8,2] [] [] t168524 = true := by
  decide +kernel
def t168523 : CertTree := (.conflictDup 1 3 5 7)
theorem t168523_ok : checkTreeNode 12 85 13 [1,3,12,5,11,9,6,7,0,8,2] [] [] t168523 = true := by
  decide +kernel
def t168522 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168522_ok : checkTreeNode 12 85 13 [1,3,0,5,11,9,6,7,0,8,2] [12] [] t168522 = true := by
  decide +kernel
def t168521 : CertTree := (.conflictDup 4 6 8 11)
theorem t168521_ok : checkTreeNode 12 85 13 [1,3,0,5,9,12,6,7,11,8,2] [] [] t168521 = true := by
  decide +kernel
def t168520 : CertTree := (.conflictDup 0 4 8 11)
theorem t168520_ok : checkTreeNode 12 85 13 [1,3,12,5,9,0,6,7,11,8,2] [] [] t168520 = true := by
  decide +kernel
def t168519 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168519_ok : checkTreeNode 12 85 13 [1,3,0,5,9,0,6,7,11,8,2] [12] [] t168519 = true := by
  decide +kernel
def t168518 : CertTree := (.conflictDup 4 6 8 10)
theorem t168518_ok : checkTreeNode 12 85 13 [1,3,0,5,9,11,6,7,12,8,2] [] [] t168518 = true := by
  decide +kernel
def t168517 : CertTree := (.conflictDup 2 4 5 7)
theorem t168517_ok : checkTreeNode 12 85 13 [1,3,12,5,9,11,6,7,0,8,2] [] [] t168517 = true := by
  decide +kernel
def t168516 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168516_ok : checkTreeNode 12 85 13 [1,3,0,5,9,11,6,7,0,8,2] [12] [] t168516 = true := by
  decide +kernel
def t168515 : CertTree := (.conflictDup 3 6 8 11)
theorem t168515_ok : checkTreeNode 12 85 13 [1,3,0,5,10,8,6,7,12,9,2] [] [] t168515 = true := by
  decide +kernel
def t168514 : CertTree := (.conflictDup 0 4 5 8)
theorem t168514_ok : checkTreeNode 12 85 13 [1,3,12,5,10,8,6,7,0,9,2] [] [] t168514 = true := by
  decide +kernel
def t168513 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168513_ok : checkTreeNode 12 85 13 [1,3,0,5,10,8,6,7,0,9,2] [12] [] t168513 = true := by
  decide +kernel
def t168512 : CertTree := (.conflictDup 3 7 7 10)
theorem t168512_ok : checkTreeNode 12 85 13 [1,3,0,5,11,7,6,12,9,8,2] [] [] t168512 = true := by
  decide +kernel
def t168511 : CertTree := (.conflictDup 2 4 8 10)
theorem t168511_ok : checkTreeNode 12 85 13 [1,3,12,5,11,7,6,0,9,8,2] [] [] t168511 = true := by
  decide +kernel
def t168510 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t168510_ok : checkTreeNode 12 85 13 [1,3,0,5,11,7,6,0,9,8,2] [12] [] t168510 = true := by
  decide +kernel
def t168509 : CertTree := (.conflictDup 4 6 8 10)
theorem t168509_ok : checkTreeNode 12 85 13 [1,3,0,5,12,7,6,9,11,8,2] [] [] t168509 = true := by
  decide +kernel
def t168508 : CertTree := (.conflictDup 0 4 8 11)
theorem t168508_ok : checkTreeNode 12 85 13 [1,3,12,5,0,7,6,9,11,8,2] [] [] t168508 = true := by
  decide +kernel
def t168507 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168507_ok : checkTreeNode 12 85 13 [1,3,0,5,0,7,6,9,11,8,2] [12] [] t168507 = true := by
  decide +kernel
def t168506 : CertTree := (.conflictDup 5 8 8 11)
theorem t168506_ok : checkTreeNode 12 85 13 [1,3,0,5,11,7,6,9,12,8,2] [] [] t168506 = true := by
  decide +kernel
def t168505 : CertTree := (.conflictDup 1 3 6 8)
theorem t168505_ok : checkTreeNode 12 85 13 [1,3,12,5,11,7,6,9,0,8,2] [] [] t168505 = true := by
  decide +kernel
def t168504 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168504_ok : checkTreeNode 12 85 13 [1,3,0,5,11,7,6,9,0,8,2] [12] [] t168504 = true := by
  decide +kernel
def t168503 : CertTree := (.conflictDup 4 7 8 11)
theorem t168503_ok : checkTreeNode 12 85 13 [1,3,0,5,9,7,6,11,12,8,2] [] [] t168503 = true := by
  decide +kernel
def t168502 : CertTree := (.conflictDup 2 4 6 8)
theorem t168502_ok : checkTreeNode 12 85 13 [1,3,12,5,9,7,6,11,0,8,2] [] [] t168502 = true := by
  decide +kernel
def t168501 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168501_ok : checkTreeNode 12 85 13 [1,3,0,5,9,7,6,11,0,8,2] [12] [] t168501 = true := by
  decide +kernel
def t168500 : CertTree := (.conflictDup 4 6 8 11)
theorem t168500_ok : checkTreeNode 12 85 13 [1,3,0,5,12,7,6,10,8,9,2] [] [] t168500 = true := by
  decide +kernel
def t168499 : CertTree := (.conflictDup 2 4 8 10)
theorem t168499_ok : checkTreeNode 12 85 13 [1,3,12,5,0,7,6,10,8,9,2] [] [] t168499 = true := by
  decide +kernel
def t168498 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168498_ok : checkTreeNode 12 85 13 [1,3,0,5,0,7,6,10,8,9,2] [12] [] t168498 = true := by
  decide +kernel
def t168497 : CertTree := (.advance 5 7 t192275)
theorem t168497_ok : checkTreeNode 12 85 13 [1,3,0,5,9,7,6,11,8,10,2] [] [] t168497 = true := by
  dsimp only [t168497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192275_ok]
  decide +kernel
def t168496 : CertTree := (.conflictDup 4 7 8 11)
theorem t168496_ok : checkTreeNode 12 85 13 [1,3,0,5,10,7,6,8,12,9,2] [] [] t168496 = true := by
  decide +kernel
def t168495 : CertTree := (.conflictDup 0 4 5 8)
theorem t168495_ok : checkTreeNode 12 85 13 [1,3,12,5,10,7,6,8,0,9,2] [] [] t168495 = true := by
  decide +kernel
def t168494 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168494_ok : checkTreeNode 12 85 13 [1,3,0,5,10,7,6,8,0,9,2] [12] [] t168494 = true := by
  decide +kernel
def t133081 : CertTree := (.conflictDup 5 7 8 11)
theorem t133081_ok : checkTreeNode 12 85 12 [1,3,0,5,0,11,6,10,8,7,2] [] [] t133081 = true := by
  decide +kernel
def t133080 : CertTree := (.conflictDup 3 5 6 8)
theorem t133080_ok : checkTreeNode 12 85 12 [1,3,0,5,11,0,6,10,8,7,2] [] [] t133080 = true := by
  decide +kernel
def t133079 : CertTree := (.conflictDup 0 3 8 10)
theorem t133079_ok : checkTreeNode 12 85 12 [1,3,11,5,0,0,6,10,8,7,2] [] [] t133079 = true := by
  decide +kernel
def t133078 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t133078_ok : checkTreeNode 12 85 12 [1,3,0,5,0,0,6,10,8,7,2] [11] [] t133078 = true := by
  decide +kernel
def t133077 : CertTree := (.conflictDup 6 8 8 11)
theorem t133077_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,6,11,8,7,2] [] [] t133077 = true := by
  decide +kernel
def t133076 : CertTree := (.conflictDup 3 5 5 7)
theorem t133076_ok : checkTreeNode 12 85 12 [1,3,0,5,11,10,6,0,8,7,2] [] [] t133076 = true := by
  decide +kernel
def t133075 : CertTree := (.conflictDup 0 3 8 10)
theorem t133075_ok : checkTreeNode 12 85 12 [1,3,11,5,0,10,6,0,8,7,2] [] [] t133075 = true := by
  decide +kernel
def t133074 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t133074_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,6,0,8,7,2] [11] [] t133074 = true := by
  decide +kernel
def t133073 : CertTree := (.conflictDup 5 7 8 10)
theorem t133073_ok : checkTreeNode 12 85 12 [1,3,0,5,0,11,6,8,10,7,2] [] [] t133073 = true := by
  decide +kernel
def t133072 : CertTree := (.branch false t168552 [(2,t168553),(5,t168554)])
theorem t133072_ok : checkTreeNode 12 85 12 [1,3,0,5,11,0,6,8,10,7,2] [] [] t133072 = true := by
  dsimp only [t133072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168552_ok,t168553_ok,t168554_ok]
  decide +kernel
def t133071 : CertTree := (.conflictDup 1 4 8 11)
theorem t133071_ok : checkTreeNode 12 85 12 [1,3,11,5,0,0,6,8,10,7,2] [] [] t133071 = true := by
  decide +kernel
def t133070 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t133070_ok : checkTreeNode 12 85 12 [1,3,0,5,0,0,6,8,10,7,2] [11] [] t133070 = true := by
  decide +kernel
def t133069 : CertTree := (.branch false t168549 [(2,t168550),(4,t168551)])
theorem t133069_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,6,8,11,7,2] [] [] t133069 = true := by
  dsimp only [t133069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168549_ok,t168550_ok,t168551_ok]
  decide +kernel
def t133068 : CertTree := (.conflictDup 3 5 5 7)
theorem t133068_ok : checkTreeNode 12 85 12 [1,3,0,5,11,10,6,8,0,7,2] [] [] t133068 = true := by
  decide +kernel
def t133067 : CertTree := (.conflictDup 1 3 6 8)
theorem t133067_ok : checkTreeNode 12 85 12 [1,3,11,5,0,10,6,8,0,7,2] [] [] t133067 = true := by
  decide +kernel
def t133066 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t133066_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,6,8,0,7,2] [11] [] t133066 = true := by
  decide +kernel
def t133065 : CertTree := (.branch false t168546 [(2,t168547),(5,t168548)])
theorem t133065_ok : checkTreeNode 12 85 12 [1,3,0,5,10,0,6,8,11,7,2] [] [] t133065 = true := by
  dsimp only [t133065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168546_ok,t168547_ok,t168548_ok]
  decide +kernel
def t133064 : CertTree := (.branch false t168543 [(2,t168544),(8,t168545)])
theorem t133064_ok : checkTreeNode 12 85 12 [1,3,0,5,10,11,6,8,0,7,2] [] [] t133064 = true := by
  dsimp only [t133064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168543_ok,t168544_ok,t168545_ok]
  decide +kernel
def t133063 : CertTree := (.conflictDup 1 3 6 8)
theorem t133063_ok : checkTreeNode 12 85 12 [1,3,11,5,10,0,6,8,0,7,2] [] [] t133063 = true := by
  decide +kernel
def t133062 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133062_ok : checkTreeNode 12 85 12 [1,3,0,5,10,0,6,8,0,7,2] [11] [] t133062 = true := by
  decide +kernel
def t133061 : CertTree := (.conflictDup 6 8 8 10)
theorem t133061_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,6,11,10,7,2] [] [] t133061 = true := by
  decide +kernel
def t133060 : CertTree := (.conflictDup 4 6 8 11)
theorem t133060_ok : checkTreeNode 12 85 12 [1,3,0,5,11,8,6,0,10,7,2] [] [] t133060 = true := by
  decide +kernel
def t133059 : CertTree := (.conflictDup 1 4 8 11)
theorem t133059_ok : checkTreeNode 12 85 12 [1,3,11,5,0,8,6,0,10,7,2] [] [] t133059 = true := by
  decide +kernel
def t133058 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t133058_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,6,0,10,7,2] [11] [] t133058 = true := by
  decide +kernel
def t133057 : CertTree := (.branch false t168540 [(2,t168541),(4,t168542)])
theorem t133057_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,6,10,11,7,2] [] [] t133057 = true := by
  dsimp only [t133057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168540_ok,t168541_ok,t168542_ok]
  decide +kernel
def t133056 : CertTree := (.conflictDup 3 5 6 8)
theorem t133056_ok : checkTreeNode 12 85 12 [1,3,0,5,11,8,6,10,0,7,2] [] [] t133056 = true := by
  decide +kernel
def t133055 : CertTree := (.conflictDup 2 4 6 8)
theorem t133055_ok : checkTreeNode 12 85 12 [1,3,11,5,0,8,6,10,0,7,2] [] [] t133055 = true := by
  decide +kernel
def t133054 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t133054_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,6,10,0,7,2] [11] [] t133054 = true := by
  decide +kernel
def t133053 : CertTree := (.conflictDup 4 6 8 10)
theorem t133053_ok : checkTreeNode 12 85 12 [1,3,0,5,10,8,6,0,11,7,2] [] [] t133053 = true := by
  decide +kernel
def t133052 : CertTree := (.branch false t168537 [(2,t168538),(8,t168539)])
theorem t133052_ok : checkTreeNode 12 85 12 [1,3,0,5,10,8,6,11,0,7,2] [] [] t133052 = true := by
  dsimp only [t133052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168537_ok,t168538_ok,t168539_ok]
  decide +kernel
def t133051 : CertTree := (.conflictDup 1 3 5 7)
theorem t133051_ok : checkTreeNode 12 85 12 [1,3,11,5,10,8,6,0,0,7,2] [] [] t133051 = true := by
  decide +kernel
def t133050 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133050_ok : checkTreeNode 12 85 12 [1,3,0,5,10,8,6,0,0,7,2] [11] [] t133050 = true := by
  decide +kernel
def t133049 : CertTree := (.conflictDup 6 8 8 10)
theorem t133049_ok : checkTreeNode 12 85 12 [1,3,0,5,8,0,6,11,10,7,2] [] [] t133049 = true := by
  decide +kernel
def t133048 : CertTree := (.conflictDup 4 6 8 11)
theorem t133048_ok : checkTreeNode 12 85 12 [1,3,0,5,8,11,6,0,10,7,2] [] [] t133048 = true := by
  decide +kernel
def t133047 : CertTree := (.conflictDup 1 4 8 11)
theorem t133047_ok : checkTreeNode 12 85 12 [1,3,11,5,8,0,6,0,10,7,2] [] [] t133047 = true := by
  decide +kernel
def t133046 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t133046_ok : checkTreeNode 12 85 12 [1,3,0,5,8,0,6,0,10,7,2] [11] [] t133046 = true := by
  decide +kernel
def t133045 : CertTree := (.branch false t168534 [(2,t168535),(5,t168536)])
theorem t133045_ok : checkTreeNode 12 85 12 [1,3,0,5,8,0,6,10,11,7,2] [] [] t133045 = true := by
  dsimp only [t133045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168534_ok,t168535_ok,t168536_ok]
  decide +kernel
def t133044 : CertTree := (.branch false t168531 [(2,t168532),(8,t168533)])
theorem t133044_ok : checkTreeNode 12 85 12 [1,3,0,5,8,11,6,10,0,7,2] [] [] t133044 = true := by
  dsimp only [t133044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168531_ok,t168532_ok,t168533_ok]
  decide +kernel
def t133043 : CertTree := (.conflictDup 2 4 6 8)
theorem t133043_ok : checkTreeNode 12 85 12 [1,3,11,5,8,0,6,10,0,7,2] [] [] t133043 = true := by
  decide +kernel
def t133042 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133042_ok : checkTreeNode 12 85 12 [1,3,0,5,8,0,6,10,0,7,2] [11] [] t133042 = true := by
  decide +kernel
def t133041 : CertTree := (.conflictDup 4 6 8 10)
theorem t133041_ok : checkTreeNode 12 85 12 [1,3,0,5,8,10,6,0,11,7,2] [] [] t133041 = true := by
  decide +kernel
def t133040 : CertTree := (.branch false t168528 [(2,t168529),(8,t168530)])
theorem t133040_ok : checkTreeNode 12 85 12 [1,3,0,5,8,10,6,11,0,7,2] [] [] t133040 = true := by
  dsimp only [t133040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168528_ok,t168529_ok,t168530_ok]
  decide +kernel
def t133039 : CertTree := (.conflictDup 2 4 5 7)
theorem t133039_ok : checkTreeNode 12 85 12 [1,3,11,5,8,10,6,0,0,7,2] [] [] t133039 = true := by
  decide +kernel
def t133038 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133038_ok : checkTreeNode 12 85 12 [1,3,0,5,8,10,6,0,0,7,2] [11] [] t133038 = true := by
  decide +kernel
def t133037 : CertTree := (.conflictDup 6 8 8 11)
theorem t133037_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,6,11,7,8,2] [] [] t133037 = true := by
  decide +kernel
def t133036 : CertTree := (.conflictDup 5 7 8 11)
theorem t133036_ok : checkTreeNode 12 85 12 [1,3,0,5,9,11,6,0,7,8,2] [] [] t133036 = true := by
  decide +kernel
def t133035 : CertTree := (.conflictDup 0 3 8 10)
theorem t133035_ok : checkTreeNode 12 85 12 [1,3,11,5,9,0,6,0,7,8,2] [] [] t133035 = true := by
  decide +kernel
def t133034 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t133034_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,6,0,7,8,2] [11] [] t133034 = true := by
  decide +kernel
def t133033 : CertTree := (.conflictDup 4 6 8 11)
theorem t133033_ok : checkTreeNode 12 85 12 [1,3,0,5,8,11,6,9,7,10,2] [] [] t133033 = true := by
  decide +kernel
def t133032 : CertTree := (.conflictDup 1 4 8 11)
theorem t133032_ok : checkTreeNode 12 85 12 [1,3,11,5,8,0,6,9,7,10,2] [] [] t133032 = true := by
  decide +kernel
def t133031 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133031_ok : checkTreeNode 12 85 12 [1,3,0,5,8,0,6,9,7,10,2] [11] [] t133031 = true := by
  decide +kernel
def t133030 : CertTree := (.conflictDup 5 7 8 10)
theorem t133030_ok : checkTreeNode 12 85 12 [1,3,0,5,0,11,6,7,9,8,2] [] [] t133030 = true := by
  decide +kernel
def t133029 : CertTree := (.conflictDup 3 5 7 9)
theorem t133029_ok : checkTreeNode 12 85 12 [1,3,0,5,11,0,6,7,9,8,2] [] [] t133029 = true := by
  decide +kernel
def t133028 : CertTree := (.conflictDup 1 4 8 11)
theorem t133028_ok : checkTreeNode 12 85 12 [1,3,11,5,0,0,6,7,9,8,2] [] [] t133028 = true := by
  decide +kernel
def t133027 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t133027_ok : checkTreeNode 12 85 12 [1,3,0,5,0,0,6,7,9,8,2] [11] [] t133027 = true := by
  decide +kernel
def t133026 : CertTree := (.branch false t168525 [(2,t168526),(4,t168527)])
theorem t133026_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,6,7,11,8,2] [] [] t133026 = true := by
  dsimp only [t133026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168525_ok,t168526_ok,t168527_ok]
  decide +kernel
def t133025 : CertTree := (.branch false t168522 [(2,t168523),(8,t168524)])
theorem t133025_ok : checkTreeNode 12 85 12 [1,3,0,5,11,9,6,7,0,8,2] [] [] t133025 = true := by
  dsimp only [t133025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168522_ok,t168523_ok,t168524_ok]
  decide +kernel
def t133024 : CertTree := (.conflictDup 0 3 5 7)
theorem t133024_ok : checkTreeNode 12 85 12 [1,3,11,5,0,9,6,7,0,8,2] [] [] t133024 = true := by
  decide +kernel
def t133023 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t133023_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,6,7,0,8,2] [11] [] t133023 = true := by
  decide +kernel
def t133022 : CertTree := (.branch false t168519 [(2,t168520),(5,t168521)])
theorem t133022_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,6,7,11,8,2] [] [] t133022 = true := by
  dsimp only [t133022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168519_ok,t168520_ok,t168521_ok]
  decide +kernel
def t133021 : CertTree := (.branch false t168516 [(2,t168517),(8,t168518)])
theorem t133021_ok : checkTreeNode 12 85 12 [1,3,0,5,9,11,6,7,0,8,2] [] [] t133021 = true := by
  dsimp only [t133021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168516_ok,t168517_ok,t168518_ok]
  decide +kernel
def t133020 : CertTree := (.conflictDup 1 3 3 5)
theorem t133020_ok : checkTreeNode 12 85 12 [1,3,11,5,9,0,6,7,0,8,2] [] [] t133020 = true := by
  decide +kernel
def t133019 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133019_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,6,7,0,8,2] [11] [] t133019 = true := by
  decide +kernel
def t133018 : CertTree := (.branch false t168513 [(2,t168514),(8,t168515)])
theorem t133018_ok : checkTreeNode 12 85 12 [1,3,0,5,10,8,6,7,0,9,2] [] [] t133018 = true := by
  dsimp only [t133018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168513_ok,t168514_ok,t168515_ok]
  decide +kernel
def t133017 : CertTree := (.conflictDup 6 8 8 10)
theorem t133017_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,6,11,9,8,2] [] [] t133017 = true := by
  decide +kernel
def t133016 : CertTree := (.branch false t168510 [(2,t168511),(7,t168512)])
theorem t133016_ok : checkTreeNode 12 85 12 [1,3,0,5,11,7,6,0,9,8,2] [] [] t133016 = true := by
  dsimp only [t133016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168510_ok,t168511_ok,t168512_ok]
  decide +kernel
def t133015 : CertTree := (.conflictDup 1 4 8 11)
theorem t133015_ok : checkTreeNode 12 85 12 [1,3,11,5,0,7,6,0,9,8,2] [] [] t133015 = true := by
  decide +kernel
def t133014 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t133014_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,6,0,9,8,2] [11] [] t133014 = true := by
  decide +kernel
def t133013 : CertTree := (.branch false t168507 [(2,t168508),(4,t168509)])
theorem t133013_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,6,9,11,8,2] [] [] t133013 = true := by
  dsimp only [t133013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168507_ok,t168508_ok,t168509_ok]
  decide +kernel
def t133012 : CertTree := (.branch false t168504 [(2,t168505),(8,t168506)])
theorem t133012_ok : checkTreeNode 12 85 12 [1,3,0,5,11,7,6,9,0,8,2] [] [] t133012 = true := by
  dsimp only [t133012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168504_ok,t168505_ok,t168506_ok]
  decide +kernel
def t133011 : CertTree := (.conflictDup 0 3 6 8)
theorem t133011_ok : checkTreeNode 12 85 12 [1,3,11,5,0,7,6,9,0,8,2] [] [] t133011 = true := by
  decide +kernel
def t133010 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t133010_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,6,9,0,8,2] [11] [] t133010 = true := by
  decide +kernel
def t133009 : CertTree := (.conflictDup 3 6 8 11)
theorem t133009_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,6,0,11,8,2] [] [] t133009 = true := by
  decide +kernel
def t133008 : CertTree := (.branch false t168501 [(2,t168502),(8,t168503)])
theorem t133008_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,6,11,0,8,2] [] [] t133008 = true := by
  dsimp only [t133008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168501_ok,t168502_ok,t168503_ok]
  decide +kernel
def t133007 : CertTree := (.conflictDup 2 4 4 6)
theorem t133007_ok : checkTreeNode 12 85 12 [1,3,11,5,9,7,6,0,0,8,2] [] [] t133007 = true := by
  decide +kernel
def t133006 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133006_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,6,0,0,8,2] [11] [] t133006 = true := by
  decide +kernel
def t133005 : CertTree := (.branch false t168498 [(2,t168499),(4,t168500)])
theorem t133005_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,6,10,8,9,2] [] [] t133005 = true := by
  dsimp only [t133005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168498_ok,t168499_ok,t168500_ok]
  decide +kernel
def t133004 : CertTree := (.conflictDup 4 6 8 10)
theorem t133004_ok : checkTreeNode 12 85 12 [1,3,0,5,11,7,6,9,8,10,2] [] [] t133004 = true := by
  decide +kernel
def t133003 : CertTree := (.conflictDup 0 4 8 11)
theorem t133003_ok : checkTreeNode 12 85 12 [1,3,11,5,0,7,6,9,8,10,2] [] [] t133003 = true := by
  decide +kernel
def t133002 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133002_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,6,9,8,10,2] [11] [] t133002 = true := by
  decide +kernel
def t133001 : CertTree := (.advance 9 11 t168497)
theorem t133001_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,6,11,8,10,2] [] [] t133001 = true := by
  dsimp only [t133001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168497_ok]
  decide +kernel
def t133000 : CertTree := (.conflictDup 0 4 8 11)
theorem t133000_ok : checkTreeNode 12 85 12 [1,3,11,5,9,7,6,0,8,10,2] [] [] t133000 = true := by
  decide +kernel
def t132999 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t132999_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,6,0,8,10,2] [11] [] t132999 = true := by
  decide +kernel
def t132998 : CertTree := (.branch false t168494 [(2,t168495),(8,t168496)])
theorem t132998_ok : checkTreeNode 12 85 12 [1,3,0,5,10,7,6,8,0,9,2] [] [] t132998 = true := by
  dsimp only [t132998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168494_ok,t168495_ok,t168496_ok]
  decide +kernel
def t94626 : CertTree := (.branch false t133078 [(2,t133079),(4,t133080),(5,t133081)])
theorem t94626_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,6,10,8,7,2] [] [] t94626 = true := by
  dsimp only [t94626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133078_ok,t133079_ok,t133080_ok,t133081_ok]
  decide +kernel
def t94625 : CertTree := (.branch false t133074 [(2,t133075),(4,t133076),(7,t133077)])
theorem t94625_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,6,0,8,7,2] [] [] t94625 = true := by
  dsimp only [t94625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133074_ok,t133075_ok,t133076_ok,t133077_ok]
  decide +kernel
def t94624 : CertTree := (.conflictDup 3 5 8 10)
theorem t94624_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,6,0,8,7,2] [] [] t94624 = true := by
  decide +kernel
def t94623 : CertTree := (.conflictDup 2 4 8 10)
theorem t94623_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,6,0,8,7,2] [] [] t94623 = true := by
  decide +kernel
def t94622 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t94622_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,6,0,8,7,2] [10] [] t94622 = true := by
  decide +kernel
def t94621 : CertTree := (.branch false t133070 [(2,t133071),(4,t133072),(5,t133073)])
theorem t94621_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,6,8,10,7,2] [] [] t94621 = true := by
  dsimp only [t94621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133070_ok,t133071_ok,t133072_ok,t133073_ok]
  decide +kernel
def t94620 : CertTree := (.branch false t133066 [(2,t133067),(4,t133068),(8,t133069)])
theorem t94620_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,6,8,0,7,2] [] [] t94620 = true := by
  dsimp only [t94620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133066_ok,t133067_ok,t133068_ok,t133069_ok]
  decide +kernel
def t94619 : CertTree := (.branch false t133062 [(2,t133063),(5,t133064),(8,t133065)])
theorem t94619_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,6,8,0,7,2] [] [] t94619 = true := by
  dsimp only [t94619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133062_ok,t133063_ok,t133064_ok,t133065_ok]
  decide +kernel
def t94618 : CertTree := (.conflictDup 0 3 6 8)
theorem t94618_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,6,8,0,7,2] [] [] t94618 = true := by
  decide +kernel
def t94617 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94617_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,6,8,0,7,2] [10] [] t94617 = true := by
  decide +kernel
def t94616 : CertTree := (.branch false t133058 [(2,t133059),(4,t133060),(7,t133061)])
theorem t94616_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,6,0,10,7,2] [] [] t94616 = true := by
  dsimp only [t94616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133058_ok,t133059_ok,t133060_ok,t133061_ok]
  decide +kernel
def t94615 : CertTree := (.branch false t133054 [(2,t133055),(4,t133056),(8,t133057)])
theorem t94615_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,6,10,0,7,2] [] [] t94615 = true := by
  dsimp only [t94615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133054_ok,t133055_ok,t133056_ok,t133057_ok]
  decide +kernel
def t94614 : CertTree := (.branch false t133050 [(2,t133051),(7,t133052),(8,t133053)])
theorem t94614_ok : checkTreeNode 12 85 11 [1,3,0,5,10,8,6,0,0,7,2] [] [] t94614 = true := by
  dsimp only [t94614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133050_ok,t133051_ok,t133052_ok,t133053_ok]
  decide +kernel
def t94613 : CertTree := (.conflictDup 0 3 5 7)
theorem t94613_ok : checkTreeNode 12 85 11 [1,3,10,5,0,8,6,0,0,7,2] [] [] t94613 = true := by
  decide +kernel
def t94612 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t94612_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,6,0,0,7,2] [10] [] t94612 = true := by
  decide +kernel
def t94611 : CertTree := (.branch false t133046 [(2,t133047),(5,t133048),(7,t133049)])
theorem t94611_ok : checkTreeNode 12 85 11 [1,3,0,5,8,0,6,0,10,7,2] [] [] t94611 = true := by
  dsimp only [t94611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133046_ok,t133047_ok,t133048_ok,t133049_ok]
  decide +kernel
def t94610 : CertTree := (.branch false t133042 [(2,t133043),(5,t133044),(8,t133045)])
theorem t94610_ok : checkTreeNode 12 85 11 [1,3,0,5,8,0,6,10,0,7,2] [] [] t94610 = true := by
  dsimp only [t94610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133042_ok,t133043_ok,t133044_ok,t133045_ok]
  decide +kernel
def t94609 : CertTree := (.branch false t133038 [(2,t133039),(7,t133040),(8,t133041)])
theorem t94609_ok : checkTreeNode 12 85 11 [1,3,0,5,8,10,6,0,0,7,2] [] [] t94609 = true := by
  dsimp only [t94609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133038_ok,t133039_ok,t133040_ok,t133041_ok]
  decide +kernel
def t94608 : CertTree := (.conflictDup 1 3 3 5)
theorem t94608_ok : checkTreeNode 12 85 11 [1,3,10,5,8,0,6,0,0,7,2] [] [] t94608 = true := by
  decide +kernel
def t94607 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t94607_ok : checkTreeNode 12 85 11 [1,3,0,5,8,0,6,0,0,7,2] [10] [] t94607 = true := by
  decide +kernel
def t94606 : CertTree := (.branch false t133034 [(2,t133035),(5,t133036),(7,t133037)])
theorem t94606_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,6,0,7,8,2] [] [] t94606 = true := by
  dsimp only [t94606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133034_ok,t133035_ok,t133036_ok,t133037_ok]
  decide +kernel
def t94605 : CertTree := (.conflictDup 5 7 8 10)
theorem t94605_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,6,8,7,9,2] [] [] t94605 = true := by
  decide +kernel
def t94604 : CertTree := (.conflictDup 3 5 7 9)
theorem t94604_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,6,8,7,9,2] [] [] t94604 = true := by
  decide +kernel
def t94603 : CertTree := (.conflictDup 1 4 8 11)
theorem t94603_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,6,8,7,9,2] [] [] t94603 = true := by
  decide +kernel
def t94602 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94602_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,6,8,7,9,2] [10] [] t94602 = true := by
  decide +kernel
def t94601 : CertTree := (.conflictDup 6 8 8 10)
theorem t94601_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,6,10,7,9,2] [] [] t94601 = true := by
  decide +kernel
def t94600 : CertTree := (.conflictDup 4 6 8 11)
theorem t94600_ok : checkTreeNode 12 85 11 [1,3,0,5,10,8,6,0,7,9,2] [] [] t94600 = true := by
  decide +kernel
def t94599 : CertTree := (.conflictDup 1 4 8 11)
theorem t94599_ok : checkTreeNode 12 85 11 [1,3,10,5,0,8,6,0,7,9,2] [] [] t94599 = true := by
  decide +kernel
def t94598 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t94598_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,6,0,7,9,2] [10] [] t94598 = true := by
  decide +kernel
def t94597 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t94597_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,6,9,7,10,2] [] [] t94597 = true := by
  decide +kernel
def t94596 : CertTree := (.conflictDup 3 5 6 8)
theorem t94596_ok : checkTreeNode 12 85 11 [1,3,0,5,10,8,6,9,7,0,2] [] [] t94596 = true := by
  decide +kernel
def t94595 : CertTree := (.conflictDup 2 4 6 8)
theorem t94595_ok : checkTreeNode 12 85 11 [1,3,10,5,0,8,6,9,7,0,2] [] [] t94595 = true := by
  decide +kernel
def t94594 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t94594_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,6,9,7,0,2] [10] [] t94594 = true := by
  decide +kernel
def t94593 : CertTree := (.conflictDup 6 8 8 10)
theorem t94593_ok : checkTreeNode 12 85 11 [1,3,0,5,8,0,6,10,7,9,2] [] [] t94593 = true := by
  decide +kernel
def t94592 : CertTree := (.conflictDup 4 6 8 11)
theorem t94592_ok : checkTreeNode 12 85 11 [1,3,0,5,8,10,6,0,7,9,2] [] [] t94592 = true := by
  decide +kernel
def t94591 : CertTree := (.conflictDup 1 4 8 11)
theorem t94591_ok : checkTreeNode 12 85 11 [1,3,10,5,8,0,6,0,7,9,2] [] [] t94591 = true := by
  decide +kernel
def t94590 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t94590_ok : checkTreeNode 12 85 11 [1,3,0,5,8,0,6,0,7,9,2] [10] [] t94590 = true := by
  decide +kernel
def t94589 : CertTree := (.branch false t133031 [(2,t133032),(5,t133033)])
theorem t94589_ok : checkTreeNode 12 85 11 [1,3,0,5,8,0,6,9,7,10,2] [] [] t94589 = true := by
  dsimp only [t94589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133031_ok,t133032_ok,t133033_ok]
  decide +kernel
def t94588 : CertTree := (.conflictDup 5 7 7 9)
theorem t94588_ok : checkTreeNode 12 85 11 [1,3,0,5,8,10,6,9,7,0,2] [] [] t94588 = true := by
  decide +kernel
def t94587 : CertTree := (.conflictDup 2 4 6 8)
theorem t94587_ok : checkTreeNode 12 85 11 [1,3,10,5,8,0,6,9,7,0,2] [] [] t94587 = true := by
  decide +kernel
def t94586 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94586_ok : checkTreeNode 12 85 11 [1,3,0,5,8,0,6,9,7,0,2] [10] [] t94586 = true := by
  decide +kernel
def t94585 : CertTree := (.conflictDup 4 6 8 10)
theorem t94585_ok : checkTreeNode 12 85 11 [1,3,0,5,8,9,6,0,7,10,2] [] [] t94585 = true := by
  decide +kernel
def t94584 : CertTree := (.conflictDup 4 6 7 9)
theorem t94584_ok : checkTreeNode 12 85 11 [1,3,0,5,8,9,6,10,7,0,2] [] [] t94584 = true := by
  decide +kernel
def t94583 : CertTree := (.conflictDup 2 4 5 7)
theorem t94583_ok : checkTreeNode 12 85 11 [1,3,10,5,8,9,6,0,7,0,2] [] [] t94583 = true := by
  decide +kernel
def t94582 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94582_ok : checkTreeNode 12 85 11 [1,3,0,5,8,9,6,0,7,0,2] [10] [] t94582 = true := by
  decide +kernel
def t94581 : CertTree := (.branch false t133027 [(2,t133028),(4,t133029),(5,t133030)])
theorem t94581_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,6,7,9,8,2] [] [] t94581 = true := by
  dsimp only [t94581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133027_ok,t133028_ok,t133029_ok,t133030_ok]
  decide +kernel
def t94580 : CertTree := (.branch false t133023 [(2,t133024),(4,t133025),(8,t133026)])
theorem t94580_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,6,7,0,8,2] [] [] t94580 = true := by
  dsimp only [t94580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133023_ok,t133024_ok,t133025_ok,t133026_ok]
  decide +kernel
def t94579 : CertTree := (.branch false t133019 [(2,t133020),(5,t133021),(8,t133022)])
theorem t94579_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,6,7,0,8,2] [] [] t94579 = true := by
  dsimp only [t94579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133019_ok,t133020_ok,t133021_ok,t133022_ok]
  decide +kernel
def t94578 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t94578_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,6,7,8,9,2] [] [] t94578 = true := by
  decide +kernel
def t94577 : CertTree := (.conflictDup 3 5 7 9)
theorem t94577_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,6,7,8,9,2] [] [] t94577 = true := by
  decide +kernel
def t94576 : CertTree := (.conflictDup 0 4 8 11)
theorem t94576_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,6,7,8,9,2] [] [] t94576 = true := by
  decide +kernel
def t94575 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94575_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,6,7,8,9,2] [10] [] t94575 = true := by
  decide +kernel
def t94574 : CertTree := (.conflictDup 5 8 8 11)
theorem t94574_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,6,7,10,9,2] [] [] t94574 = true := by
  decide +kernel
def t94573 : CertTree := (.advance 9 11 t133018)
theorem t94573_ok : checkTreeNode 12 85 11 [1,3,0,5,10,8,6,7,0,9,2] [] [] t94573 = true := by
  dsimp only [t94573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133018_ok]
  decide +kernel
def t94572 : CertTree := (.conflictDup 1 3 6 8)
theorem t94572_ok : checkTreeNode 12 85 11 [1,3,10,5,0,8,6,7,0,9,2] [] [] t94572 = true := by
  decide +kernel
def t94571 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t94571_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,6,7,0,9,2] [10] [] t94571 = true := by
  decide +kernel
def t94570 : CertTree := (.conflictDup 5 8 8 11)
theorem t94570_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,6,7,9,10,2] [] [] t94570 = true := by
  decide +kernel
def t94569 : CertTree := (.dual 12 [(1,p 0x172d4916a40b51c5a8c34618830c2)] [])
theorem t94569_ok : checkTreeNode 12 85 11 [1,3,0,5,10,8,6,7,9,0,2] [] [] t94569 = true := by
  decide +kernel
def t94568 : CertTree := (.conflictDup 1 3 6 8)
theorem t94568_ok : checkTreeNode 12 85 11 [1,3,10,5,0,8,6,7,9,0,2] [] [] t94568 = true := by
  decide +kernel
def t94567 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t94567_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,6,7,9,0,2] [10] [] t94567 = true := by
  decide +kernel
def t94566 : CertTree := (.branch false t133014 [(2,t133015),(4,t133016),(7,t133017)])
theorem t94566_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,6,0,9,8,2] [] [] t94566 = true := by
  dsimp only [t94566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133014_ok,t133015_ok,t133016_ok,t133017_ok]
  decide +kernel
def t94565 : CertTree := (.branch false t133010 [(2,t133011),(4,t133012),(8,t133013)])
theorem t94565_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,6,9,0,8,2] [] [] t94565 = true := by
  dsimp only [t94565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133010_ok,t133011_ok,t133012_ok,t133013_ok]
  decide +kernel
def t94564 : CertTree := (.branch false t133006 [(2,t133007),(7,t133008),(8,t133009)])
theorem t94564_ok : checkTreeNode 12 85 11 [1,3,0,5,9,7,6,0,0,8,2] [] [] t94564 = true := by
  dsimp only [t94564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133006_ok,t133007_ok,t133008_ok,t133009_ok]
  decide +kernel
def t94563 : CertTree := (.advance 9 11 t133005)
theorem t94563_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,6,10,8,9,2] [] [] t94563 = true := by
  dsimp only [t94563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133005_ok]
  decide +kernel
def t94562 : CertTree := (.conflictDup 4 6 8 10)
theorem t94562_ok : checkTreeNode 12 85 11 [1,3,0,5,10,7,6,0,8,9,2] [] [] t94562 = true := by
  decide +kernel
def t94561 : CertTree := (.conflictDup 0 4 8 11)
theorem t94561_ok : checkTreeNode 12 85 11 [1,3,10,5,0,7,6,0,8,9,2] [] [] t94561 = true := by
  decide +kernel
def t94560 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t94560_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,6,0,8,9,2] [10] [] t94560 = true := by
  decide +kernel
def t94559 : CertTree := (.branch false t133002 [(2,t133003),(4,t133004)])
theorem t94559_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,6,9,8,10,2] [] [] t94559 = true := by
  dsimp only [t94559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133002_ok,t133003_ok,t133004_ok]
  decide +kernel
def t94558 : CertTree := (.conflictDup 4 6 7 9)
theorem t94558_ok : checkTreeNode 12 85 11 [1,3,0,5,10,7,6,9,8,0,2] [] [] t94558 = true := by
  decide +kernel
def t94557 : CertTree := (.conflictDup 2 4 6 8)
theorem t94557_ok : checkTreeNode 12 85 11 [1,3,10,5,0,7,6,9,8,0,2] [] [] t94557 = true := by
  decide +kernel
def t94556 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t94556_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,6,9,8,0,2] [10] [] t94556 = true := by
  decide +kernel
def t94555 : CertTree := (.branch false t132999 [(2,t133000),(7,t133001)])
theorem t94555_ok : checkTreeNode 12 85 11 [1,3,0,5,9,7,6,0,8,10,2] [] [] t94555 = true := by
  dsimp only [t94555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132999_ok,t133000_ok,t133001_ok]
  decide +kernel
def t94554 : CertTree := (.conflictDup 4 6 6 8)
theorem t94554_ok : checkTreeNode 12 85 11 [1,3,0,5,9,7,6,10,8,0,2] [] [] t94554 = true := by
  decide +kernel
def t94553 : CertTree := (.conflictDup 1 3 5 7)
theorem t94553_ok : checkTreeNode 12 85 11 [1,3,10,5,9,7,6,0,8,0,2] [] [] t94553 = true := by
  decide +kernel
def t94552 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94552_ok : checkTreeNode 12 85 11 [1,3,0,5,9,7,6,0,8,0,2] [10] [] t94552 = true := by
  decide +kernel
def t94551 : CertTree := (.conflictDup 5 8 8 11)
theorem t94551_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,6,8,10,9,2] [] [] t94551 = true := by
  decide +kernel
def t94550 : CertTree := (.advance 9 11 t132998)
theorem t94550_ok : checkTreeNode 12 85 11 [1,3,0,5,10,7,6,8,0,9,2] [] [] t94550 = true := by
  dsimp only [t94550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132998_ok]
  decide +kernel
def t94549 : CertTree := (.conflictDup 0 3 6 8)
theorem t94549_ok : checkTreeNode 12 85 11 [1,3,10,5,0,7,6,8,0,9,2] [] [] t94549 = true := by
  decide +kernel
def t94548 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t94548_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,6,8,0,9,2] [10] [] t94548 = true := by
  decide +kernel
def t94547 : CertTree := (.conflictDup 5 8 8 11)
theorem t94547_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,6,8,9,10,2] [] [] t94547 = true := by
  decide +kernel
def t94546 : CertTree := (.conflictDup 4 6 7 9)
theorem t94546_ok : checkTreeNode 12 85 11 [1,3,0,5,10,7,6,8,9,0,2] [] [] t94546 = true := by
  decide +kernel
def t94545 : CertTree := (.conflictDup 0 3 6 8)
theorem t94545_ok : checkTreeNode 12 85 11 [1,3,10,5,0,7,6,8,9,0,2] [] [] t94545 = true := by
  decide +kernel
def t94544 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t94544_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,6,8,9,0,2] [10] [] t94544 = true := by
  decide +kernel
def t57681 : CertTree := (.branch false t94622 [(2,t94623),(4,t94624),(5,t94625),(7,t94626)])
theorem t57681_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,6,0,8,7,2] [] [] t57681 = true := by
  dsimp only [t57681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94622_ok,t94623_ok,t94624_ok,t94625_ok,t94626_ok]
  decide +kernel
def t57680 : CertTree := (.branch false t94617 [(2,t94618),(4,t94619),(5,t94620),(8,t94621)])
theorem t57680_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,6,8,0,7,2] [] [] t57680 = true := by
  dsimp only [t57680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94617_ok,t94618_ok,t94619_ok,t94620_ok,t94621_ok]
  decide +kernel
def t57679 : CertTree := (.branch false t94612 [(2,t94613),(4,t94614),(7,t94615),(8,t94616)])
theorem t57679_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,6,0,0,7,2] [] [] t57679 = true := by
  dsimp only [t57679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94612_ok,t94613_ok,t94614_ok,t94615_ok,t94616_ok]
  decide +kernel
def t57678 : CertTree := (.branch false t94607 [(2,t94608),(5,t94609),(7,t94610),(8,t94611)])
theorem t57678_ok : checkTreeNode 12 85 10 [1,3,0,5,8,0,6,0,0,7,2] [] [] t57678 = true := by
  dsimp only [t57678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94607_ok,t94608_ok,t94609_ok,t94610_ok,t94611_ok]
  decide +kernel
def t57677 : CertTree := (.conflictDup 6 8 8 10)
theorem t57677_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,6,9,7,8,2] [] [] t57677 = true := by
  decide +kernel
def t57676 : CertTree := (.conflictDup 5 7 8 10)
theorem t57676_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,6,0,7,8,2] [] [] t57676 = true := by
  decide +kernel
def t57675 : CertTree := (.advance 9 11 t94606)
theorem t57675_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,6,0,7,8,2] [] [] t57675 = true := by
  dsimp only [t57675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94606_ok]
  decide +kernel
def t57674 : CertTree := (.conflictDup 1 4 8 11)
theorem t57674_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,6,0,7,8,2] [] [] t57674 = true := by
  decide +kernel
def t57673 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t57673_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,6,0,7,8,2] [9] [] t57673 = true := by
  decide +kernel
def t57672 : CertTree := (.branch false t94602 [(2,t94603),(4,t94604),(5,t94605)])
theorem t57672_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,6,8,7,9,2] [] [] t57672 = true := by
  dsimp only [t57672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94602_ok,t94603_ok,t94604_ok,t94605_ok]
  decide +kernel
def t57671 : CertTree := (.conflictDup 5 7 7 9)
theorem t57671_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,6,8,7,0,2] [] [] t57671 = true := by
  decide +kernel
def t57670 : CertTree := (.conflictDup 3 5 6 8)
theorem t57670_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,6,8,7,0,2] [] [] t57670 = true := by
  decide +kernel
def t57669 : CertTree := (.conflictDup 2 4 6 8)
theorem t57669_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,6,8,7,0,2] [] [] t57669 = true := by
  decide +kernel
def t57668 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t57668_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,6,8,7,0,2] [9] [] t57668 = true := by
  decide +kernel
def t57667 : CertTree := (.branch false t94598 [(2,t94599),(4,t94600),(7,t94601)])
theorem t57667_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,6,0,7,9,2] [] [] t57667 = true := by
  dsimp only [t57667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94598_ok,t94599_ok,t94600_ok,t94601_ok]
  decide +kernel
def t57666 : CertTree := (.branch false t94594 [(2,t94595),(4,t94596),(9,t94597)])
theorem t57666_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,6,9,7,0,2] [] [] t57666 = true := by
  dsimp only [t57666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94594_ok,t94595_ok,t94596_ok,t94597_ok]
  decide +kernel
def t57665 : CertTree := (.conflictDup 3 5 5 7)
theorem t57665_ok : checkTreeNode 12 85 10 [1,3,0,5,9,8,6,0,7,0,2] [] [] t57665 = true := by
  decide +kernel
def t57664 : CertTree := (.conflictDup 2 4 5 7)
theorem t57664_ok : checkTreeNode 12 85 10 [1,3,9,5,0,8,6,0,7,0,2] [] [] t57664 = true := by
  decide +kernel
def t57663 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t57663_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,6,0,7,0,2] [9] [] t57663 = true := by
  decide +kernel
def t57662 : CertTree := (.branch false t94590 [(2,t94591),(5,t94592),(7,t94593)])
theorem t57662_ok : checkTreeNode 12 85 10 [1,3,0,5,8,0,6,0,7,9,2] [] [] t57662 = true := by
  dsimp only [t57662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94590_ok,t94591_ok,t94592_ok,t94593_ok]
  decide +kernel
def t57661 : CertTree := (.branch false t94586 [(2,t94587),(5,t94588),(9,t94589)])
theorem t57661_ok : checkTreeNode 12 85 10 [1,3,0,5,8,0,6,9,7,0,2] [] [] t57661 = true := by
  dsimp only [t57661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94586_ok,t94587_ok,t94588_ok,t94589_ok]
  decide +kernel
def t57660 : CertTree := (.branch false t94582 [(2,t94583),(7,t94584),(9,t94585)])
theorem t57660_ok : checkTreeNode 12 85 10 [1,3,0,5,8,9,6,0,7,0,2] [] [] t57660 = true := by
  dsimp only [t57660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94582_ok,t94583_ok,t94584_ok,t94585_ok]
  decide +kernel
def t57659 : CertTree := (.conflictDup 0 3 3 5)
theorem t57659_ok : checkTreeNode 12 85 10 [1,3,9,5,8,0,6,0,7,0,2] [] [] t57659 = true := by
  decide +kernel
def t57658 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t57658_ok : checkTreeNode 12 85 10 [1,3,0,5,8,0,6,0,7,0,2] [9] [] t57658 = true := by
  decide +kernel
def t57657 : CertTree := (.advance 9 11 t94581)
theorem t57657_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,6,7,9,8,2] [] [] t57657 = true := by
  dsimp only [t57657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94581_ok]
  decide +kernel
def t57656 : CertTree := (.advance 9 11 t94580)
theorem t57656_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,6,7,0,8,2] [] [] t57656 = true := by
  dsimp only [t57656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94580_ok]
  decide +kernel
def t57655 : CertTree := (.advance 9 11 t94579)
theorem t57655_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,6,7,0,8,2] [] [] t57655 = true := by
  dsimp only [t57655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94579_ok]
  decide +kernel
def t57654 : CertTree := (.conflictDup 0 3 6 8)
theorem t57654_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,6,7,0,8,2] [] [] t57654 = true := by
  decide +kernel
def t57653 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t57653_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,6,7,0,8,2] [9] [] t57653 = true := by
  decide +kernel
def t57652 : CertTree := (.branch false t94575 [(2,t94576),(4,t94577),(5,t94578)])
theorem t57652_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,6,7,8,9,2] [] [] t57652 = true := by
  dsimp only [t57652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94575_ok,t94576_ok,t94577_ok,t94578_ok]
  decide +kernel
def t57651 : CertTree := (.conflictDup 5 7 7 9)
theorem t57651_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,6,7,8,0,2] [] [] t57651 = true := by
  decide +kernel
def t57650 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t57650_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,6,7,8,0,2] [] [] t57650 = true := by
  decide +kernel
def t57649 : CertTree := (.conflictDup 0 3 6 8)
theorem t57649_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,6,7,8,0,2] [] [] t57649 = true := by
  decide +kernel
def t57648 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t57648_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,6,7,8,0,2] [9] [] t57648 = true := by
  decide +kernel
def t57647 : CertTree := (.branch false t94571 [(2,t94572),(4,t94573),(8,t94574)])
theorem t57647_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,6,7,0,9,2] [] [] t57647 = true := by
  dsimp only [t57647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94571_ok,t94572_ok,t94573_ok,t94574_ok]
  decide +kernel
def t57646 : CertTree := (.branch false t94567 [(2,t94568),(4,t94569),(9,t94570)])
theorem t57646_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,6,7,9,0,2] [] [] t57646 = true := by
  dsimp only [t57646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94567_ok,t94568_ok,t94569_ok,t94570_ok]
  decide +kernel
def t57645 : CertTree := (.conflictDup 3 5 5 7)
theorem t57645_ok : checkTreeNode 12 85 10 [1,3,0,5,9,8,6,7,0,0,2] [] [] t57645 = true := by
  decide +kernel
def t57644 : CertTree := (.conflictDup 0 3 6 8)
theorem t57644_ok : checkTreeNode 12 85 10 [1,3,9,5,0,8,6,7,0,0,2] [] [] t57644 = true := by
  decide +kernel
def t57643 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t57643_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,6,7,0,0,2] [9] [] t57643 = true := by
  decide +kernel
def t57642 : CertTree := (.advance 9 11 t94566)
theorem t57642_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,6,0,9,8,2] [] [] t57642 = true := by
  dsimp only [t57642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94566_ok]
  decide +kernel
def t57641 : CertTree := (.advance 9 11 t94565)
theorem t57641_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,6,9,0,8,2] [] [] t57641 = true := by
  dsimp only [t57641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94565_ok]
  decide +kernel
def t57640 : CertTree := (.advance 9 11 t94564)
theorem t57640_ok : checkTreeNode 12 85 10 [1,3,0,5,9,7,6,0,0,8,2] [] [] t57640 = true := by
  dsimp only [t57640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94564_ok]
  decide +kernel
def t57639 : CertTree := (.conflictDup 0 3 5 7)
theorem t57639_ok : checkTreeNode 12 85 10 [1,3,9,5,0,7,6,0,0,8,2] [] [] t57639 = true := by
  decide +kernel
def t57638 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t57638_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,6,0,0,8,2] [9] [] t57638 = true := by
  decide +kernel
def t57637 : CertTree := (.branch false t94560 [(2,t94561),(4,t94562),(7,t94563)])
theorem t57637_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,6,0,8,9,2] [] [] t57637 = true := by
  dsimp only [t57637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94560_ok,t94561_ok,t94562_ok,t94563_ok]
  decide +kernel
def t57636 : CertTree := (.branch false t94556 [(2,t94557),(4,t94558),(9,t94559)])
theorem t57636_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,6,9,8,0,2] [] [] t57636 = true := by
  dsimp only [t57636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94556_ok,t94557_ok,t94558_ok,t94559_ok]
  decide +kernel
def t57635 : CertTree := (.branch false t94552 [(2,t94553),(7,t94554),(9,t94555)])
theorem t57635_ok : checkTreeNode 12 85 10 [1,3,0,5,9,7,6,0,8,0,2] [] [] t57635 = true := by
  dsimp only [t57635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94552_ok,t94553_ok,t94554_ok,t94555_ok]
  decide +kernel
def t57634 : CertTree := (.conflictDup 0 3 5 7)
theorem t57634_ok : checkTreeNode 12 85 10 [1,3,9,5,0,7,6,0,8,0,2] [] [] t57634 = true := by
  decide +kernel
def t57633 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t57633_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,6,0,8,0,2] [9] [] t57633 = true := by
  decide +kernel
def t57632 : CertTree := (.branch false t94548 [(2,t94549),(4,t94550),(8,t94551)])
theorem t57632_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,6,8,0,9,2] [] [] t57632 = true := by
  dsimp only [t57632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94548_ok,t94549_ok,t94550_ok,t94551_ok]
  decide +kernel
def t57631 : CertTree := (.branch false t94544 [(2,t94545),(4,t94546),(9,t94547)])
theorem t57631_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,6,8,9,0,2] [] [] t57631 = true := by
  dsimp only [t57631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94544_ok,t94545_ok,t94546_ok,t94547_ok]
  decide +kernel
def t57630 : CertTree := (.conflictDup 3 5 6 8)
theorem t57630_ok : checkTreeNode 12 85 10 [1,3,0,5,9,7,6,8,0,0,2] [] [] t57630 = true := by
  decide +kernel
def t57629 : CertTree := (.conflictDup 2 4 6 8)
theorem t57629_ok : checkTreeNode 12 85 10 [1,3,9,5,0,7,6,8,0,0,2] [] [] t57629 = true := by
  decide +kernel
def t57628 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t57628_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,6,8,0,0,2] [9] [] t57628 = true := by
  decide +kernel
def t30736 : CertTree := (.advance 9 11 t57681)
theorem t30736_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,6,0,8,7,2] [] [] t30736 = true := by
  dsimp only [t30736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57681_ok]
  decide +kernel
def t30735 : CertTree := (.advance 9 11 t57680)
theorem t30735_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,6,8,0,7,2] [] [] t30735 = true := by
  dsimp only [t30735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57680_ok]
  decide +kernel
def t30734 : CertTree := (.advance 9 11 t57679)
theorem t30734_ok : checkTreeNode 12 85 9 [1,3,0,5,0,8,6,0,0,7,2] [] [] t30734 = true := by
  dsimp only [t30734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57679_ok]
  decide +kernel
def t30733 : CertTree := (.advance 9 11 t57678)
theorem t30733_ok : checkTreeNode 12 85 9 [1,3,0,5,8,0,6,0,0,7,2] [] [] t30733 = true := by
  dsimp only [t30733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57678_ok]
  decide +kernel
def t30732 : CertTree := (.dual 10001 [(1667,p 0x1744841c79a2948),(1666,p 0x1744841c7962948),(834,p 0x1121071e294a),(833,p 0x44841c294a)] [])
theorem t30732_ok : checkTreeNode 12 85 9 [1,3,8,5,0,0,6,0,0,7,2] [] [] t30732 = true := by
  decide +kernel
def t30731 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t30731_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,6,0,0,7,2] [8] [] t30731 = true := by
  decide +kernel
def t30730 : CertTree := (.branch false t57673 [(2,t57674),(4,t57675),(5,t57676),(7,t57677)])
theorem t30730_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,6,0,7,8,2] [] [] t30730 = true := by
  dsimp only [t30730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57673_ok,t57674_ok,t57675_ok,t57676_ok,t57677_ok]
  decide +kernel
def t30729 : CertTree := (.branch false t57668 [(2,t57669),(4,t57670),(5,t57671),(9,t57672)])
theorem t30729_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,6,8,7,0,2] [] [] t30729 = true := by
  dsimp only [t30729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57668_ok,t57669_ok,t57670_ok,t57671_ok,t57672_ok]
  decide +kernel
def t30728 : CertTree := (.branch false t57663 [(2,t57664),(4,t57665),(7,t57666),(9,t57667)])
theorem t30728_ok : checkTreeNode 12 85 9 [1,3,0,5,0,8,6,0,7,0,2] [] [] t30728 = true := by
  dsimp only [t30728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57663_ok,t57664_ok,t57665_ok,t57666_ok,t57667_ok]
  decide +kernel
def t30727 : CertTree := (.branch false t57658 [(2,t57659),(5,t57660),(7,t57661),(9,t57662)])
theorem t30727_ok : checkTreeNode 12 85 9 [1,3,0,5,8,0,6,0,7,0,2] [] [] t30727 = true := by
  dsimp only [t30727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57658_ok,t57659_ok,t57660_ok,t57661_ok,t57662_ok]
  decide +kernel
def t30726 : CertTree := (.dual 10000 [(294,p 0x172d49264a0e44f18a40a51852882942),(1177,p 0x2e5a924c841c79a2948),(882,p 0x5a944c841c7962948),(1176,p 0x5a9444841c7962948)] [])
theorem t30726_ok : checkTreeNode 12 85 9 [1,3,8,5,0,0,6,0,7,0,2] [] [] t30726 = true := by
  decide +kernel
def t30725 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t30725_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,6,0,7,0,2] [8] [] t30725 = true := by
  decide +kernel
def t30724 : CertTree := (.branch false t57653 [(2,t57654),(4,t57655),(5,t57656),(8,t57657)])
theorem t30724_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,6,7,0,8,2] [] [] t30724 = true := by
  dsimp only [t30724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57653_ok,t57654_ok,t57655_ok,t57656_ok,t57657_ok]
  decide +kernel
def t30723 : CertTree := (.branch false t57648 [(2,t57649),(4,t57650),(5,t57651),(9,t57652)])
theorem t30723_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,6,7,8,0,2] [] [] t30723 = true := by
  dsimp only [t30723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57648_ok,t57649_ok,t57650_ok,t57651_ok,t57652_ok]
  decide +kernel
def t30722 : CertTree := (.branch false t57643 [(2,t57644),(4,t57645),(8,t57646),(9,t57647)])
theorem t30722_ok : checkTreeNode 12 85 9 [1,3,0,5,0,8,6,7,0,0,2] [] [] t30722 = true := by
  dsimp only [t30722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57643_ok,t57644_ok,t57645_ok,t57646_ok,t57647_ok]
  decide +kernel
def t30721 : CertTree := (.conflictDup 3 5 6 8)
theorem t30721_ok : checkTreeNode 12 85 9 [1,3,0,5,8,0,6,7,0,0,2] [] [] t30721 = true := by
  decide +kernel
def t30720 : CertTree := (.conflictDup 2 4 6 8)
theorem t30720_ok : checkTreeNode 12 85 9 [1,3,8,5,0,0,6,7,0,0,2] [] [] t30720 = true := by
  decide +kernel
def t30719 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t30719_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,6,7,0,0,2] [8] [] t30719 = true := by
  decide +kernel
def t30718 : CertTree := (.branch false t57638 [(2,t57639),(4,t57640),(7,t57641),(8,t57642)])
theorem t30718_ok : checkTreeNode 12 85 9 [1,3,0,5,0,7,6,0,0,8,2] [] [] t30718 = true := by
  dsimp only [t30718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57638_ok,t57639_ok,t57640_ok,t57641_ok,t57642_ok]
  decide +kernel
def t30717 : CertTree := (.branch false t57633 [(2,t57634),(4,t57635),(7,t57636),(9,t57637)])
theorem t30717_ok : checkTreeNode 12 85 9 [1,3,0,5,0,7,6,0,8,0,2] [] [] t30717 = true := by
  dsimp only [t30717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57633_ok,t57634_ok,t57635_ok,t57636_ok,t57637_ok]
  decide +kernel
def t30716 : CertTree := (.branch false t57628 [(2,t57629),(4,t57630),(8,t57631),(9,t57632)])
theorem t30716_ok : checkTreeNode 12 85 9 [1,3,0,5,0,7,6,8,0,0,2] [] [] t30716 = true := by
  dsimp only [t30716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57628_ok,t57629_ok,t57630_ok,t57631_ok,t57632_ok]
  decide +kernel
def t30715 : CertTree := (.conflictDup 3 5 5 7)
theorem t30715_ok : checkTreeNode 12 85 9 [1,3,0,5,8,7,6,0,0,0,2] [] [] t30715 = true := by
  decide +kernel
def t30714 : CertTree := (.conflictDup 2 4 5 7)
theorem t30714_ok : checkTreeNode 12 85 9 [1,3,8,5,0,7,6,0,0,0,2] [] [] t30714 = true := by
  decide +kernel
def t30713 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t30713_ok : checkTreeNode 12 85 9 [1,3,0,5,0,7,6,0,0,0,2] [8] [] t30713 = true := by
  decide +kernel
def t15457 : CertTree := (.dual 10000 [(135,p 0x2eb96941345118a40a51852882942),(1216,p 0xbae5a504d13c62902946),(271,p 0x5d325282289a2948),(675,p 0xb52879a294a)] [])
theorem t15457_ok : checkTreeNode 12 85 8 [1,3,7,5,0,0,0,6,0,0,2] [] [] t15457 = true := by
  decide +kernel
def t15456 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t15456_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,0,6,0,0,2] [7] [] t15456 = true := by
  decide +kernel
def t15455 : CertTree := (.branch false t30731 [(2,t30732),(4,t30733),(5,t30734),(7,t30735),(8,t30736)])
theorem t15455_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,6,0,0,7,2] [] [] t15455 = true := by
  dsimp only [t15455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30731_ok,t30732_ok,t30733_ok,t30734_ok,t30735_ok,t30736_ok]
  decide +kernel
def t15454 : CertTree := (.branch false t30725 [(2,t30726),(4,t30727),(5,t30728),(7,t30729),(9,t30730)])
theorem t15454_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,6,0,7,0,2] [] [] t15454 = true := by
  dsimp only [t15454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30725_ok,t30726_ok,t30727_ok,t30728_ok,t30729_ok,t30730_ok]
  decide +kernel
def t15453 : CertTree := (.branch false t30719 [(2,t30720),(4,t30721),(5,t30722),(8,t30723),(9,t30724)])
theorem t15453_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,6,7,0,0,2] [] [] t15453 = true := by
  dsimp only [t15453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30719_ok,t30720_ok,t30721_ok,t30722_ok,t30723_ok,t30724_ok]
  decide +kernel
def t15452 : CertTree := (.branch false t30713 [(2,t30714),(4,t30715),(7,t30716),(8,t30717),(9,t30718)])
theorem t15452_ok : checkTreeNode 12 85 8 [1,3,0,5,0,7,6,0,0,0,2] [] [] t15452 = true := by
  dsimp only [t15452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30713_ok,t30714_ok,t30715_ok,t30716_ok,t30717_ok,t30718_ok]
  decide +kernel
end Pure12L85
