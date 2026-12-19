import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207519 : CertTree := (.conflictDup 3 6 7 11)
theorem t207519_ok : checkTreeNode 12 85 15 [4,1,0,9,3,14,10,11,7,6,2] [] [] t207519 = true := by
  decide +kernel
def t207518 : CertTree := (.conflictDup 1 3 8 11)
theorem t207518_ok : checkTreeNode 12 85 15 [4,1,14,9,3,0,10,11,7,6,2] [] [] t207518 = true := by
  decide +kernel
def t207517 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207517_ok : checkTreeNode 12 85 15 [4,1,0,9,3,0,10,11,7,6,2] [14] [] t207517 = true := by
  decide +kernel
def t207516 : CertTree := (.conflictDup 4 7 7 11)
theorem t207516_ok : checkTreeNode 12 85 15 [4,1,0,10,3,9,14,7,11,6,2] [] [] t207516 = true := by
  decide +kernel
def t207515 : CertTree := (.conflictDup 0 3 8 11)
theorem t207515_ok : checkTreeNode 12 85 15 [4,1,14,10,3,9,0,7,11,6,2] [] [] t207515 = true := by
  decide +kernel
def t207514 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207514_ok : checkTreeNode 12 85 15 [4,1,0,10,3,9,0,7,11,6,2] [14] [] t207514 = true := by
  decide +kernel
def t207513 : CertTree := (.conflictDup 3 6 8 11)
theorem t207513_ok : checkTreeNode 12 85 15 [4,1,0,10,3,9,11,7,14,6,2] [] [] t207513 = true := by
  decide +kernel
def t207512 : CertTree := (.conflictDup 2 5 5 8)
theorem t207512_ok : checkTreeNode 12 85 15 [4,1,14,10,3,9,11,7,0,6,2] [] [] t207512 = true := by
  decide +kernel
def t207511 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207511_ok : checkTreeNode 12 85 15 [4,1,0,10,3,9,11,7,0,6,2] [14] [] t207511 = true := by
  decide +kernel
def t207510 : CertTree := (.conflictDup 5 7 7 10)
theorem t207510_ok : checkTreeNode 12 85 15 [4,1,0,9,3,10,14,7,11,6,2] [] [] t207510 = true := by
  decide +kernel
def t207509 : CertTree := (.conflictDup 0 3 8 11)
theorem t207509_ok : checkTreeNode 12 85 15 [4,1,14,9,3,10,0,7,11,6,2] [] [] t207509 = true := by
  decide +kernel
def t207508 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207508_ok : checkTreeNode 12 85 15 [4,1,0,9,3,10,0,7,11,6,2] [14] [] t207508 = true := by
  decide +kernel
def t207507 : CertTree := (.conflictDup 3 6 8 11)
theorem t207507_ok : checkTreeNode 12 85 15 [4,1,0,9,3,10,11,7,14,6,2] [] [] t207507 = true := by
  decide +kernel
def t207506 : CertTree := (.conflictDup 0 4 5 8)
theorem t207506_ok : checkTreeNode 12 85 15 [4,1,14,9,3,10,11,7,0,6,2] [] [] t207506 = true := by
  decide +kernel
def t207505 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207505_ok : checkTreeNode 12 85 15 [4,1,0,9,3,10,11,7,0,6,2] [14] [] t207505 = true := by
  decide +kernel
def t207504 : CertTree := (.conflictDup 3 6 8 11)
theorem t207504_ok : checkTreeNode 12 85 15 [4,1,0,10,3,9,7,11,14,6,2] [] [] t207504 = true := by
  decide +kernel
def t207503 : CertTree := (.conflictDup 2 5 5 8)
theorem t207503_ok : checkTreeNode 12 85 15 [4,1,14,10,3,9,7,11,0,6,2] [] [] t207503 = true := by
  decide +kernel
def t207502 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207502_ok : checkTreeNode 12 85 15 [4,1,0,10,3,9,7,11,0,6,2] [14] [] t207502 = true := by
  decide +kernel
def t207501 : CertTree := (.conflictDup 3 6 8 11)
theorem t207501_ok : checkTreeNode 12 85 15 [4,1,0,9,3,10,7,11,14,6,2] [] [] t207501 = true := by
  decide +kernel
def t207500 : CertTree := (.conflictDup 0 4 5 8)
theorem t207500_ok : checkTreeNode 12 85 15 [4,1,14,9,3,10,7,11,0,6,2] [] [] t207500 = true := by
  decide +kernel
def t207499 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207499_ok : checkTreeNode 12 85 15 [4,1,0,9,3,10,7,11,0,6,2] [14] [] t207499 = true := by
  decide +kernel
def t200514 : CertTree := (.branch false t207517 [(2,t207518),(5,t207519)])
theorem t200514_ok : checkTreeNode 12 85 14 [4,1,0,9,3,0,10,11,7,6,2] [] [] t200514 = true := by
  dsimp only [t200514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207517_ok,t207518_ok,t207519_ok]
  decide +kernel
def t200513 : CertTree := (.conflictDup 4 7 7 10)
theorem t200513_ok : checkTreeNode 12 85 14 [4,1,10,0,3,13,9,7,12,6,2] [] [] t200513 = true := by
  decide +kernel
def t200512 : CertTree := (.conflictDup 1 5 7 11)
theorem t200512_ok : checkTreeNode 12 85 14 [4,1,10,13,3,0,9,7,12,6,2] [] [] t200512 = true := by
  decide +kernel
def t200511 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t200511_ok : checkTreeNode 12 85 14 [4,1,10,0,3,0,9,7,12,6,2] [13] [] t200511 = true := by
  decide +kernel
def t200510 : CertTree := (.conflictDup 5 7 8 10)
theorem t200510_ok : checkTreeNode 12 85 14 [4,1,0,11,3,9,10,7,13,6,2] [] [] t200510 = true := by
  decide +kernel
def t200509 : CertTree := (.conflictDup 0 4 4 8)
theorem t200509_ok : checkTreeNode 12 85 14 [4,1,13,11,3,9,10,7,0,6,2] [] [] t200509 = true := by
  decide +kernel
def t200508 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200508_ok : checkTreeNode 12 85 14 [4,1,0,11,3,9,10,7,0,6,2] [13] [] t200508 = true := by
  decide +kernel
def t200507 : CertTree := (.branch false t207514 [(2,t207515),(6,t207516)])
theorem t200507_ok : checkTreeNode 12 85 14 [4,1,0,10,3,9,0,7,11,6,2] [] [] t200507 = true := by
  dsimp only [t200507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207514_ok,t207515_ok,t207516_ok]
  decide +kernel
def t200506 : CertTree := (.branch false t207511 [(2,t207512),(8,t207513)])
theorem t200506_ok : checkTreeNode 12 85 14 [4,1,0,10,3,9,11,7,0,6,2] [] [] t200506 = true := by
  dsimp only [t200506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207511_ok,t207512_ok,t207513_ok]
  decide +kernel
def t200505 : CertTree := (.conflictDup 5 7 8 11)
theorem t200505_ok : checkTreeNode 12 85 14 [4,1,0,9,3,11,10,7,13,6,2] [] [] t200505 = true := by
  decide +kernel
def t200504 : CertTree := (.conflictDup 1 3 4 6)
theorem t200504_ok : checkTreeNode 12 85 14 [4,1,13,9,3,11,10,7,0,6,2] [] [] t200504 = true := by
  decide +kernel
def t200503 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200503_ok : checkTreeNode 12 85 14 [4,1,0,9,3,11,10,7,0,6,2] [13] [] t200503 = true := by
  decide +kernel
def t200502 : CertTree := (.branch false t207508 [(2,t207509),(6,t207510)])
theorem t200502_ok : checkTreeNode 12 85 14 [4,1,0,9,3,10,0,7,11,6,2] [] [] t200502 = true := by
  dsimp only [t200502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207508_ok,t207509_ok,t207510_ok]
  decide +kernel
def t200501 : CertTree := (.branch false t207505 [(2,t207506),(8,t207507)])
theorem t200501_ok : checkTreeNode 12 85 14 [4,1,0,9,3,10,11,7,0,6,2] [] [] t200501 = true := by
  dsimp only [t200501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207505_ok,t207506_ok,t207507_ok]
  decide +kernel
def t200500 : CertTree := (.conflictDup 4 7 7 10)
theorem t200500_ok : checkTreeNode 12 85 14 [4,1,9,0,3,12,11,7,13,6,2] [] [] t200500 = true := by
  decide +kernel
def t200499 : CertTree := (.conflictDup 0 5 5 8)
theorem t200499_ok : checkTreeNode 12 85 14 [4,1,9,13,3,12,11,7,0,6,2] [] [] t200499 = true := by
  decide +kernel
def t200498 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200498_ok : checkTreeNode 12 85 14 [4,1,9,0,3,12,11,7,0,6,2] [13] [] t200498 = true := by
  decide +kernel
def t200497 : CertTree := (.conflictDup 5 7 8 11)
theorem t200497_ok : checkTreeNode 12 85 14 [4,1,10,0,3,13,7,9,12,6,2] [] [] t200497 = true := by
  decide +kernel
def t200496 : CertTree := (.conflictDup 1 5 7 10)
theorem t200496_ok : checkTreeNode 12 85 14 [4,1,10,13,3,0,7,9,12,6,2] [] [] t200496 = true := by
  decide +kernel
def t200495 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t200495_ok : checkTreeNode 12 85 14 [4,1,10,0,3,0,7,9,12,6,2] [13] [] t200495 = true := by
  decide +kernel
def t200494 : CertTree := (.conflictDup 4 7 8 10)
theorem t200494_ok : checkTreeNode 12 85 14 [4,1,0,11,3,9,7,10,13,6,2] [] [] t200494 = true := by
  decide +kernel
def t200493 : CertTree := (.conflictDup 0 4 4 8)
theorem t200493_ok : checkTreeNode 12 85 14 [4,1,13,11,3,9,7,10,0,6,2] [] [] t200493 = true := by
  decide +kernel
def t200492 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200492_ok : checkTreeNode 12 85 14 [4,1,0,11,3,9,7,10,0,6,2] [13] [] t200492 = true := by
  decide +kernel
def t200491 : CertTree := (.branch false t207502 [(2,t207503),(8,t207504)])
theorem t200491_ok : checkTreeNode 12 85 14 [4,1,0,10,3,9,7,11,0,6,2] [] [] t200491 = true := by
  dsimp only [t200491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207502_ok,t207503_ok,t207504_ok]
  decide +kernel
def t200490 : CertTree := (.conflictDup 4 7 8 11)
theorem t200490_ok : checkTreeNode 12 85 14 [4,1,0,9,3,11,7,10,13,6,2] [] [] t200490 = true := by
  decide +kernel
def t200489 : CertTree := (.conflictDup 0 3 5 7)
theorem t200489_ok : checkTreeNode 12 85 14 [4,1,13,9,3,11,7,10,0,6,2] [] [] t200489 = true := by
  decide +kernel
def t200488 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200488_ok : checkTreeNode 12 85 14 [4,1,0,9,3,11,7,10,0,6,2] [13] [] t200488 = true := by
  decide +kernel
def t200487 : CertTree := (.branch false t207499 [(2,t207500),(8,t207501)])
theorem t200487_ok : checkTreeNode 12 85 14 [4,1,0,9,3,10,7,11,0,6,2] [] [] t200487 = true := by
  dsimp only [t200487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207499_ok,t207500_ok,t207501_ok]
  decide +kernel
def t200486 : CertTree := (.conflictDup 5 7 8 10)
theorem t200486_ok : checkTreeNode 12 85 14 [4,1,9,0,3,12,7,11,13,6,2] [] [] t200486 = true := by
  decide +kernel
def t200485 : CertTree := (.conflictDup 0 5 5 8)
theorem t200485_ok : checkTreeNode 12 85 14 [4,1,9,13,3,12,7,11,0,6,2] [] [] t200485 = true := by
  decide +kernel
def t200484 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200484_ok : checkTreeNode 12 85 14 [4,1,9,0,3,12,7,11,0,6,2] [13] [] t200484 = true := by
  decide +kernel
def t184222 : CertTree := (.conflictDup 4 6 8 11)
theorem t184222_ok : checkTreeNode 12 85 13 [4,1,0,11,3,12,9,10,7,6,2] [] [] t184222 = true := by
  decide +kernel
def t184221 : CertTree := (.conflictDup 1 3 8 10)
theorem t184221_ok : checkTreeNode 12 85 13 [4,1,12,11,3,0,9,10,7,6,2] [] [] t184221 = true := by
  decide +kernel
def t184220 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184220_ok : checkTreeNode 12 85 13 [4,1,0,11,3,0,9,10,7,6,2] [12] [] t184220 = true := by
  decide +kernel
def t184219 : CertTree := (.advance 8 10 t200514)
theorem t184219_ok : checkTreeNode 12 85 13 [4,1,0,9,3,0,10,11,7,6,2] [] [] t184219 = true := by
  dsimp only [t184219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200514_ok]
  decide +kernel
def t184218 : CertTree := (.conflictDup 4 6 8 10)
theorem t184218_ok : checkTreeNode 12 85 13 [4,1,0,10,3,12,11,7,9,6,2] [] [] t184218 = true := by
  decide +kernel
def t184217 : CertTree := (.conflictDup 0 3 8 11)
theorem t184217_ok : checkTreeNode 12 85 13 [4,1,12,10,3,0,11,7,9,6,2] [] [] t184217 = true := by
  decide +kernel
def t184216 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184216_ok : checkTreeNode 12 85 13 [4,1,0,10,3,0,11,7,9,6,2] [12] [] t184216 = true := by
  decide +kernel
def t184215 : CertTree := (.conflictDup 5 7 7 9)
theorem t184215_ok : checkTreeNode 12 85 13 [4,1,0,11,3,10,9,7,12,6,2] [] [] t184215 = true := by
  decide +kernel
def t184214 : CertTree := (.conflictDup 2 5 5 8)
theorem t184214_ok : checkTreeNode 12 85 13 [4,1,12,11,3,10,9,7,0,6,2] [] [] t184214 = true := by
  decide +kernel
def t184213 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184213_ok : checkTreeNode 12 85 13 [4,1,0,11,3,10,9,7,0,6,2] [12] [] t184213 = true := by
  decide +kernel
def t184212 : CertTree := (.conflictDup 4 7 7 10)
theorem t184212_ok : checkTreeNode 12 85 13 [4,1,0,10,3,12,9,7,11,6,2] [] [] t184212 = true := by
  decide +kernel
def t184211 : CertTree := (.conflictDup 0 3 8 10)
theorem t184211_ok : checkTreeNode 12 85 13 [4,1,12,10,3,0,9,7,11,6,2] [] [] t184211 = true := by
  decide +kernel
def t184210 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184210_ok : checkTreeNode 12 85 13 [4,1,0,10,3,0,9,7,11,6,2] [12] [] t184210 = true := by
  decide +kernel
def t184209 : CertTree := (.conflictDup 5 7 8 11)
theorem t184209_ok : checkTreeNode 12 85 13 [4,1,0,10,3,11,9,7,12,6,2] [] [] t184209 = true := by
  decide +kernel
def t184208 : CertTree := (.conflictDup 0 4 5 8)
theorem t184208_ok : checkTreeNode 12 85 13 [4,1,12,10,3,11,9,7,0,6,2] [] [] t184208 = true := by
  decide +kernel
def t184207 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184207_ok : checkTreeNode 12 85 13 [4,1,0,10,3,11,9,7,0,6,2] [12] [] t184207 = true := by
  decide +kernel
def t184206 : CertTree := (.branch false t200511 [(3,t200512),(5,t200513)])
theorem t184206_ok : checkTreeNode 12 85 13 [4,1,10,0,3,0,9,7,12,6,2] [] [] t184206 = true := by
  dsimp only [t184206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200511_ok,t200512_ok,t200513_ok]
  decide +kernel
def t184205 : CertTree := (.conflictDup 0 3 4 6)
theorem t184205_ok : checkTreeNode 12 85 13 [4,1,10,0,3,12,9,7,0,6,2] [] [] t184205 = true := by
  decide +kernel
def t184204 : CertTree := (.conflictDup 0 3 3 5)
theorem t184204_ok : checkTreeNode 12 85 13 [4,1,10,12,3,0,9,7,0,6,2] [] [] t184204 = true := by
  decide +kernel
def t184203 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t184203_ok : checkTreeNode 12 85 13 [4,1,10,0,3,0,9,7,0,6,2] [12] [] t184203 = true := by
  decide +kernel
def t184202 : CertTree := (.branch false t200508 [(2,t200509),(8,t200510)])
theorem t184202_ok : checkTreeNode 12 85 13 [4,1,0,11,3,9,10,7,0,6,2] [] [] t184202 = true := by
  dsimp only [t184202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200508_ok,t200509_ok,t200510_ok]
  decide +kernel
def t184201 : CertTree := (.advance 3 5 t200507)
theorem t184201_ok : checkTreeNode 12 85 13 [4,1,0,10,3,9,0,7,11,6,2] [] [] t184201 = true := by
  dsimp only [t184201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200507_ok]
  decide +kernel
def t184200 : CertTree := (.advance 3 5 t200506)
theorem t184200_ok : checkTreeNode 12 85 13 [4,1,0,10,3,9,11,7,0,6,2] [] [] t184200 = true := by
  dsimp only [t184200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200506_ok]
  decide +kernel
def t184199 : CertTree := (.branch false t200503 [(2,t200504),(8,t200505)])
theorem t184199_ok : checkTreeNode 12 85 13 [4,1,0,9,3,11,10,7,0,6,2] [] [] t184199 = true := by
  dsimp only [t184199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200503_ok,t200504_ok,t200505_ok]
  decide +kernel
def t184198 : CertTree := (.advance 4 6 t200502)
theorem t184198_ok : checkTreeNode 12 85 13 [4,1,0,9,3,10,0,7,11,6,2] [] [] t184198 = true := by
  dsimp only [t184198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200502_ok]
  decide +kernel
def t184197 : CertTree := (.advance 4 6 t200501)
theorem t184197_ok : checkTreeNode 12 85 13 [4,1,0,9,3,10,11,7,0,6,2] [] [] t184197 = true := by
  dsimp only [t184197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200501_ok]
  decide +kernel
def t184196 : CertTree := (.conflictDup 6 8 8 10)
theorem t184196_ok : checkTreeNode 12 85 13 [4,1,9,0,3,0,11,7,12,6,2] [] [] t184196 = true := by
  decide +kernel
def t184195 : CertTree := (.branch false t200498 [(3,t200499),(8,t200500)])
theorem t184195_ok : checkTreeNode 12 85 13 [4,1,9,0,3,12,11,7,0,6,2] [] [] t184195 = true := by
  dsimp only [t184195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200498_ok,t200499_ok,t200500_ok]
  decide +kernel
def t184194 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e4483143188),(909,p 0x5cb4a04a4e4483143188),(454,p 0x318c)] [])
theorem t184194_ok : checkTreeNode 12 85 13 [4,1,9,12,3,0,11,7,0,6,2] [] [] t184194 = true := by
  decide +kernel
def t184193 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t184193_ok : checkTreeNode 12 85 13 [4,1,9,0,3,0,11,7,0,6,2] [12] [] t184193 = true := by
  decide +kernel
def t184192 : CertTree := (.conflictDup 4 6 8 10)
theorem t184192_ok : checkTreeNode 12 85 13 [4,1,0,10,3,12,7,11,9,6,2] [] [] t184192 = true := by
  decide +kernel
def t184191 : CertTree := (.conflictDup 0 3 8 11)
theorem t184191_ok : checkTreeNode 12 85 13 [4,1,12,10,3,0,7,11,9,6,2] [] [] t184191 = true := by
  decide +kernel
def t184190 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184190_ok : checkTreeNode 12 85 13 [4,1,0,10,3,0,7,11,9,6,2] [12] [] t184190 = true := by
  decide +kernel
def t184189 : CertTree := (.conflictDup 4 7 7 9)
theorem t184189_ok : checkTreeNode 12 85 13 [4,1,0,10,3,11,7,12,9,6,2] [] [] t184189 = true := by
  decide +kernel
def t184188 : CertTree := (.conflictDup 0 3 8 11)
theorem t184188_ok : checkTreeNode 12 85 13 [4,1,12,10,3,11,7,0,9,6,2] [] [] t184188 = true := by
  decide +kernel
def t184187 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184187_ok : checkTreeNode 12 85 13 [4,1,0,10,3,11,7,0,9,6,2] [12] [] t184187 = true := by
  decide +kernel
def t184186 : CertTree := (.conflictDup 4 7 8 11)
theorem t184186_ok : checkTreeNode 12 85 13 [4,1,0,11,3,10,7,9,12,6,2] [] [] t184186 = true := by
  decide +kernel
def t184185 : CertTree := (.conflictDup 2 5 5 8)
theorem t184185_ok : checkTreeNode 12 85 13 [4,1,12,11,3,10,7,9,0,6,2] [] [] t184185 = true := by
  decide +kernel
def t184184 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184184_ok : checkTreeNode 12 85 13 [4,1,0,11,3,10,7,9,0,6,2] [12] [] t184184 = true := by
  decide +kernel
def t184183 : CertTree := (.conflictDup 5 7 8 11)
theorem t184183_ok : checkTreeNode 12 85 13 [4,1,0,10,3,12,7,9,11,6,2] [] [] t184183 = true := by
  decide +kernel
def t184182 : CertTree := (.conflictDup 0 3 8 10)
theorem t184182_ok : checkTreeNode 12 85 13 [4,1,12,10,3,0,7,9,11,6,2] [] [] t184182 = true := by
  decide +kernel
def t184181 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184181_ok : checkTreeNode 12 85 13 [4,1,0,10,3,0,7,9,11,6,2] [12] [] t184181 = true := by
  decide +kernel
def t184180 : CertTree := (.conflictDup 5 7 8 10)
theorem t184180_ok : checkTreeNode 12 85 13 [4,1,0,10,3,11,7,9,12,6,2] [] [] t184180 = true := by
  decide +kernel
def t184179 : CertTree := (.conflictDup 0 4 5 8)
theorem t184179_ok : checkTreeNode 12 85 13 [4,1,12,10,3,11,7,9,0,6,2] [] [] t184179 = true := by
  decide +kernel
def t184178 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184178_ok : checkTreeNode 12 85 13 [4,1,0,10,3,11,7,9,0,6,2] [12] [] t184178 = true := by
  decide +kernel
def t184177 : CertTree := (.branch false t200495 [(3,t200496),(5,t200497)])
theorem t184177_ok : checkTreeNode 12 85 13 [4,1,10,0,3,0,7,9,12,6,2] [] [] t184177 = true := by
  dsimp only [t184177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200495_ok,t200496_ok,t200497_ok]
  decide +kernel
def t184176 : CertTree := (.conflictDup 0 3 4 6)
theorem t184176_ok : checkTreeNode 12 85 13 [4,1,10,0,3,12,7,9,0,6,2] [] [] t184176 = true := by
  decide +kernel
def t184175 : CertTree := (.conflictDup 0 3 3 5)
theorem t184175_ok : checkTreeNode 12 85 13 [4,1,10,12,3,0,7,9,0,6,2] [] [] t184175 = true := by
  decide +kernel
def t184174 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t184174_ok : checkTreeNode 12 85 13 [4,1,10,0,3,0,7,9,0,6,2] [12] [] t184174 = true := by
  decide +kernel
def t184173 : CertTree := (.branch false t200492 [(2,t200493),(8,t200494)])
theorem t184173_ok : checkTreeNode 12 85 13 [4,1,0,11,3,9,7,10,0,6,2] [] [] t184173 = true := by
  dsimp only [t184173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200492_ok,t200493_ok,t200494_ok]
  decide +kernel
def t184172 : CertTree := (.advance 3 5 t200491)
theorem t184172_ok : checkTreeNode 12 85 13 [4,1,0,10,3,9,7,11,0,6,2] [] [] t184172 = true := by
  dsimp only [t184172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200491_ok]
  decide +kernel
def t184171 : CertTree := (.branch false t200488 [(2,t200489),(8,t200490)])
theorem t184171_ok : checkTreeNode 12 85 13 [4,1,0,9,3,11,7,10,0,6,2] [] [] t184171 = true := by
  dsimp only [t184171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200488_ok,t200489_ok,t200490_ok]
  decide +kernel
def t184170 : CertTree := (.advance 4 6 t200487)
theorem t184170_ok : checkTreeNode 12 85 13 [4,1,0,9,3,10,7,11,0,6,2] [] [] t184170 = true := by
  dsimp only [t184170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200487_ok]
  decide +kernel
def t184169 : CertTree := (.conflictDup 6 8 8 11)
theorem t184169_ok : checkTreeNode 12 85 13 [4,1,9,0,3,0,7,12,11,6,2] [] [] t184169 = true := by
  decide +kernel
def t184168 : CertTree := (.conflictDup 5 7 8 11)
theorem t184168_ok : checkTreeNode 12 85 13 [4,1,9,0,3,12,7,0,11,6,2] [] [] t184168 = true := by
  decide +kernel
def t184167 : CertTree := (.dual 8 [(1,p 0x2e4a0e3c73143188),(1,p 0x1121071e318a)] [])
theorem t184167_ok : checkTreeNode 12 85 13 [4,1,9,12,3,0,7,0,11,6,2] [] [] t184167 = true := by
  decide +kernel
def t184166 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t184166_ok : checkTreeNode 12 85 13 [4,1,9,0,3,0,7,0,11,6,2] [12] [] t184166 = true := by
  decide +kernel
def t184165 : CertTree := (.conflictDup 6 8 8 10)
theorem t184165_ok : checkTreeNode 12 85 13 [4,1,9,0,3,0,7,11,12,6,2] [] [] t184165 = true := by
  decide +kernel
def t184164 : CertTree := (.branch false t200484 [(3,t200485),(8,t200486)])
theorem t184164_ok : checkTreeNode 12 85 13 [4,1,9,0,3,12,7,11,0,6,2] [] [] t184164 = true := by
  dsimp only [t184164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200484_ok,t200485_ok,t200486_ok]
  decide +kernel
def t184163 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e4483143188),(909,p 0x5cb4a04a4e4483143188),(454,p 0x318c)] [])
theorem t184163_ok : checkTreeNode 12 85 13 [4,1,9,12,3,0,7,11,0,6,2] [] [] t184163 = true := by
  decide +kernel
def t184162 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t184162_ok : checkTreeNode 12 85 13 [4,1,9,0,3,0,7,11,0,6,2] [12] [] t184162 = true := by
  decide +kernel
def t154660 : CertTree := (.conflictDup 4 7 7 10)
theorem t154660_ok : checkTreeNode 12 85 12 [4,1,0,0,3,11,9,10,7,6,2] [] [] t154660 = true := by
  decide +kernel
def t154659 : CertTree := (.branch false t184220 [(2,t184221),(5,t184222)])
theorem t154659_ok : checkTreeNode 12 85 12 [4,1,0,11,3,0,9,10,7,6,2] [] [] t154659 = true := by
  dsimp only [t154659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184220_ok,t184221_ok,t184222_ok]
  decide +kernel
def t154658 : CertTree := (.dual 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] [])
theorem t154658_ok : checkTreeNode 12 85 12 [4,1,11,0,3,0,9,10,7,6,2] [] [] t154658 = true := by
  decide +kernel
def t154657 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t154657_ok : checkTreeNode 12 85 12 [4,1,0,0,3,0,9,10,7,6,2] [11] [] t154657 = true := by
  decide +kernel
def t154656 : CertTree := (.advance 3 5 t184219)
theorem t154656_ok : checkTreeNode 12 85 12 [4,1,0,9,3,0,10,11,7,6,2] [] [] t154656 = true := by
  dsimp only [t154656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184219_ok]
  decide +kernel
def t154655 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t154655_ok : checkTreeNode 12 85 12 [4,1,0,9,3,11,10,0,7,6,2] [] [] t154655 = true := by
  decide +kernel
def t154654 : CertTree := (.conflictDup 1 3 3 5)
theorem t154654_ok : checkTreeNode 12 85 12 [4,1,11,9,3,0,10,0,7,6,2] [] [] t154654 = true := by
  decide +kernel
def t154653 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154653_ok : checkTreeNode 12 85 12 [4,1,0,9,3,0,10,0,7,6,2] [11] [] t154653 = true := by
  decide +kernel
def t154652 : CertTree := (.conflictDup 4 7 7 11)
theorem t154652_ok : checkTreeNode 12 85 12 [4,1,0,0,3,10,11,7,9,6,2] [] [] t154652 = true := by
  decide +kernel
def t154651 : CertTree := (.conflictDup 3 6 7 11)
theorem t154651_ok : checkTreeNode 12 85 12 [4,1,0,11,3,10,0,7,9,6,2] [] [] t154651 = true := by
  decide +kernel
def t154650 : CertTree := (.conflictDup 0 3 7 9)
theorem t154650_ok : checkTreeNode 12 85 12 [4,1,11,0,3,10,0,7,9,6,2] [] [] t154650 = true := by
  decide +kernel
def t154649 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t154649_ok : checkTreeNode 12 85 12 [4,1,0,0,3,10,0,7,9,6,2] [11] [] t154649 = true := by
  decide +kernel
def t154648 : CertTree := (.branch false t184216 [(2,t184217),(5,t184218)])
theorem t154648_ok : checkTreeNode 12 85 12 [4,1,0,10,3,0,11,7,9,6,2] [] [] t154648 = true := by
  dsimp only [t154648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184216_ok,t184217_ok,t184218_ok]
  decide +kernel
def t154647 : CertTree := (.conflictDup 3 6 7 11)
theorem t154647_ok : checkTreeNode 12 85 12 [4,1,0,10,3,11,0,7,9,6,2] [] [] t154647 = true := by
  decide +kernel
def t154646 : CertTree := (.conflictDup 2 5 7 11)
theorem t154646_ok : checkTreeNode 12 85 12 [4,1,11,10,3,0,0,7,9,6,2] [] [] t154646 = true := by
  decide +kernel
def t154645 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t154645_ok : checkTreeNode 12 85 12 [4,1,0,10,3,0,0,7,9,6,2] [11] [] t154645 = true := by
  decide +kernel
def t154644 : CertTree := (.conflictDup 5 7 8 11)
theorem t154644_ok : checkTreeNode 12 85 12 [4,1,0,0,3,10,9,7,11,6,2] [] [] t154644 = true := by
  decide +kernel
def t154643 : CertTree := (.branch false t184213 [(2,t184214),(8,t184215)])
theorem t154643_ok : checkTreeNode 12 85 12 [4,1,0,11,3,10,9,7,0,6,2] [] [] t154643 = true := by
  dsimp only [t154643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184213_ok,t184214_ok,t184215_ok]
  decide +kernel
def t154642 : CertTree := (.conflictDup 0 3 6 8)
theorem t154642_ok : checkTreeNode 12 85 12 [4,1,11,0,3,10,9,7,0,6,2] [] [] t154642 = true := by
  decide +kernel
def t154641 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154641_ok : checkTreeNode 12 85 12 [4,1,0,0,3,10,9,7,0,6,2] [11] [] t154641 = true := by
  decide +kernel
def t154640 : CertTree := (.branch false t184210 [(2,t184211),(5,t184212)])
theorem t154640_ok : checkTreeNode 12 85 12 [4,1,0,10,3,0,9,7,11,6,2] [] [] t154640 = true := by
  dsimp only [t154640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184210_ok,t184211_ok,t184212_ok]
  decide +kernel
def t154639 : CertTree := (.branch false t184207 [(2,t184208),(8,t184209)])
theorem t154639_ok : checkTreeNode 12 85 12 [4,1,0,10,3,11,9,7,0,6,2] [] [] t154639 = true := by
  dsimp only [t154639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184207_ok,t184208_ok,t184209_ok]
  decide +kernel
def t154638 : CertTree := (.conflictDup 0 3 6 8)
theorem t154638_ok : checkTreeNode 12 85 12 [4,1,11,10,3,0,9,7,0,6,2] [] [] t154638 = true := by
  decide +kernel
def t154637 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t154637_ok : checkTreeNode 12 85 12 [4,1,0,10,3,0,9,7,0,6,2] [11] [] t154637 = true := by
  decide +kernel
def t154636 : CertTree := (.branch false t184203 [(3,t184204),(5,t184205),(8,t184206)])
theorem t154636_ok : checkTreeNode 12 85 12 [4,1,10,0,3,0,9,7,0,6,2] [] [] t154636 = true := by
  dsimp only [t154636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184203_ok,t184204_ok,t184205_ok,t184206_ok]
  decide +kernel
def t154635 : CertTree := (.conflictDup 6 8 8 11)
theorem t154635_ok : checkTreeNode 12 85 12 [4,1,0,0,3,9,11,7,10,6,2] [] [] t154635 = true := by
  decide +kernel
def t154634 : CertTree := (.conflictDup 3 6 7 10)
theorem t154634_ok : checkTreeNode 12 85 12 [4,1,0,11,3,9,0,7,10,6,2] [] [] t154634 = true := by
  decide +kernel
def t154633 : CertTree := (.conflictDup 0 3 8 10)
theorem t154633_ok : checkTreeNode 12 85 12 [4,1,11,0,3,9,0,7,10,6,2] [] [] t154633 = true := by
  decide +kernel
def t154632 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t154632_ok : checkTreeNode 12 85 12 [4,1,0,0,3,9,0,7,10,6,2] [11] [] t154632 = true := by
  decide +kernel
def t154631 : CertTree := (.conflictDup 5 7 8 11)
theorem t154631_ok : checkTreeNode 12 85 12 [4,1,0,0,3,9,10,7,11,6,2] [] [] t154631 = true := by
  decide +kernel
def t154630 : CertTree := (.advance 4 6 t184202)
theorem t154630_ok : checkTreeNode 12 85 12 [4,1,0,11,3,9,10,7,0,6,2] [] [] t154630 = true := by
  dsimp only [t154630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184202_ok]
  decide +kernel
def t154629 : CertTree := (.conflictDup 1 3 4 6)
theorem t154629_ok : checkTreeNode 12 85 12 [4,1,11,0,3,9,10,7,0,6,2] [] [] t154629 = true := by
  decide +kernel
def t154628 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154628_ok : checkTreeNode 12 85 12 [4,1,0,0,3,9,10,7,0,6,2] [11] [] t154628 = true := by
  decide +kernel
def t154627 : CertTree := (.advance 4 6 t184201)
theorem t154627_ok : checkTreeNode 12 85 12 [4,1,0,10,3,9,0,7,11,6,2] [] [] t154627 = true := by
  dsimp only [t154627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184201_ok]
  decide +kernel
def t154626 : CertTree := (.advance 4 6 t184200)
theorem t154626_ok : checkTreeNode 12 85 12 [4,1,0,10,3,9,11,7,0,6,2] [] [] t154626 = true := by
  dsimp only [t154626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184200_ok]
  decide +kernel
def t154625 : CertTree := (.conflictDup 1 3 4 6)
theorem t154625_ok : checkTreeNode 12 85 12 [4,1,11,10,3,9,0,7,0,6,2] [] [] t154625 = true := by
  decide +kernel
def t154624 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154624_ok : checkTreeNode 12 85 12 [4,1,0,10,3,9,0,7,0,6,2] [11] [] t154624 = true := by
  decide +kernel
def t154623 : CertTree := (.conflictDup 6 8 8 11)
theorem t154623_ok : checkTreeNode 12 85 12 [4,1,0,9,3,0,11,7,10,6,2] [] [] t154623 = true := by
  decide +kernel
def t154622 : CertTree := (.conflictDup 3 6 7 10)
theorem t154622_ok : checkTreeNode 12 85 12 [4,1,0,9,3,11,0,7,10,6,2] [] [] t154622 = true := by
  decide +kernel
def t154621 : CertTree := (.conflictDup 0 3 8 10)
theorem t154621_ok : checkTreeNode 12 85 12 [4,1,11,9,3,0,0,7,10,6,2] [] [] t154621 = true := by
  decide +kernel
def t154620 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t154620_ok : checkTreeNode 12 85 12 [4,1,0,9,3,0,0,7,10,6,2] [11] [] t154620 = true := by
  decide +kernel
def t154619 : CertTree := (.conflictDup 6 8 8 10)
theorem t154619_ok : checkTreeNode 12 85 12 [4,1,0,9,3,0,10,7,11,6,2] [] [] t154619 = true := by
  decide +kernel
def t154618 : CertTree := (.advance 3 5 t184199)
theorem t154618_ok : checkTreeNode 12 85 12 [4,1,0,9,3,11,10,7,0,6,2] [] [] t154618 = true := by
  dsimp only [t154618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184199_ok]
  decide +kernel
def t154617 : CertTree := (.conflictDup 1 3 3 5)
theorem t154617_ok : checkTreeNode 12 85 12 [4,1,11,9,3,0,10,7,0,6,2] [] [] t154617 = true := by
  decide +kernel
def t154616 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t154616_ok : checkTreeNode 12 85 12 [4,1,0,9,3,0,10,7,0,6,2] [11] [] t154616 = true := by
  decide +kernel
def t154615 : CertTree := (.advance 3 5 t184198)
theorem t154615_ok : checkTreeNode 12 85 12 [4,1,0,9,3,10,0,7,11,6,2] [] [] t154615 = true := by
  dsimp only [t154615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184198_ok]
  decide +kernel
def t154614 : CertTree := (.advance 3 5 t184197)
theorem t154614_ok : checkTreeNode 12 85 12 [4,1,0,9,3,10,11,7,0,6,2] [] [] t154614 = true := by
  dsimp only [t154614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184197_ok]
  decide +kernel
def t154613 : CertTree := (.conflictDup 1 3 3 5)
theorem t154613_ok : checkTreeNode 12 85 12 [4,1,11,9,3,10,0,7,0,6,2] [] [] t154613 = true := by
  decide +kernel
def t154612 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154612_ok : checkTreeNode 12 85 12 [4,1,0,9,3,10,0,7,0,6,2] [11] [] t154612 = true := by
  decide +kernel
def t154611 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t154611_ok : checkTreeNode 12 85 12 [4,1,9,0,3,0,0,7,11,6,2] [] [] t154611 = true := by
  decide +kernel
def t154610 : CertTree := (.branch false t184193 [(3,t184194),(5,t184195),(8,t184196)])
theorem t154610_ok : checkTreeNode 12 85 12 [4,1,9,0,3,0,11,7,0,6,2] [] [] t154610 = true := by
  dsimp only [t154610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184193_ok,t184194_ok,t184195_ok,t184196_ok]
  decide +kernel
def t154609 : CertTree := (.conflictDup 0 3 4 6)
theorem t154609_ok : checkTreeNode 12 85 12 [4,1,9,0,3,11,0,7,0,6,2] [] [] t154609 = true := by
  decide +kernel
def t154608 : CertTree := (.conflictDup 0 3 3 5)
theorem t154608_ok : checkTreeNode 12 85 12 [4,1,9,11,3,0,0,7,0,6,2] [] [] t154608 = true := by
  decide +kernel
def t154607 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t154607_ok : checkTreeNode 12 85 12 [4,1,9,0,3,0,0,7,0,6,2] [11] [] t154607 = true := by
  decide +kernel
def t154606 : CertTree := (.branch false t184190 [(2,t184191),(5,t184192)])
theorem t154606_ok : checkTreeNode 12 85 12 [4,1,0,10,3,0,7,11,9,6,2] [] [] t154606 = true := by
  dsimp only [t154606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184190_ok,t184191_ok,t184192_ok]
  decide +kernel
def t154605 : CertTree := (.branch false t184187 [(2,t184188),(7,t184189)])
theorem t154605_ok : checkTreeNode 12 85 12 [4,1,0,10,3,11,7,0,9,6,2] [] [] t154605 = true := by
  dsimp only [t154605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184187_ok,t184188_ok,t184189_ok]
  decide +kernel
def t154604 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t154604_ok : checkTreeNode 12 85 12 [4,1,11,10,3,0,7,0,9,6,2] [] [] t154604 = true := by
  decide +kernel
def t154603 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154603_ok : checkTreeNode 12 85 12 [4,1,0,10,3,0,7,0,9,6,2] [11] [] t154603 = true := by
  decide +kernel
def t154602 : CertTree := (.conflictDup 5 7 8 10)
theorem t154602_ok : checkTreeNode 12 85 12 [4,1,0,0,3,10,7,9,11,6,2] [] [] t154602 = true := by
  decide +kernel
def t154601 : CertTree := (.branch false t184184 [(2,t184185),(8,t184186)])
theorem t154601_ok : checkTreeNode 12 85 12 [4,1,0,11,3,10,7,9,0,6,2] [] [] t154601 = true := by
  dsimp only [t154601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184184_ok,t184185_ok,t184186_ok]
  decide +kernel
def t154600 : CertTree := (.conflictDup 0 3 6 8)
theorem t154600_ok : checkTreeNode 12 85 12 [4,1,11,0,3,10,7,9,0,6,2] [] [] t154600 = true := by
  decide +kernel
def t154599 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154599_ok : checkTreeNode 12 85 12 [4,1,0,0,3,10,7,9,0,6,2] [11] [] t154599 = true := by
  decide +kernel
def t154598 : CertTree := (.branch false t184181 [(2,t184182),(5,t184183)])
theorem t154598_ok : checkTreeNode 12 85 12 [4,1,0,10,3,0,7,9,11,6,2] [] [] t154598 = true := by
  dsimp only [t154598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184181_ok,t184182_ok,t184183_ok]
  decide +kernel
def t154597 : CertTree := (.branch false t184178 [(2,t184179),(8,t184180)])
theorem t154597_ok : checkTreeNode 12 85 12 [4,1,0,10,3,11,7,9,0,6,2] [] [] t154597 = true := by
  dsimp only [t154597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184178_ok,t184179_ok,t184180_ok]
  decide +kernel
def t154596 : CertTree := (.conflictDup 0 3 6 8)
theorem t154596_ok : checkTreeNode 12 85 12 [4,1,11,10,3,0,7,9,0,6,2] [] [] t154596 = true := by
  decide +kernel
def t154595 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t154595_ok : checkTreeNode 12 85 12 [4,1,0,10,3,0,7,9,0,6,2] [11] [] t154595 = true := by
  decide +kernel
def t154594 : CertTree := (.branch false t184174 [(3,t184175),(5,t184176),(8,t184177)])
theorem t154594_ok : checkTreeNode 12 85 12 [4,1,10,0,3,0,7,9,0,6,2] [] [] t154594 = true := by
  dsimp only [t154594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184174_ok,t184175_ok,t184176_ok,t184177_ok]
  decide +kernel
def t154593 : CertTree := (.conflictDup 4 7 8 11)
theorem t154593_ok : checkTreeNode 12 85 12 [4,1,0,0,3,9,7,10,11,6,2] [] [] t154593 = true := by
  decide +kernel
def t154592 : CertTree := (.advance 4 6 t184173)
theorem t154592_ok : checkTreeNode 12 85 12 [4,1,0,11,3,9,7,10,0,6,2] [] [] t154592 = true := by
  dsimp only [t154592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184173_ok]
  decide +kernel
def t154591 : CertTree := (.conflictDup 0 3 5 7)
theorem t154591_ok : checkTreeNode 12 85 12 [4,1,11,0,3,9,7,10,0,6,2] [] [] t154591 = true := by
  decide +kernel
def t154590 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154590_ok : checkTreeNode 12 85 12 [4,1,0,0,3,9,7,10,0,6,2] [11] [] t154590 = true := by
  decide +kernel
def t154589 : CertTree := (.conflictDup 4 7 8 11)
theorem t154589_ok : checkTreeNode 12 85 12 [4,1,0,10,3,9,7,0,11,6,2] [] [] t154589 = true := by
  decide +kernel
def t154588 : CertTree := (.advance 4 6 t184172)
theorem t154588_ok : checkTreeNode 12 85 12 [4,1,0,10,3,9,7,11,0,6,2] [] [] t154588 = true := by
  dsimp only [t154588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184172_ok]
  decide +kernel
def t154587 : CertTree := (.conflictDup 0 3 5 7)
theorem t154587_ok : checkTreeNode 12 85 12 [4,1,11,10,3,9,7,0,0,6,2] [] [] t154587 = true := by
  decide +kernel
def t154586 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t154586_ok : checkTreeNode 12 85 12 [4,1,0,10,3,9,7,0,0,6,2] [11] [] t154586 = true := by
  decide +kernel
def t154585 : CertTree := (.conflictDup 6 8 8 11)
theorem t154585_ok : checkTreeNode 12 85 12 [4,1,0,9,3,0,7,11,10,6,2] [] [] t154585 = true := by
  decide +kernel
def t154584 : CertTree := (.conflictDup 5 7 8 11)
theorem t154584_ok : checkTreeNode 12 85 12 [4,1,0,9,3,11,7,0,10,6,2] [] [] t154584 = true := by
  decide +kernel
def t154583 : CertTree := (.conflictDup 0 3 8 10)
theorem t154583_ok : checkTreeNode 12 85 12 [4,1,11,9,3,0,7,0,10,6,2] [] [] t154583 = true := by
  decide +kernel
def t154582 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154582_ok : checkTreeNode 12 85 12 [4,1,0,9,3,0,7,0,10,6,2] [11] [] t154582 = true := by
  decide +kernel
def t154581 : CertTree := (.conflictDup 6 8 8 10)
theorem t154581_ok : checkTreeNode 12 85 12 [4,1,0,9,3,0,7,10,11,6,2] [] [] t154581 = true := by
  decide +kernel
def t154580 : CertTree := (.advance 3 5 t184171)
theorem t154580_ok : checkTreeNode 12 85 12 [4,1,0,9,3,11,7,10,0,6,2] [] [] t154580 = true := by
  dsimp only [t154580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184171_ok]
  decide +kernel
def t154579 : CertTree := (.conflictDup 1 3 3 5)
theorem t154579_ok : checkTreeNode 12 85 12 [4,1,11,9,3,0,7,10,0,6,2] [] [] t154579 = true := by
  decide +kernel
def t154578 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t154578_ok : checkTreeNode 12 85 12 [4,1,0,9,3,0,7,10,0,6,2] [11] [] t154578 = true := by
  decide +kernel
def t154577 : CertTree := (.conflictDup 5 7 8 10)
theorem t154577_ok : checkTreeNode 12 85 12 [4,1,0,9,3,10,7,0,11,6,2] [] [] t154577 = true := by
  decide +kernel
def t154576 : CertTree := (.advance 3 5 t184170)
theorem t154576_ok : checkTreeNode 12 85 12 [4,1,0,9,3,10,7,11,0,6,2] [] [] t154576 = true := by
  dsimp only [t154576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184170_ok]
  decide +kernel
def t154575 : CertTree := (.conflictDup 2 4 4 7)
theorem t154575_ok : checkTreeNode 12 85 12 [4,1,11,9,3,10,7,0,0,6,2] [] [] t154575 = true := by
  decide +kernel
def t154574 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t154574_ok : checkTreeNode 12 85 12 [4,1,0,9,3,10,7,0,0,6,2] [11] [] t154574 = true := by
  decide +kernel
def t154573 : CertTree := (.branch false t184166 [(3,t184167),(5,t184168),(7,t184169)])
theorem t154573_ok : checkTreeNode 12 85 12 [4,1,9,0,3,0,7,0,11,6,2] [] [] t154573 = true := by
  dsimp only [t154573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184166_ok,t184167_ok,t184168_ok,t184169_ok]
  decide +kernel
def t154572 : CertTree := (.branch false t184162 [(3,t184163),(5,t184164),(8,t184165)])
theorem t154572_ok : checkTreeNode 12 85 12 [4,1,9,0,3,0,7,11,0,6,2] [] [] t154572 = true := by
  dsimp only [t154572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184162_ok,t184163_ok,t184164_ok,t184165_ok]
  decide +kernel
def t154571 : CertTree := (.conflictDup 0 3 4 6)
theorem t154571_ok : checkTreeNode 12 85 12 [4,1,9,0,3,11,7,0,0,6,2] [] [] t154571 = true := by
  decide +kernel
def t154570 : CertTree := (.conflictDup 0 3 3 5)
theorem t154570_ok : checkTreeNode 12 85 12 [4,1,9,11,3,0,7,0,0,6,2] [] [] t154570 = true := by
  decide +kernel
def t154569 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t154569_ok : checkTreeNode 12 85 12 [4,1,9,0,3,0,7,0,0,6,2] [11] [] t154569 = true := by
  decide +kernel
def t114689 : CertTree := (.branch false t154657 [(2,t154658),(3,t154659),(5,t154660)])
theorem t114689_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,9,10,7,6,2] [] [] t114689 = true := by
  dsimp only [t114689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154657_ok,t154658_ok,t154659_ok,t154660_ok]
  decide +kernel
def t114688 : CertTree := (.conflictDup 4 6 8 10)
theorem t114688_ok : checkTreeNode 12 85 11 [4,1,0,0,3,10,9,0,7,6,2] [] [] t114688 = true := by
  decide +kernel
def t114687 : CertTree := (.conflictDup 3 5 8 10)
theorem t114687_ok : checkTreeNode 12 85 11 [4,1,0,10,3,0,9,0,7,6,2] [] [] t114687 = true := by
  decide +kernel
def t114686 : CertTree := (.conflictDup 0 3 8 11)
theorem t114686_ok : checkTreeNode 12 85 11 [4,1,10,0,3,0,9,0,7,6,2] [] [] t114686 = true := by
  decide +kernel
def t114685 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t114685_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,9,0,7,6,2] [10] [] t114685 = true := by
  decide +kernel
def t114684 : CertTree := (.dual 2 [(1,p 0x3cd18c50e18c4)] [])
theorem t114684_ok : checkTreeNode 12 85 11 [4,1,0,9,3,0,0,10,7,6,2] [] [] t114684 = true := by
  decide +kernel
def t114683 : CertTree := (.branch false t154653 [(2,t154654),(5,t154655),(7,t154656)])
theorem t114683_ok : checkTreeNode 12 85 11 [4,1,0,9,3,0,10,0,7,6,2] [] [] t114683 = true := by
  dsimp only [t114683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154653_ok,t154654_ok,t154655_ok,t154656_ok]
  decide +kernel
def t114682 : CertTree := (.conflictDup 4 6 8 10)
theorem t114682_ok : checkTreeNode 12 85 11 [4,1,0,9,3,10,0,0,7,6,2] [] [] t114682 = true := by
  decide +kernel
def t114681 : CertTree := (.conflictDup 0 3 8 11)
theorem t114681_ok : checkTreeNode 12 85 11 [4,1,10,9,3,0,0,0,7,6,2] [] [] t114681 = true := by
  decide +kernel
def t114680 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t114680_ok : checkTreeNode 12 85 11 [4,1,0,9,3,0,0,0,7,6,2] [10] [] t114680 = true := by
  decide +kernel
def t114679 : CertTree := (.conflictDup 6 8 8 11)
theorem t114679_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,10,7,9,6,2] [] [] t114679 = true := by
  decide +kernel
def t114678 : CertTree := (.branch false t154649 [(2,t154650),(3,t154651),(6,t154652)])
theorem t114678_ok : checkTreeNode 12 85 11 [4,1,0,0,3,10,0,7,9,6,2] [] [] t114678 = true := by
  dsimp only [t114678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154649_ok,t154650_ok,t154651_ok,t154652_ok]
  decide +kernel
def t114677 : CertTree := (.branch false t154645 [(2,t154646),(5,t154647),(6,t154648)])
theorem t114677_ok : checkTreeNode 12 85 11 [4,1,0,10,3,0,0,7,9,6,2] [] [] t114677 = true := by
  dsimp only [t114677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154645_ok,t154646_ok,t154647_ok,t154648_ok]
  decide +kernel
def t114676 : CertTree := (.conflictDup 0 3 8 10)
theorem t114676_ok : checkTreeNode 12 85 11 [4,1,10,0,3,0,0,7,9,6,2] [] [] t114676 = true := by
  decide +kernel
def t114675 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t114675_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,0,7,9,6,2] [10] [] t114675 = true := by
  decide +kernel
def t114674 : CertTree := (.conflictDup 6 8 8 10)
theorem t114674_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,9,7,10,6,2] [] [] t114674 = true := by
  decide +kernel
def t114673 : CertTree := (.branch false t154641 [(2,t154642),(3,t154643),(8,t154644)])
theorem t114673_ok : checkTreeNode 12 85 11 [4,1,0,0,3,10,9,7,0,6,2] [] [] t114673 = true := by
  dsimp only [t114673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154641_ok,t154642_ok,t154643_ok,t154644_ok]
  decide +kernel
def t114672 : CertTree := (.branch false t154637 [(2,t154638),(5,t154639),(8,t154640)])
theorem t114672_ok : checkTreeNode 12 85 11 [4,1,0,10,3,0,9,7,0,6,2] [] [] t114672 = true := by
  dsimp only [t114672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154637_ok,t154638_ok,t154639_ok,t154640_ok]
  decide +kernel
def t114671 : CertTree := (.advance 1 3 t154636)
theorem t114671_ok : checkTreeNode 12 85 11 [4,1,10,0,3,0,9,7,0,6,2] [] [] t114671 = true := by
  dsimp only [t114671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154636_ok]
  decide +kernel
def t114670 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t114670_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,9,7,0,6,2] [10] [] t114670 = true := by
  decide +kernel
def t114669 : CertTree := (.branch false t154632 [(2,t154633),(3,t154634),(6,t154635)])
theorem t114669_ok : checkTreeNode 12 85 11 [4,1,0,0,3,9,0,7,10,6,2] [] [] t114669 = true := by
  dsimp only [t114669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154632_ok,t154633_ok,t154634_ok,t154635_ok]
  decide +kernel
def t114668 : CertTree := (.branch false t154628 [(2,t154629),(3,t154630),(8,t154631)])
theorem t114668_ok : checkTreeNode 12 85 11 [4,1,0,0,3,9,10,7,0,6,2] [] [] t114668 = true := by
  dsimp only [t114668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154628_ok,t154629_ok,t154630_ok,t154631_ok]
  decide +kernel
def t114667 : CertTree := (.branch false t154624 [(2,t154625),(6,t154626),(8,t154627)])
theorem t114667_ok : checkTreeNode 12 85 11 [4,1,0,10,3,9,0,7,0,6,2] [] [] t114667 = true := by
  dsimp only [t114667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154624_ok,t154625_ok,t154626_ok,t154627_ok]
  decide +kernel
def t114666 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t114666_ok : checkTreeNode 12 85 11 [4,1,10,0,3,9,0,7,0,6,2] [] [] t114666 = true := by
  decide +kernel
def t114665 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t114665_ok : checkTreeNode 12 85 11 [4,1,0,0,3,9,0,7,0,6,2] [10] [] t114665 = true := by
  decide +kernel
def t114664 : CertTree := (.branch false t154620 [(2,t154621),(5,t154622),(6,t154623)])
theorem t114664_ok : checkTreeNode 12 85 11 [4,1,0,9,3,0,0,7,10,6,2] [] [] t114664 = true := by
  dsimp only [t114664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154620_ok,t154621_ok,t154622_ok,t154623_ok]
  decide +kernel
def t114663 : CertTree := (.branch false t154616 [(2,t154617),(5,t154618),(8,t154619)])
theorem t114663_ok : checkTreeNode 12 85 11 [4,1,0,9,3,0,10,7,0,6,2] [] [] t114663 = true := by
  dsimp only [t114663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154616_ok,t154617_ok,t154618_ok,t154619_ok]
  decide +kernel
def t114662 : CertTree := (.branch false t154612 [(2,t154613),(6,t154614),(8,t154615)])
theorem t114662_ok : checkTreeNode 12 85 11 [4,1,0,9,3,10,0,7,0,6,2] [] [] t114662 = true := by
  dsimp only [t114662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154612_ok,t154613_ok,t154614_ok,t154615_ok]
  decide +kernel
def t114661 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t114661_ok : checkTreeNode 12 85 11 [4,1,10,9,3,0,0,7,0,6,2] [] [] t114661 = true := by
  decide +kernel
def t114660 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t114660_ok : checkTreeNode 12 85 11 [4,1,0,9,3,0,0,7,0,6,2] [10] [] t114660 = true := by
  decide +kernel
def t114659 : CertTree := (.branch false t154607 [(3,t154608),(5,t154609),(6,t154610),(8,t154611)])
theorem t114659_ok : checkTreeNode 12 85 11 [4,1,9,0,3,0,0,7,0,6,2] [] [] t114659 = true := by
  dsimp only [t114659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154607_ok,t154608_ok,t154609_ok,t154610_ok,t154611_ok]
  decide +kernel
def t114658 : CertTree := (.conflictDup 6 8 8 11)
theorem t114658_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,7,10,9,6,2] [] [] t114658 = true := by
  decide +kernel
def t114657 : CertTree := (.conflictDup 5 7 8 11)
theorem t114657_ok : checkTreeNode 12 85 11 [4,1,0,0,3,10,7,0,9,6,2] [] [] t114657 = true := by
  decide +kernel
def t114656 : CertTree := (.branch false t154603 [(2,t154604),(5,t154605),(7,t154606)])
theorem t114656_ok : checkTreeNode 12 85 11 [4,1,0,10,3,0,7,0,9,6,2] [] [] t114656 = true := by
  dsimp only [t114656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154603_ok,t154604_ok,t154605_ok,t154606_ok]
  decide +kernel
def t114655 : CertTree := (.conflictDup 0 3 8 10)
theorem t114655_ok : checkTreeNode 12 85 11 [4,1,10,0,3,0,7,0,9,6,2] [] [] t114655 = true := by
  decide +kernel
def t114654 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t114654_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,7,0,9,6,2] [10] [] t114654 = true := by
  decide +kernel
def t114653 : CertTree := (.conflictDup 6 8 8 10)
theorem t114653_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,7,9,10,6,2] [] [] t114653 = true := by
  decide +kernel
def t114652 : CertTree := (.branch false t154599 [(2,t154600),(3,t154601),(8,t154602)])
theorem t114652_ok : checkTreeNode 12 85 11 [4,1,0,0,3,10,7,9,0,6,2] [] [] t114652 = true := by
  dsimp only [t114652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154599_ok,t154600_ok,t154601_ok,t154602_ok]
  decide +kernel
def t114651 : CertTree := (.branch false t154595 [(2,t154596),(5,t154597),(8,t154598)])
theorem t114651_ok : checkTreeNode 12 85 11 [4,1,0,10,3,0,7,9,0,6,2] [] [] t114651 = true := by
  dsimp only [t114651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154595_ok,t154596_ok,t154597_ok,t154598_ok]
  decide +kernel
def t114650 : CertTree := (.advance 1 3 t154594)
theorem t114650_ok : checkTreeNode 12 85 11 [4,1,10,0,3,0,7,9,0,6,2] [] [] t114650 = true := by
  dsimp only [t114650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154594_ok]
  decide +kernel
def t114649 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t114649_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,7,9,0,6,2] [10] [] t114649 = true := by
  decide +kernel
def t114648 : CertTree := (.conflictDup 5 7 8 10)
theorem t114648_ok : checkTreeNode 12 85 11 [4,1,0,0,3,9,7,0,10,6,2] [] [] t114648 = true := by
  decide +kernel
def t114647 : CertTree := (.branch false t154590 [(2,t154591),(3,t154592),(8,t154593)])
theorem t114647_ok : checkTreeNode 12 85 11 [4,1,0,0,3,9,7,10,0,6,2] [] [] t114647 = true := by
  dsimp only [t114647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154590_ok,t154591_ok,t154592_ok,t154593_ok]
  decide +kernel
def t114646 : CertTree := (.branch false t154586 [(2,t154587),(7,t154588),(8,t154589)])
theorem t114646_ok : checkTreeNode 12 85 11 [4,1,0,10,3,9,7,0,0,6,2] [] [] t114646 = true := by
  dsimp only [t114646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154586_ok,t154587_ok,t154588_ok,t154589_ok]
  decide +kernel
def t114645 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t114645_ok : checkTreeNode 12 85 11 [4,1,10,0,3,9,7,0,0,6,2] [] [] t114645 = true := by
  decide +kernel
def t114644 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t114644_ok : checkTreeNode 12 85 11 [4,1,0,0,3,9,7,0,0,6,2] [10] [] t114644 = true := by
  decide +kernel
def t114643 : CertTree := (.branch false t154582 [(2,t154583),(5,t154584),(7,t154585)])
theorem t114643_ok : checkTreeNode 12 85 11 [4,1,0,9,3,0,7,0,10,6,2] [] [] t114643 = true := by
  dsimp only [t114643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154582_ok,t154583_ok,t154584_ok,t154585_ok]
  decide +kernel
def t114642 : CertTree := (.branch false t154578 [(2,t154579),(5,t154580),(8,t154581)])
theorem t114642_ok : checkTreeNode 12 85 11 [4,1,0,9,3,0,7,10,0,6,2] [] [] t114642 = true := by
  dsimp only [t114642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154578_ok,t154579_ok,t154580_ok,t154581_ok]
  decide +kernel
def t114641 : CertTree := (.branch false t154574 [(2,t154575),(7,t154576),(8,t154577)])
theorem t114641_ok : checkTreeNode 12 85 11 [4,1,0,9,3,10,7,0,0,6,2] [] [] t114641 = true := by
  dsimp only [t114641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154574_ok,t154575_ok,t154576_ok,t154577_ok]
  decide +kernel
def t114640 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t114640_ok : checkTreeNode 12 85 11 [4,1,10,9,3,0,7,0,0,6,2] [] [] t114640 = true := by
  decide +kernel
def t114639 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t114639_ok : checkTreeNode 12 85 11 [4,1,0,9,3,0,7,0,0,6,2] [10] [] t114639 = true := by
  decide +kernel
def t114638 : CertTree := (.branch false t154569 [(3,t154570),(5,t154571),(7,t154572),(8,t154573)])
theorem t114638_ok : checkTreeNode 12 85 11 [4,1,9,0,3,0,7,0,0,6,2] [] [] t114638 = true := by
  dsimp only [t114638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154569_ok,t154570_ok,t154571_ok,t154572_ok,t154573_ok]
  decide +kernel
def t75494 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t75494_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,0,9,7,6,2] [] [] t75494 = true := by
  decide +kernel
def t75493 : CertTree := (.branch false t114685 [(2,t114686),(3,t114687),(5,t114688),(7,t114689)])
theorem t75493_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,9,0,7,6,2] [] [] t75493 = true := by
  dsimp only [t75493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114685_ok,t114686_ok,t114687_ok,t114688_ok,t114689_ok]
  decide +kernel
def t75492 : CertTree := (.dual 2 [(1,p 0x133c739858e18c4)] [])
theorem t75492_ok : checkTreeNode 12 85 10 [4,1,0,0,3,9,0,0,7,6,2] [] [] t75492 = true := by
  decide +kernel
def t75491 : CertTree := (.branch false t114680 [(2,t114681),(5,t114682),(6,t114683),(7,t114684)])
theorem t75491_ok : checkTreeNode 12 85 10 [4,1,0,9,3,0,0,0,7,6,2] [] [] t75491 = true := by
  dsimp only [t75491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114680_ok,t114681_ok,t114682_ok,t114683_ok,t114684_ok]
  decide +kernel
def t75490 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t75490_ok : checkTreeNode 12 85 10 [4,1,9,0,3,0,0,0,7,6,2] [] [] t75490 = true := by
  decide +kernel
def t75489 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t75489_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,0,0,7,6,2] [9] [] t75489 = true := by
  decide +kernel
def t75488 : CertTree := (.branch false t114675 [(2,t114676),(3,t114677),(5,t114678),(6,t114679)])
theorem t75488_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,0,7,9,6,2] [] [] t75488 = true := by
  dsimp only [t75488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114675_ok,t114676_ok,t114677_ok,t114678_ok,t114679_ok]
  decide +kernel
def t75487 : CertTree := (.branch false t114670 [(2,t114671),(3,t114672),(5,t114673),(8,t114674)])
theorem t75487_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,9,7,0,6,2] [] [] t75487 = true := by
  dsimp only [t75487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114670_ok,t114671_ok,t114672_ok,t114673_ok,t114674_ok]
  decide +kernel
def t75486 : CertTree := (.branch false t114665 [(2,t114666),(3,t114667),(6,t114668),(8,t114669)])
theorem t75486_ok : checkTreeNode 12 85 10 [4,1,0,0,3,9,0,7,0,6,2] [] [] t75486 = true := by
  dsimp only [t75486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114665_ok,t114666_ok,t114667_ok,t114668_ok,t114669_ok]
  decide +kernel
def t75485 : CertTree := (.branch false t114660 [(2,t114661),(5,t114662),(6,t114663),(8,t114664)])
theorem t75485_ok : checkTreeNode 12 85 10 [4,1,0,9,3,0,0,7,0,6,2] [] [] t75485 = true := by
  dsimp only [t75485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114660_ok,t114661_ok,t114662_ok,t114663_ok,t114664_ok]
  decide +kernel
def t75484 : CertTree := (.advance 1 3 t114659)
theorem t75484_ok : checkTreeNode 12 85 10 [4,1,9,0,3,0,0,7,0,6,2] [] [] t75484 = true := by
  dsimp only [t75484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114659_ok]
  decide +kernel
def t75483 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t75483_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,0,7,0,6,2] [9] [] t75483 = true := by
  decide +kernel
def t75482 : CertTree := (.branch false t114654 [(2,t114655),(3,t114656),(5,t114657),(7,t114658)])
theorem t75482_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,7,0,9,6,2] [] [] t75482 = true := by
  dsimp only [t75482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114654_ok,t114655_ok,t114656_ok,t114657_ok,t114658_ok]
  decide +kernel
def t75481 : CertTree := (.branch false t114649 [(2,t114650),(3,t114651),(5,t114652),(8,t114653)])
theorem t75481_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,7,9,0,6,2] [] [] t75481 = true := by
  dsimp only [t75481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114649_ok,t114650_ok,t114651_ok,t114652_ok,t114653_ok]
  decide +kernel
def t75480 : CertTree := (.branch false t114644 [(2,t114645),(3,t114646),(7,t114647),(8,t114648)])
theorem t75480_ok : checkTreeNode 12 85 10 [4,1,0,0,3,9,7,0,0,6,2] [] [] t75480 = true := by
  dsimp only [t75480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114644_ok,t114645_ok,t114646_ok,t114647_ok,t114648_ok]
  decide +kernel
def t75479 : CertTree := (.branch false t114639 [(2,t114640),(5,t114641),(7,t114642),(8,t114643)])
theorem t75479_ok : checkTreeNode 12 85 10 [4,1,0,9,3,0,7,0,0,6,2] [] [] t75479 = true := by
  dsimp only [t75479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114639_ok,t114640_ok,t114641_ok,t114642_ok,t114643_ok]
  decide +kernel
def t75478 : CertTree := (.advance 1 3 t114638)
theorem t75478_ok : checkTreeNode 12 85 10 [4,1,9,0,3,0,7,0,0,6,2] [] [] t75478 = true := by
  dsimp only [t75478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114638_ok]
  decide +kernel
def t75477 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t75477_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,7,0,0,6,2] [9] [] t75477 = true := by
  decide +kernel
def t40618 : CertTree := (.branch false t75489 [(2,t75490),(3,t75491),(5,t75492),(6,t75493),(7,t75494)])
theorem t40618_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,0,0,7,6,2] [] [] t40618 = true := by
  dsimp only [t40618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75489_ok,t75490_ok,t75491_ok,t75492_ok,t75493_ok,t75494_ok]
  decide +kernel
def t40617 : CertTree := (.branch false t75483 [(2,t75484),(3,t75485),(5,t75486),(6,t75487),(8,t75488)])
theorem t40617_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,0,7,0,6,2] [] [] t40617 = true := by
  dsimp only [t40617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75483_ok,t75484_ok,t75485_ok,t75486_ok,t75487_ok,t75488_ok]
  decide +kernel
def t40616 : CertTree := (.branch false t75477 [(2,t75478),(3,t75479),(5,t75480),(7,t75481),(8,t75482)])
theorem t40616_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,7,0,0,6,2] [] [] t40616 = true := by
  dsimp only [t40616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75477_ok,t75478_ok,t75479_ok,t75480_ok,t75481_ok,t75482_ok]
  decide +kernel
def t20014 : CertTree := (.conflictDup 1 3 9 11)
theorem t20014_ok : checkTreeNode 12 85 8 [4,1,7,0,0,3,0,0,0,6,2] [] [] t20014 = true := by
  decide +kernel
def t20013 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t20013_ok : checkTreeNode 12 85 8 [4,1,0,0,0,3,0,0,0,6,2] [7] [] t20013 = true := by
  decide +kernel
def t19956 : CertTree := (.advance 9 11 t40618)
theorem t19956_ok : checkTreeNode 12 85 8 [4,1,0,0,3,0,0,0,7,6,2] [] [] t19956 = true := by
  dsimp only [t19956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40618_ok]
  decide +kernel
def t19955 : CertTree := (.advance 9 11 t40617)
theorem t19955_ok : checkTreeNode 12 85 8 [4,1,0,0,3,0,0,7,0,6,2] [] [] t19955 = true := by
  dsimp only [t19955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40617_ok]
  decide +kernel
def t19954 : CertTree := (.advance 9 11 t40616)
theorem t19954_ok : checkTreeNode 12 85 8 [4,1,0,0,3,0,7,0,0,6,2] [] [] t19954 = true := by
  dsimp only [t19954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40616_ok]
  decide +kernel
end Pure12L85
