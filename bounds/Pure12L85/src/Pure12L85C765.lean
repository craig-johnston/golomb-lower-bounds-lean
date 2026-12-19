import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203156 : CertTree := (.conflictDup 6 8 8 10)
theorem t203156_ok : checkTreeNode 12 85 15 [1,3,9,0,10,7,11,5,14,2,6] [] [] t203156 = true := by
  decide +kernel
def t203155 : CertTree := (.conflictDup 2 4 5 8)
theorem t203155_ok : checkTreeNode 12 85 15 [1,3,9,14,10,7,11,5,0,2,6] [] [] t203155 = true := by
  decide +kernel
def t203154 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203154_ok : checkTreeNode 12 85 15 [1,3,9,0,10,7,11,5,0,2,6] [14] [] t203154 = true := by
  decide +kernel
def t203153 : CertTree := (.conflictDup 3 5 7 10)
theorem t203153_ok : checkTreeNode 12 85 15 [1,3,9,11,10,7,0,5,14,2,6] [] [] t203153 = true := by
  decide +kernel
def t203152 : CertTree := (.conflictDup 3 5 5 7)
theorem t203152_ok : checkTreeNode 12 85 15 [1,3,9,11,10,7,14,5,0,2,6] [] [] t203152 = true := by
  decide +kernel
def t203151 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t203151_ok : checkTreeNode 12 85 15 [1,3,9,11,10,7,0,5,0,2,6] [14] [] t203151 = true := by
  decide +kernel
def t203150 : CertTree := (.conflictDup 5 7 7 10)
theorem t203150_ok : checkTreeNode 12 85 15 [1,3,9,0,7,11,10,5,14,2,6] [] [] t203150 = true := by
  decide +kernel
def t203149 : CertTree := (.conflictDup 1 4 5 8)
theorem t203149_ok : checkTreeNode 12 85 15 [1,3,9,14,7,11,10,5,0,2,6] [] [] t203149 = true := by
  decide +kernel
def t203148 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203148_ok : checkTreeNode 12 85 15 [1,3,9,0,7,11,10,5,0,2,6] [14] [] t203148 = true := by
  decide +kernel
def t203147 : CertTree := (.conflictDup 6 8 8 10)
theorem t203147_ok : checkTreeNode 12 85 15 [1,3,9,0,7,10,11,5,14,2,6] [] [] t203147 = true := by
  decide +kernel
def t203146 : CertTree := (.conflictDup 1 4 5 8)
theorem t203146_ok : checkTreeNode 12 85 15 [1,3,9,14,7,10,11,5,0,2,6] [] [] t203146 = true := by
  decide +kernel
def t203145 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203145_ok : checkTreeNode 12 85 15 [1,3,9,0,7,10,11,5,0,2,6] [14] [] t203145 = true := by
  decide +kernel
def t190264 : CertTree := (.branch false t203154 [(3,t203155),(8,t203156)])
theorem t190264_ok : checkTreeNode 12 85 14 [1,3,9,0,10,7,11,5,0,2,6] [] [] t190264 = true := by
  dsimp only [t190264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203154_ok,t203155_ok,t203156_ok]
  decide +kernel
def t190263 : CertTree := (.branch false t203151 [(6,t203152),(8,t203153)])
theorem t190263_ok : checkTreeNode 12 85 14 [1,3,9,11,10,7,0,5,0,2,6] [] [] t190263 = true := by
  dsimp only [t190263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203151_ok,t203152_ok,t203153_ok]
  decide +kernel
def t190262 : CertTree := (.branch false t203148 [(3,t203149),(8,t203150)])
theorem t190262_ok : checkTreeNode 12 85 14 [1,3,9,0,7,11,10,5,0,2,6] [] [] t190262 = true := by
  dsimp only [t190262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203148_ok,t203149_ok,t203150_ok]
  decide +kernel
def t190261 : CertTree := (.branch false t203145 [(3,t203146),(8,t203147)])
theorem t190261_ok : checkTreeNode 12 85 14 [1,3,9,0,7,10,11,5,0,2,6] [] [] t190261 = true := by
  dsimp only [t190261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203145_ok,t203146_ok,t203147_ok]
  decide +kernel
def t190260 : CertTree := (.conflictDup 4 6 8 11)
theorem t190260_ok : checkTreeNode 12 85 14 [1,3,12,7,10,11,9,5,13,2,6] [] [] t190260 = true := by
  decide +kernel
def t190259 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t190259_ok : checkTreeNode 12 85 14 [1,3,12,7,10,11,9,5,0,2,6] [13] [] t190259 = true := by
  decide +kernel
def t164558 : CertTree := (.conflictDup 3 5 8 11)
theorem t164558_ok : checkTreeNode 12 85 13 [1,3,0,11,9,7,10,5,12,2,6] [] [] t164558 = true := by
  decide +kernel
def t164557 : CertTree := (.conflictDup 1 3 6 8)
theorem t164557_ok : checkTreeNode 12 85 13 [1,3,12,11,9,7,10,5,0,2,6] [] [] t164557 = true := by
  decide +kernel
def t164556 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164556_ok : checkTreeNode 12 85 13 [1,3,0,11,9,7,10,5,0,2,6] [12] [] t164556 = true := by
  decide +kernel
def t164555 : CertTree := (.conflictDup 1 3 8 10)
theorem t164555_ok : checkTreeNode 12 85 13 [1,3,11,10,9,7,0,5,12,2,6] [] [] t164555 = true := by
  decide +kernel
def t164554 : CertTree := (.conflictDup 1 4 5 8)
theorem t164554_ok : checkTreeNode 12 85 13 [1,3,11,10,9,7,12,5,0,2,6] [] [] t164554 = true := by
  decide +kernel
def t164553 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t164553_ok : checkTreeNode 12 85 13 [1,3,11,10,9,7,0,5,0,2,6] [12] [] t164553 = true := by
  decide +kernel
def t164552 : CertTree := (.conflictDup 3 5 8 11)
theorem t164552_ok : checkTreeNode 12 85 13 [1,3,10,11,9,7,0,5,12,2,6] [] [] t164552 = true := by
  decide +kernel
def t164551 : CertTree := (.conflictDup 1 4 5 8)
theorem t164551_ok : checkTreeNode 12 85 13 [1,3,10,11,9,7,12,5,0,2,6] [] [] t164551 = true := by
  decide +kernel
def t164550 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t164550_ok : checkTreeNode 12 85 13 [1,3,10,11,9,7,0,5,0,2,6] [12] [] t164550 = true := by
  decide +kernel
def t164549 : CertTree := (.conflictDup 3 5 8 11)
theorem t164549_ok : checkTreeNode 12 85 13 [1,3,0,9,11,7,10,5,12,2,6] [] [] t164549 = true := by
  decide +kernel
def t164548 : CertTree := (.conflictDup 1 3 6 8)
theorem t164548_ok : checkTreeNode 12 85 13 [1,3,12,9,11,7,10,5,0,2,6] [] [] t164548 = true := by
  decide +kernel
def t164547 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164547_ok : checkTreeNode 12 85 13 [1,3,0,9,11,7,10,5,0,2,6] [12] [] t164547 = true := by
  decide +kernel
def t164546 : CertTree := (.conflictDup 3 5 7 10)
theorem t164546_ok : checkTreeNode 12 85 13 [1,3,0,9,10,7,11,5,12,2,6] [] [] t164546 = true := by
  decide +kernel
def t164545 : CertTree := (.conflictDup 0 3 6 8)
theorem t164545_ok : checkTreeNode 12 85 13 [1,3,12,9,10,7,11,5,0,2,6] [] [] t164545 = true := by
  decide +kernel
def t164544 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164544_ok : checkTreeNode 12 85 13 [1,3,0,9,10,7,11,5,0,2,6] [12] [] t164544 = true := by
  decide +kernel
def t164543 : CertTree := (.conflictDup 2 4 8 11)
theorem t164543_ok : checkTreeNode 12 85 13 [1,3,11,9,10,7,0,5,12,2,6] [] [] t164543 = true := by
  decide +kernel
def t164542 : CertTree := (.conflictDup 4 6 6 8)
theorem t164542_ok : checkTreeNode 12 85 13 [1,3,11,9,10,7,12,5,0,2,6] [] [] t164542 = true := by
  decide +kernel
def t164541 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t164541_ok : checkTreeNode 12 85 13 [1,3,11,9,10,7,0,5,0,2,6] [12] [] t164541 = true := by
  decide +kernel
def t164540 : CertTree := (.conflictDup 3 5 8 11)
theorem t164540_ok : checkTreeNode 12 85 13 [1,3,10,9,11,7,0,5,12,2,6] [] [] t164540 = true := by
  decide +kernel
def t164539 : CertTree := (.conflictDup 2 4 5 7)
theorem t164539_ok : checkTreeNode 12 85 13 [1,3,10,9,11,7,12,5,0,2,6] [] [] t164539 = true := by
  decide +kernel
def t164538 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t164538_ok : checkTreeNode 12 85 13 [1,3,10,9,11,7,0,5,0,2,6] [12] [] t164538 = true := by
  decide +kernel
def t164537 : CertTree := (.advance 0 3 t190264)
theorem t164537_ok : checkTreeNode 12 85 13 [1,3,9,0,10,7,11,5,0,2,6] [] [] t164537 = true := by
  dsimp only [t164537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190264_ok]
  decide +kernel
def t164536 : CertTree := (.advance 0 3 t190263)
theorem t164536_ok : checkTreeNode 12 85 13 [1,3,9,11,10,7,0,5,0,2,6] [] [] t164536 = true := by
  dsimp only [t164536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190263_ok]
  decide +kernel
def t164535 : CertTree := (.conflictDup 6 8 8 10)
theorem t164535_ok : checkTreeNode 12 85 13 [1,3,0,11,7,10,9,5,12,2,6] [] [] t164535 = true := by
  decide +kernel
def t164534 : CertTree := (.conflictDup 1 4 4 7)
theorem t164534_ok : checkTreeNode 12 85 13 [1,3,12,11,7,10,9,5,0,2,6] [] [] t164534 = true := by
  decide +kernel
def t164533 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164533_ok : checkTreeNode 12 85 13 [1,3,0,11,7,10,9,5,0,2,6] [12] [] t164533 = true := by
  decide +kernel
def t164532 : CertTree := (.conflictDup 5 7 8 11)
theorem t164532_ok : checkTreeNode 12 85 13 [1,3,0,10,7,11,9,5,12,2,6] [] [] t164532 = true := by
  decide +kernel
def t164531 : CertTree := (.conflictDup 1 4 5 8)
theorem t164531_ok : checkTreeNode 12 85 13 [1,3,12,10,7,11,9,5,0,2,6] [] [] t164531 = true := by
  decide +kernel
def t164530 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164530_ok : checkTreeNode 12 85 13 [1,3,0,10,7,11,9,5,0,2,6] [12] [] t164530 = true := by
  decide +kernel
def t164529 : CertTree := (.conflictDup 5 7 7 10)
theorem t164529_ok : checkTreeNode 12 85 13 [1,3,0,11,7,9,10,5,12,2,6] [] [] t164529 = true := by
  decide +kernel
def t164528 : CertTree := (.conflictDup 1 3 6 8)
theorem t164528_ok : checkTreeNode 12 85 13 [1,3,12,11,7,9,10,5,0,2,6] [] [] t164528 = true := by
  decide +kernel
def t164527 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164527_ok : checkTreeNode 12 85 13 [1,3,0,11,7,9,10,5,0,2,6] [12] [] t164527 = true := by
  decide +kernel
def t164526 : CertTree := (.conflictDup 1 3 8 10)
theorem t164526_ok : checkTreeNode 12 85 13 [1,3,11,10,7,9,0,5,12,2,6] [] [] t164526 = true := by
  decide +kernel
def t164525 : CertTree := (.conflictDup 3 5 6 8)
theorem t164525_ok : checkTreeNode 12 85 13 [1,3,11,10,7,9,12,5,0,2,6] [] [] t164525 = true := by
  decide +kernel
def t164524 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t164524_ok : checkTreeNode 12 85 13 [1,3,11,10,7,9,0,5,0,2,6] [12] [] t164524 = true := by
  decide +kernel
def t164523 : CertTree := (.conflictDup 0 3 8 10)
theorem t164523_ok : checkTreeNode 12 85 13 [1,3,10,11,7,9,0,5,12,2,6] [] [] t164523 = true := by
  decide +kernel
def t164522 : CertTree := (.conflictDup 2 4 5 7)
theorem t164522_ok : checkTreeNode 12 85 13 [1,3,10,11,7,9,12,5,0,2,6] [] [] t164522 = true := by
  decide +kernel
def t164521 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t164521_ok : checkTreeNode 12 85 13 [1,3,10,11,7,9,0,5,0,2,6] [12] [] t164521 = true := by
  decide +kernel
def t164520 : CertTree := (.conflictDup 3 6 6 9)
theorem t164520_ok : checkTreeNode 12 85 13 [1,3,0,9,7,11,10,5,12,2,6] [] [] t164520 = true := by
  decide +kernel
def t164519 : CertTree := (.conflictDup 1 3 6 8)
theorem t164519_ok : checkTreeNode 12 85 13 [1,3,12,9,7,11,10,5,0,2,6] [] [] t164519 = true := by
  decide +kernel
def t164518 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164518_ok : checkTreeNode 12 85 13 [1,3,0,9,7,11,10,5,0,2,6] [12] [] t164518 = true := by
  decide +kernel
def t164517 : CertTree := (.advance 0 3 t190262)
theorem t164517_ok : checkTreeNode 12 85 13 [1,3,9,0,7,11,10,5,0,2,6] [] [] t164517 = true := by
  dsimp only [t164517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190262_ok]
  decide +kernel
def t164516 : CertTree := (.advance 0 3 t190261)
theorem t164516_ok : checkTreeNode 12 85 13 [1,3,9,0,7,10,11,5,0,2,6] [] [] t164516 = true := by
  dsimp only [t164516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190261_ok]
  decide +kernel
def t164515 : CertTree := (.conflictDup 6 8 8 10)
theorem t164515_ok : checkTreeNode 12 85 13 [1,3,0,7,11,10,9,5,12,2,6] [] [] t164515 = true := by
  decide +kernel
def t164514 : CertTree := (.conflictDup 2 4 5 7)
theorem t164514_ok : checkTreeNode 12 85 13 [1,3,12,7,11,10,9,5,0,2,6] [] [] t164514 = true := by
  decide +kernel
def t164513 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164513_ok : checkTreeNode 12 85 13 [1,3,0,7,11,10,9,5,0,2,6] [12] [] t164513 = true := by
  decide +kernel
def t164512 : CertTree := (.conflictDup 5 7 8 11)
theorem t164512_ok : checkTreeNode 12 85 13 [1,3,0,7,10,11,9,5,12,2,6] [] [] t164512 = true := by
  decide +kernel
def t164511 : CertTree := (.branch false t190259 [(8,t190260)])
theorem t164511_ok : checkTreeNode 12 85 13 [1,3,12,7,10,11,9,5,0,2,6] [] [] t164511 = true := by
  dsimp only [t164511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190259_ok,t190260_ok]
  decide +kernel
def t164510 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164510_ok : checkTreeNode 12 85 13 [1,3,0,7,10,11,9,5,0,2,6] [12] [] t164510 = true := by
  decide +kernel
def t164509 : CertTree := (.conflictDup 4 6 8 11)
theorem t164509_ok : checkTreeNode 12 85 13 [1,3,0,7,11,9,10,5,12,2,6] [] [] t164509 = true := by
  decide +kernel
def t164508 : CertTree := (.conflictDup 1 3 6 8)
theorem t164508_ok : checkTreeNode 12 85 13 [1,3,12,7,11,9,10,5,0,2,6] [] [] t164508 = true := by
  decide +kernel
def t164507 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164507_ok : checkTreeNode 12 85 13 [1,3,0,7,11,9,10,5,0,2,6] [12] [] t164507 = true := by
  decide +kernel
def t164506 : CertTree := (.conflictDup 5 7 8 11)
theorem t164506_ok : checkTreeNode 12 85 13 [1,3,0,7,10,9,11,5,12,2,6] [] [] t164506 = true := by
  decide +kernel
def t164505 : CertTree := (.conflictDup 0 3 6 8)
theorem t164505_ok : checkTreeNode 12 85 13 [1,3,12,7,10,9,11,5,0,2,6] [] [] t164505 = true := by
  decide +kernel
def t164504 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164504_ok : checkTreeNode 12 85 13 [1,3,0,7,10,9,11,5,0,2,6] [12] [] t164504 = true := by
  decide +kernel
def t164503 : CertTree := (.conflictDup 4 6 8 11)
theorem t164503_ok : checkTreeNode 12 85 13 [1,3,0,7,9,11,10,5,12,2,6] [] [] t164503 = true := by
  decide +kernel
def t164502 : CertTree := (.conflictDup 1 3 6 8)
theorem t164502_ok : checkTreeNode 12 85 13 [1,3,12,7,9,11,10,5,0,2,6] [] [] t164502 = true := by
  decide +kernel
def t164501 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164501_ok : checkTreeNode 12 85 13 [1,3,0,7,9,11,10,5,0,2,6] [12] [] t164501 = true := by
  decide +kernel
def t127554 : CertTree := (.conflictDup 5 7 7 9)
theorem t127554_ok : checkTreeNode 12 85 12 [1,3,0,0,10,7,9,5,11,2,6] [] [] t127554 = true := by
  decide +kernel
def t127553 : CertTree := (.conflictDup 3 5 5 8)
theorem t127553_ok : checkTreeNode 12 85 12 [1,3,0,11,10,7,9,5,0,2,6] [] [] t127553 = true := by
  decide +kernel
def t127552 : CertTree := (.conflictDup 1 3 6 8)
theorem t127552_ok : checkTreeNode 12 85 12 [1,3,11,0,10,7,9,5,0,2,6] [] [] t127552 = true := by
  decide +kernel
def t127551 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127551_ok : checkTreeNode 12 85 12 [1,3,0,0,10,7,9,5,0,2,6] [11] [] t127551 = true := by
  decide +kernel
def t127550 : CertTree := (.conflictDup 5 7 7 9)
theorem t127550_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,9,5,11,2,6] [] [] t127550 = true := by
  decide +kernel
def t127549 : CertTree := (.conflictDup 3 5 5 8)
theorem t127549_ok : checkTreeNode 12 85 12 [1,3,0,10,11,7,9,5,0,2,6] [] [] t127549 = true := by
  decide +kernel
def t127548 : CertTree := (.conflictDup 1 3 6 8)
theorem t127548_ok : checkTreeNode 12 85 12 [1,3,11,10,0,7,9,5,0,2,6] [] [] t127548 = true := by
  decide +kernel
def t127547 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127547_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,9,5,0,2,6] [11] [] t127547 = true := by
  decide +kernel
def t127546 : CertTree := (.conflictDup 4 6 7 9)
theorem t127546_ok : checkTreeNode 12 85 12 [1,3,0,0,9,7,10,5,11,2,6] [] [] t127546 = true := by
  decide +kernel
def t127545 : CertTree := (.branch false t164556 [(2,t164557),(8,t164558)])
theorem t127545_ok : checkTreeNode 12 85 12 [1,3,0,11,9,7,10,5,0,2,6] [] [] t127545 = true := by
  dsimp only [t127545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164556_ok,t164557_ok,t164558_ok]
  decide +kernel
def t127544 : CertTree := (.conflictDup 0 3 6 8)
theorem t127544_ok : checkTreeNode 12 85 12 [1,3,11,0,9,7,10,5,0,2,6] [] [] t127544 = true := by
  decide +kernel
def t127543 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127543_ok : checkTreeNode 12 85 12 [1,3,0,0,9,7,10,5,0,2,6] [11] [] t127543 = true := by
  decide +kernel
def t127542 : CertTree := (.conflictDup 3 5 8 11)
theorem t127542_ok : checkTreeNode 12 85 12 [1,3,0,10,9,7,0,5,11,2,6] [] [] t127542 = true := by
  decide +kernel
def t127541 : CertTree := (.conflictDup 4 6 6 8)
theorem t127541_ok : checkTreeNode 12 85 12 [1,3,0,10,9,7,11,5,0,2,6] [] [] t127541 = true := by
  decide +kernel
def t127540 : CertTree := (.branch false t164553 [(6,t164554),(8,t164555)])
theorem t127540_ok : checkTreeNode 12 85 12 [1,3,11,10,9,7,0,5,0,2,6] [] [] t127540 = true := by
  dsimp only [t127540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164553_ok,t164554_ok,t164555_ok]
  decide +kernel
def t127539 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127539_ok : checkTreeNode 12 85 12 [1,3,0,10,9,7,0,5,0,2,6] [11] [] t127539 = true := by
  decide +kernel
def t127538 : CertTree := (.conflictDup 1 3 8 10)
theorem t127538_ok : checkTreeNode 12 85 12 [1,3,10,0,9,7,0,5,11,2,6] [] [] t127538 = true := by
  decide +kernel
def t127537 : CertTree := (.conflictDup 4 6 6 8)
theorem t127537_ok : checkTreeNode 12 85 12 [1,3,10,0,9,7,11,5,0,2,6] [] [] t127537 = true := by
  decide +kernel
def t127536 : CertTree := (.branch false t164550 [(6,t164551),(8,t164552)])
theorem t127536_ok : checkTreeNode 12 85 12 [1,3,10,11,9,7,0,5,0,2,6] [] [] t127536 = true := by
  dsimp only [t127536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164550_ok,t164551_ok,t164552_ok]
  decide +kernel
def t127535 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t127535_ok : checkTreeNode 12 85 12 [1,3,10,0,9,7,0,5,0,2,6] [11] [] t127535 = true := by
  decide +kernel
def t127534 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t127534_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,10,5,11,2,6] [] [] t127534 = true := by
  decide +kernel
def t127533 : CertTree := (.branch false t164547 [(2,t164548),(8,t164549)])
theorem t127533_ok : checkTreeNode 12 85 12 [1,3,0,9,11,7,10,5,0,2,6] [] [] t127533 = true := by
  dsimp only [t127533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164547_ok,t164548_ok,t164549_ok]
  decide +kernel
def t127532 : CertTree := (.conflictDup 0 3 6 8)
theorem t127532_ok : checkTreeNode 12 85 12 [1,3,11,9,0,7,10,5,0,2,6] [] [] t127532 = true := by
  decide +kernel
def t127531 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127531_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,10,5,0,2,6] [11] [] t127531 = true := by
  decide +kernel
def t127530 : CertTree := (.conflictDup 3 5 8 11)
theorem t127530_ok : checkTreeNode 12 85 12 [1,3,0,9,10,7,0,5,11,2,6] [] [] t127530 = true := by
  decide +kernel
def t127529 : CertTree := (.branch false t164544 [(2,t164545),(8,t164546)])
theorem t127529_ok : checkTreeNode 12 85 12 [1,3,0,9,10,7,11,5,0,2,6] [] [] t127529 = true := by
  dsimp only [t127529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164544_ok,t164545_ok,t164546_ok]
  decide +kernel
def t127528 : CertTree := (.branch false t164541 [(6,t164542),(8,t164543)])
theorem t127528_ok : checkTreeNode 12 85 12 [1,3,11,9,10,7,0,5,0,2,6] [] [] t127528 = true := by
  dsimp only [t127528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164541_ok,t164542_ok,t164543_ok]
  decide +kernel
def t127527 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127527_ok : checkTreeNode 12 85 12 [1,3,0,9,10,7,0,5,0,2,6] [11] [] t127527 = true := by
  decide +kernel
def t127526 : CertTree := (.conflictDup 2 4 8 11)
theorem t127526_ok : checkTreeNode 12 85 12 [1,3,10,9,0,7,0,5,11,2,6] [] [] t127526 = true := by
  decide +kernel
def t127525 : CertTree := (.conflictDup 0 4 5 8)
theorem t127525_ok : checkTreeNode 12 85 12 [1,3,10,9,0,7,11,5,0,2,6] [] [] t127525 = true := by
  decide +kernel
def t127524 : CertTree := (.branch false t164538 [(6,t164539),(8,t164540)])
theorem t127524_ok : checkTreeNode 12 85 12 [1,3,10,9,11,7,0,5,0,2,6] [] [] t127524 = true := by
  dsimp only [t127524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164538_ok,t164539_ok,t164540_ok]
  decide +kernel
def t127523 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t127523_ok : checkTreeNode 12 85 12 [1,3,10,9,0,7,0,5,0,2,6] [11] [] t127523 = true := by
  decide +kernel
def t127522 : CertTree := (.conflictDup 0 3 8 10)
theorem t127522_ok : checkTreeNode 12 85 12 [1,3,9,0,0,7,10,5,11,2,6] [] [] t127522 = true := by
  decide +kernel
def t127521 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t127521_ok : checkTreeNode 12 85 12 [1,3,9,0,11,7,10,5,0,2,6] [] [] t127521 = true := by
  decide +kernel
def t127520 : CertTree := (.dual 5 [(1,p 0x1729281a2948),(2,p 0x294a)] [])
theorem t127520_ok : checkTreeNode 12 85 12 [1,3,9,11,0,7,10,5,0,2,6] [] [] t127520 = true := by
  decide +kernel
def t127519 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t127519_ok : checkTreeNode 12 85 12 [1,3,9,0,0,7,10,5,0,2,6] [11] [] t127519 = true := by
  decide +kernel
def t127518 : CertTree := (.conflictDup 0 3 8 10)
theorem t127518_ok : checkTreeNode 12 85 12 [1,3,9,0,10,7,0,5,11,2,6] [] [] t127518 = true := by
  decide +kernel
def t127517 : CertTree := (.advance 1 3 t164537)
theorem t127517_ok : checkTreeNode 12 85 12 [1,3,9,0,10,7,11,5,0,2,6] [] [] t127517 = true := by
  dsimp only [t127517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164537_ok]
  decide +kernel
def t127516 : CertTree := (.advance 1 3 t164536)
theorem t127516_ok : checkTreeNode 12 85 12 [1,3,9,11,10,7,0,5,0,2,6] [] [] t127516 = true := by
  dsimp only [t127516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164536_ok]
  decide +kernel
def t127515 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t127515_ok : checkTreeNode 12 85 12 [1,3,9,0,10,7,0,5,0,2,6] [11] [] t127515 = true := by
  decide +kernel
def t127514 : CertTree := (.conflictDup 5 7 8 11)
theorem t127514_ok : checkTreeNode 12 85 12 [1,3,0,0,7,10,9,5,11,2,6] [] [] t127514 = true := by
  decide +kernel
def t127513 : CertTree := (.branch false t164533 [(2,t164534),(8,t164535)])
theorem t127513_ok : checkTreeNode 12 85 12 [1,3,0,11,7,10,9,5,0,2,6] [] [] t127513 = true := by
  dsimp only [t127513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164533_ok,t164534_ok,t164535_ok]
  decide +kernel
def t127512 : CertTree := (.conflictDup 1 3 6 8)
theorem t127512_ok : checkTreeNode 12 85 12 [1,3,11,0,7,10,9,5,0,2,6] [] [] t127512 = true := by
  decide +kernel
def t127511 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127511_ok : checkTreeNode 12 85 12 [1,3,0,0,7,10,9,5,0,2,6] [11] [] t127511 = true := by
  decide +kernel
def t127510 : CertTree := (.dual 10000 [(556,p 0x54831439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t127510_ok : checkTreeNode 12 85 12 [1,3,0,10,7,0,9,5,11,2,6] [] [] t127510 = true := by
  decide +kernel
def t127509 : CertTree := (.branch false t164530 [(2,t164531),(8,t164532)])
theorem t127509_ok : checkTreeNode 12 85 12 [1,3,0,10,7,11,9,5,0,2,6] [] [] t127509 = true := by
  dsimp only [t127509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164530_ok,t164531_ok,t164532_ok]
  decide +kernel
def t127508 : CertTree := (.conflictDup 1 3 6 8)
theorem t127508_ok : checkTreeNode 12 85 12 [1,3,11,10,7,0,9,5,0,2,6] [] [] t127508 = true := by
  decide +kernel
def t127507 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127507_ok : checkTreeNode 12 85 12 [1,3,0,10,7,0,9,5,0,2,6] [11] [] t127507 = true := by
  decide +kernel
def t127506 : CertTree := (.conflictDup 5 7 8 11)
theorem t127506_ok : checkTreeNode 12 85 12 [1,3,0,0,7,9,10,5,11,2,6] [] [] t127506 = true := by
  decide +kernel
def t127505 : CertTree := (.branch false t164527 [(2,t164528),(8,t164529)])
theorem t127505_ok : checkTreeNode 12 85 12 [1,3,0,11,7,9,10,5,0,2,6] [] [] t127505 = true := by
  dsimp only [t127505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164527_ok,t164528_ok,t164529_ok]
  decide +kernel
def t127504 : CertTree := (.conflictDup 0 3 6 8)
theorem t127504_ok : checkTreeNode 12 85 12 [1,3,11,0,7,9,10,5,0,2,6] [] [] t127504 = true := by
  decide +kernel
def t127503 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127503_ok : checkTreeNode 12 85 12 [1,3,0,0,7,9,10,5,0,2,6] [11] [] t127503 = true := by
  decide +kernel
def t127502 : CertTree := (.conflictDup 4 6 7 9)
theorem t127502_ok : checkTreeNode 12 85 12 [1,3,0,10,7,9,0,5,11,2,6] [] [] t127502 = true := by
  decide +kernel
def t127501 : CertTree := (.conflictDup 4 6 6 8)
theorem t127501_ok : checkTreeNode 12 85 12 [1,3,0,10,7,9,11,5,0,2,6] [] [] t127501 = true := by
  decide +kernel
def t127500 : CertTree := (.branch false t164524 [(6,t164525),(8,t164526)])
theorem t127500_ok : checkTreeNode 12 85 12 [1,3,11,10,7,9,0,5,0,2,6] [] [] t127500 = true := by
  dsimp only [t127500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164524_ok,t164525_ok,t164526_ok]
  decide +kernel
def t127499 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127499_ok : checkTreeNode 12 85 12 [1,3,0,10,7,9,0,5,0,2,6] [11] [] t127499 = true := by
  decide +kernel
def t127498 : CertTree := (.conflictDup 1 3 8 10)
theorem t127498_ok : checkTreeNode 12 85 12 [1,3,10,0,7,9,0,5,11,2,6] [] [] t127498 = true := by
  decide +kernel
def t127497 : CertTree := (.conflictDup 4 6 6 8)
theorem t127497_ok : checkTreeNode 12 85 12 [1,3,10,0,7,9,11,5,0,2,6] [] [] t127497 = true := by
  decide +kernel
def t127496 : CertTree := (.branch false t164521 [(6,t164522),(8,t164523)])
theorem t127496_ok : checkTreeNode 12 85 12 [1,3,10,11,7,9,0,5,0,2,6] [] [] t127496 = true := by
  dsimp only [t127496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164521_ok,t164522_ok,t164523_ok]
  decide +kernel
def t127495 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t127495_ok : checkTreeNode 12 85 12 [1,3,10,0,7,9,0,5,0,2,6] [11] [] t127495 = true := by
  decide +kernel
def t127494 : CertTree := (.conflictDup 3 5 7 9)
theorem t127494_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,10,5,11,2,6] [] [] t127494 = true := by
  decide +kernel
def t127493 : CertTree := (.branch false t164518 [(2,t164519),(8,t164520)])
theorem t127493_ok : checkTreeNode 12 85 12 [1,3,0,9,7,11,10,5,0,2,6] [] [] t127493 = true := by
  dsimp only [t127493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164518_ok,t164519_ok,t164520_ok]
  decide +kernel
def t127492 : CertTree := (.conflictDup 0 3 6 8)
theorem t127492_ok : checkTreeNode 12 85 12 [1,3,11,9,7,0,10,5,0,2,6] [] [] t127492 = true := by
  decide +kernel
def t127491 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127491_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,10,5,0,2,6] [11] [] t127491 = true := by
  decide +kernel
def t127490 : CertTree := (.conflictDup 3 5 7 9)
theorem t127490_ok : checkTreeNode 12 85 12 [1,3,0,9,7,10,0,5,11,2,6] [] [] t127490 = true := by
  decide +kernel
def t127489 : CertTree := (.conflictDup 3 5 6 8)
theorem t127489_ok : checkTreeNode 12 85 12 [1,3,0,9,7,10,11,5,0,2,6] [] [] t127489 = true := by
  decide +kernel
def t127488 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t127488_ok : checkTreeNode 12 85 12 [1,3,11,9,7,10,0,5,0,2,6] [] [] t127488 = true := by
  decide +kernel
def t127487 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127487_ok : checkTreeNode 12 85 12 [1,3,0,9,7,10,0,5,0,2,6] [11] [] t127487 = true := by
  decide +kernel
def t127486 : CertTree := (.conflictDup 0 3 8 10)
theorem t127486_ok : checkTreeNode 12 85 12 [1,3,9,0,7,0,10,5,11,2,6] [] [] t127486 = true := by
  decide +kernel
def t127485 : CertTree := (.advance 1 3 t164517)
theorem t127485_ok : checkTreeNode 12 85 12 [1,3,9,0,7,11,10,5,0,2,6] [] [] t127485 = true := by
  dsimp only [t127485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164517_ok]
  decide +kernel
def t127484 : CertTree := (.dual 7 [(1,p 0x5cb4a04a4e4473143188)] [])
theorem t127484_ok : checkTreeNode 12 85 12 [1,3,9,11,7,0,10,5,0,2,6] [] [] t127484 = true := by
  decide +kernel
def t127483 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t127483_ok : checkTreeNode 12 85 12 [1,3,9,0,7,0,10,5,0,2,6] [11] [] t127483 = true := by
  decide +kernel
def t127482 : CertTree := (.conflictDup 0 3 8 10)
theorem t127482_ok : checkTreeNode 12 85 12 [1,3,9,0,7,10,0,5,11,2,6] [] [] t127482 = true := by
  decide +kernel
def t127481 : CertTree := (.advance 1 3 t164516)
theorem t127481_ok : checkTreeNode 12 85 12 [1,3,9,0,7,10,11,5,0,2,6] [] [] t127481 = true := by
  dsimp only [t127481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164516_ok]
  decide +kernel
def t127480 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t127480_ok : checkTreeNode 12 85 12 [1,3,9,11,7,10,0,5,0,2,6] [] [] t127480 = true := by
  decide +kernel
def t127479 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t127479_ok : checkTreeNode 12 85 12 [1,3,9,0,7,10,0,5,0,2,6] [11] [] t127479 = true := by
  decide +kernel
def t127478 : CertTree := (.conflictDup 5 7 8 11)
theorem t127478_ok : checkTreeNode 12 85 12 [1,3,0,7,0,10,9,5,11,2,6] [] [] t127478 = true := by
  decide +kernel
def t127477 : CertTree := (.branch false t164513 [(2,t164514),(8,t164515)])
theorem t127477_ok : checkTreeNode 12 85 12 [1,3,0,7,11,10,9,5,0,2,6] [] [] t127477 = true := by
  dsimp only [t127477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164513_ok,t164514_ok,t164515_ok]
  decide +kernel
def t127476 : CertTree := (.conflictDup 1 3 6 8)
theorem t127476_ok : checkTreeNode 12 85 12 [1,3,11,7,0,10,9,5,0,2,6] [] [] t127476 = true := by
  decide +kernel
def t127475 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127475_ok : checkTreeNode 12 85 12 [1,3,0,7,0,10,9,5,0,2,6] [11] [] t127475 = true := by
  decide +kernel
def t127474 : CertTree := (.dual 10000 [(556,p 0x54831439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t127474_ok : checkTreeNode 12 85 12 [1,3,0,7,10,0,9,5,11,2,6] [] [] t127474 = true := by
  decide +kernel
def t127473 : CertTree := (.branch false t164510 [(2,t164511),(8,t164512)])
theorem t127473_ok : checkTreeNode 12 85 12 [1,3,0,7,10,11,9,5,0,2,6] [] [] t127473 = true := by
  dsimp only [t127473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164510_ok,t164511_ok,t164512_ok]
  decide +kernel
def t127472 : CertTree := (.conflictDup 1 3 6 8)
theorem t127472_ok : checkTreeNode 12 85 12 [1,3,11,7,10,0,9,5,0,2,6] [] [] t127472 = true := by
  decide +kernel
def t127471 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127471_ok : checkTreeNode 12 85 12 [1,3,0,7,10,0,9,5,0,2,6] [11] [] t127471 = true := by
  decide +kernel
def t127470 : CertTree := (.conflictDup 5 7 8 11)
theorem t127470_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,10,5,11,2,6] [] [] t127470 = true := by
  decide +kernel
def t127469 : CertTree := (.branch false t164507 [(2,t164508),(8,t164509)])
theorem t127469_ok : checkTreeNode 12 85 12 [1,3,0,7,11,9,10,5,0,2,6] [] [] t127469 = true := by
  dsimp only [t127469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164507_ok,t164508_ok,t164509_ok]
  decide +kernel
def t127468 : CertTree := (.conflictDup 0 3 6 8)
theorem t127468_ok : checkTreeNode 12 85 12 [1,3,11,7,0,9,10,5,0,2,6] [] [] t127468 = true := by
  decide +kernel
def t127467 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127467_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,10,5,0,2,6] [11] [] t127467 = true := by
  decide +kernel
def t127466 : CertTree := (.conflictDup 4 6 8 11)
theorem t127466_ok : checkTreeNode 12 85 12 [1,3,0,7,10,9,0,5,11,2,6] [] [] t127466 = true := by
  decide +kernel
def t127465 : CertTree := (.branch false t164504 [(2,t164505),(8,t164506)])
theorem t127465_ok : checkTreeNode 12 85 12 [1,3,0,7,10,9,11,5,0,2,6] [] [] t127465 = true := by
  dsimp only [t127465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164504_ok,t164505_ok,t164506_ok]
  decide +kernel
def t127464 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t127464_ok : checkTreeNode 12 85 12 [1,3,11,7,10,9,0,5,0,2,6] [] [] t127464 = true := by
  decide +kernel
def t127463 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127463_ok : checkTreeNode 12 85 12 [1,3,0,7,10,9,0,5,0,2,6] [11] [] t127463 = true := by
  decide +kernel
def t127462 : CertTree := (.conflictDup 3 5 7 9)
theorem t127462_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,10,5,11,2,6] [] [] t127462 = true := by
  decide +kernel
def t127461 : CertTree := (.branch false t164501 [(2,t164502),(8,t164503)])
theorem t127461_ok : checkTreeNode 12 85 12 [1,3,0,7,9,11,10,5,0,2,6] [] [] t127461 = true := by
  dsimp only [t127461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164501_ok,t164502_ok,t164503_ok]
  decide +kernel
def t127460 : CertTree := (.conflictDup 0 3 6 8)
theorem t127460_ok : checkTreeNode 12 85 12 [1,3,11,7,9,0,10,5,0,2,6] [] [] t127460 = true := by
  decide +kernel
def t127459 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127459_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,10,5,0,2,6] [11] [] t127459 = true := by
  decide +kernel
def t127458 : CertTree := (.conflictDup 4 6 8 11)
theorem t127458_ok : checkTreeNode 12 85 12 [1,3,0,7,9,10,0,5,11,2,6] [] [] t127458 = true := by
  decide +kernel
def t127457 : CertTree := (.conflictDup 3 5 6 8)
theorem t127457_ok : checkTreeNode 12 85 12 [1,3,0,7,9,10,11,5,0,2,6] [] [] t127457 = true := by
  decide +kernel
def t127456 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t127456_ok : checkTreeNode 12 85 12 [1,3,11,7,9,10,0,5,0,2,6] [] [] t127456 = true := by
  decide +kernel
def t127455 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127455_ok : checkTreeNode 12 85 12 [1,3,0,7,9,10,0,5,0,2,6] [11] [] t127455 = true := by
  decide +kernel
def t90470 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t90470_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,9,5,10,2,6] [] [] t90470 = true := by
  decide +kernel
def t90469 : CertTree := (.branch false t127551 [(2,t127552),(3,t127553),(8,t127554)])
theorem t90469_ok : checkTreeNode 12 85 11 [1,3,0,0,10,7,9,5,0,2,6] [] [] t90469 = true := by
  dsimp only [t90469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127551_ok,t127552_ok,t127553_ok,t127554_ok]
  decide +kernel
def t90468 : CertTree := (.branch false t127547 [(2,t127548),(4,t127549),(8,t127550)])
theorem t90468_ok : checkTreeNode 12 85 11 [1,3,0,10,0,7,9,5,0,2,6] [] [] t90468 = true := by
  dsimp only [t90468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127547_ok,t127548_ok,t127549_ok,t127550_ok]
  decide +kernel
def t90467 : CertTree := (.conflictDup 0 3 6 8)
theorem t90467_ok : checkTreeNode 12 85 11 [1,3,10,0,0,7,9,5,0,2,6] [] [] t90467 = true := by
  decide +kernel
def t90466 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t90466_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,9,5,0,2,6] [10] [] t90466 = true := by
  decide +kernel
def t90465 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t90465_ok : checkTreeNode 12 85 11 [1,3,0,0,9,7,0,5,10,2,6] [] [] t90465 = true := by
  decide +kernel
def t90464 : CertTree := (.branch false t127543 [(2,t127544),(3,t127545),(8,t127546)])
theorem t90464_ok : checkTreeNode 12 85 11 [1,3,0,0,9,7,10,5,0,2,6] [] [] t90464 = true := by
  dsimp only [t90464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127543_ok,t127544_ok,t127545_ok,t127546_ok]
  decide +kernel
def t90463 : CertTree := (.branch false t127539 [(2,t127540),(6,t127541),(8,t127542)])
theorem t90463_ok : checkTreeNode 12 85 11 [1,3,0,10,9,7,0,5,0,2,6] [] [] t90463 = true := by
  dsimp only [t90463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127539_ok,t127540_ok,t127541_ok,t127542_ok]
  decide +kernel
def t90462 : CertTree := (.branch false t127535 [(3,t127536),(6,t127537),(8,t127538)])
theorem t90462_ok : checkTreeNode 12 85 11 [1,3,10,0,9,7,0,5,0,2,6] [] [] t90462 = true := by
  dsimp only [t90462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127535_ok,t127536_ok,t127537_ok,t127538_ok]
  decide +kernel
def t90461 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90461_ok : checkTreeNode 12 85 11 [1,3,0,0,9,7,0,5,0,2,6] [10] [] t90461 = true := by
  decide +kernel
def t90460 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2)] [])
theorem t90460_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,0,5,10,2,6] [] [] t90460 = true := by
  decide +kernel
def t90459 : CertTree := (.branch false t127531 [(2,t127532),(4,t127533),(8,t127534)])
theorem t90459_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,10,5,0,2,6] [] [] t90459 = true := by
  dsimp only [t90459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127531_ok,t127532_ok,t127533_ok,t127534_ok]
  decide +kernel
def t90458 : CertTree := (.branch false t127527 [(2,t127528),(6,t127529),(8,t127530)])
theorem t90458_ok : checkTreeNode 12 85 11 [1,3,0,9,10,7,0,5,0,2,6] [] [] t90458 = true := by
  dsimp only [t90458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127527_ok,t127528_ok,t127529_ok,t127530_ok]
  decide +kernel
def t90457 : CertTree := (.branch false t127523 [(4,t127524),(6,t127525),(8,t127526)])
theorem t90457_ok : checkTreeNode 12 85 11 [1,3,10,9,0,7,0,5,0,2,6] [] [] t90457 = true := by
  dsimp only [t90457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127523_ok,t127524_ok,t127525_ok,t127526_ok]
  decide +kernel
def t90456 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t90456_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,0,5,0,2,6] [10] [] t90456 = true := by
  decide +kernel
def t90455 : CertTree := (.conflictDup 1 3 8 10)
theorem t90455_ok : checkTreeNode 12 85 11 [1,3,9,0,0,7,0,5,10,2,6] [] [] t90455 = true := by
  decide +kernel
def t90454 : CertTree := (.branch false t127519 [(3,t127520),(4,t127521),(8,t127522)])
theorem t90454_ok : checkTreeNode 12 85 11 [1,3,9,0,0,7,10,5,0,2,6] [] [] t90454 = true := by
  dsimp only [t90454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127519_ok,t127520_ok,t127521_ok,t127522_ok]
  decide +kernel
def t90453 : CertTree := (.branch false t127515 [(3,t127516),(6,t127517),(8,t127518)])
theorem t90453_ok : checkTreeNode 12 85 11 [1,3,9,0,10,7,0,5,0,2,6] [] [] t90453 = true := by
  dsimp only [t90453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127515_ok,t127516_ok,t127517_ok,t127518_ok]
  decide +kernel
def t90452 : CertTree := (.dual 10001 [(526,p 0x172d282641cc3462902946),(527,p 0x172d282241cc3462902946),(526,p 0xb96941120e61a2948),(3158,p 0x739c294a)] [])
theorem t90452_ok : checkTreeNode 12 85 11 [1,3,9,10,0,7,0,5,0,2,6] [] [] t90452 = true := by
  decide +kernel
def t90451 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t90451_ok : checkTreeNode 12 85 11 [1,3,9,0,0,7,0,5,0,2,6] [10] [] t90451 = true := by
  decide +kernel
def t90450 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90450_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,9,5,10,2,6] [] [] t90450 = true := by
  decide +kernel
def t90449 : CertTree := (.branch false t127511 [(2,t127512),(3,t127513),(8,t127514)])
theorem t90449_ok : checkTreeNode 12 85 11 [1,3,0,0,7,10,9,5,0,2,6] [] [] t90449 = true := by
  dsimp only [t90449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127511_ok,t127512_ok,t127513_ok,t127514_ok]
  decide +kernel
def t90448 : CertTree := (.branch false t127507 [(2,t127508),(5,t127509),(8,t127510)])
theorem t90448_ok : checkTreeNode 12 85 11 [1,3,0,10,7,0,9,5,0,2,6] [] [] t90448 = true := by
  dsimp only [t90448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127507_ok,t127508_ok,t127509_ok,t127510_ok]
  decide +kernel
def t90447 : CertTree := (.conflictDup 0 3 6 8)
theorem t90447_ok : checkTreeNode 12 85 11 [1,3,10,0,7,0,9,5,0,2,6] [] [] t90447 = true := by
  decide +kernel
def t90446 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90446_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,9,5,0,2,6] [10] [] t90446 = true := by
  decide +kernel
def t90445 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t90445_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,0,5,10,2,6] [] [] t90445 = true := by
  decide +kernel
def t90444 : CertTree := (.branch false t127503 [(2,t127504),(3,t127505),(8,t127506)])
theorem t90444_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,10,5,0,2,6] [] [] t90444 = true := by
  dsimp only [t90444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127503_ok,t127504_ok,t127505_ok,t127506_ok]
  decide +kernel
def t90443 : CertTree := (.branch false t127499 [(2,t127500),(6,t127501),(8,t127502)])
theorem t90443_ok : checkTreeNode 12 85 11 [1,3,0,10,7,9,0,5,0,2,6] [] [] t90443 = true := by
  dsimp only [t90443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127499_ok,t127500_ok,t127501_ok,t127502_ok]
  decide +kernel
def t90442 : CertTree := (.branch false t127495 [(3,t127496),(6,t127497),(8,t127498)])
theorem t90442_ok : checkTreeNode 12 85 11 [1,3,10,0,7,9,0,5,0,2,6] [] [] t90442 = true := by
  dsimp only [t90442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127495_ok,t127496_ok,t127497_ok,t127498_ok]
  decide +kernel
def t90441 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90441_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,0,5,0,2,6] [10] [] t90441 = true := by
  decide +kernel
def t90440 : CertTree := (.dual 3 [(1,p 0x89e318a1c318818c2)] [])
theorem t90440_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,0,5,10,2,6] [] [] t90440 = true := by
  decide +kernel
def t90439 : CertTree := (.branch false t127491 [(2,t127492),(5,t127493),(8,t127494)])
theorem t90439_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,10,5,0,2,6] [] [] t90439 = true := by
  dsimp only [t90439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127491_ok,t127492_ok,t127493_ok,t127494_ok]
  decide +kernel
def t90438 : CertTree := (.branch false t127487 [(2,t127488),(6,t127489),(8,t127490)])
theorem t90438_ok : checkTreeNode 12 85 11 [1,3,0,9,7,10,0,5,0,2,6] [] [] t90438 = true := by
  dsimp only [t90438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127487_ok,t127488_ok,t127489_ok,t127490_ok]
  decide +kernel
def t90437 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t90437_ok : checkTreeNode 12 85 11 [1,3,10,9,7,0,0,5,0,2,6] [] [] t90437 = true := by
  decide +kernel
def t90436 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t90436_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,0,5,0,2,6] [10] [] t90436 = true := by
  decide +kernel
def t90435 : CertTree := (.conflictDup 1 3 8 10)
theorem t90435_ok : checkTreeNode 12 85 11 [1,3,9,0,7,0,0,5,10,2,6] [] [] t90435 = true := by
  decide +kernel
def t90434 : CertTree := (.branch false t127483 [(3,t127484),(5,t127485),(8,t127486)])
theorem t90434_ok : checkTreeNode 12 85 11 [1,3,9,0,7,0,10,5,0,2,6] [] [] t90434 = true := by
  dsimp only [t90434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127483_ok,t127484_ok,t127485_ok,t127486_ok]
  decide +kernel
def t90433 : CertTree := (.branch false t127479 [(3,t127480),(6,t127481),(8,t127482)])
theorem t90433_ok : checkTreeNode 12 85 11 [1,3,9,0,7,10,0,5,0,2,6] [] [] t90433 = true := by
  dsimp only [t90433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127479_ok,t127480_ok,t127481_ok,t127482_ok]
  decide +kernel
def t90432 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t90432_ok : checkTreeNode 12 85 11 [1,3,9,10,7,0,0,5,0,2,6] [] [] t90432 = true := by
  decide +kernel
def t90431 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t90431_ok : checkTreeNode 12 85 11 [1,3,9,0,7,0,0,5,0,2,6] [10] [] t90431 = true := by
  decide +kernel
def t90430 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t90430_ok : checkTreeNode 12 85 11 [1,3,0,7,0,0,9,5,10,2,6] [] [] t90430 = true := by
  decide +kernel
def t90429 : CertTree := (.branch false t127475 [(2,t127476),(4,t127477),(8,t127478)])
theorem t90429_ok : checkTreeNode 12 85 11 [1,3,0,7,0,10,9,5,0,2,6] [] [] t90429 = true := by
  dsimp only [t90429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127475_ok,t127476_ok,t127477_ok,t127478_ok]
  decide +kernel
def t90428 : CertTree := (.branch false t127471 [(2,t127472),(5,t127473),(8,t127474)])
theorem t90428_ok : checkTreeNode 12 85 11 [1,3,0,7,10,0,9,5,0,2,6] [] [] t90428 = true := by
  dsimp only [t90428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127471_ok,t127472_ok,t127473_ok,t127474_ok]
  decide +kernel
def t90427 : CertTree := (.conflictDup 0 3 6 8)
theorem t90427_ok : checkTreeNode 12 85 11 [1,3,10,7,0,0,9,5,0,2,6] [] [] t90427 = true := by
  decide +kernel
def t90426 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t90426_ok : checkTreeNode 12 85 11 [1,3,0,7,0,0,9,5,0,2,6] [10] [] t90426 = true := by
  decide +kernel
def t90425 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t90425_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,0,5,10,2,6] [] [] t90425 = true := by
  decide +kernel
def t90424 : CertTree := (.branch false t127467 [(2,t127468),(4,t127469),(8,t127470)])
theorem t90424_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,10,5,0,2,6] [] [] t90424 = true := by
  dsimp only [t90424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127467_ok,t127468_ok,t127469_ok,t127470_ok]
  decide +kernel
def t90423 : CertTree := (.branch false t127463 [(2,t127464),(6,t127465),(8,t127466)])
theorem t90423_ok : checkTreeNode 12 85 11 [1,3,0,7,10,9,0,5,0,2,6] [] [] t90423 = true := by
  dsimp only [t90423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127463_ok,t127464_ok,t127465_ok,t127466_ok]
  decide +kernel
def t90422 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t90422_ok : checkTreeNode 12 85 11 [1,3,10,7,0,9,0,5,0,2,6] [] [] t90422 = true := by
  decide +kernel
def t90421 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t90421_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,0,5,0,2,6] [10] [] t90421 = true := by
  decide +kernel
def t90420 : CertTree := (.dual 6 [(1,p 0x15446314318824418820c2)] [])
theorem t90420_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,0,5,10,2,6] [] [] t90420 = true := by
  decide +kernel
def t90419 : CertTree := (.branch false t127459 [(2,t127460),(5,t127461),(8,t127462)])
theorem t90419_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,10,5,0,2,6] [] [] t90419 = true := by
  dsimp only [t90419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127459_ok,t127460_ok,t127461_ok,t127462_ok]
  decide +kernel
def t90418 : CertTree := (.branch false t127455 [(2,t127456),(6,t127457),(8,t127458)])
theorem t90418_ok : checkTreeNode 12 85 11 [1,3,0,7,9,10,0,5,0,2,6] [] [] t90418 = true := by
  dsimp only [t90418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127455_ok,t127456_ok,t127457_ok,t127458_ok]
  decide +kernel
def t90417 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t90417_ok : checkTreeNode 12 85 11 [1,3,10,7,9,0,0,5,0,2,6] [] [] t90417 = true := by
  decide +kernel
def t90416 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t90416_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,0,5,0,2,6] [10] [] t90416 = true := by
  decide +kernel
def t54425 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t54425_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,0,5,9,2,6] [] [] t54425 = true := by
  decide +kernel
def t54424 : CertTree := (.branch false t90466 [(2,t90467),(3,t90468),(4,t90469),(8,t90470)])
theorem t54424_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,9,5,0,2,6] [] [] t54424 = true := by
  dsimp only [t54424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90466_ok,t90467_ok,t90468_ok,t90469_ok,t90470_ok]
  decide +kernel
def t54423 : CertTree := (.branch false t90461 [(2,t90462),(3,t90463),(6,t90464),(8,t90465)])
theorem t54423_ok : checkTreeNode 12 85 10 [1,3,0,0,9,7,0,5,0,2,6] [] [] t54423 = true := by
  dsimp only [t54423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90461_ok,t90462_ok,t90463_ok,t90464_ok,t90465_ok]
  decide +kernel
def t54422 : CertTree := (.branch false t90456 [(2,t90457),(4,t90458),(6,t90459),(8,t90460)])
theorem t54422_ok : checkTreeNode 12 85 10 [1,3,0,9,0,7,0,5,0,2,6] [] [] t54422 = true := by
  dsimp only [t54422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90456_ok,t90457_ok,t90458_ok,t90459_ok,t90460_ok]
  decide +kernel
def t54421 : CertTree := (.branch false t90451 [(3,t90452),(4,t90453),(6,t90454),(8,t90455)])
theorem t54421_ok : checkTreeNode 12 85 10 [1,3,9,0,0,7,0,5,0,2,6] [] [] t54421 = true := by
  dsimp only [t54421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90451_ok,t90452_ok,t90453_ok,t90454_ok,t90455_ok]
  decide +kernel
def t54420 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t54420_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,0,5,0,2,6] [9] [] t54420 = true := by
  decide +kernel
def t54419 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t54419_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,0,5,9,2,6] [] [] t54419 = true := by
  decide +kernel
def t54418 : CertTree := (.branch false t90446 [(2,t90447),(3,t90448),(5,t90449),(8,t90450)])
theorem t54418_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,9,5,0,2,6] [] [] t54418 = true := by
  dsimp only [t54418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90446_ok,t90447_ok,t90448_ok,t90449_ok,t90450_ok]
  decide +kernel
def t54417 : CertTree := (.branch false t90441 [(2,t90442),(3,t90443),(6,t90444),(8,t90445)])
theorem t54417_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,0,5,0,2,6] [] [] t54417 = true := by
  dsimp only [t54417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90441_ok,t90442_ok,t90443_ok,t90444_ok,t90445_ok]
  decide +kernel
def t54416 : CertTree := (.branch false t90436 [(2,t90437),(5,t90438),(6,t90439),(8,t90440)])
theorem t54416_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,0,5,0,2,6] [] [] t54416 = true := by
  dsimp only [t54416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90436_ok,t90437_ok,t90438_ok,t90439_ok,t90440_ok]
  decide +kernel
def t54415 : CertTree := (.branch false t90431 [(3,t90432),(5,t90433),(6,t90434),(8,t90435)])
theorem t54415_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,0,5,0,2,6] [] [] t54415 = true := by
  dsimp only [t54415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90431_ok,t90432_ok,t90433_ok,t90434_ok,t90435_ok]
  decide +kernel
def t54414 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t54414_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,0,5,0,2,6] [9] [] t54414 = true := by
  decide +kernel
def t54413 : CertTree := (.dual 10003 [(1429,p 0x2689e31482c418820c2),(1428,p 0x79a294a)] [])
theorem t54413_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,0,5,9,2,6] [] [] t54413 = true := by
  decide +kernel
def t54412 : CertTree := (.branch false t90426 [(2,t90427),(4,t90428),(5,t90429),(8,t90430)])
theorem t54412_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,9,5,0,2,6] [] [] t54412 = true := by
  dsimp only [t54412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90426_ok,t90427_ok,t90428_ok,t90429_ok,t90430_ok]
  decide +kernel
def t54411 : CertTree := (.branch false t90421 [(2,t90422),(4,t90423),(6,t90424),(8,t90425)])
theorem t54411_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,0,5,0,2,6] [] [] t54411 = true := by
  dsimp only [t54411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90421_ok,t90422_ok,t90423_ok,t90424_ok,t90425_ok]
  decide +kernel
def t54410 : CertTree := (.branch false t90416 [(2,t90417),(5,t90418),(6,t90419),(8,t90420)])
theorem t54410_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,0,5,0,2,6] [] [] t54410 = true := by
  dsimp only [t54410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90416_ok,t90417_ok,t90418_ok,t90419_ok,t90420_ok]
  decide +kernel
def t54409 : CertTree := (.dual 10003 [(1429,p 0x2e5a504d13c62902946),(1428,p 0x79a294a)] [])
theorem t54409_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,0,5,0,2,6] [] [] t54409 = true := by
  decide +kernel
def t54408 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t54408_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,0,5,0,2,6] [9] [] t54408 = true := by
  decide +kernel
def t29045 : CertTree := (.branch false t54420 [(2,t54421),(3,t54422),(4,t54423),(6,t54424),(8,t54425)])
theorem t29045_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,0,5,0,2,6] [] [] t29045 = true := by
  dsimp only [t29045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54420_ok,t54421_ok,t54422_ok,t54423_ok,t54424_ok,t54425_ok]
  decide +kernel
def t29044 : CertTree := (.branch false t54414 [(2,t54415),(3,t54416),(5,t54417),(6,t54418),(8,t54419)])
theorem t29044_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,0,5,0,2,6] [] [] t29044 = true := by
  dsimp only [t29044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54414_ok,t54415_ok,t54416_ok,t54417_ok,t54418_ok,t54419_ok]
  decide +kernel
def t29043 : CertTree := (.branch false t54408 [(2,t54409),(4,t54410),(5,t54411),(6,t54412),(8,t54413)])
theorem t29043_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,0,5,0,2,6] [] [] t29043 = true := by
  dsimp only [t29043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54408_ok,t54409_ok,t54410_ok,t54411_ok,t54412_ok,t54413_ok]
  decide +kernel
def t14791 : CertTree := (.advance 9 11 t29045)
theorem t14791_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,0,5,0,2,6] [] [] t14791 = true := by
  dsimp only [t14791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29045_ok]
  decide +kernel
def t14790 : CertTree := (.advance 9 11 t29044)
theorem t14790_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,0,5,0,2,6] [] [] t14790 = true := by
  dsimp only [t14790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29044_ok]
  decide +kernel
def t14789 : CertTree := (.advance 9 11 t29043)
theorem t14789_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,0,5,0,2,6] [] [] t14789 = true := by
  dsimp only [t14789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29043_ok]
  decide +kernel
def t14788 : CertTree := (.dual 40 [(2,p 0x172d282a8a268a41852082902),(4,p 0x172d282289a58841842082102),(2,p 0x226962108),(1,p 0x89a294a),(2,p 0x79a294a),(5,p 0x1a294a)] [])
theorem t14788_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,0,5,0,2,6] [] [] t14788 = true := by
  decide +kernel
def t14787 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t14787_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,0,5,0,2,6] [7] [] t14787 = true := by
  decide +kernel
def t14765 : CertTree := (.dual 10002 [(741,p 0xb9483913cb24418820c2),(740,p 0xa90838f34b1c318818c2),(1112,p 0x10840f2c91c318818c2),(1851,p 0x6962108),(1852,p 0x162108)] [])
theorem t14765_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,5,0,7,2,6] [] [] t14765 = true := by
  decide +kernel
end Pure12L85
