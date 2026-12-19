import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230474 : CertTree := (.conflictDup 1 6 6 10)
theorem t230474_ok : checkTreeNode 11 72 19 [1,7,12,5,4,6,18,3,11,2] [] [] t230474 = true := by
  decide +kernel
def t230473 : CertTree := (.dual 7 [(1,p 0x4c839841ca)] [])
theorem t230473_ok : checkTreeNode 11 72 19 [1,7,12,5,4,6,0,3,11,2] [18] [] t230473 = true := by
  decide +kernel
def t230127 : CertTree := (.conflictDup 0 3 6 8)
theorem t230127_ok : checkTreeNode 11 72 18 [1,7,12,6,4,5,17,3,11,2] [] [] t230127 = true := by
  decide +kernel
def t230126 : CertTree := (.dual 7 [(1,p 0x4c839841ca)] [])
theorem t230126_ok : checkTreeNode 11 72 18 [1,7,12,6,4,5,0,3,11,2] [17] [] t230126 = true := by
  decide +kernel
def t230125 : CertTree := (.branch false t230473 [(6,t230474)])
theorem t230125_ok : checkTreeNode 11 72 18 [1,7,12,5,4,6,0,3,11,2] [] [] t230125 = true := by
  dsimp only [t230125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230473_ok,t230474_ok]
  decide +kernel
def t229315 : CertTree := (.branch false t230126 [(6,t230127)])
theorem t229315_ok : checkTreeNode 11 72 17 [1,7,12,6,4,5,0,3,11,2] [] [] t229315 = true := by
  dsimp only [t229315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230126_ok,t230127_ok]
  decide +kernel
def t229314 : CertTree := (.advance 2 4 t230125)
theorem t229314_ok : checkTreeNode 11 72 17 [1,7,12,5,4,6,0,3,11,2] [] [] t229314 = true := by
  dsimp only [t229314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230125_ok]
  decide +kernel
def t227306 : CertTree := (.advance 7 10 t229315)
theorem t227306_ok : checkTreeNode 11 72 16 [1,7,12,6,4,5,0,3,11,2] [] [] t227306 = true := by
  dsimp only [t227306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229315_ok]
  decide +kernel
def t227305 : CertTree := (.conflictDup 2 4 6 10)
theorem t227305_ok : checkTreeNode 11 72 16 [1,6,15,12,4,5,14,3,8,2] [] [] t227305 = true := by
  decide +kernel
def t227304 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t227304_ok : checkTreeNode 11 72 16 [1,6,0,12,4,5,14,3,8,2] [15] [] t227304 = true := by
  decide +kernel
def t227303 : CertTree := (.advance 7 10 t229314)
theorem t227303_ok : checkTreeNode 11 72 16 [1,7,12,5,4,6,0,3,11,2] [] [] t227303 = true := by
  dsimp only [t227303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229314_ok]
  decide +kernel
def t227302 : CertTree := (.conflictDup 0 4 6 10)
theorem t227302_ok : checkTreeNode 11 72 16 [1,6,15,5,4,12,14,3,8,2] [] [] t227302 = true := by
  decide +kernel
def t227301 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t227301_ok : checkTreeNode 11 72 16 [1,6,0,5,4,12,14,3,8,2] [15] [] t227301 = true := by
  decide +kernel
def t223557 : CertTree := (.advance 3 6 t227306)
theorem t223557_ok : checkTreeNode 11 72 15 [1,7,12,6,4,5,0,3,11,2] [] [] t223557 = true := by
  dsimp only [t223557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227306_ok]
  decide +kernel
def t223556 : CertTree := (.conflictDup 3 6 6 9)
theorem t223556_ok : checkTreeNode 11 72 15 [1,6,0,14,4,5,12,3,8,2] [] [] t223556 = true := by
  decide +kernel
def t223555 : CertTree := (.conflictDup 1 3 5 8)
theorem t223555_ok : checkTreeNode 11 72 15 [1,6,14,0,4,5,12,3,8,2] [] [] t223555 = true := by
  decide +kernel
def t223554 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t223554_ok : checkTreeNode 11 72 15 [1,6,0,0,4,5,12,3,8,2] [14] [] t223554 = true := by
  decide +kernel
def t223553 : CertTree := (.branch false t227304 [(2,t227305)])
theorem t223553_ok : checkTreeNode 11 72 15 [1,6,0,12,4,5,14,3,8,2] [] [] t223553 = true := by
  dsimp only [t223553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227304_ok,t227305_ok]
  decide +kernel
def t223552 : CertTree := (.conflictDup 0 3 3 6)
theorem t223552_ok : checkTreeNode 11 72 15 [1,6,14,12,4,5,0,3,8,2] [] [] t223552 = true := by
  decide +kernel
def t223551 : CertTree := (.dual 3 [(1,p 0x44739818c6)] [])
theorem t223551_ok : checkTreeNode 11 72 15 [1,6,0,12,4,5,0,3,8,2] [14] [] t223551 = true := by
  decide +kernel
def t223550 : CertTree := (.conflictDup 0 3 5 7)
theorem t223550_ok : checkTreeNode 11 72 15 [1,6,12,0,4,5,14,3,8,2] [] [] t223550 = true := by
  decide +kernel
def t223549 : CertTree := (.conflictDup 1 3 3 5)
theorem t223549_ok : checkTreeNode 11 72 15 [1,6,12,14,4,5,0,3,8,2] [] [] t223549 = true := by
  decide +kernel
def t223548 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t223548_ok : checkTreeNode 11 72 15 [1,6,12,0,4,5,0,3,8,2] [14] [] t223548 = true := by
  decide +kernel
def t223547 : CertTree := (.advance 3 6 t227303)
theorem t223547_ok : checkTreeNode 11 72 15 [1,7,12,5,4,6,0,3,11,2] [] [] t223547 = true := by
  dsimp only [t223547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227303_ok]
  decide +kernel
def t223546 : CertTree := (.conflictDup 3 6 6 9)
theorem t223546_ok : checkTreeNode 11 72 15 [1,6,0,5,4,14,12,3,8,2] [] [] t223546 = true := by
  decide +kernel
def t223545 : CertTree := (.conflictDup 1 4 6 10)
theorem t223545_ok : checkTreeNode 11 72 15 [1,6,14,5,4,0,12,3,8,2] [] [] t223545 = true := by
  decide +kernel
def t223544 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t223544_ok : checkTreeNode 11 72 15 [1,6,0,5,4,0,12,3,8,2] [14] [] t223544 = true := by
  decide +kernel
def t223543 : CertTree := (.branch false t227301 [(2,t227302)])
theorem t223543_ok : checkTreeNode 11 72 15 [1,6,0,5,4,12,14,3,8,2] [] [] t223543 = true := by
  dsimp only [t223543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227301_ok,t227302_ok]
  decide +kernel
def t223542 : CertTree := (.conflictDup 0 3 3 6)
theorem t223542_ok : checkTreeNode 11 72 15 [1,6,14,5,4,12,0,3,8,2] [] [] t223542 = true := by
  decide +kernel
def t223541 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t223541_ok : checkTreeNode 11 72 15 [1,6,0,5,4,12,0,3,8,2] [14] [] t223541 = true := by
  decide +kernel
def t223540 : CertTree := (.conflictDup 1 5 6 10)
theorem t223540_ok : checkTreeNode 11 72 15 [1,6,12,5,4,0,14,3,8,2] [] [] t223540 = true := by
  decide +kernel
def t223539 : CertTree := (.conflictDup 1 3 4 6)
theorem t223539_ok : checkTreeNode 11 72 15 [1,6,12,5,4,14,0,3,8,2] [] [] t223539 = true := by
  decide +kernel
def t223538 : CertTree := (.dual 2 [(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t223538_ok : checkTreeNode 11 72 15 [1,6,12,5,4,0,0,3,8,2] [14] [] t223538 = true := by
  decide +kernel
def t223537 : CertTree := (.conflictDup 3 6 6 10)
theorem t223537_ok : checkTreeNode 11 72 15 [1,6,0,5,4,14,8,3,10,2] [] [] t223537 = true := by
  decide +kernel
def t223536 : CertTree := (.conflictDup 2 5 6 10)
theorem t223536_ok : checkTreeNode 11 72 15 [1,6,14,5,4,0,8,3,10,2] [] [] t223536 = true := by
  decide +kernel
def t223535 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t223535_ok : checkTreeNode 11 72 15 [1,6,0,5,4,0,8,3,10,2] [14] [] t223535 = true := by
  decide +kernel
def t214661 : CertTree := (.advance 7 9 t223557)
theorem t214661_ok : checkTreeNode 11 72 14 [1,7,12,6,4,5,0,3,11,2] [] [] t214661 = true := by
  dsimp only [t214661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223557_ok]
  decide +kernel
def t214660 : CertTree := (.branch false t223554 [(2,t223555),(3,t223556)])
theorem t214660_ok : checkTreeNode 11 72 14 [1,6,0,0,4,5,12,3,8,2] [] [] t214660 = true := by
  dsimp only [t214660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223554_ok,t223555_ok,t223556_ok]
  decide +kernel
def t214659 : CertTree := (.branch false t223551 [(2,t223552),(6,t223553)])
theorem t214659_ok : checkTreeNode 11 72 14 [1,6,0,12,4,5,0,3,8,2] [] [] t214659 = true := by
  dsimp only [t214659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223551_ok,t223552_ok,t223553_ok]
  decide +kernel
def t214658 : CertTree := (.branch false t223548 [(3,t223549),(6,t223550)])
theorem t214658_ok : checkTreeNode 11 72 14 [1,6,12,0,4,5,0,3,8,2] [] [] t214658 = true := by
  dsimp only [t214658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223548_ok,t223549_ok,t223550_ok]
  decide +kernel
def t214657 : CertTree := (.advance 7 9 t223547)
theorem t214657_ok : checkTreeNode 11 72 14 [1,7,12,5,4,6,0,3,11,2] [] [] t214657 = true := by
  dsimp only [t214657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223547_ok]
  decide +kernel
def t214656 : CertTree := (.branch false t223544 [(2,t223545),(5,t223546)])
theorem t214656_ok : checkTreeNode 11 72 14 [1,6,0,5,4,0,12,3,8,2] [] [] t214656 = true := by
  dsimp only [t214656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223544_ok,t223545_ok,t223546_ok]
  decide +kernel
def t214655 : CertTree := (.branch false t223541 [(2,t223542),(6,t223543)])
theorem t214655_ok : checkTreeNode 11 72 14 [1,6,0,5,4,12,0,3,8,2] [] [] t214655 = true := by
  dsimp only [t214655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223541_ok,t223542_ok,t223543_ok]
  decide +kernel
def t214654 : CertTree := (.branch false t223538 [(5,t223539),(6,t223540)])
theorem t214654_ok : checkTreeNode 11 72 14 [1,6,12,5,4,0,0,3,8,2] [] [] t214654 = true := by
  dsimp only [t214654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223538_ok,t223539_ok,t223540_ok]
  decide +kernel
def t214653 : CertTree := (.branch false t223535 [(2,t223536),(5,t223537)])
theorem t214653_ok : checkTreeNode 11 72 14 [1,6,0,5,4,0,8,3,10,2] [] [] t214653 = true := by
  dsimp only [t214653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223535_ok,t223536_ok,t223537_ok]
  decide +kernel
def t196485 : CertTree := (.conflictDup 3 6 6 8)
theorem t196485_ok : checkTreeNode 11 72 13 [1,7,0,6,4,5,12,3,11,2] [] [] t196485 = true := by
  decide +kernel
def t196484 : CertTree := (.advance 8 10 t214661)
theorem t196484_ok : checkTreeNode 11 72 13 [1,7,12,6,4,5,0,3,11,2] [] [] t196484 = true := by
  dsimp only [t196484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214661_ok]
  decide +kernel
def t196483 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t196483_ok : checkTreeNode 11 72 13 [1,7,0,6,4,5,0,3,11,2] [12] [] t196483 = true := by
  decide +kernel
def t196482 : CertTree := (.conflictDup 6 8 8 10)
theorem t196482_ok : checkTreeNode 11 72 13 [1,7,0,6,4,5,11,3,12,2] [] [] t196482 = true := by
  decide +kernel
def t196481 : CertTree := (.conflictDup 1 3 5 8)
theorem t196481_ok : checkTreeNode 11 72 13 [1,7,12,6,4,5,11,3,0,2] [] [] t196481 = true := by
  decide +kernel
def t196480 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t196480_ok : checkTreeNode 11 72 13 [1,7,0,6,4,5,11,3,0,2] [12] [] t196480 = true := by
  decide +kernel
def t196479 : CertTree := (.conflictDup 2 4 7 10)
theorem t196479_ok : checkTreeNode 11 72 13 [1,7,11,6,4,5,0,3,12,2] [] [] t196479 = true := by
  decide +kernel
def t196478 : CertTree := (.conflictDup 3 6 6 8)
theorem t196478_ok : checkTreeNode 11 72 13 [1,7,11,6,4,5,12,3,0,2] [] [] t196478 = true := by
  decide +kernel
def t196477 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t196477_ok : checkTreeNode 11 72 13 [1,7,11,6,4,5,0,3,0,2] [12] [] t196477 = true := by
  decide +kernel
def t196476 : CertTree := (.advance 7 10 t214660)
theorem t196476_ok : checkTreeNode 11 72 13 [1,6,0,0,4,5,12,3,8,2] [] [] t196476 = true := by
  dsimp only [t196476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214660_ok]
  decide +kernel
def t196475 : CertTree := (.advance 7 10 t214659)
theorem t196475_ok : checkTreeNode 11 72 13 [1,6,0,12,4,5,0,3,8,2] [] [] t196475 = true := by
  dsimp only [t196475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214659_ok]
  decide +kernel
def t196474 : CertTree := (.advance 7 10 t214658)
theorem t196474_ok : checkTreeNode 11 72 13 [1,6,12,0,4,5,0,3,8,2] [] [] t196474 = true := by
  dsimp only [t196474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214658_ok]
  decide +kernel
def t196473 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t196473_ok : checkTreeNode 11 72 13 [1,6,0,0,4,5,0,3,8,2] [12] [] t196473 = true := by
  decide +kernel
def t196472 : CertTree := (.conflictDup 3 5 8 10)
theorem t196472_ok : checkTreeNode 11 72 13 [1,6,0,10,4,5,8,3,12,2] [] [] t196472 = true := by
  decide +kernel
def t196471 : CertTree := (.conflictDup 0 3 3 6)
theorem t196471_ok : checkTreeNode 11 72 13 [1,6,12,10,4,5,8,3,0,2] [] [] t196471 = true := by
  decide +kernel
def t196470 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t196470_ok : checkTreeNode 11 72 13 [1,6,0,10,4,5,8,3,0,2] [12] [] t196470 = true := by
  decide +kernel
def t196469 : CertTree := (.conflictDup 3 6 6 8)
theorem t196469_ok : checkTreeNode 11 72 13 [1,7,0,5,4,6,12,3,11,2] [] [] t196469 = true := by
  decide +kernel
def t196468 : CertTree := (.advance 8 10 t214657)
theorem t196468_ok : checkTreeNode 11 72 13 [1,7,12,5,4,6,0,3,11,2] [] [] t196468 = true := by
  dsimp only [t196468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214657_ok]
  decide +kernel
def t196467 : CertTree := (.dual 9997 [(833,p 0xa90730839439c834618830c2),(2500,p 0x39ce)] [])
theorem t196467_ok : checkTreeNode 11 72 13 [1,7,0,5,4,6,0,3,11,2] [12] [] t196467 = true := by
  decide +kernel
def t196466 : CertTree := (.conflictDup 6 8 8 10)
theorem t196466_ok : checkTreeNode 11 72 13 [1,7,0,5,4,6,11,3,12,2] [] [] t196466 = true := by
  decide +kernel
def t196465 : CertTree := (.conflictDup 0 3 5 8)
theorem t196465_ok : checkTreeNode 11 72 13 [1,7,12,5,4,6,11,3,0,2] [] [] t196465 = true := by
  decide +kernel
def t196464 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t196464_ok : checkTreeNode 11 72 13 [1,7,0,5,4,6,11,3,0,2] [12] [] t196464 = true := by
  decide +kernel
def t196463 : CertTree := (.conflictDup 3 6 7 9)
theorem t196463_ok : checkTreeNode 11 72 13 [1,7,11,5,4,6,0,3,12,2] [] [] t196463 = true := by
  decide +kernel
def t196462 : CertTree := (.conflictDup 3 6 6 8)
theorem t196462_ok : checkTreeNode 11 72 13 [1,7,11,5,4,6,12,3,0,2] [] [] t196462 = true := by
  decide +kernel
def t196461 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t196461_ok : checkTreeNode 11 72 13 [1,7,11,5,4,6,0,3,0,2] [12] [] t196461 = true := by
  decide +kernel
def t196460 : CertTree := (.advance 7 10 t214656)
theorem t196460_ok : checkTreeNode 11 72 13 [1,6,0,5,4,0,12,3,8,2] [] [] t196460 = true := by
  dsimp only [t196460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214656_ok]
  decide +kernel
def t196459 : CertTree := (.advance 7 10 t214655)
theorem t196459_ok : checkTreeNode 11 72 13 [1,6,0,5,4,12,0,3,8,2] [] [] t196459 = true := by
  dsimp only [t196459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214655_ok]
  decide +kernel
def t196458 : CertTree := (.advance 7 10 t214654)
theorem t196458_ok : checkTreeNode 11 72 13 [1,6,12,5,4,0,0,3,8,2] [] [] t196458 = true := by
  dsimp only [t196458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214654_ok]
  decide +kernel
def t196457 : CertTree := (.dual 4 [(1,p 0x89a318a24318818c2),(2,p 0x1e318c)] [])
theorem t196457_ok : checkTreeNode 11 72 13 [1,6,0,5,4,0,0,3,8,2] [12] [] t196457 = true := by
  decide +kernel
def t196456 : CertTree := (.advance 7 9 t214653)
theorem t196456_ok : checkTreeNode 11 72 13 [1,6,0,5,4,0,8,3,10,2] [] [] t196456 = true := by
  dsimp only [t196456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214653_ok]
  decide +kernel
def t196455 : CertTree := (.conflictDup 4 6 8 10)
theorem t196455_ok : checkTreeNode 11 72 13 [1,6,0,5,4,10,8,3,12,2] [] [] t196455 = true := by
  decide +kernel
def t196454 : CertTree := (.conflictDup 2 5 5 8)
theorem t196454_ok : checkTreeNode 11 72 13 [1,6,12,5,4,10,8,3,0,2] [] [] t196454 = true := by
  decide +kernel
def t196453 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t196453_ok : checkTreeNode 11 72 13 [1,6,0,5,4,10,8,3,0,2] [12] [] t196453 = true := by
  decide +kernel
def t196452 : CertTree := (.conflictDup 0 3 7 10)
theorem t196452_ok : checkTreeNode 11 72 13 [1,6,10,5,4,0,8,3,12,2] [] [] t196452 = true := by
  decide +kernel
def t196451 : CertTree := (.conflictDup 1 3 4 6)
theorem t196451_ok : checkTreeNode 11 72 13 [1,6,10,5,4,12,8,3,0,2] [] [] t196451 = true := by
  decide +kernel
def t196450 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t196450_ok : checkTreeNode 11 72 13 [1,6,10,5,4,0,8,3,0,2] [12] [] t196450 = true := by
  decide +kernel
def t168032 : CertTree := (.branch false t196483 [(2,t196484),(6,t196485)])
theorem t168032_ok : checkTreeNode 11 72 12 [1,7,0,6,4,5,0,3,11,2] [] [] t168032 = true := by
  dsimp only [t168032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196483_ok,t196484_ok,t196485_ok]
  decide +kernel
def t168031 : CertTree := (.branch false t196480 [(2,t196481),(8,t196482)])
theorem t168031_ok : checkTreeNode 11 72 12 [1,7,0,6,4,5,11,3,0,2] [] [] t168031 = true := by
  dsimp only [t168031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196480_ok,t196481_ok,t196482_ok]
  decide +kernel
def t168030 : CertTree := (.branch false t196477 [(6,t196478),(8,t196479)])
theorem t168030_ok : checkTreeNode 11 72 12 [1,7,11,6,4,5,0,3,0,2] [] [] t168030 = true := by
  dsimp only [t168030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196477_ok,t196478_ok,t196479_ok]
  decide +kernel
def t168029 : CertTree := (.dual 11 [(1,p 0x54a4a0a94730839439c834518828c2)] [])
theorem t168029_ok : checkTreeNode 11 72 12 [1,7,0,6,4,5,0,3,0,2] [11] [] t168029 = true := by
  decide +kernel
def t168028 : CertTree := (.branch false t196473 [(2,t196474),(3,t196475),(6,t196476)])
theorem t168028_ok : checkTreeNode 11 72 12 [1,6,0,0,4,5,0,3,8,2] [] [] t168028 = true := by
  dsimp only [t168028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196473_ok,t196474_ok,t196475_ok,t196476_ok]
  decide +kernel
def t168027 : CertTree := (.branch false t196470 [(2,t196471),(8,t196472)])
theorem t168027_ok : checkTreeNode 11 72 12 [1,6,0,10,4,5,8,3,0,2] [] [] t168027 = true := by
  dsimp only [t168027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196470_ok,t196471_ok,t196472_ok]
  decide +kernel
def t168026 : CertTree := (.conflictDup 6 8 8 10)
theorem t168026_ok : checkTreeNode 11 72 12 [1,6,0,8,4,5,10,3,11,2] [] [] t168026 = true := by
  decide +kernel
def t168025 : CertTree := (.conflictDup 0 3 5 8)
theorem t168025_ok : checkTreeNode 11 72 12 [1,6,11,8,4,5,10,3,0,2] [] [] t168025 = true := by
  decide +kernel
def t168024 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t168024_ok : checkTreeNode 11 72 12 [1,6,0,8,4,5,10,3,0,2] [11] [] t168024 = true := by
  decide +kernel
def t168023 : CertTree := (.branch false t196467 [(2,t196468),(6,t196469)])
theorem t168023_ok : checkTreeNode 11 72 12 [1,7,0,5,4,6,0,3,11,2] [] [] t168023 = true := by
  dsimp only [t168023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196467_ok,t196468_ok,t196469_ok]
  decide +kernel
def t168022 : CertTree := (.branch false t196464 [(2,t196465),(8,t196466)])
theorem t168022_ok : checkTreeNode 11 72 12 [1,7,0,5,4,6,11,3,0,2] [] [] t168022 = true := by
  dsimp only [t168022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196464_ok,t196465_ok,t196466_ok]
  decide +kernel
def t168021 : CertTree := (.branch false t196461 [(6,t196462),(8,t196463)])
theorem t168021_ok : checkTreeNode 11 72 12 [1,7,11,5,4,6,0,3,0,2] [] [] t168021 = true := by
  dsimp only [t168021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196461_ok,t196462_ok,t196463_ok]
  decide +kernel
def t168020 : CertTree := (.dual 11 [(1,p 0x54a4a0a94730839439c834518828c2)] [])
theorem t168020_ok : checkTreeNode 11 72 12 [1,7,0,5,4,6,0,3,0,2] [11] [] t168020 = true := by
  decide +kernel
def t168019 : CertTree := (.branch false t196457 [(2,t196458),(5,t196459),(6,t196460)])
theorem t168019_ok : checkTreeNode 11 72 12 [1,6,0,5,4,0,0,3,8,2] [] [] t168019 = true := by
  dsimp only [t168019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196457_ok,t196458_ok,t196459_ok,t196460_ok]
  decide +kernel
def t168018 : CertTree := (.advance 8 10 t196456)
theorem t168018_ok : checkTreeNode 11 72 12 [1,6,0,5,4,0,8,3,10,2] [] [] t168018 = true := by
  dsimp only [t168018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196456_ok]
  decide +kernel
def t168017 : CertTree := (.branch false t196453 [(2,t196454),(8,t196455)])
theorem t168017_ok : checkTreeNode 11 72 12 [1,6,0,5,4,10,8,3,0,2] [] [] t168017 = true := by
  dsimp only [t168017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196453_ok,t196454_ok,t196455_ok]
  decide +kernel
def t168016 : CertTree := (.branch false t196450 [(5,t196451),(8,t196452)])
theorem t168016_ok : checkTreeNode 11 72 12 [1,6,10,5,4,0,8,3,0,2] [] [] t168016 = true := by
  dsimp only [t168016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196450_ok,t196451_ok,t196452_ok]
  decide +kernel
def t168015 : CertTree := (.conflictDup 6 8 8 10)
theorem t168015_ok : checkTreeNode 11 72 12 [1,6,0,5,4,8,10,3,11,2] [] [] t168015 = true := by
  decide +kernel
def t168014 : CertTree := (.conflictDup 0 3 5 7)
theorem t168014_ok : checkTreeNode 11 72 12 [1,6,11,5,4,8,10,3,0,2] [] [] t168014 = true := by
  decide +kernel
def t168013 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t168013_ok : checkTreeNode 11 72 12 [1,6,0,5,4,8,10,3,0,2] [11] [] t168013 = true := by
  decide +kernel
def t168012 : CertTree := (.conflictDup 0 3 8 10)
theorem t168012_ok : checkTreeNode 11 72 12 [1,7,5,0,4,10,6,3,11,2] [] [] t168012 = true := by
  decide +kernel
def t168011 : CertTree := (.conflictDup 2 4 5 7)
theorem t168011_ok : checkTreeNode 11 72 12 [1,7,5,11,4,10,6,3,0,2] [] [] t168011 = true := by
  decide +kernel
def t168010 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t168010_ok : checkTreeNode 11 72 12 [1,7,5,0,4,10,6,3,0,2] [11] [] t168010 = true := by
  decide +kernel
def t168009 : CertTree := (.conflictDup 0 3 8 10)
theorem t168009_ok : checkTreeNode 11 72 12 [1,7,5,10,4,0,6,3,11,2] [] [] t168009 = true := by
  decide +kernel
def t168008 : CertTree := (.conflictDup 2 4 4 6)
theorem t168008_ok : checkTreeNode 11 72 12 [1,7,5,10,4,11,6,3,0,2] [] [] t168008 = true := by
  decide +kernel
def t168007 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t168007_ok : checkTreeNode 11 72 12 [1,7,5,10,4,0,6,3,0,2] [11] [] t168007 = true := by
  decide +kernel
def t168006 : CertTree := (.conflictDup 3 5 8 10)
theorem t168006_ok : checkTreeNode 11 72 12 [1,5,0,9,4,8,7,3,11,2] [] [] t168006 = true := by
  decide +kernel
def t168005 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t168005_ok : checkTreeNode 11 72 12 [1,5,11,9,4,8,7,3,0,2] [] [] t168005 = true := by
  decide +kernel
def t168004 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t168004_ok : checkTreeNode 11 72 12 [1,5,0,9,4,8,7,3,0,2] [11] [] t168004 = true := by
  decide +kernel
def t168003 : CertTree := (.conflictDup 4 6 8 10)
theorem t168003_ok : checkTreeNode 11 72 12 [1,5,0,8,4,9,7,3,11,2] [] [] t168003 = true := by
  decide +kernel
def t168002 : CertTree := (.conflictDup 2 4 5 8)
theorem t168002_ok : checkTreeNode 11 72 12 [1,5,11,8,4,9,7,3,0,2] [] [] t168002 = true := by
  decide +kernel
def t168001 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t168001_ok : checkTreeNode 11 72 12 [1,5,0,8,4,9,7,3,0,2] [11] [] t168001 = true := by
  decide +kernel
def t168000 : CertTree := (.conflictDup 1 3 7 9)
theorem t168000_ok : checkTreeNode 11 72 12 [1,5,9,8,4,0,7,3,11,2] [] [] t168000 = true := by
  decide +kernel
def t167999 : CertTree := (.conflictDup 2 5 5 8)
theorem t167999_ok : checkTreeNode 11 72 12 [1,5,9,8,4,11,7,3,0,2] [] [] t167999 = true := by
  decide +kernel
def t167998 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167998_ok : checkTreeNode 11 72 12 [1,5,9,8,4,0,7,3,0,2] [11] [] t167998 = true := by
  decide +kernel
def t131475 : CertTree := (.branch false t168029 [(2,t168030),(6,t168031),(8,t168032)])
theorem t131475_ok : checkTreeNode 11 72 11 [1,7,0,6,4,5,0,3,0,2] [] [] t131475 = true := by
  dsimp only [t131475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168029_ok,t168030_ok,t168031_ok,t168032_ok]
  decide +kernel
def t131474 : CertTree := (.conflictDup 1 3 7 9)
theorem t131474_ok : checkTreeNode 11 72 11 [1,7,6,0,4,5,0,3,10,2] [] [] t131474 = true := by
  decide +kernel
def t131473 : CertTree := (.conflictDup 1 3 6 8)
theorem t131473_ok : checkTreeNode 11 72 11 [1,7,6,0,4,5,10,3,0,2] [] [] t131473 = true := by
  decide +kernel
def t131472 : CertTree := (.conflictDup 0 3 3 5)
theorem t131472_ok : checkTreeNode 11 72 11 [1,7,6,10,4,5,0,3,0,2] [] [] t131472 = true := by
  decide +kernel
def t131471 : CertTree := (.dual 5 [(1,p 0x1529282241cc1ce51a2906)] [])
theorem t131471_ok : checkTreeNode 11 72 11 [1,7,6,0,4,5,0,3,0,2] [10] [] t131471 = true := by
  decide +kernel
def t131470 : CertTree := (.advance 7 9 t168028)
theorem t131470_ok : checkTreeNode 11 72 11 [1,6,0,0,4,5,0,3,8,2] [] [] t131470 = true := by
  dsimp only [t131470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168028_ok]
  decide +kernel
def t131469 : CertTree := (.conflictDup 5 7 7 9)
theorem t131469_ok : checkTreeNode 11 72 11 [1,6,0,0,4,5,8,3,10,2] [] [] t131469 = true := by
  decide +kernel
def t131468 : CertTree := (.advance 6 8 t168027)
theorem t131468_ok : checkTreeNode 11 72 11 [1,6,0,10,4,5,8,3,0,2] [] [] t131468 = true := by
  dsimp only [t131468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168027_ok]
  decide +kernel
def t131467 : CertTree := (.conflictDup 1 3 5 8)
theorem t131467_ok : checkTreeNode 11 72 11 [1,6,10,0,4,5,8,3,0,2] [] [] t131467 = true := by
  decide +kernel
def t131466 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t131466_ok : checkTreeNode 11 72 11 [1,6,0,0,4,5,8,3,0,2] [10] [] t131466 = true := by
  decide +kernel
def t131465 : CertTree := (.conflictDup 3 5 8 10)
theorem t131465_ok : checkTreeNode 11 72 11 [1,6,0,8,4,5,0,3,10,2] [] [] t131465 = true := by
  decide +kernel
def t131464 : CertTree := (.branch false t168024 [(2,t168025),(8,t168026)])
theorem t131464_ok : checkTreeNode 11 72 11 [1,6,0,8,4,5,10,3,0,2] [] [] t131464 = true := by
  dsimp only [t131464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168024_ok,t168025_ok,t168026_ok]
  decide +kernel
def t131463 : CertTree := (.conflictDup 0 3 3 6)
theorem t131463_ok : checkTreeNode 11 72 11 [1,6,10,8,4,5,0,3,0,2] [] [] t131463 = true := by
  decide +kernel
def t131462 : CertTree := (.dual 10006 [(556,p 0x54a4a0a94730a39441c834618830c2),(1111,p 0x1529281e39cc1c318818c2)] [])
theorem t131462_ok : checkTreeNode 11 72 11 [1,6,0,8,4,5,0,3,0,2] [10] [] t131462 = true := by
  decide +kernel
def t131461 : CertTree := (.conflictDup 0 3 7 10)
theorem t131461_ok : checkTreeNode 11 72 11 [1,6,8,0,4,5,0,3,10,2] [] [] t131461 = true := by
  decide +kernel
def t131460 : CertTree := (.conflictDup 0 3 5 7)
theorem t131460_ok : checkTreeNode 11 72 11 [1,6,8,0,4,5,10,3,0,2] [] [] t131460 = true := by
  decide +kernel
def t131459 : CertTree := (.conflictDup 1 3 3 5)
theorem t131459_ok : checkTreeNode 11 72 11 [1,6,8,10,4,5,0,3,0,2] [] [] t131459 = true := by
  decide +kernel
def t131458 : CertTree := (.dual 10000 [(714,p 0x54a4a0a90730839468c41852082902),(1429,p 0x2a52504473982908)] [])
theorem t131458_ok : checkTreeNode 11 72 11 [1,6,8,0,4,5,0,3,0,2] [10] [] t131458 = true := by
  decide +kernel
def t131457 : CertTree := (.branch false t168020 [(2,t168021),(6,t168022),(8,t168023)])
theorem t131457_ok : checkTreeNode 11 72 11 [1,7,0,5,4,6,0,3,0,2] [] [] t131457 = true := by
  dsimp only [t131457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168020_ok,t168021_ok,t168022_ok,t168023_ok]
  decide +kernel
def t131456 : CertTree := (.advance 7 9 t168019)
theorem t131456_ok : checkTreeNode 11 72 11 [1,6,0,5,4,0,0,3,8,2] [] [] t131456 = true := by
  dsimp only [t131456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168019_ok]
  decide +kernel
def t131455 : CertTree := (.advance 6 8 t168018)
theorem t131455_ok : checkTreeNode 11 72 11 [1,6,0,5,4,0,8,3,10,2] [] [] t131455 = true := by
  dsimp only [t131455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168018_ok]
  decide +kernel
def t131454 : CertTree := (.advance 6 8 t168017)
theorem t131454_ok : checkTreeNode 11 72 11 [1,6,0,5,4,10,8,3,0,2] [] [] t131454 = true := by
  dsimp only [t131454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168017_ok]
  decide +kernel
def t131453 : CertTree := (.advance 6 8 t168016)
theorem t131453_ok : checkTreeNode 11 72 11 [1,6,10,5,4,0,8,3,0,2] [] [] t131453 = true := by
  dsimp only [t131453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168016_ok]
  decide +kernel
def t131452 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t131452_ok : checkTreeNode 11 72 11 [1,6,0,5,4,0,8,3,0,2] [10] [] t131452 = true := by
  decide +kernel
def t131451 : CertTree := (.conflictDup 4 6 8 10)
theorem t131451_ok : checkTreeNode 11 72 11 [1,6,0,5,4,8,0,3,10,2] [] [] t131451 = true := by
  decide +kernel
def t131450 : CertTree := (.branch false t168013 [(2,t168014),(8,t168015)])
theorem t131450_ok : checkTreeNode 11 72 11 [1,6,0,5,4,8,10,3,0,2] [] [] t131450 = true := by
  dsimp only [t131450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168013_ok,t168014_ok,t168015_ok]
  decide +kernel
def t131449 : CertTree := (.conflictDup 0 3 3 6)
theorem t131449_ok : checkTreeNode 11 72 11 [1,6,10,5,4,8,0,3,0,2] [] [] t131449 = true := by
  decide +kernel
def t131448 : CertTree := (.dual 10000 [(714,p 0x54a4a0a90730839441c834518828c2),(1429,p 0xa94940839c20c6)] [])
theorem t131448_ok : checkTreeNode 11 72 11 [1,6,0,5,4,8,0,3,0,2] [10] [] t131448 = true := by
  decide +kernel
def t131447 : CertTree := (.conflictDup 1 3 8 10)
theorem t131447_ok : checkTreeNode 11 72 11 [1,7,5,0,4,0,6,3,10,2] [] [] t131447 = true := by
  decide +kernel
def t131446 : CertTree := (.branch false t168010 [(3,t168011),(8,t168012)])
theorem t131446_ok : checkTreeNode 11 72 11 [1,7,5,0,4,10,6,3,0,2] [] [] t131446 = true := by
  dsimp only [t131446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168010_ok,t168011_ok,t168012_ok]
  decide +kernel
def t131445 : CertTree := (.branch false t168007 [(5,t168008),(8,t168009)])
theorem t131445_ok : checkTreeNode 11 72 11 [1,7,5,10,4,0,6,3,0,2] [] [] t131445 = true := by
  dsimp only [t131445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168007_ok,t168008_ok,t168009_ok]
  decide +kernel
def t131444 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t131444_ok : checkTreeNode 11 72 11 [1,7,5,0,4,0,6,3,0,2] [10] [] t131444 = true := by
  decide +kernel
def t131443 : CertTree := (.branch false t168004 [(2,t168005),(8,t168006)])
theorem t131443_ok : checkTreeNode 11 72 11 [1,5,0,9,4,8,7,3,0,2] [] [] t131443 = true := by
  dsimp only [t131443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168004_ok,t168005_ok,t168006_ok]
  decide +kernel
def t131442 : CertTree := (.branch false t168001 [(2,t168002),(8,t168003)])
theorem t131442_ok : checkTreeNode 11 72 11 [1,5,0,8,4,9,7,3,0,2] [] [] t131442 = true := by
  dsimp only [t131442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168001_ok,t168002_ok,t168003_ok]
  decide +kernel
def t131441 : CertTree := (.branch false t167998 [(5,t167999),(8,t168000)])
theorem t131441_ok : checkTreeNode 11 72 11 [1,5,9,8,4,0,7,3,0,2] [] [] t131441 = true := by
  dsimp only [t131441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167998_ok,t167999_ok,t168000_ok]
  decide +kernel
def t131440 : CertTree := (.conflictDup 3 5 8 10)
theorem t131440_ok : checkTreeNode 11 72 11 [1,5,9,8,4,7,0,3,10,2] [] [] t131440 = true := by
  decide +kernel
def t131439 : CertTree := (.conflictDup 2 4 5 7)
theorem t131439_ok : checkTreeNode 11 72 11 [1,5,9,8,4,7,10,3,0,2] [] [] t131439 = true := by
  decide +kernel
def t131438 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t131438_ok : checkTreeNode 11 72 11 [1,5,9,8,4,7,0,3,0,2] [10] [] t131438 = true := by
  decide +kernel
def t131437 : CertTree := (.conflictDup 6 8 8 10)
theorem t131437_ok : checkTreeNode 11 72 11 [1,5,8,0,4,7,9,3,10,2] [] [] t131437 = true := by
  decide +kernel
def t131436 : CertTree := (.conflictDup 1 4 4 8)
theorem t131436_ok : checkTreeNode 11 72 11 [1,5,8,10,4,7,9,3,0,2] [] [] t131436 = true := by
  decide +kernel
def t131435 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t131435_ok : checkTreeNode 11 72 11 [1,5,8,0,4,7,9,3,0,2] [10] [] t131435 = true := by
  decide +kernel
def t131434 : CertTree := (.conflictDup 6 8 8 10)
theorem t131434_ok : checkTreeNode 11 72 11 [1,5,8,7,4,0,9,3,10,2] [] [] t131434 = true := by
  decide +kernel
def t131433 : CertTree := (.conflictDup 2 5 5 7)
theorem t131433_ok : checkTreeNode 11 72 11 [1,5,8,7,4,10,9,3,0,2] [] [] t131433 = true := by
  decide +kernel
def t131432 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t131432_ok : checkTreeNode 11 72 11 [1,5,8,7,4,0,9,3,0,2] [10] [] t131432 = true := by
  decide +kernel
def t91838 : CertTree := (.advance 3 5 t131475)
theorem t91838_ok : checkTreeNode 11 72 10 [1,7,0,6,4,5,0,3,0,2] [] [] t91838 = true := by
  dsimp only [t91838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131475_ok]
  decide +kernel
def t91837 : CertTree := (.branch false t131471 [(3,t131472),(6,t131473),(8,t131474)])
theorem t91837_ok : checkTreeNode 11 72 10 [1,7,6,0,4,5,0,3,0,2] [] [] t91837 = true := by
  dsimp only [t91837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131471_ok,t131472_ok,t131473_ok,t131474_ok]
  decide +kernel
def t91836 : CertTree := (.advance 8 10 t131470)
theorem t91836_ok : checkTreeNode 11 72 10 [1,6,0,0,4,5,0,3,8,2] [] [] t91836 = true := by
  dsimp only [t91836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131470_ok]
  decide +kernel
def t91835 : CertTree := (.branch false t131466 [(2,t131467),(3,t131468),(8,t131469)])
theorem t91835_ok : checkTreeNode 11 72 10 [1,6,0,0,4,5,8,3,0,2] [] [] t91835 = true := by
  dsimp only [t91835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131466_ok,t131467_ok,t131468_ok,t131469_ok]
  decide +kernel
def t91834 : CertTree := (.branch false t131462 [(2,t131463),(6,t131464),(8,t131465)])
theorem t91834_ok : checkTreeNode 11 72 10 [1,6,0,8,4,5,0,3,0,2] [] [] t91834 = true := by
  dsimp only [t91834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131462_ok,t131463_ok,t131464_ok,t131465_ok]
  decide +kernel
def t91833 : CertTree := (.branch false t131458 [(3,t131459),(6,t131460),(8,t131461)])
theorem t91833_ok : checkTreeNode 11 72 10 [1,6,8,0,4,5,0,3,0,2] [] [] t91833 = true := by
  dsimp only [t91833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131458_ok,t131459_ok,t131460_ok,t131461_ok]
  decide +kernel
def t91832 : CertTree := (.advance 4 6 t131457)
theorem t91832_ok : checkTreeNode 11 72 10 [1,7,0,5,4,6,0,3,0,2] [] [] t91832 = true := by
  dsimp only [t91832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131457_ok]
  decide +kernel
def t91831 : CertTree := (.advance 8 10 t131456)
theorem t91831_ok : checkTreeNode 11 72 10 [1,6,0,5,4,0,0,3,8,2] [] [] t91831 = true := by
  dsimp only [t91831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131456_ok]
  decide +kernel
def t91830 : CertTree := (.branch false t131452 [(2,t131453),(5,t131454),(8,t131455)])
theorem t91830_ok : checkTreeNode 11 72 10 [1,6,0,5,4,0,8,3,0,2] [] [] t91830 = true := by
  dsimp only [t91830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131452_ok,t131453_ok,t131454_ok,t131455_ok]
  decide +kernel
def t91829 : CertTree := (.branch false t131448 [(2,t131449),(6,t131450),(8,t131451)])
theorem t91829_ok : checkTreeNode 11 72 10 [1,6,0,5,4,8,0,3,0,2] [] [] t91829 = true := by
  dsimp only [t91829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131448_ok,t131449_ok,t131450_ok,t131451_ok]
  decide +kernel
def t91828 : CertTree := (.branch false t131444 [(3,t131445),(5,t131446),(8,t131447)])
theorem t91828_ok : checkTreeNode 11 72 10 [1,7,5,0,4,0,6,3,0,2] [] [] t91828 = true := by
  dsimp only [t91828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131444_ok,t131445_ok,t131446_ok,t131447_ok]
  decide +kernel
def t91827 : CertTree := (.conflictDup 1 3 7 9)
theorem t91827_ok : checkTreeNode 11 72 10 [1,7,5,0,4,6,0,3,9,2] [] [] t91827 = true := by
  decide +kernel
def t91826 : CertTree := (.conflictDup 1 3 6 8)
theorem t91826_ok : checkTreeNode 11 72 10 [1,7,5,0,4,6,9,3,0,2] [] [] t91826 = true := by
  decide +kernel
def t91825 : CertTree := (.conflictDup 0 3 3 5)
theorem t91825_ok : checkTreeNode 11 72 10 [1,7,5,9,4,6,0,3,0,2] [] [] t91825 = true := by
  decide +kernel
def t91824 : CertTree := (.dual 10001 [(455,p 0x54a4a0890730739468a41842082102),(909,p 0x1529282241cc1ce51a2106),(454,p 0xa94941120e61a2106),(682,p 0x2a52503c73982908)] [])
theorem t91824_ok : checkTreeNode 11 72 10 [1,7,5,0,4,6,0,3,0,2] [9] [] t91824 = true := by
  decide +kernel
def t91823 : CertTree := (.conflictDup 4 6 7 9)
theorem t91823_ok : checkTreeNode 11 72 10 [1,5,0,0,4,8,7,3,9,2] [] [] t91823 = true := by
  decide +kernel
def t91822 : CertTree := (.advance 6 8 t131443)
theorem t91822_ok : checkTreeNode 11 72 10 [1,5,0,9,4,8,7,3,0,2] [] [] t91822 = true := by
  dsimp only [t91822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131443_ok]
  decide +kernel
def t91821 : CertTree := (.conflictDup 0 3 5 7)
theorem t91821_ok : checkTreeNode 11 72 10 [1,5,9,0,4,8,7,3,0,2] [] [] t91821 = true := by
  decide +kernel
def t91820 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t91820_ok : checkTreeNode 11 72 10 [1,5,0,0,4,8,7,3,0,2] [9] [] t91820 = true := by
  decide +kernel
def t91819 : CertTree := (.conflictDup 3 5 7 9)
theorem t91819_ok : checkTreeNode 11 72 10 [1,5,0,8,4,0,7,3,9,2] [] [] t91819 = true := by
  decide +kernel
def t91818 : CertTree := (.advance 6 8 t131442)
theorem t91818_ok : checkTreeNode 11 72 10 [1,5,0,8,4,9,7,3,0,2] [] [] t91818 = true := by
  dsimp only [t91818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131442_ok]
  decide +kernel
def t91817 : CertTree := (.advance 6 8 t131441)
theorem t91817_ok : checkTreeNode 11 72 10 [1,5,9,8,4,0,7,3,0,2] [] [] t91817 = true := by
  dsimp only [t91817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131441_ok]
  decide +kernel
def t91816 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t91816_ok : checkTreeNode 11 72 10 [1,5,0,8,4,0,7,3,0,2] [9] [] t91816 = true := by
  decide +kernel
def t91815 : CertTree := (.conflictDup 0 3 7 10)
theorem t91815_ok : checkTreeNode 11 72 10 [1,5,8,0,4,0,7,3,9,2] [] [] t91815 = true := by
  decide +kernel
def t91814 : CertTree := (.conflictDup 1 3 4 6)
theorem t91814_ok : checkTreeNode 11 72 10 [1,5,8,0,4,9,7,3,0,2] [] [] t91814 = true := by
  decide +kernel
def t91813 : CertTree := (.conflictDup 1 3 3 5)
theorem t91813_ok : checkTreeNode 11 72 10 [1,5,8,9,4,0,7,3,0,2] [] [] t91813 = true := by
  decide +kernel
def t91812 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t91812_ok : checkTreeNode 11 72 10 [1,5,8,0,4,0,7,3,0,2] [9] [] t91812 = true := by
  decide +kernel
def t91811 : CertTree := (.conflictDup 4 6 8 10)
theorem t91811_ok : checkTreeNode 11 72 10 [1,5,0,8,4,7,0,3,9,2] [] [] t91811 = true := by
  decide +kernel
def t91810 : CertTree := (.conflictDup 3 5 6 8)
theorem t91810_ok : checkTreeNode 11 72 10 [1,5,0,8,4,7,9,3,0,2] [] [] t91810 = true := by
  decide +kernel
def t91809 : CertTree := (.branch false t131438 [(6,t131439),(8,t131440)])
theorem t91809_ok : checkTreeNode 11 72 10 [1,5,9,8,4,7,0,3,0,2] [] [] t91809 = true := by
  dsimp only [t91809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131438_ok,t131439_ok,t131440_ok]
  decide +kernel
def t91808 : CertTree := (.dual 5001 [(242,p 0x54a4a0a94730a39441c834618830c2),(484,p 0x1529282239cc24318818c2),(161,p 0xa94940739c18c6)] [])
theorem t91808_ok : checkTreeNode 11 72 10 [1,5,0,8,4,7,0,3,0,2] [9] [] t91808 = true := by
  decide +kernel
def t91807 : CertTree := (.conflictDup 4 6 8 10)
theorem t91807_ok : checkTreeNode 11 72 10 [1,5,8,0,4,7,0,3,9,2] [] [] t91807 = true := by
  decide +kernel
def t91806 : CertTree := (.branch false t131435 [(3,t131436),(8,t131437)])
theorem t91806_ok : checkTreeNode 11 72 10 [1,5,8,0,4,7,9,3,0,2] [] [] t91806 = true := by
  dsimp only [t91806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131435_ok,t131436_ok,t131437_ok]
  decide +kernel
def t91805 : CertTree := (.conflictDup 1 3 3 5)
theorem t91805_ok : checkTreeNode 11 72 10 [1,5,8,9,4,7,0,3,0,2] [] [] t91805 = true := by
  decide +kernel
def t91804 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839468a41852082902),(264,p 0xa9494111ce6162106),(789,p 0x2a52504473982908),(263,p 0xa94940839c2908)] [])
theorem t91804_ok : checkTreeNode 11 72 10 [1,5,8,0,4,7,0,3,0,2] [9] [] t91804 = true := by
  decide +kernel
def t91803 : CertTree := (.conflictDup 3 5 8 10)
theorem t91803_ok : checkTreeNode 11 72 10 [1,5,0,7,4,8,0,3,9,2] [] [] t91803 = true := by
  decide +kernel
def t91802 : CertTree := (.conflictDup 4 6 6 8)
theorem t91802_ok : checkTreeNode 11 72 10 [1,5,0,7,4,8,9,3,0,2] [] [] t91802 = true := by
  decide +kernel
def t91801 : CertTree := (.dual 8 [(1,p 0x2a525044839839ca),(1,p 0x1529282239cc)] [])
theorem t91801_ok : checkTreeNode 11 72 10 [1,5,9,7,4,8,0,3,0,2] [] [] t91801 = true := by
  decide +kernel
def t91800 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839439c834518828c2),(264,p 0x1529282239cc24318818c2),(1052,p 0xa94940839c18c6)] [])
theorem t91800_ok : checkTreeNode 11 72 10 [1,5,0,7,4,8,0,3,0,2] [9] [] t91800 = true := by
  decide +kernel
def t91799 : CertTree := (.conflictDup 3 5 8 10)
theorem t91799_ok : checkTreeNode 11 72 10 [1,5,8,7,4,0,0,3,9,2] [] [] t91799 = true := by
  decide +kernel
def t91798 : CertTree := (.branch false t131432 [(5,t131433),(8,t131434)])
theorem t91798_ok : checkTreeNode 11 72 10 [1,5,8,7,4,0,9,3,0,2] [] [] t91798 = true := by
  dsimp only [t91798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131432_ok,t131433_ok,t131434_ok]
  decide +kernel
def t91797 : CertTree := (.conflictDup 1 3 4 6)
theorem t91797_ok : checkTreeNode 11 72 10 [1,5,8,7,4,9,0,3,0,2] [] [] t91797 = true := by
  decide +kernel
def t91796 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t91796_ok : checkTreeNode 11 72 10 [1,5,8,7,4,0,0,3,0,2] [9] [] t91796 = true := by
  decide +kernel
def t91795 : CertTree := (.conflictDup 6 8 8 10)
theorem t91795_ok : checkTreeNode 11 72 10 [1,5,7,0,4,0,8,3,9,2] [] [] t91795 = true := by
  decide +kernel
def t91794 : CertTree := (.conflictDup 0 3 4 6)
theorem t91794_ok : checkTreeNode 11 72 10 [1,5,7,0,4,9,8,3,0,2] [] [] t91794 = true := by
  decide +kernel
def t91793 : CertTree := (.conflictDup 0 3 3 5)
theorem t91793_ok : checkTreeNode 11 72 10 [1,5,7,9,4,0,8,3,0,2] [] [] t91793 = true := by
  decide +kernel
def t91792 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t91792_ok : checkTreeNode 11 72 10 [1,5,7,0,4,0,8,3,0,2] [9] [] t91792 = true := by
  decide +kernel
def t55563 : CertTree := (.conflictDup 3 5 8 10)
theorem t55563_ok : checkTreeNode 11 72 9 [1,0,7,6,4,5,0,3,8,2] [] [] t55563 = true := by
  decide +kernel
def t55562 : CertTree := (.conflictDup 2 4 5 7)
theorem t55562_ok : checkTreeNode 11 72 9 [1,0,7,6,4,5,8,3,0,2] [] [] t55562 = true := by
  decide +kernel
def t55561 : CertTree := (.conflictDup 0 2 4 6)
theorem t55561_ok : checkTreeNode 11 72 9 [1,8,7,6,4,5,0,3,0,2] [] [] t55561 = true := by
  decide +kernel
def t55560 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t55560_ok : checkTreeNode 11 72 9 [1,0,7,6,4,5,0,3,0,2] [8] [] t55560 = true := by
  decide +kernel
def t55559 : CertTree := (.advance 4 6 t91838)
theorem t55559_ok : checkTreeNode 11 72 9 [1,7,0,6,4,5,0,3,0,2] [] [] t55559 = true := by
  dsimp only [t55559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91838_ok]
  decide +kernel
def t55558 : CertTree := (.conflictDup 2 4 7 10)
theorem t55558_ok : checkTreeNode 11 72 9 [1,0,6,7,4,5,0,3,8,2] [] [] t55558 = true := by
  decide +kernel
def t55557 : CertTree := (.conflictDup 3 5 6 8)
theorem t55557_ok : checkTreeNode 11 72 9 [1,0,6,7,4,5,8,3,0,2] [] [] t55557 = true := by
  decide +kernel
def t55556 : CertTree := (.conflictDup 0 2 4 6)
theorem t55556_ok : checkTreeNode 11 72 9 [1,8,6,7,4,5,0,3,0,2] [] [] t55556 = true := by
  decide +kernel
def t55555 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t55555_ok : checkTreeNode 11 72 9 [1,0,6,7,4,5,0,3,0,2] [8] [] t55555 = true := by
  decide +kernel
def t55554 : CertTree := (.advance 4 6 t91837)
theorem t55554_ok : checkTreeNode 11 72 9 [1,7,6,0,4,5,0,3,0,2] [] [] t55554 = true := by
  dsimp only [t55554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91837_ok]
  decide +kernel
def t55553 : CertTree := (.advance 4 6 t91836)
theorem t55553_ok : checkTreeNode 11 72 9 [1,6,0,0,4,5,0,3,8,2] [] [] t55553 = true := by
  dsimp only [t55553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91836_ok]
  decide +kernel
def t55552 : CertTree := (.advance 4 6 t91835)
theorem t55552_ok : checkTreeNode 11 72 9 [1,6,0,0,4,5,8,3,0,2] [] [] t55552 = true := by
  dsimp only [t55552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91835_ok]
  decide +kernel
def t55551 : CertTree := (.advance 4 6 t91834)
theorem t55551_ok : checkTreeNode 11 72 9 [1,6,0,8,4,5,0,3,0,2] [] [] t55551 = true := by
  dsimp only [t55551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91834_ok]
  decide +kernel
def t55550 : CertTree := (.advance 4 6 t91833)
theorem t55550_ok : checkTreeNode 11 72 9 [1,6,8,0,4,5,0,3,0,2] [] [] t55550 = true := by
  dsimp only [t55550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91833_ok]
  decide +kernel
def t55549 : CertTree := (.dual 4 [(1,p 0x54a4a0890730d24318818c2)] [])
theorem t55549_ok : checkTreeNode 11 72 9 [1,6,0,0,4,5,0,3,0,2] [8] [] t55549 = true := by
  decide +kernel
def t55548 : CertTree := (.conflictDup 4 6 8 10)
theorem t55548_ok : checkTreeNode 11 72 9 [1,0,7,5,4,6,0,3,8,2] [] [] t55548 = true := by
  decide +kernel
def t55547 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t55547_ok : checkTreeNode 11 72 9 [1,0,7,5,4,6,8,3,0,2] [] [] t55547 = true := by
  decide +kernel
def t55546 : CertTree := (.conflictDup 1 3 3 6)
theorem t55546_ok : checkTreeNode 11 72 9 [1,8,7,5,4,6,0,3,0,2] [] [] t55546 = true := by
  decide +kernel
def t55545 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t55545_ok : checkTreeNode 11 72 9 [1,0,7,5,4,6,0,3,0,2] [8] [] t55545 = true := by
  decide +kernel
def t55544 : CertTree := (.advance 3 5 t91832)
theorem t55544_ok : checkTreeNode 11 72 9 [1,7,0,5,4,6,0,3,0,2] [] [] t55544 = true := by
  dsimp only [t55544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91832_ok]
  decide +kernel
def t55543 : CertTree := (.conflictDup 6 8 8 10)
theorem t55543_ok : checkTreeNode 11 72 9 [1,0,6,5,4,0,7,3,8,2] [] [] t55543 = true := by
  decide +kernel
def t55542 : CertTree := (.conflictDup 2 5 5 7)
theorem t55542_ok : checkTreeNode 11 72 9 [1,0,6,5,4,8,7,3,0,2] [] [] t55542 = true := by
  decide +kernel
def t55541 : CertTree := (.conflictDup 0 2 3 5)
theorem t55541_ok : checkTreeNode 11 72 9 [1,8,6,5,4,0,7,3,0,2] [] [] t55541 = true := by
  decide +kernel
def t55540 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t55540_ok : checkTreeNode 11 72 9 [1,0,6,5,4,0,7,3,0,2] [8] [] t55540 = true := by
  decide +kernel
def t55539 : CertTree := (.advance 3 5 t91831)
theorem t55539_ok : checkTreeNode 11 72 9 [1,6,0,5,4,0,0,3,8,2] [] [] t55539 = true := by
  dsimp only [t55539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91831_ok]
  decide +kernel
def t55538 : CertTree := (.advance 3 5 t91830)
theorem t55538_ok : checkTreeNode 11 72 9 [1,6,0,5,4,0,8,3,0,2] [] [] t55538 = true := by
  dsimp only [t55538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91830_ok]
  decide +kernel
def t55537 : CertTree := (.advance 3 5 t91829)
theorem t55537_ok : checkTreeNode 11 72 9 [1,6,0,5,4,8,0,3,0,2] [] [] t55537 = true := by
  dsimp only [t55537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91829_ok]
  decide +kernel
def t55536 : CertTree := (.dual 10001 [(1667,p 0xa9494114463143188),(833,p 0x54a4a089a318a)] [])
theorem t55536_ok : checkTreeNode 11 72 9 [1,6,8,5,4,0,0,3,0,2] [] [] t55536 = true := by
  decide +kernel
def t55535 : CertTree := (.dual 9999 [(625,p 0xa949415448314398834518828c2),(208,p 0xa94941544831439882c518828c2),(209,p 0xa949411346314318824318818c2),(1041,p 0xa94941134631418c6)] [])
theorem t55535_ok : checkTreeNode 11 72 9 [1,6,0,5,4,0,0,3,0,2] [8] [] t55535 = true := by
  decide +kernel
def t55534 : CertTree := (.conflictDup 5 7 7 10)
theorem t55534_ok : checkTreeNode 11 72 9 [1,0,5,0,4,7,6,3,8,2] [] [] t55534 = true := by
  decide +kernel
def t55533 : CertTree := (.conflictDup 2 4 5 7)
theorem t55533_ok : checkTreeNode 11 72 9 [1,0,5,8,4,7,6,3,0,2] [] [] t55533 = true := by
  decide +kernel
def t55532 : CertTree := (.conflictDup 0 2 6 8)
theorem t55532_ok : checkTreeNode 11 72 9 [1,8,5,0,4,7,6,3,0,2] [] [] t55532 = true := by
  decide +kernel
def t55531 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t55531_ok : checkTreeNode 11 72 9 [1,0,5,0,4,7,6,3,0,2] [8] [] t55531 = true := by
  decide +kernel
def t55530 : CertTree := (.conflictDup 3 5 7 9)
theorem t55530_ok : checkTreeNode 11 72 9 [1,0,5,7,4,0,6,3,8,2] [] [] t55530 = true := by
  decide +kernel
def t55529 : CertTree := (.conflictDup 2 4 4 6)
theorem t55529_ok : checkTreeNode 11 72 9 [1,0,5,7,4,8,6,3,0,2] [] [] t55529 = true := by
  decide +kernel
def t55528 : CertTree := (.conflictDup 0 2 6 8)
theorem t55528_ok : checkTreeNode 11 72 9 [1,8,5,7,4,0,6,3,0,2] [] [] t55528 = true := by
  decide +kernel
def t55527 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t55527_ok : checkTreeNode 11 72 9 [1,0,5,7,4,0,6,3,0,2] [8] [] t55527 = true := by
  decide +kernel
def t55526 : CertTree := (.advance 6 8 t91828)
theorem t55526_ok : checkTreeNode 11 72 9 [1,7,5,0,4,0,6,3,0,2] [] [] t55526 = true := by
  dsimp only [t55526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91828_ok]
  decide +kernel
def t55525 : CertTree := (.conflictDup 4 6 8 10)
theorem t55525_ok : checkTreeNode 11 72 9 [1,0,5,7,4,6,0,3,8,2] [] [] t55525 = true := by
  decide +kernel
def t55524 : CertTree := (.conflictDup 3 5 6 8)
theorem t55524_ok : checkTreeNode 11 72 9 [1,0,5,7,4,6,8,3,0,2] [] [] t55524 = true := by
  decide +kernel
def t55523 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t55523_ok : checkTreeNode 11 72 9 [1,8,5,7,4,6,0,3,0,2] [] [] t55523 = true := by
  decide +kernel
def t55522 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t55522_ok : checkTreeNode 11 72 9 [1,0,5,7,4,6,0,3,0,2] [8] [] t55522 = true := by
  decide +kernel
def t55521 : CertTree := (.branch false t91824 [(3,t91825),(6,t91826),(8,t91827)])
theorem t55521_ok : checkTreeNode 11 72 9 [1,7,5,0,4,6,0,3,0,2] [] [] t55521 = true := by
  dsimp only [t55521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91824_ok,t91825_ok,t91826_ok,t91827_ok]
  decide +kernel
def t55520 : CertTree := (.conflictDup 1 3 7 9)
theorem t55520_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,0,3,8,2] [] [] t55520 = true := by
  decide +kernel
def t55519 : CertTree := (.conflictDup 1 3 6 8)
theorem t55519_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,8,3,0,2] [] [] t55519 = true := by
  decide +kernel
def t55518 : CertTree := (.conflictDup 0 3 4 6)
theorem t55518_ok : checkTreeNode 11 72 9 [1,6,5,0,4,8,0,3,0,2] [] [] t55518 = true := by
  decide +kernel
def t55517 : CertTree := (.conflictDup 0 3 3 5)
theorem t55517_ok : checkTreeNode 11 72 9 [1,6,5,8,4,0,0,3,0,2] [] [] t55517 = true := by
  decide +kernel
def t55516 : CertTree := (.dual 10000 [(806,p 0xa94941544831468c41852082902),(323,p 0x2a525044f18c5162106),(645,p 0xa9494113c63142108),(323,p 0xa9494113463142108)] [])
theorem t55516_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,0,3,0,2] [8] [] t55516 = true := by
  decide +kernel
def t55515 : CertTree := (.dual 1 [(1,p 0x18c61218c6)] [])
theorem t55515_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,8,3,7,2] [] [] t55515 = true := by
  decide +kernel
def t55514 : CertTree := (.conflictDup 4 6 7 10)
theorem t55514_ok : checkTreeNode 11 72 9 [1,5,0,0,4,8,0,3,7,2] [] [] t55514 = true := by
  decide +kernel
def t55513 : CertTree := (.conflictDup 3 5 7 10)
theorem t55513_ok : checkTreeNode 11 72 9 [1,5,0,8,4,0,0,3,7,2] [] [] t55513 = true := by
  decide +kernel
def t55512 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t55512_ok : checkTreeNode 11 72 9 [1,5,8,0,4,0,0,3,7,2] [] [] t55512 = true := by
  decide +kernel
def t55511 : CertTree := (.dual 5 [(1,p 0x1e68c628b1c318818c2),(1,p 0x3cd18c51618c6),(1,p 0xf18c61218c6)] [])
theorem t55511_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,0,3,7,2] [8] [] t55511 = true := by
  decide +kernel
def t55510 : CertTree := (.conflictDup 6 8 8 10)
theorem t55510_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,7,3,8,2] [] [] t55510 = true := by
  decide +kernel
def t55509 : CertTree := (.branch false t91820 [(2,t91821),(3,t91822),(8,t91823)])
theorem t55509_ok : checkTreeNode 11 72 9 [1,5,0,0,4,8,7,3,0,2] [] [] t55509 = true := by
  dsimp only [t55509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91820_ok,t91821_ok,t91822_ok,t91823_ok]
  decide +kernel
def t55508 : CertTree := (.branch false t91816 [(2,t91817),(5,t91818),(8,t91819)])
theorem t55508_ok : checkTreeNode 11 72 9 [1,5,0,8,4,0,7,3,0,2] [] [] t55508 = true := by
  dsimp only [t55508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91816_ok,t91817_ok,t91818_ok,t91819_ok]
  decide +kernel
def t55507 : CertTree := (.branch false t91812 [(3,t91813),(5,t91814),(8,t91815)])
theorem t55507_ok : checkTreeNode 11 72 9 [1,5,8,0,4,0,7,3,0,2] [] [] t55507 = true := by
  dsimp only [t55507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91812_ok,t91813_ok,t91814_ok,t91815_ok]
  decide +kernel
def t55506 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t55506_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,7,3,0,2] [8] [] t55506 = true := by
  decide +kernel
def t55505 : CertTree := (.conflictDup 4 6 7 9)
theorem t55505_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,0,3,8,2] [] [] t55505 = true := by
  decide +kernel
def t55504 : CertTree := (.conflictDup 4 6 6 8)
theorem t55504_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,8,3,0,2] [] [] t55504 = true := by
  decide +kernel
def t55503 : CertTree := (.branch false t91808 [(2,t91809),(6,t91810),(8,t91811)])
theorem t55503_ok : checkTreeNode 11 72 9 [1,5,0,8,4,7,0,3,0,2] [] [] t55503 = true := by
  dsimp only [t55503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91808_ok,t91809_ok,t91810_ok,t91811_ok]
  decide +kernel
def t55502 : CertTree := (.branch false t91804 [(3,t91805),(6,t91806),(8,t91807)])
theorem t55502_ok : checkTreeNode 11 72 9 [1,5,8,0,4,7,0,3,0,2] [] [] t55502 = true := by
  dsimp only [t55502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91804_ok,t91805_ok,t91806_ok,t91807_ok]
  decide +kernel
def t55501 : CertTree := (.dual 4 [(1,p 0x54a4a0890730d24318818c2)] [])
theorem t55501_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,0,3,0,2] [8] [] t55501 = true := by
  decide +kernel
def t55500 : CertTree := (.conflictDup 3 5 7 9)
theorem t55500_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,0,3,8,2] [] [] t55500 = true := by
  decide +kernel
def t55499 : CertTree := (.conflictDup 3 5 6 8)
theorem t55499_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,8,3,0,2] [] [] t55499 = true := by
  decide +kernel
def t55498 : CertTree := (.branch false t91800 [(2,t91801),(6,t91802),(8,t91803)])
theorem t55498_ok : checkTreeNode 11 72 9 [1,5,0,7,4,8,0,3,0,2] [] [] t55498 = true := by
  dsimp only [t55498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91800_ok,t91801_ok,t91802_ok,t91803_ok]
  decide +kernel
def t55497 : CertTree := (.branch false t91796 [(5,t91797),(6,t91798),(8,t91799)])
theorem t55497_ok : checkTreeNode 11 72 9 [1,5,8,7,4,0,0,3,0,2] [] [] t55497 = true := by
  dsimp only [t55497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91796_ok,t91797_ok,t91798_ok,t91799_ok]
  decide +kernel
def t55496 : CertTree := (.dual 9999 [(625,p 0xa949415448314398834518828c2),(208,p 0xa94941544831439882c518828c2),(209,p 0xa949411346314318824318818c2),(1041,p 0xa94941134631418c6)] [])
theorem t55496_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,0,3,0,2] [8] [] t55496 = true := by
  decide +kernel
def t55495 : CertTree := (.conflictDup 0 3 7 10)
theorem t55495_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,0,3,8,2] [] [] t55495 = true := by
  decide +kernel
def t55494 : CertTree := (.branch false t91792 [(3,t91793),(5,t91794),(8,t91795)])
theorem t55494_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,8,3,0,2] [] [] t55494 = true := by
  dsimp only [t55494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91792_ok,t91793_ok,t91794_ok,t91795_ok]
  decide +kernel
def t55493 : CertTree := (.conflictDup 1 3 4 6)
theorem t55493_ok : checkTreeNode 11 72 9 [1,5,7,0,4,8,0,3,0,2] [] [] t55493 = true := by
  decide +kernel
def t55492 : CertTree := (.conflictDup 1 3 3 5)
theorem t55492_ok : checkTreeNode 11 72 9 [1,5,7,8,4,0,0,3,0,2] [] [] t55492 = true := by
  decide +kernel
def t55491 : CertTree := (.dual 10000 [(806,p 0xa94941544831468c41852082902),(323,p 0x2a525044f18c5162106),(645,p 0xa9494113c63142108),(323,p 0xa9494113463142108)] [])
theorem t55491_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,0,3,0,2] [8] [] t55491 = true := by
  decide +kernel
def t28701 : CertTree := (.conflictDup 4 6 8 10)
theorem t28701_ok : checkTreeNode 11 72 8 [1,0,0,6,4,5,0,3,7,2] [] [] t28701 = true := by
  decide +kernel
def t28700 : CertTree := (.conflictDup 3 5 6 8)
theorem t28700_ok : checkTreeNode 11 72 8 [1,0,0,6,4,5,7,3,0,2] [] [] t28700 = true := by
  decide +kernel
def t28699 : CertTree := (.branch false t55560 [(1,t55561),(6,t55562),(8,t55563)])
theorem t28699_ok : checkTreeNode 11 72 8 [1,0,7,6,4,5,0,3,0,2] [] [] t28699 = true := by
  dsimp only [t28699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55560_ok,t55561_ok,t55562_ok,t55563_ok]
  decide +kernel
def t28698 : CertTree := (.advance 0 2 t55559)
theorem t28698_ok : checkTreeNode 11 72 8 [1,7,0,6,4,5,0,3,0,2] [] [] t28698 = true := by
  dsimp only [t28698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55559_ok]
  decide +kernel
def t28697 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t28697_ok : checkTreeNode 11 72 8 [1,0,0,6,4,5,0,3,0,2] [7] [] t28697 = true := by
  decide +kernel
def t28696 : CertTree := (.conflictDup 4 6 8 10)
theorem t28696_ok : checkTreeNode 11 72 8 [1,0,6,0,4,5,0,3,7,2] [] [] t28696 = true := by
  decide +kernel
def t28695 : CertTree := (.dual 10000 [(294,p 0x54a4a0524e292614929120831a3082),(1765,p 0xa94940b10830e1882)] [])
theorem t28695_ok : checkTreeNode 11 72 8 [1,0,6,0,4,5,7,3,0,2] [] [] t28695 = true := by
  decide +kernel
def t28694 : CertTree := (.branch false t55555 [(1,t55556),(6,t55557),(8,t55558)])
theorem t28694_ok : checkTreeNode 11 72 8 [1,0,6,7,4,5,0,3,0,2] [] [] t28694 = true := by
  dsimp only [t28694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55555_ok,t55556_ok,t55557_ok,t55558_ok]
  decide +kernel
def t28693 : CertTree := (.advance 0 2 t55554)
theorem t28693_ok : checkTreeNode 11 72 8 [1,7,6,0,4,5,0,3,0,2] [] [] t28693 = true := by
  dsimp only [t28693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55554_ok]
  decide +kernel
def t28692 : CertTree := (.dual 5000 [(357,p 0xa94941528e610728f1883162882),(536,p 0x1529281e39cc14840e1882)] [])
theorem t28692_ok : checkTreeNode 11 72 8 [1,0,6,0,4,5,0,3,0,2] [7] [] t28692 = true := by
  decide +kernel
def t28691 : CertTree := (.branch false t55549 [(2,t55550),(3,t55551),(6,t55552),(8,t55553)])
theorem t28691_ok : checkTreeNode 11 72 8 [1,6,0,0,4,5,0,3,0,2] [] [] t28691 = true := by
  dsimp only [t28691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55549_ok,t55550_ok,t55551_ok,t55552_ok,t55553_ok]
  decide +kernel
def t28690 : CertTree := (.conflictDup 3 5 8 10)
theorem t28690_ok : checkTreeNode 11 72 8 [1,0,0,5,4,6,0,3,7,2] [] [] t28690 = true := by
  decide +kernel
def t28689 : CertTree := (.conflictDup 4 6 6 8)
theorem t28689_ok : checkTreeNode 11 72 8 [1,0,0,5,4,6,7,3,0,2] [] [] t28689 = true := by
  decide +kernel
def t28688 : CertTree := (.branch false t55545 [(1,t55546),(6,t55547),(8,t55548)])
theorem t28688_ok : checkTreeNode 11 72 8 [1,0,7,5,4,6,0,3,0,2] [] [] t28688 = true := by
  dsimp only [t28688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55545_ok,t55546_ok,t55547_ok,t55548_ok]
  decide +kernel
def t28687 : CertTree := (.advance 0 2 t55544)
theorem t28687_ok : checkTreeNode 11 72 8 [1,7,0,5,4,6,0,3,0,2] [] [] t28687 = true := by
  dsimp only [t28687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55544_ok]
  decide +kernel
def t28686 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t28686_ok : checkTreeNode 11 72 8 [1,0,0,5,4,6,0,3,0,2] [7] [] t28686 = true := by
  decide +kernel
def t28685 : CertTree := (.conflictDup 3 5 8 10)
theorem t28685_ok : checkTreeNode 11 72 8 [1,0,6,5,4,0,0,3,7,2] [] [] t28685 = true := by
  decide +kernel
def t28684 : CertTree := (.branch false t55540 [(1,t55541),(5,t55542),(8,t55543)])
theorem t28684_ok : checkTreeNode 11 72 8 [1,0,6,5,4,0,7,3,0,2] [] [] t28684 = true := by
  dsimp only [t28684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55540_ok,t55541_ok,t55542_ok,t55543_ok]
  decide +kernel
def t28683 : CertTree := (.conflictDup 2 4 4 6)
theorem t28683_ok : checkTreeNode 11 72 8 [1,0,6,5,4,7,0,3,0,2] [] [] t28683 = true := by
  decide +kernel
def t28682 : CertTree := (.dual 16 [(2,p 0xa9494154473143188),(1,p 0x54a4a089a318a)] [])
theorem t28682_ok : checkTreeNode 11 72 8 [1,7,6,5,4,0,0,3,0,2] [] [] t28682 = true := by
  decide +kernel
def t28681 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t28681_ok : checkTreeNode 11 72 8 [1,0,6,5,4,0,0,3,0,2] [7] [] t28681 = true := by
  decide +kernel
def t28680 : CertTree := (.branch false t55535 [(2,t55536),(5,t55537),(6,t55538),(8,t55539)])
theorem t28680_ok : checkTreeNode 11 72 8 [1,6,0,5,4,0,0,3,0,2] [] [] t28680 = true := by
  dsimp only [t28680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55535_ok,t55536_ok,t55537_ok,t55538_ok,t55539_ok]
  decide +kernel
def t28679 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t28679_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,7,3,6,2] [] [] t28679 = true := by
  decide +kernel
def t28678 : CertTree := (.conflictDup 4 6 7 10)
theorem t28678_ok : checkTreeNode 11 72 8 [1,0,5,0,4,7,0,3,6,2] [] [] t28678 = true := by
  decide +kernel
def t28677 : CertTree := (.conflictDup 3 5 7 10)
theorem t28677_ok : checkTreeNode 11 72 8 [1,0,5,7,4,0,0,3,6,2] [] [] t28677 = true := by
  decide +kernel
def t28676 : CertTree := (.conflictDup 0 2 8 10)
theorem t28676_ok : checkTreeNode 11 72 8 [1,7,5,0,4,0,0,3,6,2] [] [] t28676 = true := by
  decide +kernel
def t28675 : CertTree := (.dual 8 [(1,p 0x2678e628b14830e1882),(1,p 0x1e78c628b14830e1882),(1,p 0x1e318c)] [])
theorem t28675_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,0,3,6,2] [7] [] t28675 = true := by
  decide +kernel
def t28674 : CertTree := (.conflictDup 6 8 8 10)
theorem t28674_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,6,3,7,2] [] [] t28674 = true := by
  decide +kernel
def t28673 : CertTree := (.branch false t55531 [(1,t55532),(3,t55533),(8,t55534)])
theorem t28673_ok : checkTreeNode 11 72 8 [1,0,5,0,4,7,6,3,0,2] [] [] t28673 = true := by
  dsimp only [t28673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55531_ok,t55532_ok,t55533_ok,t55534_ok]
  decide +kernel
def t28672 : CertTree := (.branch false t55527 [(1,t55528),(5,t55529),(8,t55530)])
theorem t28672_ok : checkTreeNode 11 72 8 [1,0,5,7,4,0,6,3,0,2] [] [] t28672 = true := by
  dsimp only [t28672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55527_ok,t55528_ok,t55529_ok,t55530_ok]
  decide +kernel
def t28671 : CertTree := (.advance 0 2 t55526)
theorem t28671_ok : checkTreeNode 11 72 8 [1,7,5,0,4,0,6,3,0,2] [] [] t28671 = true := by
  dsimp only [t28671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55526_ok]
  decide +kernel
def t28670 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t28670_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,6,3,0,2] [7] [] t28670 = true := by
  decide +kernel
def t28669 : CertTree := (.conflictDup 4 6 7 9)
theorem t28669_ok : checkTreeNode 11 72 8 [1,0,5,0,4,6,0,3,7,2] [] [] t28669 = true := by
  decide +kernel
def t28668 : CertTree := (.conflictDup 4 6 6 8)
theorem t28668_ok : checkTreeNode 11 72 8 [1,0,5,0,4,6,7,3,0,2] [] [] t28668 = true := by
  decide +kernel
def t28667 : CertTree := (.branch false t55522 [(1,t55523),(6,t55524),(8,t55525)])
theorem t28667_ok : checkTreeNode 11 72 8 [1,0,5,7,4,6,0,3,0,2] [] [] t28667 = true := by
  dsimp only [t28667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55522_ok,t55523_ok,t55524_ok,t55525_ok]
  decide +kernel
def t28666 : CertTree := (.advance 0 2 t55521)
theorem t28666_ok : checkTreeNode 11 72 8 [1,7,5,0,4,6,0,3,0,2] [] [] t28666 = true := by
  dsimp only [t28666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55521_ok]
  decide +kernel
def t28665 : CertTree := (.dual 5000 [(357,p 0xa94941528e610728f1883162882),(536,p 0x1529281e39cc14840e1882)] [])
theorem t28665_ok : checkTreeNode 11 72 8 [1,0,5,0,4,6,0,3,0,2] [7] [] t28665 = true := by
  decide +kernel
def t28664 : CertTree := (.conflictDup 3 5 7 9)
theorem t28664_ok : checkTreeNode 11 72 8 [1,0,5,6,4,0,0,3,7,2] [] [] t28664 = true := by
  decide +kernel
def t28663 : CertTree := (.conflictDup 3 5 6 8)
theorem t28663_ok : checkTreeNode 11 72 8 [1,0,5,6,4,0,7,3,0,2] [] [] t28663 = true := by
  decide +kernel
def t28662 : CertTree := (.conflictDup 2 4 4 6)
theorem t28662_ok : checkTreeNode 11 72 8 [1,0,5,6,4,7,0,3,0,2] [] [] t28662 = true := by
  decide +kernel
def t28661 : CertTree := (.dual 16 [(2,p 0xa9494154473143188),(1,p 0x54a4a089a318a)] [])
theorem t28661_ok : checkTreeNode 11 72 8 [1,7,5,6,4,0,0,3,0,2] [] [] t28661 = true := by
  decide +kernel
def t28660 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t28660_ok : checkTreeNode 11 72 8 [1,0,5,6,4,0,0,3,0,2] [7] [] t28660 = true := by
  decide +kernel
def t28659 : CertTree := (.branch false t55516 [(3,t55517),(5,t55518),(6,t55519),(8,t55520)])
theorem t28659_ok : checkTreeNode 11 72 8 [1,6,5,0,4,0,0,3,0,2] [] [] t28659 = true := by
  dsimp only [t28659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55516_ok,t55517_ok,t55518_ok,t55519_ok,t55520_ok]
  decide +kernel
def t28658 : CertTree := (.branch false t55511 [(2,t55512),(3,t55513),(5,t55514),(6,t55515)])
theorem t28658_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,0,3,7,2] [] [] t28658 = true := by
  dsimp only [t28658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55511_ok,t55512_ok,t55513_ok,t55514_ok,t55515_ok]
  decide +kernel
def t28657 : CertTree := (.branch false t55506 [(2,t55507),(3,t55508),(5,t55509),(8,t55510)])
theorem t28657_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,7,3,0,2] [] [] t28657 = true := by
  dsimp only [t28657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55506_ok,t55507_ok,t55508_ok,t55509_ok,t55510_ok]
  decide +kernel
def t28656 : CertTree := (.branch false t55501 [(2,t55502),(3,t55503),(6,t55504),(8,t55505)])
theorem t28656_ok : checkTreeNode 11 72 8 [1,5,0,0,4,7,0,3,0,2] [] [] t28656 = true := by
  dsimp only [t28656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55501_ok,t55502_ok,t55503_ok,t55504_ok,t55505_ok]
  decide +kernel
def t28655 : CertTree := (.branch false t55496 [(2,t55497),(5,t55498),(6,t55499),(8,t55500)])
theorem t28655_ok : checkTreeNode 11 72 8 [1,5,0,7,4,0,0,3,0,2] [] [] t28655 = true := by
  dsimp only [t28655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55496_ok,t55497_ok,t55498_ok,t55499_ok,t55500_ok]
  decide +kernel
def t28654 : CertTree := (.branch false t55491 [(3,t55492),(5,t55493),(6,t55494),(8,t55495)])
theorem t28654_ok : checkTreeNode 11 72 8 [1,5,7,0,4,0,0,3,0,2] [] [] t28654 = true := by
  dsimp only [t28654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55491_ok,t55492_ok,t55493_ok,t55494_ok,t55495_ok]
  decide +kernel
def t28653 : CertTree := (.dual 10001 [(625,p 0x1529282a890628f2c518828c2),(417,p 0x1529282278c628d1c318818c2),(833,p 0x1529282278c628b1c318818c2),(208,p 0x1529282268c628b1c318818c2),(209,p 0x14948f3463142908)] [])
theorem t28653_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,0,3,0,2] [7] [] t28653 = true := by
  decide +kernel
def t11973 : CertTree := (.conflictDup 4 6 7 9)
theorem t11973_ok : checkTreeNode 11 72 7 [1,0,0,0,4,5,0,3,6,2] [] [] t11973 = true := by
  decide +kernel
def t11972 : CertTree := (.conflictDup 4 6 6 8)
theorem t11972_ok : checkTreeNode 11 72 7 [1,0,0,0,4,5,6,3,0,2] [] [] t11972 = true := by
  decide +kernel
def t11971 : CertTree := (.branch false t28697 [(1,t28698),(2,t28699),(6,t28700),(8,t28701)])
theorem t11971_ok : checkTreeNode 11 72 7 [1,0,0,6,4,5,0,3,0,2] [] [] t11971 = true := by
  dsimp only [t11971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28697_ok,t28698_ok,t28699_ok,t28700_ok,t28701_ok]
  decide +kernel
def t11970 : CertTree := (.branch false t28692 [(1,t28693),(3,t28694),(6,t28695),(8,t28696)])
theorem t11970_ok : checkTreeNode 11 72 7 [1,0,6,0,4,5,0,3,0,2] [] [] t11970 = true := by
  dsimp only [t11970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28692_ok,t28693_ok,t28694_ok,t28695_ok,t28696_ok]
  decide +kernel
def t11969 : CertTree := (.advance 0 2 t28691)
theorem t11969_ok : checkTreeNode 11 72 7 [1,6,0,0,4,5,0,3,0,2] [] [] t11969 = true := by
  dsimp only [t11969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28691_ok]
  decide +kernel
def t11968 : CertTree := (.dual 10005 [(556,p 0x1529282a51cc28e51e69a3082),(555,p 0x1529281e39cc1ce51a38e1882),(556,p 0xa94940f1ce61638e1882)] [])
theorem t11968_ok : checkTreeNode 11 72 7 [1,0,0,0,4,5,0,3,0,2] [6] [] t11968 = true := by
  decide +kernel
def t11967 : CertTree := (.conflictDup 3 5 7 9)
theorem t11967_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,0,3,6,2] [] [] t11967 = true := by
  decide +kernel
def t11966 : CertTree := (.conflictDup 3 5 6 8)
theorem t11966_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,6,3,0,2] [] [] t11966 = true := by
  decide +kernel
def t11965 : CertTree := (.branch false t28686 [(1,t28687),(2,t28688),(6,t28689),(8,t28690)])
theorem t11965_ok : checkTreeNode 11 72 7 [1,0,0,5,4,6,0,3,0,2] [] [] t11965 = true := by
  dsimp only [t11965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28686_ok,t28687_ok,t28688_ok,t28689_ok,t28690_ok]
  decide +kernel
def t11964 : CertTree := (.branch false t28681 [(1,t28682),(5,t28683),(6,t28684),(8,t28685)])
theorem t11964_ok : checkTreeNode 11 72 7 [1,0,6,5,4,0,0,3,0,2] [] [] t11964 = true := by
  dsimp only [t11964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28681_ok,t28682_ok,t28683_ok,t28684_ok,t28685_ok]
  decide +kernel
def t11963 : CertTree := (.advance 0 2 t28680)
theorem t11963_ok : checkTreeNode 11 72 7 [1,6,0,5,4,0,0,3,0,2] [] [] t11963 = true := by
  dsimp only [t11963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28680_ok]
  decide +kernel
def t11962 : CertTree := (.dual 8 [(1,p 0x1529282a88e62863105922082),(1,p 0x14948f34631438a1082)] [])
theorem t11962_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,0,3,0,2] [6] [] t11962 = true := by
  decide +kernel
def t11961 : CertTree := (.branch false t28675 [(1,t28676),(3,t28677),(5,t28678),(6,t28679)])
theorem t11961_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,0,3,6,2] [] [] t11961 = true := by
  dsimp only [t11961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28675_ok,t28676_ok,t28677_ok,t28678_ok,t28679_ok]
  decide +kernel
def t11960 : CertTree := (.branch false t28670 [(1,t28671),(3,t28672),(5,t28673),(8,t28674)])
theorem t11960_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,6,3,0,2] [] [] t11960 = true := by
  dsimp only [t11960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28670_ok,t28671_ok,t28672_ok,t28673_ok,t28674_ok]
  decide +kernel
def t11959 : CertTree := (.branch false t28665 [(1,t28666),(3,t28667),(6,t28668),(8,t28669)])
theorem t11959_ok : checkTreeNode 11 72 7 [1,0,5,0,4,6,0,3,0,2] [] [] t11959 = true := by
  dsimp only [t11959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28665_ok,t28666_ok,t28667_ok,t28668_ok,t28669_ok]
  decide +kernel
def t11958 : CertTree := (.branch false t28660 [(1,t28661),(5,t28662),(6,t28663),(8,t28664)])
theorem t11958_ok : checkTreeNode 11 72 7 [1,0,5,6,4,0,0,3,0,2] [] [] t11958 = true := by
  dsimp only [t11958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28660_ok,t28661_ok,t28662_ok,t28663_ok,t28664_ok]
  decide +kernel
def t11957 : CertTree := (.advance 0 2 t28659)
theorem t11957_ok : checkTreeNode 11 72 7 [1,6,5,0,4,0,0,3,0,2] [] [] t11957 = true := by
  dsimp only [t11957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28659_ok]
  decide +kernel
def t11956 : CertTree := (.dual 16 [(2,p 0x1529282a88e628d1483122082),(1,p 0x54a4a079e318a14840e1882)] [])
theorem t11956_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,0,3,0,2] [6] [] t11956 = true := by
  decide +kernel
def t11955 : CertTree := (.branch false t28653 [(2,t28654),(3,t28655),(5,t28656),(6,t28657),(8,t28658)])
theorem t11955_ok : checkTreeNode 11 72 7 [1,5,0,0,4,0,0,3,0,2] [] [] t11955 = true := by
  dsimp only [t11955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28653_ok,t28654_ok,t28655_ok,t28656_ok,t28657_ok,t28658_ok]
  decide +kernel
def t3772 : CertTree := (.branch false t11968 [(1,t11969),(2,t11970),(3,t11971),(6,t11972),(8,t11973)])
theorem t3772_ok : checkTreeNode 11 72 6 [1,0,0,0,4,5,0,3,0,2] [] [] t3772 = true := by
  dsimp only [t3772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11968_ok,t11969_ok,t11970_ok,t11971_ok,t11972_ok,t11973_ok]
  decide +kernel
def t3771 : CertTree := (.branch false t11962 [(1,t11963),(2,t11964),(5,t11965),(6,t11966),(8,t11967)])
theorem t3771_ok : checkTreeNode 11 72 6 [1,0,0,5,4,0,0,3,0,2] [] [] t3771 = true := by
  dsimp only [t3771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11962_ok,t11963_ok,t11964_ok,t11965_ok,t11966_ok,t11967_ok]
  decide +kernel
def t3770 : CertTree := (.branch false t11956 [(1,t11957),(3,t11958),(5,t11959),(6,t11960),(8,t11961)])
theorem t3770_ok : checkTreeNode 11 72 6 [1,0,5,0,4,0,0,3,0,2] [] [] t3770 = true := by
  dsimp only [t3770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11956_ok,t11957_ok,t11958_ok,t11959_ok,t11960_ok,t11961_ok]
  decide +kernel
def t3769 : CertTree := (.advance 0 2 t11955)
theorem t3769_ok : checkTreeNode 11 72 6 [1,5,0,0,4,0,0,3,0,2] [] [] t3769 = true := by
  dsimp only [t3769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11955_ok]
  decide +kernel
end Pure11L72
