import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225804 : CertTree := (.conflictDup 2 4 7 10)
theorem t225804_ok : checkTreeNode 11 72 16 [1,2,15,4,9,7,10,8,6,5] [12] [] t225804 = true := by
  decide +kernel
def t225803 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225803_ok : checkTreeNode 11 72 16 [1,2,0,4,9,7,10,8,6,5] [15,12] [] t225803 = true := by
  decide +kernel
def t220298 : CertTree := (.branch false t225803 [(2,t225804)])
theorem t220298_ok : checkTreeNode 11 72 15 [1,2,0,4,9,7,10,8,6,5] [12] [] t220298 = true := by
  dsimp only [t220298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225803_ok,t225804_ok]
  decide +kernel
def t207609 : CertTree := (.advance 7 9 t220298)
theorem t207609_ok : checkTreeNode 11 72 14 [1,2,0,4,9,7,10,8,6,5] [12] [] t207609 = true := by
  dsimp only [t207609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220298_ok]
  decide +kernel
def t183245 : CertTree := (.conflictDup 1 4 7 10)
theorem t183245_ok : checkTreeNode 11 72 13 [1,2,12,4,10,9,8,7,6,5] [] [] t183245 = true := by
  decide +kernel
def t183244 : CertTree := (.dual 9999 [(1111,p 0x2c518828c2)] [])
theorem t183244_ok : checkTreeNode 11 72 13 [1,2,0,4,10,9,8,7,6,5] [12] [] t183244 = true := by
  decide +kernel
def t183243 : CertTree := (.conflictDup 0 4 7 10)
theorem t183243_ok : checkTreeNode 11 72 13 [1,2,12,4,9,7,10,8,6,5] [] [] t183243 = true := by
  decide +kernel
def t183242 : CertTree := (.advance 3 5 t207609)
theorem t183242_ok : checkTreeNode 11 72 13 [1,2,0,4,9,7,10,8,6,5] [12] [] t183242 = true := by
  dsimp only [t183242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207609_ok]
  decide +kernel
def t150487 : CertTree := (.branch false t183244 [(2,t183245)])
theorem t150487_ok : checkTreeNode 11 72 12 [1,2,0,4,10,9,8,7,6,5] [] [] t150487 = true := by
  dsimp only [t150487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183244_ok,t183245_ok]
  decide +kernel
def t150486 : CertTree := (.branch false t183242 [(2,t183243)])
theorem t150486_ok : checkTreeNode 11 72 12 [1,2,0,4,9,7,10,8,6,5] [] [] t150486 = true := by
  dsimp only [t150486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183242_ok,t183243_ok]
  decide +kernel
def t150485 : CertTree := (.conflictDup 2 4 7 9)
theorem t150485_ok : checkTreeNode 11 72 12 [1,2,11,4,9,10,6,8,7,5] [] [] t150485 = true := by
  decide +kernel
def t150484 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t150484_ok : checkTreeNode 11 72 12 [1,2,0,4,9,10,6,8,7,5] [11] [] t150484 = true := by
  decide +kernel
def t111590 : CertTree := (.advance 8 10 t150487)
theorem t111590_ok : checkTreeNode 11 72 11 [1,2,0,4,10,9,8,7,6,5] [] [] t111590 = true := by
  dsimp only [t111590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150487_ok]
  decide +kernel
def t111589 : CertTree := (.conflictDup 0 3 7 9)
theorem t111589_ok : checkTreeNode 11 72 11 [1,2,10,4,0,9,8,7,6,5] [] [] t111589 = true := by
  decide +kernel
def t111588 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111588_ok : checkTreeNode 11 72 11 [1,2,0,4,0,9,8,7,6,5] [10] [] t111588 = true := by
  decide +kernel
def t111587 : CertTree := (.conflictDup 4 6 7 10)
theorem t111587_ok : checkTreeNode 11 72 11 [1,2,0,4,10,8,9,7,6,5] [] [] t111587 = true := by
  decide +kernel
def t111586 : CertTree := (.conflictDup 0 3 7 9)
theorem t111586_ok : checkTreeNode 11 72 11 [1,2,10,4,0,8,9,7,6,5] [] [] t111586 = true := by
  decide +kernel
def t111585 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t111585_ok : checkTreeNode 11 72 11 [1,2,0,4,0,8,9,7,6,5] [10] [] t111585 = true := by
  decide +kernel
def t111584 : CertTree := (.conflictDup 4 6 7 10)
theorem t111584_ok : checkTreeNode 11 72 11 [1,2,0,4,8,10,9,7,6,5] [] [] t111584 = true := by
  decide +kernel
def t111583 : CertTree := (.conflictDup 0 3 7 9)
theorem t111583_ok : checkTreeNode 11 72 11 [1,2,10,4,8,0,9,7,6,5] [] [] t111583 = true := by
  decide +kernel
def t111582 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] [])
theorem t111582_ok : checkTreeNode 11 72 11 [1,2,0,4,8,0,9,7,6,5] [10] [] t111582 = true := by
  decide +kernel
def t111581 : CertTree := (.conflictDup 4 6 6 8)
theorem t111581_ok : checkTreeNode 11 72 11 [1,2,0,4,8,9,10,7,6,5] [] [] t111581 = true := by
  decide +kernel
def t111580 : CertTree := (.conflictDup 0 3 7 9)
theorem t111580_ok : checkTreeNode 11 72 11 [1,2,10,4,8,9,0,7,6,5] [] [] t111580 = true := by
  decide +kernel
def t111579 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t111579_ok : checkTreeNode 11 72 11 [1,2,0,4,8,9,0,7,6,5] [10] [] t111579 = true := by
  decide +kernel
def t111578 : CertTree := (.conflictDup 4 6 7 10)
theorem t111578_ok : checkTreeNode 11 72 11 [1,2,0,4,10,9,7,8,6,5] [] [] t111578 = true := by
  decide +kernel
def t111577 : CertTree := (.conflictDup 2 4 7 9)
theorem t111577_ok : checkTreeNode 11 72 11 [1,2,10,4,0,9,7,8,6,5] [] [] t111577 = true := by
  decide +kernel
def t111576 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111576_ok : checkTreeNode 11 72 11 [1,2,0,4,0,9,7,8,6,5] [10] [] t111576 = true := by
  decide +kernel
def t111575 : CertTree := (.conflictDup 4 6 7 10)
theorem t111575_ok : checkTreeNode 11 72 11 [1,2,0,4,9,10,7,8,6,5] [] [] t111575 = true := by
  decide +kernel
def t111574 : CertTree := (.conflictDup 2 4 7 9)
theorem t111574_ok : checkTreeNode 11 72 11 [1,2,10,4,9,0,7,8,6,5] [] [] t111574 = true := by
  decide +kernel
def t111573 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111573_ok : checkTreeNode 11 72 11 [1,2,0,4,9,0,7,8,6,5] [10] [] t111573 = true := by
  decide +kernel
def t111572 : CertTree := (.conflictDup 3 6 7 10)
theorem t111572_ok : checkTreeNode 11 72 11 [1,2,0,4,9,8,7,10,6,5] [] [] t111572 = true := by
  decide +kernel
def t111571 : CertTree := (.conflictDup 0 4 4 6)
theorem t111571_ok : checkTreeNode 11 72 11 [1,2,10,4,9,8,7,0,6,5] [] [] t111571 = true := by
  decide +kernel
def t111570 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t111570_ok : checkTreeNode 11 72 11 [1,2,0,4,9,8,7,0,6,5] [10] [] t111570 = true := by
  decide +kernel
def t111569 : CertTree := (.conflictDup 3 6 6 9)
theorem t111569_ok : checkTreeNode 11 72 11 [1,2,0,4,8,10,7,9,6,5] [] [] t111569 = true := by
  decide +kernel
def t111568 : CertTree := (.conflictDup 2 5 6 9)
theorem t111568_ok : checkTreeNode 11 72 11 [1,2,10,4,8,0,7,9,6,5] [] [] t111568 = true := by
  decide +kernel
def t111567 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t111567_ok : checkTreeNode 11 72 11 [1,2,0,4,8,0,7,9,6,5] [10] [] t111567 = true := by
  decide +kernel
def t111566 : CertTree := (.conflictDup 3 6 7 10)
theorem t111566_ok : checkTreeNode 11 72 11 [1,2,0,4,8,9,7,10,6,5] [] [] t111566 = true := by
  decide +kernel
def t111565 : CertTree := (.conflictDup 1 4 5 7)
theorem t111565_ok : checkTreeNode 11 72 11 [1,2,10,4,8,9,7,0,6,5] [] [] t111565 = true := by
  decide +kernel
def t111564 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t111564_ok : checkTreeNode 11 72 11 [1,2,0,4,8,9,7,0,6,5] [10] [] t111564 = true := by
  decide +kernel
def t111563 : CertTree := (.conflictDup 3 5 7 9)
theorem t111563_ok : checkTreeNode 11 72 11 [1,2,0,4,10,7,9,8,6,5] [] [] t111563 = true := by
  decide +kernel
def t111562 : CertTree := (.conflictDup 2 4 7 9)
theorem t111562_ok : checkTreeNode 11 72 11 [1,2,10,4,0,7,9,8,6,5] [] [] t111562 = true := by
  decide +kernel
def t111561 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t111561_ok : checkTreeNode 11 72 11 [1,2,0,4,0,7,9,8,6,5] [10] [] t111561 = true := by
  decide +kernel
def t111560 : CertTree := (.advance 8 10 t150486)
theorem t111560_ok : checkTreeNode 11 72 11 [1,2,0,4,9,7,10,8,6,5] [] [] t111560 = true := by
  dsimp only [t111560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150486_ok]
  decide +kernel
def t111559 : CertTree := (.conflictDup 2 4 7 9)
theorem t111559_ok : checkTreeNode 11 72 11 [1,2,10,4,9,7,0,8,6,5] [] [] t111559 = true := by
  decide +kernel
def t111558 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t111558_ok : checkTreeNode 11 72 11 [1,2,0,4,9,7,0,8,6,5] [10] [] t111558 = true := by
  decide +kernel
def t111557 : CertTree := (.conflictDup 4 6 7 9)
theorem t111557_ok : checkTreeNode 11 72 11 [1,2,0,4,9,7,8,10,6,5] [] [] t111557 = true := by
  decide +kernel
def t111556 : CertTree := (.conflictDup 1 4 4 6)
theorem t111556_ok : checkTreeNode 11 72 11 [1,2,10,4,9,7,8,0,6,5] [] [] t111556 = true := by
  decide +kernel
def t111555 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t111555_ok : checkTreeNode 11 72 11 [1,2,0,4,9,7,8,0,6,5] [10] [] t111555 = true := by
  decide +kernel
def t111554 : CertTree := (.conflictDup 5 7 7 9)
theorem t111554_ok : checkTreeNode 11 72 11 [1,2,0,4,8,7,9,10,6,5] [] [] t111554 = true := by
  decide +kernel
def t111553 : CertTree := (.conflictDup 1 4 5 7)
theorem t111553_ok : checkTreeNode 11 72 11 [1,2,10,4,8,7,9,0,6,5] [] [] t111553 = true := by
  decide +kernel
def t111552 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t111552_ok : checkTreeNode 11 72 11 [1,2,0,4,8,7,9,0,6,5] [10] [] t111552 = true := by
  decide +kernel
def t111551 : CertTree := (.conflictDup 3 5 6 8)
theorem t111551_ok : checkTreeNode 11 72 11 [1,2,0,4,10,9,8,6,7,5] [] [] t111551 = true := by
  decide +kernel
def t111550 : CertTree := (.conflictDup 1 3 8 10)
theorem t111550_ok : checkTreeNode 11 72 11 [1,2,10,4,0,9,8,6,7,5] [] [] t111550 = true := by
  decide +kernel
def t111549 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111549_ok : checkTreeNode 11 72 11 [1,2,0,4,0,9,8,6,7,5] [10] [] t111549 = true := by
  decide +kernel
def t111548 : CertTree := (.conflictDup 4 6 7 10)
theorem t111548_ok : checkTreeNode 11 72 11 [1,2,0,4,10,8,9,6,7,5] [] [] t111548 = true := by
  decide +kernel
def t111547 : CertTree := (.conflictDup 1 3 8 10)
theorem t111547_ok : checkTreeNode 11 72 11 [1,2,10,4,0,8,9,6,7,5] [] [] t111547 = true := by
  decide +kernel
def t111546 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111546_ok : checkTreeNode 11 72 11 [1,2,0,4,0,8,9,6,7,5] [10] [] t111546 = true := by
  decide +kernel
def t111545 : CertTree := (.conflictDup 3 6 6 9)
theorem t111545_ok : checkTreeNode 11 72 11 [1,2,0,4,8,10,7,6,9,5] [] [] t111545 = true := by
  decide +kernel
def t111544 : CertTree := (.conflictDup 2 4 8 10)
theorem t111544_ok : checkTreeNode 11 72 11 [1,2,10,4,8,0,7,6,9,5] [] [] t111544 = true := by
  decide +kernel
def t111543 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111543_ok : checkTreeNode 11 72 11 [1,2,0,4,8,0,7,6,9,5] [10] [] t111543 = true := by
  decide +kernel
def t111542 : CertTree := (.conflictDup 3 6 7 10)
theorem t111542_ok : checkTreeNode 11 72 11 [1,2,0,4,8,9,7,6,10,5] [] [] t111542 = true := by
  decide +kernel
def t111541 : CertTree := (.conflictDup 0 3 6 8)
theorem t111541_ok : checkTreeNode 11 72 11 [1,2,10,4,8,9,7,6,0,5] [] [] t111541 = true := by
  decide +kernel
def t111540 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111540_ok : checkTreeNode 11 72 11 [1,2,0,4,8,9,7,6,0,5] [10] [] t111540 = true := by
  decide +kernel
def t111539 : CertTree := (.conflictDup 3 5 7 9)
theorem t111539_ok : checkTreeNode 11 72 11 [1,2,0,4,10,7,9,6,8,5] [] [] t111539 = true := by
  decide +kernel
def t111538 : CertTree := (.conflictDup 0 3 8 10)
theorem t111538_ok : checkTreeNode 11 72 11 [1,2,10,4,0,7,9,6,8,5] [] [] t111538 = true := by
  decide +kernel
def t111537 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111537_ok : checkTreeNode 11 72 11 [1,2,0,4,0,7,9,6,8,5] [10] [] t111537 = true := by
  decide +kernel
def t111536 : CertTree := (.conflictDup 5 7 8 10)
theorem t111536_ok : checkTreeNode 11 72 11 [1,2,0,4,9,7,8,6,10,5] [] [] t111536 = true := by
  decide +kernel
def t111535 : CertTree := (.conflictDup 2 4 6 8)
theorem t111535_ok : checkTreeNode 11 72 11 [1,2,10,4,9,7,8,6,0,5] [] [] t111535 = true := by
  decide +kernel
def t111534 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111534_ok : checkTreeNode 11 72 11 [1,2,0,4,9,7,8,6,0,5] [10] [] t111534 = true := by
  decide +kernel
def t111533 : CertTree := (.conflictDup 5 7 7 10)
theorem t111533_ok : checkTreeNode 11 72 11 [1,2,0,4,7,10,9,6,8,5] [] [] t111533 = true := by
  decide +kernel
def t111532 : CertTree := (.conflictDup 0 3 8 10)
theorem t111532_ok : checkTreeNode 11 72 11 [1,2,10,4,7,0,9,6,8,5] [] [] t111532 = true := by
  decide +kernel
def t111531 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111531_ok : checkTreeNode 11 72 11 [1,2,0,4,7,0,9,6,8,5] [10] [] t111531 = true := by
  decide +kernel
def t111530 : CertTree := (.conflictDup 5 7 7 10)
theorem t111530_ok : checkTreeNode 11 72 11 [1,2,0,4,7,9,10,6,8,5] [] [] t111530 = true := by
  decide +kernel
def t111529 : CertTree := (.conflictDup 0 3 8 10)
theorem t111529_ok : checkTreeNode 11 72 11 [1,2,10,4,7,9,0,6,8,5] [] [] t111529 = true := by
  decide +kernel
def t111528 : CertTree := (.dual 10 [(1,p 0xa90730839441c834518828c2)] [])
theorem t111528_ok : checkTreeNode 11 72 11 [1,2,0,4,7,9,0,6,8,5] [10] [] t111528 = true := by
  decide +kernel
def t111527 : CertTree := (.conflictDup 4 6 7 9)
theorem t111527_ok : checkTreeNode 11 72 11 [1,2,0,4,7,9,8,6,10,5] [] [] t111527 = true := by
  decide +kernel
def t111526 : CertTree := (.conflictDup 2 4 6 8)
theorem t111526_ok : checkTreeNode 11 72 11 [1,2,10,4,7,9,8,6,0,5] [] [] t111526 = true := by
  decide +kernel
def t111525 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111525_ok : checkTreeNode 11 72 11 [1,2,0,4,7,9,8,6,0,5] [10] [] t111525 = true := by
  decide +kernel
def t111524 : CertTree := (.branch false t150484 [(2,t150485)])
theorem t111524_ok : checkTreeNode 11 72 11 [1,2,0,4,9,10,6,8,7,5] [] [] t111524 = true := by
  dsimp only [t111524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150484_ok,t150485_ok]
  decide +kernel
def t111523 : CertTree := (.conflictDup 1 3 8 10)
theorem t111523_ok : checkTreeNode 11 72 11 [1,2,10,4,9,0,6,8,7,5] [] [] t111523 = true := by
  decide +kernel
def t111522 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111522_ok : checkTreeNode 11 72 11 [1,2,0,4,9,0,6,8,7,5] [10] [] t111522 = true := by
  decide +kernel
def t111521 : CertTree := (.conflictDup 3 6 6 9)
theorem t111521_ok : checkTreeNode 11 72 11 [1,2,0,4,10,8,6,9,7,5] [] [] t111521 = true := by
  decide +kernel
def t111520 : CertTree := (.conflictDup 1 3 8 10)
theorem t111520_ok : checkTreeNode 11 72 11 [1,2,10,4,0,8,6,9,7,5] [] [] t111520 = true := by
  decide +kernel
def t111519 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t111519_ok : checkTreeNode 11 72 11 [1,2,0,4,0,8,6,9,7,5] [10] [] t111519 = true := by
  decide +kernel
def t111518 : CertTree := (.conflictDup 4 6 7 9)
theorem t111518_ok : checkTreeNode 11 72 11 [1,2,0,4,9,8,6,10,7,5] [] [] t111518 = true := by
  decide +kernel
def t111517 : CertTree := (.conflictDup 1 3 8 10)
theorem t111517_ok : checkTreeNode 11 72 11 [1,2,10,4,9,8,6,0,7,5] [] [] t111517 = true := by
  decide +kernel
def t111516 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t111516_ok : checkTreeNode 11 72 11 [1,2,0,4,9,8,6,0,7,5] [10] [] t111516 = true := by
  decide +kernel
def t111515 : CertTree := (.conflictDup 5 7 7 9)
theorem t111515_ok : checkTreeNode 11 72 11 [1,2,0,4,8,10,6,7,9,5] [] [] t111515 = true := by
  decide +kernel
def t111514 : CertTree := (.conflictDup 2 4 8 10)
theorem t111514_ok : checkTreeNode 11 72 11 [1,2,10,4,8,0,6,7,9,5] [] [] t111514 = true := by
  decide +kernel
def t111513 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111513_ok : checkTreeNode 11 72 11 [1,2,0,4,8,0,6,7,9,5] [10] [] t111513 = true := by
  decide +kernel
def t111512 : CertTree := (.conflictDup 5 7 8 10)
theorem t111512_ok : checkTreeNode 11 72 11 [1,2,0,4,8,9,6,7,10,5] [] [] t111512 = true := by
  decide +kernel
def t111511 : CertTree := (.conflictDup 0 3 6 8)
theorem t111511_ok : checkTreeNode 11 72 11 [1,2,10,4,8,9,6,7,0,5] [] [] t111511 = true := by
  decide +kernel
def t111510 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111510_ok : checkTreeNode 11 72 11 [1,2,0,4,8,9,6,7,0,5] [10] [] t111510 = true := by
  decide +kernel
def t111509 : CertTree := (.conflictDup 3 6 7 9)
theorem t111509_ok : checkTreeNode 11 72 11 [1,2,0,4,8,7,6,10,9,5] [] [] t111509 = true := by
  decide +kernel
def t111508 : CertTree := (.conflictDup 2 4 8 10)
theorem t111508_ok : checkTreeNode 11 72 11 [1,2,10,4,8,7,6,0,9,5] [] [] t111508 = true := by
  decide +kernel
def t111507 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111507_ok : checkTreeNode 11 72 11 [1,2,0,4,8,7,6,0,9,5] [10] [] t111507 = true := by
  decide +kernel
def t111506 : CertTree := (.conflictDup 4 6 7 9)
theorem t111506_ok : checkTreeNode 11 72 11 [1,2,0,4,7,10,6,9,8,5] [] [] t111506 = true := by
  decide +kernel
def t111505 : CertTree := (.conflictDup 0 3 8 10)
theorem t111505_ok : checkTreeNode 11 72 11 [1,2,10,4,7,0,6,9,8,5] [] [] t111505 = true := by
  decide +kernel
def t111504 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111504_ok : checkTreeNode 11 72 11 [1,2,0,4,7,0,6,9,8,5] [10] [] t111504 = true := by
  decide +kernel
def t111503 : CertTree := (.conflictDup 4 6 6 8)
theorem t111503_ok : checkTreeNode 11 72 11 [1,2,0,4,7,9,6,10,8,5] [] [] t111503 = true := by
  decide +kernel
def t111502 : CertTree := (.conflictDup 0 3 8 10)
theorem t111502_ok : checkTreeNode 11 72 11 [1,2,10,4,7,9,6,0,8,5] [] [] t111502 = true := by
  decide +kernel
def t111501 : CertTree := (.dual 9998 [(139,p 0x15290714830a41452083c618828c2),(833,p 0xa948388418420a34518828c2)] [])
theorem t111501_ok : checkTreeNode 11 72 11 [1,2,0,4,7,9,6,0,8,5] [10] [] t111501 = true := by
  decide +kernel
def t111500 : CertTree := (.conflictDup 5 7 8 10)
theorem t111500_ok : checkTreeNode 11 72 11 [1,2,0,4,7,9,6,8,10,5] [] [] t111500 = true := by
  decide +kernel
def t111499 : CertTree := (.conflictDup 2 4 6 8)
theorem t111499_ok : checkTreeNode 11 72 11 [1,2,10,4,7,9,6,8,0,5] [] [] t111499 = true := by
  decide +kernel
def t111498 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111498_ok : checkTreeNode 11 72 11 [1,2,0,4,7,9,6,8,0,5] [10] [] t111498 = true := by
  decide +kernel
def t72017 : CertTree := (.branch false t111588 [(2,t111589),(4,t111590)])
theorem t72017_ok : checkTreeNode 11 72 10 [1,2,0,4,0,9,8,7,6,5] [] [] t72017 = true := by
  dsimp only [t72017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111588_ok,t111589_ok,t111590_ok]
  decide +kernel
def t72016 : CertTree := (.conflictDup 3 5 7 9)
theorem t72016_ok : checkTreeNode 11 72 10 [1,2,0,4,9,0,8,7,6,5] [] [] t72016 = true := by
  decide +kernel
def t72015 : CertTree := (.conflictDup 1 3 8 10)
theorem t72015_ok : checkTreeNode 11 72 10 [1,2,9,4,0,0,8,7,6,5] [] [] t72015 = true := by
  decide +kernel
def t72014 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t72014_ok : checkTreeNode 11 72 10 [1,2,0,4,0,0,8,7,6,5] [9] [] t72014 = true := by
  decide +kernel
def t72013 : CertTree := (.branch false t111585 [(2,t111586),(4,t111587)])
theorem t72013_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,9,7,6,5] [] [] t72013 = true := by
  dsimp only [t72013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111585_ok,t111586_ok,t111587_ok]
  decide +kernel
def t72012 : CertTree := (.conflictDup 3 5 7 9)
theorem t72012_ok : checkTreeNode 11 72 10 [1,2,0,4,9,8,0,7,6,5] [] [] t72012 = true := by
  decide +kernel
def t72011 : CertTree := (.conflictDup 1 3 8 10)
theorem t72011_ok : checkTreeNode 11 72 10 [1,2,9,4,0,8,0,7,6,5] [] [] t72011 = true := by
  decide +kernel
def t72010 : CertTree := (.dual 7 [(1,p 0x1520e61e31482c418820c2)] [])
theorem t72010_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,0,7,6,5] [9] [] t72010 = true := by
  decide +kernel
def t72009 : CertTree := (.branch false t111582 [(2,t111583),(5,t111584)])
theorem t72009_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,9,7,6,5] [] [] t72009 = true := by
  dsimp only [t72009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111582_ok,t111583_ok,t111584_ok]
  decide +kernel
def t72008 : CertTree := (.branch false t111579 [(2,t111580),(6,t111581)])
theorem t72008_ok : checkTreeNode 11 72 10 [1,2,0,4,8,9,0,7,6,5] [] [] t72008 = true := by
  dsimp only [t72008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111579_ok,t111580_ok,t111581_ok]
  decide +kernel
def t72007 : CertTree := (.conflictDup 1 3 8 10)
theorem t72007_ok : checkTreeNode 11 72 10 [1,2,9,4,8,0,0,7,6,5] [] [] t72007 = true := by
  decide +kernel
def t72006 : CertTree := (.dual 10004 [(355,p 0x15548314398834518828c2),(496,p 0x153c631431882c518820c2),(497,p 0x89a318a18c41620c4),(2624,p 0x1e318c)] [])
theorem t72006_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,0,7,6,5] [9] [] t72006 = true := by
  decide +kernel
def t72005 : CertTree := (.branch false t111576 [(2,t111577),(4,t111578)])
theorem t72005_ok : checkTreeNode 11 72 10 [1,2,0,4,0,9,7,8,6,5] [] [] t72005 = true := by
  dsimp only [t72005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111576_ok,t111577_ok,t111578_ok]
  decide +kernel
def t72004 : CertTree := (.branch false t111573 [(2,t111574),(5,t111575)])
theorem t72004_ok : checkTreeNode 11 72 10 [1,2,0,4,9,0,7,8,6,5] [] [] t72004 = true := by
  dsimp only [t72004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111573_ok,t111574_ok,t111575_ok]
  decide +kernel
def t72003 : CertTree := (.conflictDup 1 3 8 10)
theorem t72003_ok : checkTreeNode 11 72 10 [1,2,9,4,0,0,7,8,6,5] [] [] t72003 = true := by
  decide +kernel
def t72002 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t72002_ok : checkTreeNode 11 72 10 [1,2,0,4,0,0,7,8,6,5] [9] [] t72002 = true := by
  decide +kernel
def t72001 : CertTree := (.conflictDup 5 7 7 9)
theorem t72001_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,7,9,6,5] [] [] t72001 = true := by
  decide +kernel
def t72000 : CertTree := (.branch false t111570 [(2,t111571),(7,t111572)])
theorem t72000_ok : checkTreeNode 11 72 10 [1,2,0,4,9,8,7,0,6,5] [] [] t72000 = true := by
  dsimp only [t72000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111570_ok,t111571_ok,t111572_ok]
  decide +kernel
def t71999 : CertTree := (.conflictDup 1 3 8 10)
theorem t71999_ok : checkTreeNode 11 72 10 [1,2,9,4,0,8,7,0,6,5] [] [] t71999 = true := by
  decide +kernel
def t71998 : CertTree := (.dual 10002 [(373,p 0x2a520e290622394834518828c2),(821,p 0x2a520e21061e31482c418820c2),(75,p 0x29081a31482c418820c2),(298,p 0x2108162948)] [])
theorem t71998_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,7,0,6,5] [9] [] t71998 = true := by
  decide +kernel
def t71997 : CertTree := (.branch false t111567 [(2,t111568),(5,t111569)])
theorem t71997_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,7,9,6,5] [] [] t71997 = true := by
  dsimp only [t71997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111567_ok,t111568_ok,t111569_ok]
  decide +kernel
def t71996 : CertTree := (.branch false t111564 [(2,t111565),(7,t111566)])
theorem t71996_ok : checkTreeNode 11 72 10 [1,2,0,4,8,9,7,0,6,5] [] [] t71996 = true := by
  dsimp only [t71996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111564_ok,t111565_ok,t111566_ok]
  decide +kernel
def t71995 : CertTree := (.conflictDup 1 3 8 10)
theorem t71995_ok : checkTreeNode 11 72 10 [1,2,9,4,8,0,7,0,6,5] [] [] t71995 = true := by
  decide +kernel
def t71994 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t71994_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,7,0,6,5] [9] [] t71994 = true := by
  decide +kernel
def t71993 : CertTree := (.branch false t111561 [(2,t111562),(4,t111563)])
theorem t71993_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,9,8,6,5] [] [] t71993 = true := by
  dsimp only [t71993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111561_ok,t111562_ok,t111563_ok]
  decide +kernel
def t71992 : CertTree := (.branch false t111558 [(2,t111559),(6,t111560)])
theorem t71992_ok : checkTreeNode 11 72 10 [1,2,0,4,9,7,0,8,6,5] [] [] t71992 = true := by
  dsimp only [t71992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111558_ok,t111559_ok,t111560_ok]
  decide +kernel
def t71991 : CertTree := (.conflictDup 1 3 8 10)
theorem t71991_ok : checkTreeNode 11 72 10 [1,2,9,4,0,7,0,8,6,5] [] [] t71991 = true := by
  decide +kernel
def t71990 : CertTree := (.dual 7 [(1,p 0x1520e61e31482c418820c2)] [])
theorem t71990_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,0,8,6,5] [9] [] t71990 = true := by
  decide +kernel
def t71989 : CertTree := (.conflictDup 5 7 7 9)
theorem t71989_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,8,9,6,5] [] [] t71989 = true := by
  decide +kernel
def t71988 : CertTree := (.branch false t111555 [(2,t111556),(7,t111557)])
theorem t71988_ok : checkTreeNode 11 72 10 [1,2,0,4,9,7,8,0,6,5] [] [] t71988 = true := by
  dsimp only [t71988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111555_ok,t111556_ok,t111557_ok]
  decide +kernel
def t71987 : CertTree := (.conflictDup 1 3 8 10)
theorem t71987_ok : checkTreeNode 11 72 10 [1,2,9,4,0,7,8,0,6,5] [] [] t71987 = true := by
  decide +kernel
def t71986 : CertTree := (.dual 10002 [(373,p 0x2a520e290622394834518828c2),(821,p 0x2a520e21061e31482c418820c2),(75,p 0x29081a31482c418820c2),(298,p 0x2108162948)] [])
theorem t71986_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,8,0,6,5] [9] [] t71986 = true := by
  decide +kernel
def t71985 : CertTree := (.conflictDup 4 6 7 9)
theorem t71985_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,0,9,6,5] [] [] t71985 = true := by
  decide +kernel
def t71984 : CertTree := (.branch false t111552 [(2,t111553),(7,t111554)])
theorem t71984_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,9,0,6,5] [] [] t71984 = true := by
  dsimp only [t71984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111552_ok,t111553_ok,t111554_ok]
  decide +kernel
def t71983 : CertTree := (.conflictDup 1 3 8 10)
theorem t71983_ok : checkTreeNode 11 72 10 [1,2,9,4,8,7,0,0,6,5] [] [] t71983 = true := by
  decide +kernel
def t71982 : CertTree := (.dual 10000 [(909,p 0x2a990730739439c834618828c2),(3636,p 0x2239ce),(910,p 0x4210)] [])
theorem t71982_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,0,0,6,5] [9] [] t71982 = true := by
  decide +kernel
def t71981 : CertTree := (.branch false t111549 [(2,t111550),(4,t111551)])
theorem t71981_ok : checkTreeNode 11 72 10 [1,2,0,4,0,9,8,6,7,5] [] [] t71981 = true := by
  dsimp only [t71981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111549_ok,t111550_ok,t111551_ok]
  decide +kernel
def t71980 : CertTree := (.conflictDup 3 5 7 9)
theorem t71980_ok : checkTreeNode 11 72 10 [1,2,0,4,9,0,8,6,7,5] [] [] t71980 = true := by
  decide +kernel
def t71979 : CertTree := (.conflictDup 0 3 8 10)
theorem t71979_ok : checkTreeNode 11 72 10 [1,2,9,4,0,0,8,6,7,5] [] [] t71979 = true := by
  decide +kernel
def t71978 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71978_ok : checkTreeNode 11 72 10 [1,2,0,4,0,0,8,6,7,5] [9] [] t71978 = true := by
  decide +kernel
def t71977 : CertTree := (.branch false t111546 [(2,t111547),(4,t111548)])
theorem t71977_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,9,6,7,5] [] [] t71977 = true := by
  dsimp only [t71977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111546_ok,t111547_ok,t111548_ok]
  decide +kernel
def t71976 : CertTree := (.conflictDup 3 5 7 9)
theorem t71976_ok : checkTreeNode 11 72 10 [1,2,0,4,9,8,0,6,7,5] [] [] t71976 = true := by
  decide +kernel
def t71975 : CertTree := (.conflictDup 0 3 8 10)
theorem t71975_ok : checkTreeNode 11 72 10 [1,2,9,4,0,8,0,6,7,5] [] [] t71975 = true := by
  decide +kernel
def t71974 : CertTree := (.dual 10002 [(373,p 0x1528e622394834518828c2),(821,p 0x1520e61e31482c418820c2),(75,p 0xf1ce61a31482c418820c2),(298,p 0x162948)] [])
theorem t71974_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,0,6,7,5] [9] [] t71974 = true := by
  decide +kernel
def t71973 : CertTree := (.conflictDup 5 7 7 9)
theorem t71973_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,7,6,9,5] [] [] t71973 = true := by
  decide +kernel
def t71972 : CertTree := (.conflictDup 3 5 6 8)
theorem t71972_ok : checkTreeNode 11 72 10 [1,2,0,4,9,8,7,6,0,5] [] [] t71972 = true := by
  decide +kernel
def t71971 : CertTree := (.conflictDup 2 4 6 8)
theorem t71971_ok : checkTreeNode 11 72 10 [1,2,9,4,0,8,7,6,0,5] [] [] t71971 = true := by
  decide +kernel
def t71970 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71970_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,7,6,0,5] [9] [] t71970 = true := by
  decide +kernel
def t71969 : CertTree := (.branch false t111543 [(2,t111544),(5,t111545)])
theorem t71969_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,7,6,9,5] [] [] t71969 = true := by
  dsimp only [t71969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111543_ok,t111544_ok,t111545_ok]
  decide +kernel
def t71968 : CertTree := (.branch false t111540 [(2,t111541),(8,t111542)])
theorem t71968_ok : checkTreeNode 11 72 10 [1,2,0,4,8,9,7,6,0,5] [] [] t71968 = true := by
  dsimp only [t71968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111540_ok,t111541_ok,t111542_ok]
  decide +kernel
def t71967 : CertTree := (.conflictDup 2 4 6 8)
theorem t71967_ok : checkTreeNode 11 72 10 [1,2,9,4,8,0,7,6,0,5] [] [] t71967 = true := by
  decide +kernel
def t71966 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t71966_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,7,6,0,5] [9] [] t71966 = true := by
  decide +kernel
def t71965 : CertTree := (.branch false t111537 [(2,t111538),(4,t111539)])
theorem t71965_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,9,6,8,5] [] [] t71965 = true := by
  dsimp only [t71965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111537_ok,t111538_ok,t111539_ok]
  decide +kernel
def t71964 : CertTree := (.conflictDup 3 5 8 10)
theorem t71964_ok : checkTreeNode 11 72 10 [1,2,0,4,9,7,0,6,8,5] [] [] t71964 = true := by
  decide +kernel
def t71963 : CertTree := (.conflictDup 2 4 8 10)
theorem t71963_ok : checkTreeNode 11 72 10 [1,2,9,4,0,7,0,6,8,5] [] [] t71963 = true := by
  decide +kernel
def t71962 : CertTree := (.dual 10002 [(373,p 0x1528e622394834518828c2),(821,p 0x1520e61e31482c418820c2),(75,p 0xf1ce61a31482c418820c2),(298,p 0x162948)] [])
theorem t71962_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,0,6,8,5] [9] [] t71962 = true := by
  decide +kernel
def t71961 : CertTree := (.conflictDup 6 8 8 10)
theorem t71961_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,8,6,9,5] [] [] t71961 = true := by
  decide +kernel
def t71960 : CertTree := (.branch false t111534 [(2,t111535),(8,t111536)])
theorem t71960_ok : checkTreeNode 11 72 10 [1,2,0,4,9,7,8,6,0,5] [] [] t71960 = true := by
  dsimp only [t71960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111534_ok,t111535_ok,t111536_ok]
  decide +kernel
def t71959 : CertTree := (.conflictDup 1 4 5 7)
theorem t71959_ok : checkTreeNode 11 72 10 [1,2,9,4,0,7,8,6,0,5] [] [] t71959 = true := by
  decide +kernel
def t71958 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71958_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,8,6,0,5] [9] [] t71958 = true := by
  decide +kernel
def t71957 : CertTree := (.conflictDup 4 6 7 9)
theorem t71957_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,0,6,9,5] [] [] t71957 = true := by
  decide +kernel
def t71956 : CertTree := (.conflictDup 4 6 6 8)
theorem t71956_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,9,6,0,5] [] [] t71956 = true := by
  decide +kernel
def t71955 : CertTree := (.conflictDup 1 4 4 6)
theorem t71955_ok : checkTreeNode 11 72 10 [1,2,9,4,8,7,0,6,0,5] [] [] t71955 = true := by
  decide +kernel
def t71954 : CertTree := (.dual 11 [(1,p 0x54a4a0a90730839441c834618828c2),(1,p 0xa4a439ce),(3,p 0x4a52)] [])
theorem t71954_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,0,6,0,5] [9] [] t71954 = true := by
  decide +kernel
def t71953 : CertTree := (.branch false t111531 [(2,t111532),(5,t111533)])
theorem t71953_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,9,6,8,5] [] [] t71953 = true := by
  dsimp only [t71953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111531_ok,t111532_ok,t111533_ok]
  decide +kernel
def t71952 : CertTree := (.branch false t111528 [(2,t111529),(6,t111530)])
theorem t71952_ok : checkTreeNode 11 72 10 [1,2,0,4,7,9,0,6,8,5] [] [] t71952 = true := by
  dsimp only [t71952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111528_ok,t111529_ok,t111530_ok]
  decide +kernel
def t71951 : CertTree := (.conflictDup 2 4 8 10)
theorem t71951_ok : checkTreeNode 11 72 10 [1,2,9,4,7,0,0,6,8,5] [] [] t71951 = true := by
  decide +kernel
def t71950 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t71950_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,0,6,8,5] [9] [] t71950 = true := by
  decide +kernel
def t71949 : CertTree := (.conflictDup 6 8 8 10)
theorem t71949_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,8,6,9,5] [] [] t71949 = true := by
  decide +kernel
def t71948 : CertTree := (.branch false t111525 [(2,t111526),(8,t111527)])
theorem t71948_ok : checkTreeNode 11 72 10 [1,2,0,4,7,9,8,6,0,5] [] [] t71948 = true := by
  dsimp only [t71948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111525_ok,t111526_ok,t111527_ok]
  decide +kernel
def t71947 : CertTree := (.conflictDup 1 3 3 5)
theorem t71947_ok : checkTreeNode 11 72 10 [1,2,9,4,7,0,8,6,0,5] [] [] t71947 = true := by
  decide +kernel
def t71946 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t71946_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,8,6,0,5] [9] [] t71946 = true := by
  decide +kernel
def t71945 : CertTree := (.conflictDup 4 6 7 9)
theorem t71945_ok : checkTreeNode 11 72 10 [1,2,0,4,7,8,0,6,9,5] [] [] t71945 = true := by
  decide +kernel
def t71944 : CertTree := (.conflictDup 4 6 6 8)
theorem t71944_ok : checkTreeNode 11 72 10 [1,2,0,4,7,8,9,6,0,5] [] [] t71944 = true := by
  decide +kernel
def t71943 : CertTree := (.conflictDup 1 4 4 6)
theorem t71943_ok : checkTreeNode 11 72 10 [1,2,9,4,7,8,0,6,0,5] [] [] t71943 = true := by
  decide +kernel
def t71942 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t71942_ok : checkTreeNode 11 72 10 [1,2,0,4,7,8,0,6,0,5] [9] [] t71942 = true := by
  decide +kernel
def t71941 : CertTree := (.conflictDup 5 7 7 9)
theorem t71941_ok : checkTreeNode 11 72 10 [1,2,0,4,0,9,6,8,7,5] [] [] t71941 = true := by
  decide +kernel
def t71940 : CertTree := (.branch false t111522 [(2,t111523),(5,t111524)])
theorem t71940_ok : checkTreeNode 11 72 10 [1,2,0,4,9,0,6,8,7,5] [] [] t71940 = true := by
  dsimp only [t71940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111522_ok,t111523_ok,t111524_ok]
  decide +kernel
def t71939 : CertTree := (.conflictDup 0 3 8 10)
theorem t71939_ok : checkTreeNode 11 72 10 [1,2,9,4,0,0,6,8,7,5] [] [] t71939 = true := by
  decide +kernel
def t71938 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71938_ok : checkTreeNode 11 72 10 [1,2,0,4,0,0,6,8,7,5] [9] [] t71938 = true := by
  decide +kernel
def t71937 : CertTree := (.branch false t111519 [(2,t111520),(4,t111521)])
theorem t71937_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,6,9,7,5] [] [] t71937 = true := by
  dsimp only [t71937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111519_ok,t111520_ok,t111521_ok]
  decide +kernel
def t71936 : CertTree := (.branch false t111516 [(2,t111517),(7,t111518)])
theorem t71936_ok : checkTreeNode 11 72 10 [1,2,0,4,9,8,6,0,7,5] [] [] t71936 = true := by
  dsimp only [t71936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111516_ok,t111517_ok,t111518_ok]
  decide +kernel
def t71935 : CertTree := (.conflictDup 0 3 8 10)
theorem t71935_ok : checkTreeNode 11 72 10 [1,2,9,4,0,8,6,0,7,5] [] [] t71935 = true := by
  decide +kernel
def t71934 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t71934_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,6,0,7,5] [9] [] t71934 = true := by
  decide +kernel
def t71933 : CertTree := (.conflictDup 5 7 8 10)
theorem t71933_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,6,7,9,5] [] [] t71933 = true := by
  decide +kernel
def t71932 : CertTree := (.conflictDup 3 5 6 8)
theorem t71932_ok : checkTreeNode 11 72 10 [1,2,0,4,9,8,6,7,0,5] [] [] t71932 = true := by
  decide +kernel
def t71931 : CertTree := (.conflictDup 2 4 6 8)
theorem t71931_ok : checkTreeNode 11 72 10 [1,2,9,4,0,8,6,7,0,5] [] [] t71931 = true := by
  decide +kernel
def t71930 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71930_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,6,7,0,5] [9] [] t71930 = true := by
  decide +kernel
def t71929 : CertTree := (.branch false t111513 [(2,t111514),(5,t111515)])
theorem t71929_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,6,7,9,5] [] [] t71929 = true := by
  dsimp only [t71929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111513_ok,t111514_ok,t111515_ok]
  decide +kernel
def t71928 : CertTree := (.branch false t111510 [(2,t111511),(8,t111512)])
theorem t71928_ok : checkTreeNode 11 72 10 [1,2,0,4,8,9,6,7,0,5] [] [] t71928 = true := by
  dsimp only [t71928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111510_ok,t111511_ok,t111512_ok]
  decide +kernel
def t71927 : CertTree := (.conflictDup 2 4 6 8)
theorem t71927_ok : checkTreeNode 11 72 10 [1,2,9,4,8,0,6,7,0,5] [] [] t71927 = true := by
  decide +kernel
def t71926 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t71926_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,6,7,0,5] [9] [] t71926 = true := by
  decide +kernel
def t71925 : CertTree := (.conflictDup 6 8 8 10)
theorem t71925_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,6,8,9,5] [] [] t71925 = true := by
  decide +kernel
def t71924 : CertTree := (.conflictDup 3 5 5 7)
theorem t71924_ok : checkTreeNode 11 72 10 [1,2,0,4,9,7,6,8,0,5] [] [] t71924 = true := by
  decide +kernel
def t71923 : CertTree := (.conflictDup 2 4 5 7)
theorem t71923_ok : checkTreeNode 11 72 10 [1,2,9,4,0,7,6,8,0,5] [] [] t71923 = true := by
  decide +kernel
def t71922 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71922_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,6,8,0,5] [9] [] t71922 = true := by
  decide +kernel
def t71921 : CertTree := (.branch false t111507 [(2,t111508),(7,t111509)])
theorem t71921_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,6,0,9,5] [] [] t71921 = true := by
  dsimp only [t71921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111507_ok,t111508_ok,t111509_ok]
  decide +kernel
def t71920 : CertTree := (.conflictDup 4 6 6 8)
theorem t71920_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,6,9,0,5] [] [] t71920 = true := by
  decide +kernel
def t71919 : CertTree := (.conflictDup 2 4 5 7)
theorem t71919_ok : checkTreeNode 11 72 10 [1,2,9,4,8,7,6,0,0,5] [] [] t71919 = true := by
  decide +kernel
def t71918 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t71918_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,6,0,0,5] [9] [] t71918 = true := by
  decide +kernel
def t71917 : CertTree := (.branch false t111504 [(2,t111505),(5,t111506)])
theorem t71917_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,6,9,8,5] [] [] t71917 = true := by
  dsimp only [t71917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111504_ok,t111505_ok,t111506_ok]
  decide +kernel
def t71916 : CertTree := (.branch false t111501 [(2,t111502),(7,t111503)])
theorem t71916_ok : checkTreeNode 11 72 10 [1,2,0,4,7,9,6,0,8,5] [] [] t71916 = true := by
  dsimp only [t71916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111501_ok,t111502_ok,t111503_ok]
  decide +kernel
def t71915 : CertTree := (.conflictDup 2 4 8 10)
theorem t71915_ok : checkTreeNode 11 72 10 [1,2,9,4,7,0,6,0,8,5] [] [] t71915 = true := by
  decide +kernel
def t71914 : CertTree := (.dual 10000 [(833,p 0x2a520e44831439882c518828c2),(834,p 0x1521071e398a1c318818c2)] [])
theorem t71914_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,6,0,8,5] [9] [] t71914 = true := by
  decide +kernel
def t71913 : CertTree := (.conflictDup 6 8 8 10)
theorem t71913_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,6,8,9,5] [] [] t71913 = true := by
  decide +kernel
def t71912 : CertTree := (.branch false t111498 [(2,t111499),(8,t111500)])
theorem t71912_ok : checkTreeNode 11 72 10 [1,2,0,4,7,9,6,8,0,5] [] [] t71912 = true := by
  dsimp only [t71912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111498_ok,t111499_ok,t111500_ok]
  decide +kernel
def t71911 : CertTree := (.conflictDup 1 3 3 5)
theorem t71911_ok : checkTreeNode 11 72 10 [1,2,9,4,7,0,6,8,0,5] [] [] t71911 = true := by
  decide +kernel
def t71910 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t71910_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,6,8,0,5] [9] [] t71910 = true := by
  decide +kernel
def t71909 : CertTree := (.conflictDup 5 7 8 10)
theorem t71909_ok : checkTreeNode 11 72 10 [1,2,0,4,7,8,6,0,9,5] [] [] t71909 = true := by
  decide +kernel
def t71908 : CertTree := (.conflictDup 4 6 6 8)
theorem t71908_ok : checkTreeNode 11 72 10 [1,2,0,4,7,8,6,9,0,5] [] [] t71908 = true := by
  decide +kernel
def t71907 : CertTree := (.conflictDup 1 4 4 6)
theorem t71907_ok : checkTreeNode 11 72 10 [1,2,9,4,7,8,6,0,0,5] [] [] t71907 = true := by
  decide +kernel
def t71906 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t71906_ok : checkTreeNode 11 72 10 [1,2,0,4,7,8,6,0,0,5] [9] [] t71906 = true := by
  decide +kernel
def t39788 : CertTree := (.branch false t72014 [(2,t72015),(4,t72016),(5,t72017)])
theorem t39788_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,8,7,6,5] [] [] t39788 = true := by
  dsimp only [t39788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72014_ok,t72015_ok,t72016_ok,t72017_ok]
  decide +kernel
def t39787 : CertTree := (.branch false t72010 [(2,t72011),(4,t72012),(6,t72013)])
theorem t39787_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,0,7,6,5] [] [] t39787 = true := by
  dsimp only [t39787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72010_ok,t72011_ok,t72012_ok,t72013_ok]
  decide +kernel
def t39786 : CertTree := (.branch false t72006 [(2,t72007),(5,t72008),(6,t72009)])
theorem t39786_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,0,7,6,5] [] [] t39786 = true := by
  dsimp only [t39786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72006_ok,t72007_ok,t72008_ok,t72009_ok]
  decide +kernel
def t39785 : CertTree := (.conflictDup 0 3 8 10)
theorem t39785_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,0,7,6,5] [] [] t39785 = true := by
  decide +kernel
def t39784 : CertTree := (.dual 7 [(1,p 0x2a89e31482c418820c2)] [])
theorem t39784_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,0,7,6,5] [8] [] t39784 = true := by
  decide +kernel
def t39783 : CertTree := (.branch false t72002 [(2,t72003),(4,t72004),(5,t72005)])
theorem t39783_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,7,8,6,5] [] [] t39783 = true := by
  dsimp only [t39783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72002_ok,t72003_ok,t72004_ok,t72005_ok]
  decide +kernel
def t39782 : CertTree := (.branch false t71998 [(2,t71999),(4,t72000),(7,t72001)])
theorem t39782_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,7,0,6,5] [] [] t39782 = true := by
  dsimp only [t39782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71998_ok,t71999_ok,t72000_ok,t72001_ok]
  decide +kernel
def t39781 : CertTree := (.branch false t71994 [(2,t71995),(5,t71996),(7,t71997)])
theorem t39781_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,7,0,6,5] [] [] t39781 = true := by
  dsimp only [t39781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71994_ok,t71995_ok,t71996_ok,t71997_ok]
  decide +kernel
def t39780 : CertTree := (.conflictDup 0 3 8 10)
theorem t39780_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,7,0,6,5] [] [] t39780 = true := by
  decide +kernel
def t39779 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t39779_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,7,0,6,5] [8] [] t39779 = true := by
  decide +kernel
def t39778 : CertTree := (.branch false t71990 [(2,t71991),(4,t71992),(6,t71993)])
theorem t39778_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,0,8,6,5] [] [] t39778 = true := by
  dsimp only [t39778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71990_ok,t71991_ok,t71992_ok,t71993_ok]
  decide +kernel
def t39777 : CertTree := (.branch false t71986 [(2,t71987),(4,t71988),(7,t71989)])
theorem t39777_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,8,0,6,5] [] [] t39777 = true := by
  dsimp only [t39777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71986_ok,t71987_ok,t71988_ok,t71989_ok]
  decide +kernel
def t39776 : CertTree := (.branch false t71982 [(2,t71983),(6,t71984),(7,t71985)])
theorem t39776_ok : checkTreeNode 11 72 9 [1,2,0,4,8,7,0,0,6,5] [] [] t39776 = true := by
  dsimp only [t39776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71982_ok,t71983_ok,t71984_ok,t71985_ok]
  decide +kernel
def t39775 : CertTree := (.conflictDup 0 3 8 10)
theorem t39775_ok : checkTreeNode 11 72 9 [1,2,8,4,0,7,0,0,6,5] [] [] t39775 = true := by
  decide +kernel
def t39774 : CertTree := (.dual 7 [(1,p 0x55520e61e31482c418820c2)] [])
theorem t39774_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,0,0,6,5] [8] [] t39774 = true := by
  decide +kernel
def t39773 : CertTree := (.branch false t71978 [(2,t71979),(4,t71980),(5,t71981)])
theorem t39773_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,8,6,7,5] [] [] t39773 = true := by
  dsimp only [t39773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71978_ok,t71979_ok,t71980_ok,t71981_ok]
  decide +kernel
def t39772 : CertTree := (.branch false t71974 [(2,t71975),(4,t71976),(6,t71977)])
theorem t39772_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,0,6,7,5] [] [] t39772 = true := by
  dsimp only [t39772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71974_ok,t71975_ok,t71976_ok,t71977_ok]
  decide +kernel
def t39771 : CertTree := (.conflictDup 3 5 8 10)
theorem t39771_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,0,6,7,5] [] [] t39771 = true := by
  decide +kernel
def t39770 : CertTree := (.conflictDup 2 4 8 10)
theorem t39770_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,0,6,7,5] [] [] t39770 = true := by
  decide +kernel
def t39769 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t39769_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,0,6,7,5] [8] [] t39769 = true := by
  decide +kernel
def t39768 : CertTree := (.conflictDup 6 8 8 10)
theorem t39768_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,7,6,8,5] [] [] t39768 = true := by
  decide +kernel
def t39767 : CertTree := (.branch false t71970 [(2,t71971),(4,t71972),(8,t71973)])
theorem t39767_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,7,6,0,5] [] [] t39767 = true := by
  dsimp only [t39767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71970_ok,t71971_ok,t71972_ok,t71973_ok]
  decide +kernel
def t39766 : CertTree := (.branch false t71966 [(2,t71967),(5,t71968),(8,t71969)])
theorem t39766_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,7,6,0,5] [] [] t39766 = true := by
  dsimp only [t39766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71966_ok,t71967_ok,t71968_ok,t71969_ok]
  decide +kernel
def t39765 : CertTree := (.dual 8 [(1,p 0x1529281493913c62902946),(1,p 0xa4a47962948)] [])
theorem t39765_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,7,6,0,5] [] [] t39765 = true := by
  decide +kernel
def t39764 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t39764_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,7,6,0,5] [8] [] t39764 = true := by
  decide +kernel
def t39763 : CertTree := (.branch false t71962 [(2,t71963),(4,t71964),(6,t71965)])
theorem t39763_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,0,6,8,5] [] [] t39763 = true := by
  dsimp only [t39763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71962_ok,t71963_ok,t71964_ok,t71965_ok]
  decide +kernel
def t39762 : CertTree := (.branch false t71958 [(2,t71959),(4,t71960),(8,t71961)])
theorem t39762_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,8,6,0,5] [] [] t39762 = true := by
  dsimp only [t39762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71958_ok,t71959_ok,t71960_ok,t71961_ok]
  decide +kernel
def t39761 : CertTree := (.branch false t71954 [(2,t71955),(6,t71956),(8,t71957)])
theorem t39761_ok : checkTreeNode 11 72 9 [1,2,0,4,8,7,0,6,0,5] [] [] t39761 = true := by
  dsimp only [t39761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71954_ok,t71955_ok,t71956_ok,t71957_ok]
  decide +kernel
def t39760 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t39760_ok : checkTreeNode 11 72 9 [1,2,8,4,0,7,0,6,0,5] [] [] t39760 = true := by
  decide +kernel
def t39759 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t39759_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,0,6,0,5] [8] [] t39759 = true := by
  decide +kernel
def t39758 : CertTree := (.branch false t71950 [(2,t71951),(5,t71952),(6,t71953)])
theorem t39758_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,0,6,8,5] [] [] t39758 = true := by
  dsimp only [t39758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71950_ok,t71951_ok,t71952_ok,t71953_ok]
  decide +kernel
def t39757 : CertTree := (.branch false t71946 [(2,t71947),(5,t71948),(8,t71949)])
theorem t39757_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,8,6,0,5] [] [] t39757 = true := by
  dsimp only [t39757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71946_ok,t71947_ok,t71948_ok,t71949_ok]
  decide +kernel
def t39756 : CertTree := (.branch false t71942 [(2,t71943),(6,t71944),(8,t71945)])
theorem t39756_ok : checkTreeNode 11 72 9 [1,2,0,4,7,8,0,6,0,5] [] [] t39756 = true := by
  dsimp only [t39756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71942_ok,t71943_ok,t71944_ok,t71945_ok]
  decide +kernel
def t39755 : CertTree := (.conflictDup 0 3 3 5)
theorem t39755_ok : checkTreeNode 11 72 9 [1,2,8,4,7,0,0,6,0,5] [] [] t39755 = true := by
  decide +kernel
def t39754 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t39754_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,0,6,0,5] [8] [] t39754 = true := by
  decide +kernel
def t39753 : CertTree := (.branch false t71938 [(2,t71939),(4,t71940),(5,t71941)])
theorem t39753_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,6,8,7,5] [] [] t39753 = true := by
  dsimp only [t39753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71938_ok,t71939_ok,t71940_ok,t71941_ok]
  decide +kernel
def t39752 : CertTree := (.branch false t71934 [(2,t71935),(4,t71936),(7,t71937)])
theorem t39752_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,6,0,7,5] [] [] t39752 = true := by
  dsimp only [t39752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71934_ok,t71935_ok,t71936_ok,t71937_ok]
  decide +kernel
def t39751 : CertTree := (.conflictDup 3 5 8 10)
theorem t39751_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,6,0,7,5] [] [] t39751 = true := by
  decide +kernel
def t39750 : CertTree := (.conflictDup 2 4 8 10)
theorem t39750_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,6,0,7,5] [] [] t39750 = true := by
  decide +kernel
def t39749 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t39749_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,6,0,7,5] [8] [] t39749 = true := by
  decide +kernel
def t39748 : CertTree := (.conflictDup 6 8 8 10)
theorem t39748_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,6,7,8,5] [] [] t39748 = true := by
  decide +kernel
def t39747 : CertTree := (.branch false t71930 [(2,t71931),(4,t71932),(8,t71933)])
theorem t39747_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,6,7,0,5] [] [] t39747 = true := by
  dsimp only [t39747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71930_ok,t71931_ok,t71932_ok,t71933_ok]
  decide +kernel
def t39746 : CertTree := (.branch false t71926 [(2,t71927),(5,t71928),(8,t71929)])
theorem t39746_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,6,7,0,5] [] [] t39746 = true := by
  dsimp only [t39746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71926_ok,t71927_ok,t71928_ok,t71929_ok]
  decide +kernel
def t39745 : CertTree := (.dual 8 [(1,p 0x1529281493913c62902946),(1,p 0xa4a47962948)] [])
theorem t39745_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,6,7,0,5] [] [] t39745 = true := by
  decide +kernel
def t39744 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t39744_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,6,7,0,5] [8] [] t39744 = true := by
  decide +kernel
def t39743 : CertTree := (.conflictDup 5 7 8 10)
theorem t39743_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,6,0,8,5] [] [] t39743 = true := by
  decide +kernel
def t39742 : CertTree := (.branch false t71922 [(2,t71923),(4,t71924),(8,t71925)])
theorem t39742_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,6,8,0,5] [] [] t39742 = true := by
  dsimp only [t39742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71922_ok,t71923_ok,t71924_ok,t71925_ok]
  decide +kernel
def t39741 : CertTree := (.branch false t71918 [(2,t71919),(7,t71920),(8,t71921)])
theorem t39741_ok : checkTreeNode 11 72 9 [1,2,0,4,8,7,6,0,0,5] [] [] t39741 = true := by
  dsimp only [t39741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71918_ok,t71919_ok,t71920_ok,t71921_ok]
  decide +kernel
def t39740 : CertTree := (.dual 10001 [(833,p 0x1554841c420c3462903146),(834,p 0xaaa420e2106162948),(1666,p 0x152108162948)] [])
theorem t39740_ok : checkTreeNode 11 72 9 [1,2,8,4,0,7,6,0,0,5] [] [] t39740 = true := by
  decide +kernel
def t39739 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t39739_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,6,0,0,5] [8] [] t39739 = true := by
  decide +kernel
def t39738 : CertTree := (.branch false t71914 [(2,t71915),(5,t71916),(7,t71917)])
theorem t39738_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,6,0,8,5] [] [] t39738 = true := by
  dsimp only [t39738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71914_ok,t71915_ok,t71916_ok,t71917_ok]
  decide +kernel
def t39737 : CertTree := (.branch false t71910 [(2,t71911),(5,t71912),(8,t71913)])
theorem t39737_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,6,8,0,5] [] [] t39737 = true := by
  dsimp only [t39737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71910_ok,t71911_ok,t71912_ok,t71913_ok]
  decide +kernel
def t39736 : CertTree := (.branch false t71906 [(2,t71907),(7,t71908),(8,t71909)])
theorem t39736_ok : checkTreeNode 11 72 9 [1,2,0,4,7,8,6,0,0,5] [] [] t39736 = true := by
  dsimp only [t39736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71906_ok,t71907_ok,t71908_ok,t71909_ok]
  decide +kernel
def t39735 : CertTree := (.conflictDup 0 3 3 5)
theorem t39735_ok : checkTreeNode 11 72 9 [1,2,8,4,7,0,6,0,0,5] [] [] t39735 = true := by
  decide +kernel
def t39734 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44831439882c518828c2),(556,p 0x1521081a318a),(555,p 0x2a4210)] [])
theorem t39734_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,6,0,0,5] [8] [] t39734 = true := by
  decide +kernel
def t19163 : CertTree := (.branch false t39784 [(2,t39785),(4,t39786),(5,t39787),(6,t39788)])
theorem t19163_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,0,7,6,5] [] [] t19163 = true := by
  dsimp only [t19163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39784_ok,t39785_ok,t39786_ok,t39787_ok,t39788_ok]
  decide +kernel
def t19162 : CertTree := (.branch false t39779 [(2,t39780),(4,t39781),(5,t39782),(7,t39783)])
theorem t19162_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,7,0,6,5] [] [] t19162 = true := by
  dsimp only [t19162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39779_ok,t39780_ok,t39781_ok,t39782_ok,t39783_ok]
  decide +kernel
def t19161 : CertTree := (.branch false t39774 [(2,t39775),(4,t39776),(6,t39777),(7,t39778)])
theorem t19161_ok : checkTreeNode 11 72 8 [1,2,0,4,0,7,0,0,6,5] [] [] t19161 = true := by
  dsimp only [t19161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39774_ok,t39775_ok,t39776_ok,t39777_ok,t39778_ok]
  decide +kernel
def t19160 : CertTree := (.conflictDup 3 5 8 10)
theorem t19160_ok : checkTreeNode 11 72 8 [1,2,0,4,7,0,0,0,6,5] [] [] t19160 = true := by
  decide +kernel
def t19159 : CertTree := (.conflictDup 2 4 8 10)
theorem t19159_ok : checkTreeNode 11 72 8 [1,2,7,4,0,0,0,0,6,5] [] [] t19159 = true := by
  decide +kernel
def t19158 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t19158_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,0,0,6,5] [7] [] t19158 = true := by
  decide +kernel
def t19157 : CertTree := (.branch false t39769 [(2,t39770),(4,t39771),(5,t39772),(6,t39773)])
theorem t19157_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,0,6,7,5] [] [] t19157 = true := by
  dsimp only [t19157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39769_ok,t39770_ok,t39771_ok,t39772_ok,t39773_ok]
  decide +kernel
def t19156 : CertTree := (.branch false t39764 [(2,t39765),(4,t39766),(5,t39767),(8,t39768)])
theorem t19156_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,7,6,0,5] [] [] t19156 = true := by
  dsimp only [t19156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39764_ok,t39765_ok,t39766_ok,t39767_ok,t39768_ok]
  decide +kernel
def t19155 : CertTree := (.branch false t39759 [(2,t39760),(4,t39761),(6,t39762),(8,t39763)])
theorem t19155_ok : checkTreeNode 11 72 8 [1,2,0,4,0,7,0,6,0,5] [] [] t19155 = true := by
  dsimp only [t19155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39759_ok,t39760_ok,t39761_ok,t39762_ok,t39763_ok]
  decide +kernel
def t19154 : CertTree := (.branch false t39754 [(2,t39755),(5,t39756),(6,t39757),(8,t39758)])
theorem t19154_ok : checkTreeNode 11 72 8 [1,2,0,4,7,0,0,6,0,5] [] [] t19154 = true := by
  dsimp only [t19154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39754_ok,t39755_ok,t39756_ok,t39757_ok,t39758_ok]
  decide +kernel
def t19153 : CertTree := (.dual 10000 [(833,p 0xa94941144d18a40c51852882942),(1667,p 0x152928228962948)] [])
theorem t19153_ok : checkTreeNode 11 72 8 [1,2,7,4,0,0,0,6,0,5] [] [] t19153 = true := by
  decide +kernel
def t19152 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t19152_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,0,6,0,5] [7] [] t19152 = true := by
  decide +kernel
def t19151 : CertTree := (.branch false t39749 [(2,t39750),(4,t39751),(5,t39752),(7,t39753)])
theorem t19151_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,6,0,7,5] [] [] t19151 = true := by
  dsimp only [t19151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39749_ok,t39750_ok,t39751_ok,t39752_ok,t39753_ok]
  decide +kernel
def t19150 : CertTree := (.branch false t39744 [(2,t39745),(4,t39746),(5,t39747),(8,t39748)])
theorem t19150_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,6,7,0,5] [] [] t19150 = true := by
  dsimp only [t19150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39744_ok,t39745_ok,t39746_ok,t39747_ok,t39748_ok]
  decide +kernel
def t19149 : CertTree := (.branch false t39739 [(2,t39740),(4,t39741),(7,t39742),(8,t39743)])
theorem t19149_ok : checkTreeNode 11 72 8 [1,2,0,4,0,7,6,0,0,5] [] [] t19149 = true := by
  dsimp only [t19149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39739_ok,t39740_ok,t39741_ok,t39742_ok,t39743_ok]
  decide +kernel
def t19148 : CertTree := (.branch false t39734 [(2,t39735),(5,t39736),(7,t39737),(8,t39738)])
theorem t19148_ok : checkTreeNode 11 72 8 [1,2,0,4,7,0,6,0,0,5] [] [] t19148 = true := by
  dsimp only [t19148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39734_ok,t39735_ok,t39736_ok,t39737_ok,t39738_ok]
  decide +kernel
def t19147 : CertTree := (.dual 8 [(1,p 0x2aa90838f3452902946),(1,p 0x55121071e314a),(2,p 0x1321081a294a)] [])
theorem t19147_ok : checkTreeNode 11 72 8 [1,2,7,4,0,0,6,0,0,5] [] [] t19147 = true := by
  decide +kernel
def t19146 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t19146_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,6,0,0,5] [7] [] t19146 = true := by
  decide +kernel
def t6996 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f34518828c2),(2,p 0x2aaaa88e628d2c418820c2),(2,p 0x2aa9e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t6996_ok : checkTreeNode 11 72 7 [1,2,0,0,4,0,0,0,0,5] [6] [] t6996 = true := by
  decide +kernel
def t6960 : CertTree := (.branch false t19158 [(2,t19159),(4,t19160),(5,t19161),(6,t19162),(7,t19163)])
theorem t6960_ok : checkTreeNode 11 72 7 [1,2,0,4,0,0,0,0,6,5] [] [] t6960 = true := by
  dsimp only [t6960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19158_ok,t19159_ok,t19160_ok,t19161_ok,t19162_ok,t19163_ok]
  decide +kernel
def t6959 : CertTree := (.branch false t19152 [(2,t19153),(4,t19154),(5,t19155),(6,t19156),(8,t19157)])
theorem t6959_ok : checkTreeNode 11 72 7 [1,2,0,4,0,0,0,6,0,5] [] [] t6959 = true := by
  dsimp only [t6959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19152_ok,t19153_ok,t19154_ok,t19155_ok,t19156_ok,t19157_ok]
  decide +kernel
def t6958 : CertTree := (.branch false t19146 [(2,t19147),(4,t19148),(5,t19149),(7,t19150),(8,t19151)])
theorem t6958_ok : checkTreeNode 11 72 7 [1,2,0,4,0,0,6,0,0,5] [] [] t6958 = true := by
  dsimp only [t6958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19146_ok,t19147_ok,t19148_ok,t19149_ok,t19150_ok,t19151_ok]
  decide +kernel
end Pure11L72
