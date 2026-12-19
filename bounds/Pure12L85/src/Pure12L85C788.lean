import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t192299 : CertTree := (.conflictDup 3 6 7 10)
theorem t192299_ok : checkTreeNode 12 85 14 [1,3,0,5,7,13,9,6,11,8,2] [] [] t192299 = true := by
  decide +kernel
def t192298 : CertTree := (.conflictDup 1 4 8 11)
theorem t192298_ok : checkTreeNode 12 85 14 [1,3,13,5,7,0,9,6,11,8,2] [] [] t192298 = true := by
  decide +kernel
def t192297 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192297_ok : checkTreeNode 12 85 14 [1,3,0,5,7,0,9,6,11,8,2] [13] [] t192297 = true := by
  decide +kernel
def t192296 : CertTree := (.conflictDup 3 6 8 11)
theorem t192296_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,9,6,13,8,2] [] [] t192296 = true := by
  decide +kernel
def t192295 : CertTree := (.conflictDup 2 4 4 6)
theorem t192295_ok : checkTreeNode 12 85 14 [1,3,13,5,7,11,9,6,0,8,2] [] [] t192295 = true := by
  decide +kernel
def t192294 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192294_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,9,6,0,8,2] [13] [] t192294 = true := by
  decide +kernel
def t192293 : CertTree := (.conflictDup 3 6 8 10)
theorem t192293_ok : checkTreeNode 12 85 14 [1,3,0,5,7,9,11,6,13,8,2] [] [] t192293 = true := by
  decide +kernel
def t192292 : CertTree := (.conflictDup 0 3 6 8)
theorem t192292_ok : checkTreeNode 12 85 14 [1,3,13,5,7,9,11,6,0,8,2] [] [] t192292 = true := by
  decide +kernel
def t192291 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192291_ok : checkTreeNode 12 85 14 [1,3,0,5,7,9,11,6,0,8,2] [13] [] t192291 = true := by
  decide +kernel
def t192290 : CertTree := (.conflictDup 3 6 7 11)
theorem t192290_ok : checkTreeNode 12 85 14 [1,3,0,5,7,13,10,6,8,9,2] [] [] t192290 = true := by
  decide +kernel
def t192289 : CertTree := (.conflictDup 0 3 8 10)
theorem t192289_ok : checkTreeNode 12 85 14 [1,3,13,5,7,0,10,6,8,9,2] [] [] t192289 = true := by
  decide +kernel
def t192288 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192288_ok : checkTreeNode 12 85 14 [1,3,0,5,7,0,10,6,8,9,2] [13] [] t192288 = true := by
  decide +kernel
def t192287 : CertTree := (.conflictDup 5 7 8 11)
theorem t192287_ok : checkTreeNode 12 85 14 [1,3,0,5,7,13,8,6,10,9,2] [] [] t192287 = true := by
  decide +kernel
def t192286 : CertTree := (.conflictDup 1 4 8 11)
theorem t192286_ok : checkTreeNode 12 85 14 [1,3,13,5,7,0,8,6,10,9,2] [] [] t192286 = true := by
  decide +kernel
def t192285 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192285_ok : checkTreeNode 12 85 14 [1,3,0,5,7,0,8,6,10,9,2] [13] [] t192285 = true := by
  decide +kernel
def t192284 : CertTree := (.conflictDup 5 8 8 11)
theorem t192284_ok : checkTreeNode 12 85 14 [1,3,0,5,7,10,8,6,13,9,2] [] [] t192284 = true := by
  decide +kernel
def t192283 : CertTree := (.conflictDup 2 4 5 7)
theorem t192283_ok : checkTreeNode 12 85 14 [1,3,13,5,7,10,8,6,0,9,2] [] [] t192283 = true := by
  decide +kernel
def t192282 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192282_ok : checkTreeNode 12 85 14 [1,3,0,5,7,10,8,6,0,9,2] [13] [] t192282 = true := by
  decide +kernel
def t192281 : CertTree := (.conflictDup 5 7 8 11)
theorem t192281_ok : checkTreeNode 12 85 14 [1,3,0,5,7,8,13,6,10,9,2] [] [] t192281 = true := by
  decide +kernel
def t192280 : CertTree := (.conflictDup 1 4 8 11)
theorem t192280_ok : checkTreeNode 12 85 14 [1,3,13,5,7,8,0,6,10,9,2] [] [] t192280 = true := by
  decide +kernel
def t192279 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192279_ok : checkTreeNode 12 85 14 [1,3,0,5,7,8,0,6,10,9,2] [13] [] t192279 = true := by
  decide +kernel
def t192278 : CertTree := (.conflictDup 5 8 8 11)
theorem t192278_ok : checkTreeNode 12 85 14 [1,3,0,5,7,8,10,6,13,9,2] [] [] t192278 = true := by
  decide +kernel
def t192277 : CertTree := (.conflictDup 1 3 6 8)
theorem t192277_ok : checkTreeNode 12 85 14 [1,3,13,5,7,8,10,6,0,9,2] [] [] t192277 = true := by
  decide +kernel
def t192276 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192276_ok : checkTreeNode 12 85 14 [1,3,0,5,7,8,10,6,0,9,2] [13] [] t192276 = true := by
  decide +kernel
def t168601 : CertTree := (.conflictDup 5 7 7 10)
theorem t168601_ok : checkTreeNode 12 85 13 [1,3,0,5,11,9,12,6,7,8,2] [] [] t168601 = true := by
  decide +kernel
def t168600 : CertTree := (.conflictDup 2 4 8 11)
theorem t168600_ok : checkTreeNode 12 85 13 [1,3,12,5,11,9,0,6,7,8,2] [] [] t168600 = true := by
  decide +kernel
def t168599 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168599_ok : checkTreeNode 12 85 13 [1,3,0,5,11,9,0,6,7,8,2] [12] [] t168599 = true := by
  decide +kernel
def t168598 : CertTree := (.conflictDup 5 7 7 11)
theorem t168598_ok : checkTreeNode 12 85 13 [1,3,0,5,9,11,12,6,7,8,2] [] [] t168598 = true := by
  decide +kernel
def t168597 : CertTree := (.conflictDup 2 4 8 11)
theorem t168597_ok : checkTreeNode 12 85 13 [1,3,12,5,9,11,0,6,7,8,2] [] [] t168597 = true := by
  decide +kernel
def t168596 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168596_ok : checkTreeNode 12 85 13 [1,3,0,5,9,11,0,6,7,8,2] [12] [] t168596 = true := by
  decide +kernel
def t168595 : CertTree := (.conflictDup 4 6 7 10)
theorem t168595_ok : checkTreeNode 12 85 13 [1,3,0,5,10,12,8,6,7,9,2] [] [] t168595 = true := by
  decide +kernel
def t168594 : CertTree := (.conflictDup 0 3 8 10)
theorem t168594_ok : checkTreeNode 12 85 13 [1,3,12,5,10,0,8,6,7,9,2] [] [] t168594 = true := by
  decide +kernel
def t168593 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168593_ok : checkTreeNode 12 85 13 [1,3,0,5,10,0,8,6,7,9,2] [12] [] t168593 = true := by
  decide +kernel
def t168592 : CertTree := (.conflictDup 3 5 8 10)
theorem t168592_ok : checkTreeNode 12 85 13 [1,3,0,5,12,11,7,6,9,8,2] [] [] t168592 = true := by
  decide +kernel
def t168591 : CertTree := (.conflictDup 2 4 8 10)
theorem t168591_ok : checkTreeNode 12 85 13 [1,3,12,5,0,11,7,6,9,8,2] [] [] t168591 = true := by
  decide +kernel
def t168590 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168590_ok : checkTreeNode 12 85 13 [1,3,0,5,0,11,7,6,9,8,2] [12] [] t168590 = true := by
  decide +kernel
def t168589 : CertTree := (.conflictDup 5 7 8 11)
theorem t168589_ok : checkTreeNode 12 85 13 [1,3,0,5,11,12,7,6,9,8,2] [] [] t168589 = true := by
  decide +kernel
def t168588 : CertTree := (.conflictDup 2 4 8 10)
theorem t168588_ok : checkTreeNode 12 85 13 [1,3,12,5,11,0,7,6,9,8,2] [] [] t168588 = true := by
  decide +kernel
def t168587 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168587_ok : checkTreeNode 12 85 13 [1,3,0,5,11,0,7,6,9,8,2] [12] [] t168587 = true := by
  decide +kernel
def t168586 : CertTree := (.conflictDup 4 6 8 11)
theorem t168586_ok : checkTreeNode 12 85 13 [1,3,0,5,12,9,7,6,11,8,2] [] [] t168586 = true := by
  decide +kernel
def t168585 : CertTree := (.conflictDup 0 4 8 11)
theorem t168585_ok : checkTreeNode 12 85 13 [1,3,12,5,0,9,7,6,11,8,2] [] [] t168585 = true := by
  decide +kernel
def t168584 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168584_ok : checkTreeNode 12 85 13 [1,3,0,5,0,9,7,6,11,8,2] [12] [] t168584 = true := by
  decide +kernel
def t168583 : CertTree := (.conflictDup 4 6 8 11)
theorem t168583_ok : checkTreeNode 12 85 13 [1,3,0,5,9,12,7,6,11,8,2] [] [] t168583 = true := by
  decide +kernel
def t168582 : CertTree := (.conflictDup 0 4 8 11)
theorem t168582_ok : checkTreeNode 12 85 13 [1,3,12,5,9,0,7,6,11,8,2] [] [] t168582 = true := by
  decide +kernel
def t168581 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168581_ok : checkTreeNode 12 85 13 [1,3,0,5,9,0,7,6,11,8,2] [12] [] t168581 = true := by
  decide +kernel
def t168580 : CertTree := (.conflictDup 4 6 8 10)
theorem t168580_ok : checkTreeNode 12 85 13 [1,3,0,5,9,11,7,6,12,8,2] [] [] t168580 = true := by
  decide +kernel
def t168579 : CertTree := (.conflictDup 1 4 4 6)
theorem t168579_ok : checkTreeNode 12 85 13 [1,3,12,5,9,11,7,6,0,8,2] [] [] t168579 = true := by
  decide +kernel
def t168578 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168578_ok : checkTreeNode 12 85 13 [1,3,0,5,9,11,7,6,0,8,2] [12] [] t168578 = true := by
  decide +kernel
def t168577 : CertTree := (.conflictDup 5 7 8 11)
theorem t168577_ok : checkTreeNode 12 85 13 [1,3,0,5,10,12,7,6,8,9,2] [] [] t168577 = true := by
  decide +kernel
def t168576 : CertTree := (.conflictDup 2 4 8 10)
theorem t168576_ok : checkTreeNode 12 85 13 [1,3,12,5,10,0,7,6,8,9,2] [] [] t168576 = true := by
  decide +kernel
def t168575 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168575_ok : checkTreeNode 12 85 13 [1,3,0,5,10,0,7,6,8,9,2] [12] [] t168575 = true := by
  decide +kernel
def t168574 : CertTree := (.conflictDup 4 6 8 10)
theorem t168574_ok : checkTreeNode 12 85 13 [1,3,0,5,12,7,9,6,11,8,2] [] [] t168574 = true := by
  decide +kernel
def t168573 : CertTree := (.conflictDup 0 4 8 11)
theorem t168573_ok : checkTreeNode 12 85 13 [1,3,12,5,0,7,9,6,11,8,2] [] [] t168573 = true := by
  decide +kernel
def t168572 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168572_ok : checkTreeNode 12 85 13 [1,3,0,5,0,7,9,6,11,8,2] [12] [] t168572 = true := by
  decide +kernel
def t168571 : CertTree := (.conflictDup 5 7 7 9)
theorem t168571_ok : checkTreeNode 12 85 13 [1,3,0,5,9,7,11,6,12,8,2] [] [] t168571 = true := by
  decide +kernel
def t168570 : CertTree := (.conflictDup 2 4 6 8)
theorem t168570_ok : checkTreeNode 12 85 13 [1,3,12,5,9,7,11,6,0,8,2] [] [] t168570 = true := by
  decide +kernel
def t168569 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168569_ok : checkTreeNode 12 85 13 [1,3,0,5,9,7,11,6,0,8,2] [12] [] t168569 = true := by
  decide +kernel
def t168568 : CertTree := (.conflictDup 5 7 8 10)
theorem t168568_ok : checkTreeNode 12 85 13 [1,3,0,5,8,7,12,6,10,9,2] [] [] t168568 = true := by
  decide +kernel
def t168567 : CertTree := (.conflictDup 0 4 8 11)
theorem t168567_ok : checkTreeNode 12 85 13 [1,3,12,5,8,7,0,6,10,9,2] [] [] t168567 = true := by
  decide +kernel
def t168566 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168566_ok : checkTreeNode 12 85 13 [1,3,0,5,8,7,0,6,10,9,2] [12] [] t168566 = true := by
  decide +kernel
def t168565 : CertTree := (.conflictDup 5 8 8 11)
theorem t168565_ok : checkTreeNode 12 85 13 [1,3,0,5,8,7,10,6,12,9,2] [] [] t168565 = true := by
  decide +kernel
def t168564 : CertTree := (.conflictDup 0 3 6 8)
theorem t168564_ok : checkTreeNode 12 85 13 [1,3,12,5,8,7,10,6,0,9,2] [] [] t168564 = true := by
  decide +kernel
def t168563 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168563_ok : checkTreeNode 12 85 13 [1,3,0,5,8,7,10,6,0,9,2] [12] [] t168563 = true := by
  decide +kernel
def t168562 : CertTree := (.branch false t192297 [(2,t192298),(5,t192299)])
theorem t168562_ok : checkTreeNode 12 85 13 [1,3,0,5,7,0,9,6,11,8,2] [] [] t168562 = true := by
  dsimp only [t168562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192297_ok,t192298_ok,t192299_ok]
  decide +kernel
def t168561 : CertTree := (.branch false t192294 [(2,t192295),(8,t192296)])
theorem t168561_ok : checkTreeNode 12 85 13 [1,3,0,5,7,11,9,6,0,8,2] [] [] t168561 = true := by
  dsimp only [t168561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192294_ok,t192295_ok,t192296_ok]
  decide +kernel
def t168560 : CertTree := (.branch false t192291 [(2,t192292),(8,t192293)])
theorem t168560_ok : checkTreeNode 12 85 13 [1,3,0,5,7,9,11,6,0,8,2] [] [] t168560 = true := by
  dsimp only [t168560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192291_ok,t192292_ok,t192293_ok]
  decide +kernel
def t168559 : CertTree := (.branch false t192288 [(2,t192289),(5,t192290)])
theorem t168559_ok : checkTreeNode 12 85 13 [1,3,0,5,7,0,10,6,8,9,2] [] [] t168559 = true := by
  dsimp only [t168559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192288_ok,t192289_ok,t192290_ok]
  decide +kernel
def t168558 : CertTree := (.branch false t192285 [(2,t192286),(5,t192287)])
theorem t168558_ok : checkTreeNode 12 85 13 [1,3,0,5,7,0,8,6,10,9,2] [] [] t168558 = true := by
  dsimp only [t168558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192285_ok,t192286_ok,t192287_ok]
  decide +kernel
def t168557 : CertTree := (.branch false t192282 [(2,t192283),(8,t192284)])
theorem t168557_ok : checkTreeNode 12 85 13 [1,3,0,5,7,10,8,6,0,9,2] [] [] t168557 = true := by
  dsimp only [t168557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192282_ok,t192283_ok,t192284_ok]
  decide +kernel
def t168556 : CertTree := (.branch false t192279 [(2,t192280),(6,t192281)])
theorem t168556_ok : checkTreeNode 12 85 13 [1,3,0,5,7,8,0,6,10,9,2] [] [] t168556 = true := by
  dsimp only [t168556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192279_ok,t192280_ok,t192281_ok]
  decide +kernel
def t168555 : CertTree := (.branch false t192276 [(2,t192277),(8,t192278)])
theorem t168555_ok : checkTreeNode 12 85 13 [1,3,0,5,7,8,10,6,0,9,2] [] [] t168555 = true := by
  dsimp only [t168555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192276_ok,t192277_ok,t192278_ok]
  decide +kernel
def t133143 : CertTree := (.conflictDup 6 8 8 11)
theorem t133143_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,11,6,7,8,2] [] [] t133143 = true := by
  decide +kernel
def t133142 : CertTree := (.branch false t168599 [(2,t168600),(6,t168601)])
theorem t133142_ok : checkTreeNode 12 85 12 [1,3,0,5,11,9,0,6,7,8,2] [] [] t133142 = true := by
  dsimp only [t133142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168599_ok,t168600_ok,t168601_ok]
  decide +kernel
def t133141 : CertTree := (.conflictDup 0 3 8 10)
theorem t133141_ok : checkTreeNode 12 85 12 [1,3,11,5,0,9,0,6,7,8,2] [] [] t133141 = true := by
  decide +kernel
def t133140 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t133140_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,0,6,7,8,2] [11] [] t133140 = true := by
  decide +kernel
def t133139 : CertTree := (.conflictDup 6 8 8 11)
theorem t133139_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,11,6,7,8,2] [] [] t133139 = true := by
  decide +kernel
def t133138 : CertTree := (.branch false t168596 [(2,t168597),(6,t168598)])
theorem t133138_ok : checkTreeNode 12 85 12 [1,3,0,5,9,11,0,6,7,8,2] [] [] t133138 = true := by
  dsimp only [t133138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168596_ok,t168597_ok,t168598_ok]
  decide +kernel
def t133137 : CertTree := (.conflictDup 0 3 8 10)
theorem t133137_ok : checkTreeNode 12 85 12 [1,3,11,5,9,0,0,6,7,8,2] [] [] t133137 = true := by
  decide +kernel
def t133136 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133136_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,0,6,7,8,2] [11] [] t133136 = true := by
  decide +kernel
def t133135 : CertTree := (.branch false t168593 [(2,t168594),(5,t168595)])
theorem t133135_ok : checkTreeNode 12 85 12 [1,3,0,5,10,0,8,6,7,9,2] [] [] t133135 = true := by
  dsimp only [t133135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168593_ok,t168594_ok,t168595_ok]
  decide +kernel
def t133134 : CertTree := (.conflictDup 7 9 9 11)
theorem t133134_ok : checkTreeNode 12 85 12 [1,3,0,5,9,8,10,6,7,11,2] [] [] t133134 = true := by
  decide +kernel
def t133133 : CertTree := (.conflictDup 2 4 6 8)
theorem t133133_ok : checkTreeNode 12 85 12 [1,3,11,5,9,8,10,6,7,0,2] [] [] t133133 = true := by
  decide +kernel
def t133132 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t133132_ok : checkTreeNode 12 85 12 [1,3,0,5,9,8,10,6,7,0,2] [11] [] t133132 = true := by
  decide +kernel
def t133131 : CertTree := (.branch false t168590 [(2,t168591),(4,t168592)])
theorem t133131_ok : checkTreeNode 12 85 12 [1,3,0,5,0,11,7,6,9,8,2] [] [] t133131 = true := by
  dsimp only [t133131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168590_ok,t168591_ok,t168592_ok]
  decide +kernel
def t133130 : CertTree := (.branch false t168587 [(2,t168588),(5,t168589)])
theorem t133130_ok : checkTreeNode 12 85 12 [1,3,0,5,11,0,7,6,9,8,2] [] [] t133130 = true := by
  dsimp only [t133130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168587_ok,t168588_ok,t168589_ok]
  decide +kernel
def t133129 : CertTree := (.conflictDup 1 4 8 11)
theorem t133129_ok : checkTreeNode 12 85 12 [1,3,11,5,0,0,7,6,9,8,2] [] [] t133129 = true := by
  decide +kernel
def t133128 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t133128_ok : checkTreeNode 12 85 12 [1,3,0,5,0,0,7,6,9,8,2] [11] [] t133128 = true := by
  decide +kernel
def t133127 : CertTree := (.branch false t168584 [(2,t168585),(4,t168586)])
theorem t133127_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,7,6,11,8,2] [] [] t133127 = true := by
  dsimp only [t133127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168584_ok,t168585_ok,t168586_ok]
  decide +kernel
def t133126 : CertTree := (.conflictDup 3 5 5 7)
theorem t133126_ok : checkTreeNode 12 85 12 [1,3,0,5,11,9,7,6,0,8,2] [] [] t133126 = true := by
  decide +kernel
def t133125 : CertTree := (.conflictDup 2 4 5 7)
theorem t133125_ok : checkTreeNode 12 85 12 [1,3,11,5,0,9,7,6,0,8,2] [] [] t133125 = true := by
  decide +kernel
def t133124 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t133124_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,7,6,0,8,2] [11] [] t133124 = true := by
  decide +kernel
def t133123 : CertTree := (.branch false t168581 [(2,t168582),(5,t168583)])
theorem t133123_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,7,6,11,8,2] [] [] t133123 = true := by
  dsimp only [t133123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168581_ok,t168582_ok,t168583_ok]
  decide +kernel
def t133122 : CertTree := (.branch false t168578 [(2,t168579),(8,t168580)])
theorem t133122_ok : checkTreeNode 12 85 12 [1,3,0,5,9,11,7,6,0,8,2] [] [] t133122 = true := by
  dsimp only [t133122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168578_ok,t168579_ok,t168580_ok]
  decide +kernel
def t133121 : CertTree := (.conflictDup 1 3 3 5)
theorem t133121_ok : checkTreeNode 12 85 12 [1,3,11,5,9,0,7,6,0,8,2] [] [] t133121 = true := by
  decide +kernel
def t133120 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133120_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,7,6,0,8,2] [11] [] t133120 = true := by
  decide +kernel
def t133119 : CertTree := (.branch false t168575 [(2,t168576),(5,t168577)])
theorem t133119_ok : checkTreeNode 12 85 12 [1,3,0,5,10,0,7,6,8,9,2] [] [] t133119 = true := by
  dsimp only [t133119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168575_ok,t168576_ok,t168577_ok]
  decide +kernel
def t133118 : CertTree := (.conflictDup 5 8 8 10)
theorem t133118_ok : checkTreeNode 12 85 12 [1,3,0,5,9,8,7,6,11,10,2] [] [] t133118 = true := by
  decide +kernel
def t133117 : CertTree := (.conflictDup 0 3 5 7)
theorem t133117_ok : checkTreeNode 12 85 12 [1,3,11,5,9,8,7,6,0,10,2] [] [] t133117 = true := by
  decide +kernel
def t133116 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t133116_ok : checkTreeNode 12 85 12 [1,3,0,5,9,8,7,6,0,10,2] [11] [] t133116 = true := by
  decide +kernel
def t133115 : CertTree := (.conflictDup 6 8 8 10)
theorem t133115_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,11,6,9,8,2] [] [] t133115 = true := by
  decide +kernel
def t133114 : CertTree := (.conflictDup 3 6 7 10)
theorem t133114_ok : checkTreeNode 12 85 12 [1,3,0,5,11,7,0,6,9,8,2] [] [] t133114 = true := by
  decide +kernel
def t133113 : CertTree := (.conflictDup 1 4 8 11)
theorem t133113_ok : checkTreeNode 12 85 12 [1,3,11,5,0,7,0,6,9,8,2] [] [] t133113 = true := by
  decide +kernel
def t133112 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t133112_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,0,6,9,8,2] [11] [] t133112 = true := by
  decide +kernel
def t133111 : CertTree := (.branch false t168572 [(2,t168573),(4,t168574)])
theorem t133111_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,9,6,11,8,2] [] [] t133111 = true := by
  dsimp only [t133111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168572_ok,t168573_ok,t168574_ok]
  decide +kernel
def t133110 : CertTree := (.conflictDup 3 5 5 7)
theorem t133110_ok : checkTreeNode 12 85 12 [1,3,0,5,11,7,9,6,0,8,2] [] [] t133110 = true := by
  decide +kernel
def t133109 : CertTree := (.conflictDup 0 3 6 8)
theorem t133109_ok : checkTreeNode 12 85 12 [1,3,11,5,0,7,9,6,0,8,2] [] [] t133109 = true := by
  decide +kernel
def t133108 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t133108_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,9,6,0,8,2] [11] [] t133108 = true := by
  decide +kernel
def t133107 : CertTree := (.conflictDup 3 6 8 11)
theorem t133107_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,0,6,11,8,2] [] [] t133107 = true := by
  decide +kernel
def t133106 : CertTree := (.branch false t168569 [(2,t168570),(8,t168571)])
theorem t133106_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,11,6,0,8,2] [] [] t133106 = true := by
  dsimp only [t133106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168569_ok,t168570_ok,t168571_ok]
  decide +kernel
def t133105 : CertTree := (.conflictDup 2 4 4 6)
theorem t133105_ok : checkTreeNode 12 85 12 [1,3,11,5,9,7,0,6,0,8,2] [] [] t133105 = true := by
  decide +kernel
def t133104 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133104_ok : checkTreeNode 12 85 12 [1,3,0,5,9,7,0,6,0,8,2] [11] [] t133104 = true := by
  decide +kernel
def t133103 : CertTree := (.conflictDup 4 6 8 10)
theorem t133103_ok : checkTreeNode 12 85 12 [1,3,0,5,11,7,9,6,8,10,2] [] [] t133103 = true := by
  decide +kernel
def t133102 : CertTree := (.conflictDup 0 4 8 11)
theorem t133102_ok : checkTreeNode 12 85 12 [1,3,11,5,0,7,9,6,8,10,2] [] [] t133102 = true := by
  decide +kernel
def t133101 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133101_ok : checkTreeNode 12 85 12 [1,3,0,5,0,7,9,6,8,10,2] [11] [] t133101 = true := by
  decide +kernel
def t133100 : CertTree := (.branch false t168566 [(2,t168567),(6,t168568)])
theorem t133100_ok : checkTreeNode 12 85 12 [1,3,0,5,8,7,0,6,10,9,2] [] [] t133100 = true := by
  dsimp only [t133100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168566_ok,t168567_ok,t168568_ok]
  decide +kernel
def t133099 : CertTree := (.branch false t168563 [(2,t168564),(8,t168565)])
theorem t133099_ok : checkTreeNode 12 85 12 [1,3,0,5,8,7,10,6,0,9,2] [] [] t133099 = true := by
  dsimp only [t133099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168563_ok,t168564_ok,t168565_ok]
  decide +kernel
def t133098 : CertTree := (.conflictDup 6 8 8 10)
theorem t133098_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,11,6,9,8,2] [] [] t133098 = true := by
  decide +kernel
def t133097 : CertTree := (.conflictDup 3 6 7 10)
theorem t133097_ok : checkTreeNode 12 85 12 [1,3,0,5,7,11,0,6,9,8,2] [] [] t133097 = true := by
  decide +kernel
def t133096 : CertTree := (.conflictDup 1 4 8 11)
theorem t133096_ok : checkTreeNode 12 85 12 [1,3,11,5,7,0,0,6,9,8,2] [] [] t133096 = true := by
  decide +kernel
def t133095 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133095_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,0,6,9,8,2] [11] [] t133095 = true := by
  decide +kernel
def t133094 : CertTree := (.advance 3 5 t168562)
theorem t133094_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,9,6,11,8,2] [] [] t133094 = true := by
  dsimp only [t133094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168562_ok]
  decide +kernel
def t133093 : CertTree := (.advance 3 5 t168561)
theorem t133093_ok : checkTreeNode 12 85 12 [1,3,0,5,7,11,9,6,0,8,2] [] [] t133093 = true := by
  dsimp only [t133093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168561_ok]
  decide +kernel
def t133092 : CertTree := (.conflictDup 0 3 6 8)
theorem t133092_ok : checkTreeNode 12 85 12 [1,3,11,5,7,0,9,6,0,8,2] [] [] t133092 = true := by
  decide +kernel
def t133091 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133091_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,9,6,0,8,2] [11] [] t133091 = true := by
  decide +kernel
def t133090 : CertTree := (.conflictDup 3 6 8 11)
theorem t133090_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,0,6,11,8,2] [] [] t133090 = true := by
  decide +kernel
def t133089 : CertTree := (.advance 3 5 t168560)
theorem t133089_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,11,6,0,8,2] [] [] t133089 = true := by
  dsimp only [t133089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168560_ok]
  decide +kernel
def t133088 : CertTree := (.conflictDup 2 4 4 6)
theorem t133088_ok : checkTreeNode 12 85 12 [1,3,11,5,7,9,0,6,0,8,2] [] [] t133088 = true := by
  decide +kernel
def t133087 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133087_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,0,6,0,8,2] [11] [] t133087 = true := by
  decide +kernel
def t133086 : CertTree := (.advance 3 5 t168559)
theorem t133086_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,10,6,8,9,2] [] [] t133086 = true := by
  dsimp only [t133086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168559_ok]
  decide +kernel
def t133085 : CertTree := (.advance 3 5 t168558)
theorem t133085_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,8,6,10,9,2] [] [] t133085 = true := by
  dsimp only [t133085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168558_ok]
  decide +kernel
def t133084 : CertTree := (.advance 3 5 t168557)
theorem t133084_ok : checkTreeNode 12 85 12 [1,3,0,5,7,10,8,6,0,9,2] [] [] t133084 = true := by
  dsimp only [t133084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168557_ok]
  decide +kernel
def t133083 : CertTree := (.advance 3 5 t168556)
theorem t133083_ok : checkTreeNode 12 85 12 [1,3,0,5,7,8,0,6,10,9,2] [] [] t133083 = true := by
  dsimp only [t133083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168556_ok]
  decide +kernel
def t133082 : CertTree := (.advance 3 5 t168555)
theorem t133082_ok : checkTreeNode 12 85 12 [1,3,0,5,7,8,10,6,0,9,2] [] [] t133082 = true := by
  dsimp only [t133082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168555_ok]
  decide +kernel
def t94713 : CertTree := (.branch false t133140 [(2,t133141),(4,t133142),(6,t133143)])
theorem t94713_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,0,6,7,8,2] [] [] t94713 = true := by
  dsimp only [t94713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133140_ok,t133141_ok,t133142_ok,t133143_ok]
  decide +kernel
def t94712 : CertTree := (.branch false t133136 [(2,t133137),(5,t133138),(6,t133139)])
theorem t94712_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,0,6,7,8,2] [] [] t94712 = true := by
  dsimp only [t94712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133136_ok,t133137_ok,t133138_ok,t133139_ok]
  decide +kernel
def t94711 : CertTree := (.conflictDup 5 7 8 11)
theorem t94711_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,8,6,7,9,2] [] [] t94711 = true := by
  decide +kernel
def t94710 : CertTree := (.advance 9 11 t133135)
theorem t94710_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,8,6,7,9,2] [] [] t94710 = true := by
  dsimp only [t94710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133135_ok]
  decide +kernel
def t94709 : CertTree := (.conflictDup 1 4 8 11)
theorem t94709_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,8,6,7,9,2] [] [] t94709 = true := by
  decide +kernel
def t94708 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94708_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,8,6,7,9,2] [10] [] t94708 = true := by
  decide +kernel
def t94707 : CertTree := (.conflictDup 5 7 8 10)
theorem t94707_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,8,6,7,10,2] [] [] t94707 = true := by
  decide +kernel
def t94706 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c528c2c518828c2)] [])
theorem t94706_ok : checkTreeNode 12 85 11 [1,3,0,5,10,9,8,6,7,0,2] [] [] t94706 = true := by
  decide +kernel
def t94705 : CertTree := (.conflictDup 1 3 7 9)
theorem t94705_ok : checkTreeNode 12 85 11 [1,3,10,5,0,9,8,6,7,0,2] [] [] t94705 = true := by
  decide +kernel
def t94704 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t94704_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,8,6,7,0,2] [10] [] t94704 = true := by
  decide +kernel
def t94703 : CertTree := (.conflictDup 5 7 8 11)
theorem t94703_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,10,6,7,9,2] [] [] t94703 = true := by
  decide +kernel
def t94702 : CertTree := (.conflictDup 4 6 8 11)
theorem t94702_ok : checkTreeNode 12 85 11 [1,3,0,5,10,8,0,6,7,9,2] [] [] t94702 = true := by
  decide +kernel
def t94701 : CertTree := (.conflictDup 1 4 8 11)
theorem t94701_ok : checkTreeNode 12 85 11 [1,3,10,5,0,8,0,6,7,9,2] [] [] t94701 = true := by
  decide +kernel
def t94700 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94700_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,0,6,7,9,2] [10] [] t94700 = true := by
  decide +kernel
def t94699 : CertTree := (.conflictDup 5 7 8 10)
theorem t94699_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,9,6,7,10,2] [] [] t94699 = true := by
  decide +kernel
def t94698 : CertTree := (.conflictDup 3 5 6 8)
theorem t94698_ok : checkTreeNode 12 85 11 [1,3,0,5,10,8,9,6,7,0,2] [] [] t94698 = true := by
  decide +kernel
def t94697 : CertTree := (.conflictDup 1 3 7 9)
theorem t94697_ok : checkTreeNode 12 85 11 [1,3,10,5,0,8,9,6,7,0,2] [] [] t94697 = true := by
  decide +kernel
def t94696 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t94696_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,9,6,7,0,2] [10] [] t94696 = true := by
  decide +kernel
def t94695 : CertTree := (.conflictDup 4 6 8 10)
theorem t94695_ok : checkTreeNode 12 85 11 [1,3,0,5,9,8,0,6,7,10,2] [] [] t94695 = true := by
  decide +kernel
def t94694 : CertTree := (.branch false t133132 [(2,t133133),(9,t133134)])
theorem t94694_ok : checkTreeNode 12 85 11 [1,3,0,5,9,8,10,6,7,0,2] [] [] t94694 = true := by
  dsimp only [t94694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133132_ok,t133133_ok,t133134_ok]
  decide +kernel
def t94693 : CertTree := (.conflictDup 1 3 7 9)
theorem t94693_ok : checkTreeNode 12 85 11 [1,3,10,5,9,8,0,6,7,0,2] [] [] t94693 = true := by
  decide +kernel
def t94692 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t94692_ok : checkTreeNode 12 85 11 [1,3,0,5,9,8,0,6,7,0,2] [10] [] t94692 = true := by
  decide +kernel
def t94691 : CertTree := (.branch false t133128 [(2,t133129),(4,t133130),(5,t133131)])
theorem t94691_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,7,6,9,8,2] [] [] t94691 = true := by
  dsimp only [t94691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133128_ok,t133129_ok,t133130_ok,t133131_ok]
  decide +kernel
def t94690 : CertTree := (.branch false t133124 [(2,t133125),(4,t133126),(8,t133127)])
theorem t94690_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,7,6,0,8,2] [] [] t94690 = true := by
  dsimp only [t94690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133124_ok,t133125_ok,t133126_ok,t133127_ok]
  decide +kernel
def t94689 : CertTree := (.branch false t133120 [(2,t133121),(5,t133122),(8,t133123)])
theorem t94689_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,7,6,0,8,2] [] [] t94689 = true := by
  dsimp only [t94689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133120_ok,t133121_ok,t133122_ok,t133123_ok]
  decide +kernel
def t94688 : CertTree := (.conflictDup 5 7 8 10)
theorem t94688_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,7,6,8,9,2] [] [] t94688 = true := by
  decide +kernel
def t94687 : CertTree := (.advance 9 11 t133119)
theorem t94687_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,7,6,8,9,2] [] [] t94687 = true := by
  dsimp only [t94687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133119_ok]
  decide +kernel
def t94686 : CertTree := (.conflictDup 0 4 8 11)
theorem t94686_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,7,6,8,9,2] [] [] t94686 = true := by
  decide +kernel
def t94685 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94685_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,7,6,8,9,2] [10] [] t94685 = true := by
  decide +kernel
def t94684 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t94684_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,7,6,8,10,2] [] [] t94684 = true := by
  decide +kernel
def t94683 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2)] [])
theorem t94683_ok : checkTreeNode 12 85 11 [1,3,0,5,10,9,7,6,8,0,2] [] [] t94683 = true := by
  decide +kernel
def t94682 : CertTree := (.conflictDup 0 3 7 9)
theorem t94682_ok : checkTreeNode 12 85 11 [1,3,10,5,0,9,7,6,8,0,2] [] [] t94682 = true := by
  decide +kernel
def t94681 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t94681_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,7,6,8,0,2] [10] [] t94681 = true := by
  decide +kernel
def t94680 : CertTree := (.conflictDup 5 8 8 11)
theorem t94680_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,7,6,10,9,2] [] [] t94680 = true := by
  decide +kernel
def t94679 : CertTree := (.conflictDup 3 5 5 7)
theorem t94679_ok : checkTreeNode 12 85 11 [1,3,0,5,10,8,7,6,0,9,2] [] [] t94679 = true := by
  decide +kernel
def t94678 : CertTree := (.conflictDup 1 3 6 8)
theorem t94678_ok : checkTreeNode 12 85 11 [1,3,10,5,0,8,7,6,0,9,2] [] [] t94678 = true := by
  decide +kernel
def t94677 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t94677_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,7,6,0,9,2] [10] [] t94677 = true := by
  decide +kernel
def t94676 : CertTree := (.branch false t133116 [(2,t133117),(8,t133118)])
theorem t94676_ok : checkTreeNode 12 85 11 [1,3,0,5,9,8,7,6,0,10,2] [] [] t94676 = true := by
  dsimp only [t94676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133116_ok,t133117_ok,t133118_ok]
  decide +kernel
def t94675 : CertTree := (.dual 12 [(1,p 0x172d4916a40b51c5a8c34618830c2)] [])
theorem t94675_ok : checkTreeNode 12 85 11 [1,3,0,5,9,8,7,6,10,0,2] [] [] t94675 = true := by
  decide +kernel
def t94674 : CertTree := (.conflictDup 1 3 6 8)
theorem t94674_ok : checkTreeNode 12 85 11 [1,3,10,5,9,8,7,6,0,0,2] [] [] t94674 = true := by
  decide +kernel
def t94673 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t94673_ok : checkTreeNode 12 85 11 [1,3,0,5,9,8,7,6,0,0,2] [10] [] t94673 = true := by
  decide +kernel
def t94672 : CertTree := (.branch false t133112 [(2,t133113),(4,t133114),(6,t133115)])
theorem t94672_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,0,6,9,8,2] [] [] t94672 = true := by
  dsimp only [t94672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133112_ok,t133113_ok,t133114_ok,t133115_ok]
  decide +kernel
def t94671 : CertTree := (.branch false t133108 [(2,t133109),(4,t133110),(8,t133111)])
theorem t94671_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,9,6,0,8,2] [] [] t94671 = true := by
  dsimp only [t94671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133108_ok,t133109_ok,t133110_ok,t133111_ok]
  decide +kernel
def t94670 : CertTree := (.branch false t133104 [(2,t133105),(6,t133106),(8,t133107)])
theorem t94670_ok : checkTreeNode 12 85 11 [1,3,0,5,9,7,0,6,0,8,2] [] [] t94670 = true := by
  dsimp only [t94670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133104_ok,t133105_ok,t133106_ok,t133107_ok]
  decide +kernel
def t94669 : CertTree := (.conflictDup 5 7 8 10)
theorem t94669_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,10,6,8,9,2] [] [] t94669 = true := by
  decide +kernel
def t94668 : CertTree := (.conflictDup 4 6 8 10)
theorem t94668_ok : checkTreeNode 12 85 11 [1,3,0,5,10,7,0,6,8,9,2] [] [] t94668 = true := by
  decide +kernel
def t94667 : CertTree := (.conflictDup 0 4 8 11)
theorem t94667_ok : checkTreeNode 12 85 11 [1,3,10,5,0,7,0,6,8,9,2] [] [] t94667 = true := by
  decide +kernel
def t94666 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94666_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,0,6,8,9,2] [10] [] t94666 = true := by
  decide +kernel
def t94665 : CertTree := (.branch false t133101 [(2,t133102),(4,t133103)])
theorem t94665_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,9,6,8,10,2] [] [] t94665 = true := by
  dsimp only [t94665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133101_ok,t133102_ok,t133103_ok]
  decide +kernel
def t94664 : CertTree := (.conflictDup 3 5 6 8)
theorem t94664_ok : checkTreeNode 12 85 11 [1,3,0,5,10,7,9,6,8,0,2] [] [] t94664 = true := by
  decide +kernel
def t94663 : CertTree := (.conflictDup 0 3 7 9)
theorem t94663_ok : checkTreeNode 12 85 11 [1,3,10,5,0,7,9,6,8,0,2] [] [] t94663 = true := by
  decide +kernel
def t94662 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t94662_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,9,6,8,0,2] [10] [] t94662 = true := by
  decide +kernel
def t94661 : CertTree := (.conflictDup 5 8 8 11)
theorem t94661_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,8,6,10,9,2] [] [] t94661 = true := by
  decide +kernel
def t94660 : CertTree := (.conflictDup 3 5 5 7)
theorem t94660_ok : checkTreeNode 12 85 11 [1,3,0,5,10,7,8,6,0,9,2] [] [] t94660 = true := by
  decide +kernel
def t94659 : CertTree := (.conflictDup 0 3 6 8)
theorem t94659_ok : checkTreeNode 12 85 11 [1,3,10,5,0,7,8,6,0,9,2] [] [] t94659 = true := by
  decide +kernel
def t94658 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t94658_ok : checkTreeNode 12 85 11 [1,3,0,5,0,7,8,6,0,9,2] [10] [] t94658 = true := by
  decide +kernel
def t94657 : CertTree := (.advance 9 11 t133100)
theorem t94657_ok : checkTreeNode 12 85 11 [1,3,0,5,8,7,0,6,10,9,2] [] [] t94657 = true := by
  dsimp only [t94657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133100_ok]
  decide +kernel
def t94656 : CertTree := (.advance 9 11 t133099)
theorem t94656_ok : checkTreeNode 12 85 11 [1,3,0,5,8,7,10,6,0,9,2] [] [] t94656 = true := by
  dsimp only [t94656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133099_ok]
  decide +kernel
def t94655 : CertTree := (.conflictDup 2 4 4 6)
theorem t94655_ok : checkTreeNode 12 85 11 [1,3,10,5,8,7,0,6,0,9,2] [] [] t94655 = true := by
  decide +kernel
def t94654 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t94654_ok : checkTreeNode 12 85 11 [1,3,0,5,8,7,0,6,0,9,2] [10] [] t94654 = true := by
  decide +kernel
def t94653 : CertTree := (.branch false t133095 [(2,t133096),(5,t133097),(6,t133098)])
theorem t94653_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,0,6,9,8,2] [] [] t94653 = true := by
  dsimp only [t94653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133095_ok,t133096_ok,t133097_ok,t133098_ok]
  decide +kernel
def t94652 : CertTree := (.branch false t133091 [(2,t133092),(5,t133093),(8,t133094)])
theorem t94652_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,9,6,0,8,2] [] [] t94652 = true := by
  dsimp only [t94652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133091_ok,t133092_ok,t133093_ok,t133094_ok]
  decide +kernel
def t94651 : CertTree := (.branch false t133087 [(2,t133088),(6,t133089),(8,t133090)])
theorem t94651_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,0,6,0,8,2] [] [] t94651 = true := by
  dsimp only [t94651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133087_ok,t133088_ok,t133089_ok,t133090_ok]
  decide +kernel
def t94650 : CertTree := (.advance 9 11 t133086)
theorem t94650_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,10,6,8,9,2] [] [] t94650 = true := by
  dsimp only [t94650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133086_ok]
  decide +kernel
def t94649 : CertTree := (.conflictDup 4 6 8 10)
theorem t94649_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,0,6,8,9,2] [] [] t94649 = true := by
  decide +kernel
def t94648 : CertTree := (.conflictDup 0 4 8 11)
theorem t94648_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,0,6,8,9,2] [] [] t94648 = true := by
  decide +kernel
def t94647 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t94647_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,0,6,8,9,2] [10] [] t94647 = true := by
  decide +kernel
def t94646 : CertTree := (.conflictDup 3 5 9 11)
theorem t94646_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,9,6,8,10,2] [] [] t94646 = true := by
  decide +kernel
def t94645 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2),(1,p 0x5a94)] [])
theorem t94645_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,9,6,8,0,2] [] [] t94645 = true := by
  decide +kernel
def t94644 : CertTree := (.conflictDup 0 3 7 9)
theorem t94644_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,9,6,8,0,2] [] [] t94644 = true := by
  decide +kernel
def t94643 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94643_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,9,6,8,0,2] [10] [] t94643 = true := by
  decide +kernel
def t94642 : CertTree := (.conflictDup 3 5 9 11)
theorem t94642_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,0,6,8,10,2] [] [] t94642 = true := by
  decide +kernel
def t94641 : CertTree := (.conflictDup 4 6 6 8)
theorem t94641_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,10,6,8,0,2] [] [] t94641 = true := by
  decide +kernel
def t94640 : CertTree := (.conflictDup 0 3 7 9)
theorem t94640_ok : checkTreeNode 12 85 11 [1,3,10,5,7,9,0,6,8,0,2] [] [] t94640 = true := by
  decide +kernel
def t94639 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t94639_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,0,6,8,0,2] [10] [] t94639 = true := by
  decide +kernel
def t94638 : CertTree := (.advance 9 11 t133085)
theorem t94638_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,8,6,10,9,2] [] [] t94638 = true := by
  dsimp only [t94638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133085_ok]
  decide +kernel
def t94637 : CertTree := (.advance 9 11 t133084)
theorem t94637_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,8,6,0,9,2] [] [] t94637 = true := by
  dsimp only [t94637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133084_ok]
  decide +kernel
def t94636 : CertTree := (.conflictDup 0 3 6 8)
theorem t94636_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,8,6,0,9,2] [] [] t94636 = true := by
  decide +kernel
def t94635 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t94635_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,8,6,0,9,2] [10] [] t94635 = true := by
  decide +kernel
def t94634 : CertTree := (.conflictDup 3 5 9 11)
theorem t94634_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,8,6,9,10,2] [] [] t94634 = true := by
  decide +kernel
def t94633 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2),(1,p 0x5a94)] [])
theorem t94633_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,8,6,9,0,2] [] [] t94633 = true := by
  decide +kernel
def t94632 : CertTree := (.conflictDup 2 4 7 9)
theorem t94632_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,8,6,9,0,2] [] [] t94632 = true := by
  decide +kernel
def t94631 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94631_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,8,6,9,0,2] [10] [] t94631 = true := by
  decide +kernel
def t94630 : CertTree := (.advance 9 11 t133083)
theorem t94630_ok : checkTreeNode 12 85 11 [1,3,0,5,7,8,0,6,10,9,2] [] [] t94630 = true := by
  dsimp only [t94630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133083_ok]
  decide +kernel
def t94629 : CertTree := (.advance 9 11 t133082)
theorem t94629_ok : checkTreeNode 12 85 11 [1,3,0,5,7,8,10,6,0,9,2] [] [] t94629 = true := by
  dsimp only [t94629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133082_ok]
  decide +kernel
def t94628 : CertTree := (.conflictDup 2 4 4 6)
theorem t94628_ok : checkTreeNode 12 85 11 [1,3,10,5,7,8,0,6,0,9,2] [] [] t94628 = true := by
  decide +kernel
def t94627 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t94627_ok : checkTreeNode 12 85 11 [1,3,0,5,7,8,0,6,0,9,2] [10] [] t94627 = true := by
  decide +kernel
def t57751 : CertTree := (.conflictDup 6 8 8 10)
theorem t57751_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,9,6,7,8,2] [] [] t57751 = true := by
  decide +kernel
def t57750 : CertTree := (.advance 9 11 t94713)
theorem t57750_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,0,6,7,8,2] [] [] t57750 = true := by
  dsimp only [t57750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94713_ok]
  decide +kernel
def t57749 : CertTree := (.advance 9 11 t94712)
theorem t57749_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,0,6,7,8,2] [] [] t57749 = true := by
  dsimp only [t57749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94712_ok]
  decide +kernel
def t57748 : CertTree := (.conflictDup 1 4 8 11)
theorem t57748_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,0,6,7,8,2] [] [] t57748 = true := by
  decide +kernel
def t57747 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t57747_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,0,6,7,8,2] [9] [] t57747 = true := by
  decide +kernel
def t57746 : CertTree := (.branch false t94708 [(2,t94709),(4,t94710),(5,t94711)])
theorem t57746_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,8,6,7,9,2] [] [] t57746 = true := by
  dsimp only [t57746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94708_ok,t94709_ok,t94710_ok,t94711_ok]
  decide +kernel
def t57745 : CertTree := (.branch false t94704 [(2,t94705),(4,t94706),(9,t94707)])
theorem t57745_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,8,6,7,0,2] [] [] t57745 = true := by
  dsimp only [t57745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94704_ok,t94705_ok,t94706_ok,t94707_ok]
  decide +kernel
def t57744 : CertTree := (.conflictDup 3 5 6 8)
theorem t57744_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,8,6,7,0,2] [] [] t57744 = true := by
  decide +kernel
def t57743 : CertTree := (.conflictDup 0 3 7 9)
theorem t57743_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,8,6,7,0,2] [] [] t57743 = true := by
  decide +kernel
def t57742 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t57742_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,8,6,7,0,2] [9] [] t57742 = true := by
  decide +kernel
def t57741 : CertTree := (.branch false t94700 [(2,t94701),(4,t94702),(6,t94703)])
theorem t57741_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,0,6,7,9,2] [] [] t57741 = true := by
  dsimp only [t57741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94700_ok,t94701_ok,t94702_ok,t94703_ok]
  decide +kernel
def t57740 : CertTree := (.branch false t94696 [(2,t94697),(4,t94698),(9,t94699)])
theorem t57740_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,9,6,7,0,2] [] [] t57740 = true := by
  dsimp only [t57740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94696_ok,t94697_ok,t94698_ok,t94699_ok]
  decide +kernel
def t57739 : CertTree := (.branch false t94692 [(2,t94693),(6,t94694),(9,t94695)])
theorem t57739_ok : checkTreeNode 12 85 10 [1,3,0,5,9,8,0,6,7,0,2] [] [] t57739 = true := by
  dsimp only [t57739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94692_ok,t94693_ok,t94694_ok,t94695_ok]
  decide +kernel
def t57738 : CertTree := (.conflictDup 0 3 7 9)
theorem t57738_ok : checkTreeNode 12 85 10 [1,3,9,5,0,8,0,6,7,0,2] [] [] t57738 = true := by
  decide +kernel
def t57737 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t57737_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,0,6,7,0,2] [9] [] t57737 = true := by
  decide +kernel
def t57736 : CertTree := (.advance 9 11 t94691)
theorem t57736_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,7,6,9,8,2] [] [] t57736 = true := by
  dsimp only [t57736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94691_ok]
  decide +kernel
def t57735 : CertTree := (.advance 9 11 t94690)
theorem t57735_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,7,6,0,8,2] [] [] t57735 = true := by
  dsimp only [t57735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94690_ok]
  decide +kernel
def t57734 : CertTree := (.advance 9 11 t94689)
theorem t57734_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,7,6,0,8,2] [] [] t57734 = true := by
  dsimp only [t57734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94689_ok]
  decide +kernel
def t57733 : CertTree := (.conflictDup 0 3 6 8)
theorem t57733_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,7,6,0,8,2] [] [] t57733 = true := by
  decide +kernel
def t57732 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t57732_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,7,6,0,8,2] [9] [] t57732 = true := by
  decide +kernel
def t57731 : CertTree := (.branch false t94685 [(2,t94686),(4,t94687),(5,t94688)])
theorem t57731_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,7,6,8,9,2] [] [] t57731 = true := by
  dsimp only [t57731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94685_ok,t94686_ok,t94687_ok,t94688_ok]
  decide +kernel
def t57730 : CertTree := (.branch false t94681 [(2,t94682),(4,t94683),(9,t94684)])
theorem t57730_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,7,6,8,0,2] [] [] t57730 = true := by
  dsimp only [t57730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94681_ok,t94682_ok,t94683_ok,t94684_ok]
  decide +kernel
def t57729 : CertTree := (.conflictDup 3 5 7 9)
theorem t57729_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,7,6,8,0,2] [] [] t57729 = true := by
  decide +kernel
def t57728 : CertTree := (.conflictDup 2 4 7 9)
theorem t57728_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,7,6,8,0,2] [] [] t57728 = true := by
  decide +kernel
def t57727 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t57727_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,7,6,8,0,2] [9] [] t57727 = true := by
  decide +kernel
def t57726 : CertTree := (.branch false t94677 [(2,t94678),(4,t94679),(8,t94680)])
theorem t57726_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,7,6,0,9,2] [] [] t57726 = true := by
  dsimp only [t57726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94677_ok,t94678_ok,t94679_ok,t94680_ok]
  decide +kernel
def t57725 : CertTree := (.conflictDup 5 7 7 9)
theorem t57725_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,7,6,9,0,2] [] [] t57725 = true := by
  decide +kernel
def t57724 : CertTree := (.branch false t94673 [(2,t94674),(8,t94675),(9,t94676)])
theorem t57724_ok : checkTreeNode 12 85 10 [1,3,0,5,9,8,7,6,0,0,2] [] [] t57724 = true := by
  dsimp only [t57724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94673_ok,t94674_ok,t94675_ok,t94676_ok]
  decide +kernel
def t57723 : CertTree := (.conflictDup 0 3 6 8)
theorem t57723_ok : checkTreeNode 12 85 10 [1,3,9,5,0,8,7,6,0,0,2] [] [] t57723 = true := by
  decide +kernel
def t57722 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t57722_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,7,6,0,0,2] [9] [] t57722 = true := by
  decide +kernel
def t57721 : CertTree := (.advance 9 11 t94672)
theorem t57721_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,0,6,9,8,2] [] [] t57721 = true := by
  dsimp only [t57721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94672_ok]
  decide +kernel
def t57720 : CertTree := (.advance 9 11 t94671)
theorem t57720_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,9,6,0,8,2] [] [] t57720 = true := by
  dsimp only [t57720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94671_ok]
  decide +kernel
def t57719 : CertTree := (.advance 9 11 t94670)
theorem t57719_ok : checkTreeNode 12 85 10 [1,3,0,5,9,7,0,6,0,8,2] [] [] t57719 = true := by
  dsimp only [t57719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94670_ok]
  decide +kernel
def t57718 : CertTree := (.dual 10002 [(435,p 0x5cb4a0890730d18a40c51852882942),(869,p 0xb92941120e61a2948),(870,p 0xa92941120e61a2948),(435,p 0xa9294111ce61a2948)] [])
theorem t57718_ok : checkTreeNode 12 85 10 [1,3,9,5,0,7,0,6,0,8,2] [] [] t57718 = true := by
  decide +kernel
def t57717 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t57717_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,0,6,0,8,2] [9] [] t57717 = true := by
  decide +kernel
def t57716 : CertTree := (.branch false t94666 [(2,t94667),(4,t94668),(6,t94669)])
theorem t57716_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,0,6,8,9,2] [] [] t57716 = true := by
  dsimp only [t57716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94666_ok,t94667_ok,t94668_ok,t94669_ok]
  decide +kernel
def t57715 : CertTree := (.branch false t94662 [(2,t94663),(4,t94664),(9,t94665)])
theorem t57715_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,9,6,8,0,2] [] [] t57715 = true := by
  dsimp only [t57715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94662_ok,t94663_ok,t94664_ok,t94665_ok]
  decide +kernel
def t57714 : CertTree := (.conflictDup 3 5 7 9)
theorem t57714_ok : checkTreeNode 12 85 10 [1,3,0,5,9,7,0,6,8,0,2] [] [] t57714 = true := by
  decide +kernel
def t57713 : CertTree := (.conflictDup 2 4 7 9)
theorem t57713_ok : checkTreeNode 12 85 10 [1,3,9,5,0,7,0,6,8,0,2] [] [] t57713 = true := by
  decide +kernel
def t57712 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t57712_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,0,6,8,0,2] [9] [] t57712 = true := by
  decide +kernel
def t57711 : CertTree := (.branch false t94658 [(2,t94659),(4,t94660),(8,t94661)])
theorem t57711_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,8,6,0,9,2] [] [] t57711 = true := by
  dsimp only [t57711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94658_ok,t94659_ok,t94660_ok,t94661_ok]
  decide +kernel
def t57710 : CertTree := (.conflictDup 5 7 7 9)
theorem t57710_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,8,6,9,0,2] [] [] t57710 = true := by
  decide +kernel
def t57709 : CertTree := (.conflictDup 3 5 6 8)
theorem t57709_ok : checkTreeNode 12 85 10 [1,3,0,5,9,7,8,6,0,0,2] [] [] t57709 = true := by
  decide +kernel
def t57708 : CertTree := (.conflictDup 2 4 6 8)
theorem t57708_ok : checkTreeNode 12 85 10 [1,3,9,5,0,7,8,6,0,0,2] [] [] t57708 = true := by
  decide +kernel
def t57707 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t57707_ok : checkTreeNode 12 85 10 [1,3,0,5,0,7,8,6,0,0,2] [9] [] t57707 = true := by
  decide +kernel
def t57706 : CertTree := (.branch false t94654 [(2,t94655),(6,t94656),(8,t94657)])
theorem t57706_ok : checkTreeNode 12 85 10 [1,3,0,5,8,7,0,6,0,9,2] [] [] t57706 = true := by
  dsimp only [t57706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94654_ok,t94655_ok,t94656_ok,t94657_ok]
  decide +kernel
def t57705 : CertTree := (.conflictDup 4 6 7 9)
theorem t57705_ok : checkTreeNode 12 85 10 [1,3,0,5,8,7,0,6,9,0,2] [] [] t57705 = true := by
  decide +kernel
def t57704 : CertTree := (.conflictDup 4 6 6 8)
theorem t57704_ok : checkTreeNode 12 85 10 [1,3,0,5,8,7,9,6,0,0,2] [] [] t57704 = true := by
  decide +kernel
def t57703 : CertTree := (.conflictDup 0 3 3 5)
theorem t57703_ok : checkTreeNode 12 85 10 [1,3,9,5,8,7,0,6,0,0,2] [] [] t57703 = true := by
  decide +kernel
def t57702 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t57702_ok : checkTreeNode 12 85 10 [1,3,0,5,8,7,0,6,0,0,2] [9] [] t57702 = true := by
  decide +kernel
def t57701 : CertTree := (.advance 9 11 t94653)
theorem t57701_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,0,6,9,8,2] [] [] t57701 = true := by
  dsimp only [t57701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94653_ok]
  decide +kernel
def t57700 : CertTree := (.advance 9 11 t94652)
theorem t57700_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,9,6,0,8,2] [] [] t57700 = true := by
  dsimp only [t57700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94652_ok]
  decide +kernel
def t57699 : CertTree := (.advance 9 11 t94651)
theorem t57699_ok : checkTreeNode 12 85 10 [1,3,0,5,7,9,0,6,0,8,2] [] [] t57699 = true := by
  dsimp only [t57699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94651_ok]
  decide +kernel
def t57698 : CertTree := (.conflictDup 1 3 3 5)
theorem t57698_ok : checkTreeNode 12 85 10 [1,3,9,5,7,0,0,6,0,8,2] [] [] t57698 = true := by
  decide +kernel
def t57697 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t57697_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,0,6,0,8,2] [9] [] t57697 = true := by
  decide +kernel
def t57696 : CertTree := (.branch false t94647 [(2,t94648),(5,t94649),(6,t94650)])
theorem t57696_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,0,6,8,9,2] [] [] t57696 = true := by
  dsimp only [t57696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94647_ok,t94648_ok,t94649_ok,t94650_ok]
  decide +kernel
def t57695 : CertTree := (.branch false t94643 [(2,t94644),(5,t94645),(9,t94646)])
theorem t57695_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,9,6,8,0,2] [] [] t57695 = true := by
  dsimp only [t57695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94643_ok,t94644_ok,t94645_ok,t94646_ok]
  decide +kernel
def t57694 : CertTree := (.branch false t94639 [(2,t94640),(6,t94641),(9,t94642)])
theorem t57694_ok : checkTreeNode 12 85 10 [1,3,0,5,7,9,0,6,8,0,2] [] [] t57694 = true := by
  dsimp only [t57694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94639_ok,t94640_ok,t94641_ok,t94642_ok]
  decide +kernel
def t57693 : CertTree := (.conflictDup 2 4 7 9)
theorem t57693_ok : checkTreeNode 12 85 10 [1,3,9,5,7,0,0,6,8,0,2] [] [] t57693 = true := by
  decide +kernel
def t57692 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t57692_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,0,6,8,0,2] [9] [] t57692 = true := by
  decide +kernel
def t57691 : CertTree := (.branch false t94635 [(2,t94636),(5,t94637),(8,t94638)])
theorem t57691_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,8,6,0,9,2] [] [] t57691 = true := by
  dsimp only [t57691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94635_ok,t94636_ok,t94637_ok,t94638_ok]
  decide +kernel
def t57690 : CertTree := (.branch false t94631 [(2,t94632),(5,t94633),(9,t94634)])
theorem t57690_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,8,6,9,0,2] [] [] t57690 = true := by
  dsimp only [t57690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94631_ok,t94632_ok,t94633_ok,t94634_ok]
  decide +kernel
def t57689 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t57689_ok : checkTreeNode 12 85 10 [1,3,0,5,7,9,8,6,0,0,2] [] [] t57689 = true := by
  decide +kernel
def t57688 : CertTree := (.conflictDup 2 4 6 8)
theorem t57688_ok : checkTreeNode 12 85 10 [1,3,9,5,7,0,8,6,0,0,2] [] [] t57688 = true := by
  decide +kernel
def t57687 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398834518828c2),(1,p 0x175cb4a04a4e44731431882c418820c2),(2,p 0xbae5a50447314318824418820c2),(3,p 0x172d291e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t57687_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,8,6,0,0,2] [9] [] t57687 = true := by
  decide +kernel
def t57686 : CertTree := (.branch false t94627 [(2,t94628),(6,t94629),(8,t94630)])
theorem t57686_ok : checkTreeNode 12 85 10 [1,3,0,5,7,8,0,6,0,9,2] [] [] t57686 = true := by
  dsimp only [t57686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94627_ok,t94628_ok,t94629_ok,t94630_ok]
  decide +kernel
def t57685 : CertTree := (.conflictDup 4 6 7 9)
theorem t57685_ok : checkTreeNode 12 85 10 [1,3,0,5,7,8,0,6,9,0,2] [] [] t57685 = true := by
  decide +kernel
def t57684 : CertTree := (.conflictDup 4 6 6 8)
theorem t57684_ok : checkTreeNode 12 85 10 [1,3,0,5,7,8,9,6,0,0,2] [] [] t57684 = true := by
  decide +kernel
def t57683 : CertTree := (.conflictDup 1 3 3 5)
theorem t57683_ok : checkTreeNode 12 85 10 [1,3,9,5,7,8,0,6,0,0,2] [] [] t57683 = true := by
  decide +kernel
def t57682 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t57682_ok : checkTreeNode 12 85 10 [1,3,0,5,7,8,0,6,0,0,2] [9] [] t57682 = true := by
  decide +kernel
def t30760 : CertTree := (.branch false t57747 [(2,t57748),(4,t57749),(5,t57750),(6,t57751)])
theorem t30760_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,0,6,7,8,2] [] [] t30760 = true := by
  dsimp only [t30760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57747_ok,t57748_ok,t57749_ok,t57750_ok,t57751_ok]
  decide +kernel
def t30759 : CertTree := (.branch false t57742 [(2,t57743),(4,t57744),(5,t57745),(9,t57746)])
theorem t30759_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,8,6,7,0,2] [] [] t30759 = true := by
  dsimp only [t30759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57742_ok,t57743_ok,t57744_ok,t57745_ok,t57746_ok]
  decide +kernel
def t30758 : CertTree := (.branch false t57737 [(2,t57738),(4,t57739),(6,t57740),(9,t57741)])
theorem t30758_ok : checkTreeNode 12 85 9 [1,3,0,5,0,8,0,6,7,0,2] [] [] t30758 = true := by
  dsimp only [t30758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57737_ok,t57738_ok,t57739_ok,t57740_ok,t57741_ok]
  decide +kernel
def t30757 : CertTree := (.conflictDup 3 5 7 9)
theorem t30757_ok : checkTreeNode 12 85 9 [1,3,0,5,8,0,0,6,7,0,2] [] [] t30757 = true := by
  decide +kernel
def t30756 : CertTree := (.conflictDup 2 4 7 9)
theorem t30756_ok : checkTreeNode 12 85 9 [1,3,8,5,0,0,0,6,7,0,2] [] [] t30756 = true := by
  decide +kernel
def t30755 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t30755_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,0,6,7,0,2] [8] [] t30755 = true := by
  decide +kernel
def t30754 : CertTree := (.branch false t57732 [(2,t57733),(4,t57734),(5,t57735),(8,t57736)])
theorem t30754_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,7,6,0,8,2] [] [] t30754 = true := by
  dsimp only [t30754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57732_ok,t57733_ok,t57734_ok,t57735_ok,t57736_ok]
  decide +kernel
def t30753 : CertTree := (.branch false t57727 [(2,t57728),(4,t57729),(5,t57730),(9,t57731)])
theorem t30753_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,7,6,8,0,2] [] [] t30753 = true := by
  dsimp only [t30753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57727_ok,t57728_ok,t57729_ok,t57730_ok,t57731_ok]
  decide +kernel
def t30752 : CertTree := (.branch false t57722 [(2,t57723),(4,t57724),(8,t57725),(9,t57726)])
theorem t30752_ok : checkTreeNode 12 85 9 [1,3,0,5,0,8,7,6,0,0,2] [] [] t30752 = true := by
  dsimp only [t30752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57722_ok,t57723_ok,t57724_ok,t57725_ok,t57726_ok]
  decide +kernel
def t30751 : CertTree := (.conflictDup 3 5 6 8)
theorem t30751_ok : checkTreeNode 12 85 9 [1,3,0,5,8,0,7,6,0,0,2] [] [] t30751 = true := by
  decide +kernel
def t30750 : CertTree := (.conflictDup 2 4 6 8)
theorem t30750_ok : checkTreeNode 12 85 9 [1,3,8,5,0,0,7,6,0,0,2] [] [] t30750 = true := by
  decide +kernel
def t30749 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t30749_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,7,6,0,0,2] [8] [] t30749 = true := by
  decide +kernel
def t30748 : CertTree := (.branch false t57717 [(2,t57718),(4,t57719),(6,t57720),(8,t57721)])
theorem t30748_ok : checkTreeNode 12 85 9 [1,3,0,5,0,7,0,6,0,8,2] [] [] t30748 = true := by
  dsimp only [t30748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57717_ok,t57718_ok,t57719_ok,t57720_ok,t57721_ok]
  decide +kernel
def t30747 : CertTree := (.branch false t57712 [(2,t57713),(4,t57714),(6,t57715),(9,t57716)])
theorem t30747_ok : checkTreeNode 12 85 9 [1,3,0,5,0,7,0,6,8,0,2] [] [] t30747 = true := by
  dsimp only [t30747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57712_ok,t57713_ok,t57714_ok,t57715_ok,t57716_ok]
  decide +kernel
def t30746 : CertTree := (.branch false t57707 [(2,t57708),(4,t57709),(8,t57710),(9,t57711)])
theorem t30746_ok : checkTreeNode 12 85 9 [1,3,0,5,0,7,8,6,0,0,2] [] [] t30746 = true := by
  dsimp only [t30746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57707_ok,t57708_ok,t57709_ok,t57710_ok,t57711_ok]
  decide +kernel
def t30745 : CertTree := (.branch false t57702 [(2,t57703),(6,t57704),(8,t57705),(9,t57706)])
theorem t30745_ok : checkTreeNode 12 85 9 [1,3,0,5,8,7,0,6,0,0,2] [] [] t30745 = true := by
  dsimp only [t30745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57702_ok,t57703_ok,t57704_ok,t57705_ok,t57706_ok]
  decide +kernel
def t30744 : CertTree := (.dual 10 [(1,p 0x2eb92941120e61a3148),(1,p 0x2eb9294111ce61a2948),(1,p 0xb9294911ce61a2948)] [])
theorem t30744_ok : checkTreeNode 12 85 9 [1,3,8,5,0,7,0,6,0,0,2] [] [] t30744 = true := by
  decide +kernel
def t30743 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t30743_ok : checkTreeNode 12 85 9 [1,3,0,5,0,7,0,6,0,0,2] [8] [] t30743 = true := by
  decide +kernel
def t30742 : CertTree := (.branch false t57697 [(2,t57698),(5,t57699),(6,t57700),(8,t57701)])
theorem t30742_ok : checkTreeNode 12 85 9 [1,3,0,5,7,0,0,6,0,8,2] [] [] t30742 = true := by
  dsimp only [t30742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57697_ok,t57698_ok,t57699_ok,t57700_ok,t57701_ok]
  decide +kernel
def t30741 : CertTree := (.branch false t57692 [(2,t57693),(5,t57694),(6,t57695),(9,t57696)])
theorem t30741_ok : checkTreeNode 12 85 9 [1,3,0,5,7,0,0,6,8,0,2] [] [] t30741 = true := by
  dsimp only [t30741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57692_ok,t57693_ok,t57694_ok,t57695_ok,t57696_ok]
  decide +kernel
def t30740 : CertTree := (.branch false t57687 [(2,t57688),(5,t57689),(8,t57690),(9,t57691)])
theorem t30740_ok : checkTreeNode 12 85 9 [1,3,0,5,7,0,8,6,0,0,2] [] [] t30740 = true := by
  dsimp only [t30740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57687_ok,t57688_ok,t57689_ok,t57690_ok,t57691_ok]
  decide +kernel
def t30739 : CertTree := (.branch false t57682 [(2,t57683),(6,t57684),(8,t57685),(9,t57686)])
theorem t30739_ok : checkTreeNode 12 85 9 [1,3,0,5,7,8,0,6,0,0,2] [] [] t30739 = true := by
  dsimp only [t30739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57682_ok,t57683_ok,t57684_ok,t57685_ok,t57686_ok]
  decide +kernel
def t30738 : CertTree := (.conflictDup 0 3 3 5)
theorem t30738_ok : checkTreeNode 12 85 9 [1,3,8,5,7,0,0,6,0,0,2] [] [] t30738 = true := by
  decide +kernel
def t30737 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t30737_ok : checkTreeNode 12 85 9 [1,3,0,5,7,0,0,6,0,0,2] [8] [] t30737 = true := by
  decide +kernel
def t15461 : CertTree := (.branch false t30755 [(2,t30756),(4,t30757),(5,t30758),(6,t30759),(9,t30760)])
theorem t15461_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,0,6,7,0,2] [] [] t15461 = true := by
  dsimp only [t15461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30755_ok,t30756_ok,t30757_ok,t30758_ok,t30759_ok,t30760_ok]
  decide +kernel
def t15460 : CertTree := (.branch false t30749 [(2,t30750),(4,t30751),(5,t30752),(8,t30753),(9,t30754)])
theorem t15460_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,7,6,0,0,2] [] [] t15460 = true := by
  dsimp only [t15460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30749_ok,t30750_ok,t30751_ok,t30752_ok,t30753_ok,t30754_ok]
  decide +kernel
def t15459 : CertTree := (.branch false t30743 [(2,t30744),(4,t30745),(6,t30746),(8,t30747),(9,t30748)])
theorem t15459_ok : checkTreeNode 12 85 8 [1,3,0,5,0,7,0,6,0,0,2] [] [] t15459 = true := by
  dsimp only [t15459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30743_ok,t30744_ok,t30745_ok,t30746_ok,t30747_ok,t30748_ok]
  decide +kernel
def t15458 : CertTree := (.branch false t30737 [(2,t30738),(5,t30739),(6,t30740),(8,t30741),(9,t30742)])
theorem t15458_ok : checkTreeNode 12 85 8 [1,3,0,5,7,0,0,6,0,0,2] [] [] t15458 = true := by
  dsimp only [t15458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30737_ok,t30738_ok,t30739_ok,t30740_ok,t30741_ok,t30742_ok]
  decide +kernel
end Pure12L85
