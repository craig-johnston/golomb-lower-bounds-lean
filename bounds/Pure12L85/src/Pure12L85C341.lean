import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t175231 : CertTree := (.conflictDup 0 3 7 9)
theorem t175231_ok : checkTreeNode 12 85 13 [1,9,7,0,4,0,3,12,5,6,2] [] [] t175231 = true := by
  decide +kernel
def t175230 : CertTree := (.conflictDup 1 3 4 6)
theorem t175230_ok : checkTreeNode 12 85 13 [1,9,7,0,4,12,3,0,5,6,2] [] [] t175230 = true := by
  decide +kernel
def t175229 : CertTree := (.conflictDup 1 3 3 5)
theorem t175229_ok : checkTreeNode 12 85 13 [1,9,7,12,4,0,3,0,5,6,2] [] [] t175229 = true := by
  decide +kernel
def t175228 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t175228_ok : checkTreeNode 12 85 13 [1,9,7,0,4,0,3,0,5,6,2] [12] [] t175228 = true := by
  decide +kernel
def t175227 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t175227_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,3,12,5,9,2] [] [] t175227 = true := by
  decide +kernel
def t175226 : CertTree := (.conflictDup 4 6 8 11)
theorem t175226_ok : checkTreeNode 12 85 13 [1,7,0,6,4,12,3,0,5,9,2] [] [] t175226 = true := by
  decide +kernel
def t175225 : CertTree := (.dual 8 [(1,p 0x5ca41c88e62873103186)] [])
theorem t175225_ok : checkTreeNode 12 85 13 [1,7,12,6,4,0,3,0,5,9,2] [] [] t175225 = true := by
  decide +kernel
def t175224 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t175224_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,3,0,5,9,2] [12] [] t175224 = true := by
  decide +kernel
def t141537 : CertTree := (.branch false t175228 [(3,t175229),(5,t175230),(7,t175231)])
theorem t141537_ok : checkTreeNode 12 85 12 [1,9,7,0,4,0,3,0,5,6,2] [] [] t141537 = true := by
  dsimp only [t141537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175228_ok,t175229_ok,t175230_ok,t175231_ok]
  decide +kernel
def t141536 : CertTree := (.branch false t175224 [(2,t175225),(5,t175226),(7,t175227)])
theorem t141536_ok : checkTreeNode 12 85 12 [1,7,0,6,4,0,3,0,5,9,2] [] [] t141536 = true := by
  dsimp only [t141536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175224_ok,t175225_ok,t175226_ok,t175227_ok]
  decide +kernel
def t102590 : CertTree := (.advance 8 10 t141537)
theorem t102590_ok : checkTreeNode 12 85 11 [1,9,7,0,4,0,3,0,5,6,2] [] [] t102590 = true := by
  dsimp only [t102590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141537_ok]
  decide +kernel
def t102589 : CertTree := (.advance 9 11 t141536)
theorem t102589_ok : checkTreeNode 12 85 11 [1,7,0,6,4,0,3,0,5,9,2] [] [] t102589 = true := by
  dsimp only [t102589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141536_ok]
  decide +kernel
def t102588 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t102588_ok : checkTreeNode 12 85 11 [1,6,0,8,4,0,3,10,5,9,2] [] [] t102588 = true := by
  decide +kernel
def t102587 : CertTree := (.conflictDup 4 6 8 10)
theorem t102587_ok : checkTreeNode 12 85 11 [1,6,0,8,4,10,3,0,5,9,2] [] [] t102587 = true := by
  decide +kernel
def t102586 : CertTree := (.conflictDup 1 3 8 11)
theorem t102586_ok : checkTreeNode 12 85 11 [1,6,10,8,4,0,3,0,5,9,2] [] [] t102586 = true := by
  decide +kernel
def t102585 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102585_ok : checkTreeNode 12 85 11 [1,6,0,8,4,0,3,0,5,9,2] [10] [] t102585 = true := by
  decide +kernel
def t102584 : CertTree := (.conflictDup 5 7 9 11)
theorem t102584_ok : checkTreeNode 12 85 11 [1,6,8,0,4,9,3,0,5,10,2] [] [] t102584 = true := by
  decide +kernel
def t102583 : CertTree := (.conflictDup 0 3 7 9)
theorem t102583_ok : checkTreeNode 12 85 11 [1,6,8,0,4,9,3,10,5,0,2] [] [] t102583 = true := by
  decide +kernel
def t102582 : CertTree := (.conflictDup 1 3 3 5)
theorem t102582_ok : checkTreeNode 12 85 11 [1,6,8,10,4,9,3,0,5,0,2] [] [] t102582 = true := by
  decide +kernel
def t102581 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t102581_ok : checkTreeNode 12 85 11 [1,6,8,0,4,9,3,0,5,0,2] [10] [] t102581 = true := by
  decide +kernel
def t64601 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64601_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,3,9,5,6,2] [] [] t64601 = true := by
  decide +kernel
def t64600 : CertTree := (.conflictDup 4 6 8 11)
theorem t64600_ok : checkTreeNode 12 85 10 [1,0,7,0,4,9,3,0,5,6,2] [] [] t64600 = true := by
  decide +kernel
def t64599 : CertTree := (.conflictDup 3 5 8 11)
theorem t64599_ok : checkTreeNode 12 85 10 [1,0,7,9,4,0,3,0,5,6,2] [] [] t64599 = true := by
  decide +kernel
def t64598 : CertTree := (.advance 0 2 t102590)
theorem t64598_ok : checkTreeNode 12 85 10 [1,9,7,0,4,0,3,0,5,6,2] [] [] t64598 = true := by
  dsimp only [t64598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102590_ok]
  decide +kernel
def t64597 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t64597_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,3,0,5,6,2] [9] [] t64597 = true := by
  decide +kernel
def t64596 : CertTree := (.advance 3 5 t102589)
theorem t64596_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,3,0,5,9,2] [] [] t64596 = true := by
  dsimp only [t64596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102589_ok]
  decide +kernel
def t64595 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931431882c518828c2)] [])
theorem t64595_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,3,9,5,0,2] [] [] t64595 = true := by
  decide +kernel
def t64594 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2),(3666,p 0x5294)] [])
theorem t64594_ok : checkTreeNode 12 85 10 [1,7,0,6,4,9,3,0,5,0,2] [] [] t64594 = true := by
  decide +kernel
def t64593 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t64593_ok : checkTreeNode 12 85 10 [1,7,9,6,4,0,3,0,5,0,2] [] [] t64593 = true := by
  decide +kernel
def t64592 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64592_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,3,0,5,0,2] [9] [] t64592 = true := by
  decide +kernel
def t64591 : CertTree := (.conflictDup 0 3 8 10)
theorem t64591_ok : checkTreeNode 12 85 10 [1,7,6,0,4,0,3,0,5,9,2] [] [] t64591 = true := by
  decide +kernel
def t64590 : CertTree := (.conflictDup 0 3 7 9)
theorem t64590_ok : checkTreeNode 12 85 10 [1,7,6,0,4,0,3,9,5,0,2] [] [] t64590 = true := by
  decide +kernel
def t64589 : CertTree := (.conflictDup 1 3 4 6)
theorem t64589_ok : checkTreeNode 12 85 10 [1,7,6,0,4,9,3,0,5,0,2] [] [] t64589 = true := by
  decide +kernel
def t64588 : CertTree := (.conflictDup 1 3 3 5)
theorem t64588_ok : checkTreeNode 12 85 10 [1,7,6,9,4,0,3,0,5,0,2] [] [] t64588 = true := by
  decide +kernel
def t64587 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64587_ok : checkTreeNode 12 85 10 [1,7,6,0,4,0,3,0,5,0,2] [9] [] t64587 = true := by
  decide +kernel
def t64586 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t64586_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,3,9,5,8,2] [] [] t64586 = true := by
  decide +kernel
def t64585 : CertTree := (.conflictDup 4 6 8 10)
theorem t64585_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,3,0,5,8,2] [] [] t64585 = true := by
  decide +kernel
def t64584 : CertTree := (.conflictDup 3 5 8 10)
theorem t64584_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,3,0,5,8,2] [] [] t64584 = true := by
  decide +kernel
def t64583 : CertTree := (.conflictDup 1 3 8 11)
theorem t64583_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,3,0,5,8,2] [] [] t64583 = true := by
  decide +kernel
def t64582 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t64582_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,3,0,5,8,2] [9] [] t64582 = true := by
  decide +kernel
def t64581 : CertTree := (.conflictDup 5 7 9 11)
theorem t64581_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,3,0,5,9,2] [] [] t64581 = true := by
  decide +kernel
def t64580 : CertTree := (.conflictDup 4 6 6 8)
theorem t64580_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,3,9,5,0,2] [] [] t64580 = true := by
  decide +kernel
def t64579 : CertTree := (.dual 2501 [(134,p 0xb96a4972d071683094144a083c718838c2),(67,p 0x5cb5244a1024318818c2),(223,p 0xb96a48842018c6)] [])
theorem t64579_ok : checkTreeNode 12 85 10 [1,6,0,9,4,8,3,0,5,0,2] [] [] t64579 = true := by
  decide +kernel
def t64578 : CertTree := (.conflictDup 1 3 4 7)
theorem t64578_ok : checkTreeNode 12 85 10 [1,6,9,0,4,8,3,0,5,0,2] [] [] t64578 = true := by
  decide +kernel
def t64577 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t64577_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,3,0,5,0,2] [9] [] t64577 = true := by
  decide +kernel
def t64576 : CertTree := (.branch false t102585 [(2,t102586),(5,t102587),(7,t102588)])
theorem t64576_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,3,0,5,9,2] [] [] t64576 = true := by
  dsimp only [t64576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102585_ok,t102586_ok,t102587_ok,t102588_ok]
  decide +kernel
def t64575 : CertTree := (.conflictDup 3 5 6 8)
theorem t64575_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,3,9,5,0,2] [] [] t64575 = true := by
  decide +kernel
def t64574 : CertTree := (.conflictDup 3 5 5 7)
theorem t64574_ok : checkTreeNode 12 85 10 [1,6,0,8,4,9,3,0,5,0,2] [] [] t64574 = true := by
  decide +kernel
def t64573 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t64573_ok : checkTreeNode 12 85 10 [1,6,9,8,4,0,3,0,5,0,2] [] [] t64573 = true := by
  decide +kernel
def t64572 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64572_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,3,0,5,0,2] [9] [] t64572 = true := by
  decide +kernel
def t64571 : CertTree := (.conflictDup 1 3 8 10)
theorem t64571_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,3,0,5,9,2] [] [] t64571 = true := by
  decide +kernel
def t64570 : CertTree := (.conflictDup 1 3 7 9)
theorem t64570_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,3,9,5,0,2] [] [] t64570 = true := by
  decide +kernel
def t64569 : CertTree := (.branch false t102581 [(3,t102582),(7,t102583),(9,t102584)])
theorem t64569_ok : checkTreeNode 12 85 10 [1,6,8,0,4,9,3,0,5,0,2] [] [] t64569 = true := by
  dsimp only [t64569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102581_ok,t102582_ok,t102583_ok,t102584_ok]
  decide +kernel
def t64568 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t64568_ok : checkTreeNode 12 85 10 [1,6,8,9,4,0,3,0,5,0,2] [] [] t64568 = true := by
  decide +kernel
def t64567 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64567_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,3,0,5,0,2] [9] [] t64567 = true := by
  decide +kernel
def t34581 : CertTree := (.branch false t64597 [(1,t64598),(3,t64599),(5,t64600),(7,t64601)])
theorem t34581_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,3,0,5,6,2] [] [] t34581 = true := by
  dsimp only [t34581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64597_ok,t64598_ok,t64599_ok,t64600_ok,t64601_ok]
  decide +kernel
def t34580 : CertTree := (.dual 48 [(2,p 0x99062873106962882),(1,p 0x88e62863105922082),(2,p 0x88e62863104922082),(3,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t34580_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,3,8,5,7,2] [] [] t34580 = true := by
  decide +kernel
def t34579 : CertTree := (.conflictDup 4 6 8 10)
theorem t34579_ok : checkTreeNode 12 85 9 [1,0,0,6,4,8,3,0,5,7,2] [] [] t34579 = true := by
  decide +kernel
def t34578 : CertTree := (.conflictDup 2 4 8 11)
theorem t34578_ok : checkTreeNode 12 85 9 [1,0,8,6,4,0,3,0,5,7,2] [] [] t34578 = true := by
  decide +kernel
def t34577 : CertTree := (.conflictDup 0 2 9 11)
theorem t34577_ok : checkTreeNode 12 85 9 [1,8,0,6,4,0,3,0,5,7,2] [] [] t34577 = true := by
  decide +kernel
def t34576 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t34576_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,3,0,5,7,2] [8] [] t34576 = true := by
  decide +kernel
def t34575 : CertTree := (.branch false t64592 [(2,t64593),(5,t64594),(7,t64595),(9,t64596)])
theorem t34575_ok : checkTreeNode 12 85 9 [1,7,0,6,4,0,3,0,5,0,2] [] [] t34575 = true := by
  dsimp only [t34575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64592_ok,t64593_ok,t64594_ok,t64595_ok,t64596_ok]
  decide +kernel
def t34574 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t34574_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,3,8,5,7,2] [] [] t34574 = true := by
  decide +kernel
def t34573 : CertTree := (.conflictDup 4 6 8 10)
theorem t34573_ok : checkTreeNode 12 85 9 [1,0,6,0,4,8,3,0,5,7,2] [] [] t34573 = true := by
  decide +kernel
def t34572 : CertTree := (.conflictDup 2 4 8 11)
theorem t34572_ok : checkTreeNode 12 85 9 [1,0,6,8,4,0,3,0,5,7,2] [] [] t34572 = true := by
  decide +kernel
def t34571 : CertTree := (.conflictDup 0 2 9 11)
theorem t34571_ok : checkTreeNode 12 85 9 [1,8,6,0,4,0,3,0,5,7,2] [] [] t34571 = true := by
  decide +kernel
def t34570 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t34570_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,3,0,5,7,2] [8] [] t34570 = true := by
  decide +kernel
def t34569 : CertTree := (.branch false t64587 [(3,t64588),(5,t64589),(7,t64590),(9,t64591)])
theorem t34569_ok : checkTreeNode 12 85 9 [1,7,6,0,4,0,3,0,5,0,2] [] [] t34569 = true := by
  dsimp only [t34569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64587_ok,t64588_ok,t64589_ok,t64590_ok,t64591_ok]
  decide +kernel
def t34568 : CertTree := (.branch false t64582 [(2,t64583),(3,t64584),(5,t64585),(7,t64586)])
theorem t34568_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,3,0,5,8,2] [] [] t34568 = true := by
  dsimp only [t34568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64582_ok,t64583_ok,t64584_ok,t64585_ok,t64586_ok]
  decide +kernel
def t34567 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t34567_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,3,8,5,0,2] [] [] t34567 = true := by
  decide +kernel
def t34566 : CertTree := (.branch false t64577 [(2,t64578),(3,t64579),(7,t64580),(9,t64581)])
theorem t34566_ok : checkTreeNode 12 85 9 [1,6,0,0,4,8,3,0,5,0,2] [] [] t34566 = true := by
  dsimp only [t34566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64577_ok,t64578_ok,t64579_ok,t64580_ok,t64581_ok]
  decide +kernel
def t34565 : CertTree := (.branch false t64572 [(2,t64573),(5,t64574),(7,t64575),(9,t64576)])
theorem t34565_ok : checkTreeNode 12 85 9 [1,6,0,8,4,0,3,0,5,0,2] [] [] t34565 = true := by
  dsimp only [t34565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64572_ok,t64573_ok,t64574_ok,t64575_ok,t64576_ok]
  decide +kernel
def t34564 : CertTree := (.branch false t64567 [(3,t64568),(5,t64569),(7,t64570),(9,t64571)])
theorem t34564_ok : checkTreeNode 12 85 9 [1,6,8,0,4,0,3,0,5,0,2] [] [] t34564 = true := by
  dsimp only [t34564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64567_ok,t64568_ok,t64569_ok,t64570_ok,t64571_ok]
  decide +kernel
def t34563 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t34563_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,3,0,5,0,2] [8] [] t34563 = true := by
  decide +kernel
def t17505 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t17505_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,3,7,5,6,2] [] [] t17505 = true := by
  decide +kernel
def t17504 : CertTree := (.conflictDup 4 6 8 10)
theorem t17504_ok : checkTreeNode 12 85 8 [1,0,0,0,4,7,3,0,5,6,2] [] [] t17504 = true := by
  decide +kernel
def t17503 : CertTree := (.conflictDup 3 5 8 10)
theorem t17503_ok : checkTreeNode 12 85 8 [1,0,0,7,4,0,3,0,5,6,2] [] [] t17503 = true := by
  decide +kernel
def t17502 : CertTree := (.advance 9 11 t34581)
theorem t17502_ok : checkTreeNode 12 85 8 [1,0,7,0,4,0,3,0,5,6,2] [] [] t17502 = true := by
  dsimp only [t17502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34581_ok]
  decide +kernel
def t17501 : CertTree := (.conflictDup 0 2 9 11)
theorem t17501_ok : checkTreeNode 12 85 8 [1,7,0,0,4,0,3,0,5,6,2] [] [] t17501 = true := by
  decide +kernel
def t17500 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t17500_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,3,0,5,6,2] [7] [] t17500 = true := by
  decide +kernel
def t17499 : CertTree := (.branch false t34576 [(1,t34577),(2,t34578),(5,t34579),(7,t34580)])
theorem t17499_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,3,0,5,7,2] [] [] t17499 = true := by
  dsimp only [t17499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34576_ok,t34577_ok,t34578_ok,t34579_ok,t34580_ok]
  decide +kernel
def t17498 : CertTree := (.conflictDup 3 5 6 8)
theorem t17498_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,3,7,5,0,2] [] [] t17498 = true := by
  decide +kernel
def t17497 : CertTree := (.conflictDup 3 5 5 7)
theorem t17497_ok : checkTreeNode 12 85 8 [1,0,0,6,4,7,3,0,5,0,2] [] [] t17497 = true := by
  decide +kernel
def t17496 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t17496_ok : checkTreeNode 12 85 8 [1,0,7,6,4,0,3,0,5,0,2] [] [] t17496 = true := by
  decide +kernel
def t17495 : CertTree := (.advance 0 2 t34575)
theorem t17495_ok : checkTreeNode 12 85 8 [1,7,0,6,4,0,3,0,5,0,2] [] [] t17495 = true := by
  dsimp only [t17495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34575_ok]
  decide +kernel
def t17494 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t17494_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,3,0,5,0,2] [7] [] t17494 = true := by
  decide +kernel
def t17493 : CertTree := (.branch false t34570 [(1,t34571),(3,t34572),(5,t34573),(7,t34574)])
theorem t17493_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,3,0,5,7,2] [] [] t17493 = true := by
  dsimp only [t17493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34570_ok,t34571_ok,t34572_ok,t34573_ok,t34574_ok]
  decide +kernel
def t17492 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t17492_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,3,7,5,0,2] [] [] t17492 = true := by
  decide +kernel
def t17491 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t17491_ok : checkTreeNode 12 85 8 [1,0,6,0,4,7,3,0,5,0,2] [] [] t17491 = true := by
  decide +kernel
def t17490 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t17490_ok : checkTreeNode 12 85 8 [1,0,6,7,4,0,3,0,5,0,2] [] [] t17490 = true := by
  decide +kernel
def t17489 : CertTree := (.advance 0 2 t34569)
theorem t17489_ok : checkTreeNode 12 85 8 [1,7,6,0,4,0,3,0,5,0,2] [] [] t17489 = true := by
  dsimp only [t17489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34569_ok]
  decide +kernel
def t17488 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t17488_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,3,0,5,0,2] [7] [] t17488 = true := by
  decide +kernel
def t17487 : CertTree := (.branch false t34563 [(2,t34564),(3,t34565),(5,t34566),(7,t34567),(9,t34568)])
theorem t17487_ok : checkTreeNode 12 85 8 [1,6,0,0,4,0,3,0,5,0,2] [] [] t17487 = true := by
  dsimp only [t17487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34563_ok,t34564_ok,t34565_ok,t34566_ok,t34567_ok,t34568_ok]
  decide +kernel
def t8157 : CertTree := (.branch false t17500 [(1,t17501),(2,t17502),(3,t17503),(5,t17504),(7,t17505)])
theorem t8157_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,3,0,5,6,2] [] [] t8157 = true := by
  dsimp only [t8157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17500_ok,t17501_ok,t17502_ok,t17503_ok,t17504_ok,t17505_ok]
  decide +kernel
def t8156 : CertTree := (.dual 10002 [(93,p 0x2e5a922d4816a39324c51e6962882),(561,p 0x2e5a922d4816a39320c51e6962882),(94,p 0x2e5a922d4816a39320c51e5962882),(327,p 0xb96a48f1cc51638e1882),(514,p 0xb96a48d18c51638e1882),(93,p 0xb96a48d18c51638a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t8156_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,3,6,5,0,2] [] [] t8156 = true := by
  decide +kernel
def t8155 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t8155_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,3,0,5,0,2] [] [] t8155 = true := by
  decide +kernel
def t8154 : CertTree := (.branch false t17494 [(1,t17495),(2,t17496),(5,t17497),(7,t17498),(9,t17499)])
theorem t8154_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,3,0,5,0,2] [] [] t8154 = true := by
  dsimp only [t8154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17494_ok,t17495_ok,t17496_ok,t17497_ok,t17498_ok,t17499_ok]
  decide +kernel
def t8153 : CertTree := (.branch false t17488 [(1,t17489),(3,t17490),(5,t17491),(7,t17492),(9,t17493)])
theorem t8153_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,3,0,5,0,2] [] [] t8153 = true := by
  dsimp only [t8153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17488_ok,t17489_ok,t17490_ok,t17491_ok,t17492_ok,t17493_ok]
  decide +kernel
def t8152 : CertTree := (.advance 0 2 t17487)
theorem t8152_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,3,0,5,0,2] [] [] t8152 = true := by
  dsimp only [t8152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17487_ok]
  decide +kernel
def t8151 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t8151_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,3,0,5,0,2] [6] [] t8151 = true := by
  decide +kernel
def t3090 : CertTree := (.branch false t8151 [(1,t8152),(2,t8153),(3,t8154),(5,t8155),(7,t8156),(9,t8157)])
theorem t3090_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,3,0,5,0,2] [] [] t3090 = true := by
  dsimp only [t3090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8151_ok,t8152_ok,t8153_ok,t8154_ok,t8155_ok,t8156_ok,t8157_ok]
  decide +kernel
end Pure12L85
