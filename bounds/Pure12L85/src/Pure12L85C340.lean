import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205757 : CertTree := (.conflictDup 5 7 8 10)
theorem t205757_ok : checkTreeNode 12 85 15 [1,6,5,0,4,14,3,13,9,8,2] [] [] t205757 = true := by
  decide +kernel
def t205756 : CertTree := (.conflictDup 2 4 8 11)
theorem t205756_ok : checkTreeNode 12 85 15 [1,6,5,14,4,0,3,13,9,8,2] [] [] t205756 = true := by
  decide +kernel
def t205755 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205755_ok : checkTreeNode 12 85 15 [1,6,5,0,4,0,3,13,9,8,2] [14] [] t205755 = true := by
  decide +kernel
def t195783 : CertTree := (.branch false t205755 [(3,t205756),(5,t205757)])
theorem t195783_ok : checkTreeNode 12 85 14 [1,6,5,0,4,0,3,13,9,8,2] [] [] t195783 = true := by
  dsimp only [t195783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205755_ok,t205756_ok,t205757_ok]
  decide +kernel
def t195782 : CertTree := (.conflictDup 4 6 8 10)
theorem t195782_ok : checkTreeNode 12 85 14 [1,6,5,0,4,13,3,0,9,8,2] [] [] t195782 = true := by
  decide +kernel
def t195781 : CertTree := (.conflictDup 3 5 8 10)
theorem t195781_ok : checkTreeNode 12 85 14 [1,6,5,13,4,0,3,0,9,8,2] [] [] t195781 = true := by
  decide +kernel
def t195780 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t195780_ok : checkTreeNode 12 85 14 [1,6,5,0,4,0,3,0,9,8,2] [13] [] t195780 = true := by
  decide +kernel
def t175223 : CertTree := (.conflictDup 0 3 7 9)
theorem t175223_ok : checkTreeNode 12 85 13 [1,10,6,0,4,0,3,5,12,7,2] [] [] t175223 = true := by
  decide +kernel
def t175222 : CertTree := (.conflictDup 1 3 4 6)
theorem t175222_ok : checkTreeNode 12 85 13 [1,10,6,0,4,12,3,5,0,7,2] [] [] t175222 = true := by
  decide +kernel
def t175221 : CertTree := (.conflictDup 1 3 3 5)
theorem t175221_ok : checkTreeNode 12 85 13 [1,10,6,12,4,0,3,5,0,7,2] [] [] t175221 = true := by
  decide +kernel
def t175220 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175220_ok : checkTreeNode 12 85 13 [1,10,6,0,4,0,3,5,0,7,2] [12] [] t175220 = true := by
  decide +kernel
def t175219 : CertTree := (.conflictDup 0 3 7 9)
theorem t175219_ok : checkTreeNode 12 85 13 [1,6,10,0,4,0,3,5,12,9,2] [] [] t175219 = true := by
  decide +kernel
def t175218 : CertTree := (.conflictDup 1 3 4 6)
theorem t175218_ok : checkTreeNode 12 85 13 [1,6,10,0,4,12,3,5,0,9,2] [] [] t175218 = true := by
  decide +kernel
def t175217 : CertTree := (.conflictDup 1 3 3 5)
theorem t175217_ok : checkTreeNode 12 85 13 [1,6,10,12,4,0,3,5,0,9,2] [] [] t175217 = true := by
  decide +kernel
def t175216 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175216_ok : checkTreeNode 12 85 13 [1,6,10,0,4,0,3,5,0,9,2] [12] [] t175216 = true := by
  decide +kernel
def t175215 : CertTree := (.conflictDup 6 8 8 11)
theorem t175215_ok : checkTreeNode 12 85 13 [1,10,0,5,4,0,3,12,7,6,2] [] [] t175215 = true := by
  decide +kernel
def t175214 : CertTree := (.conflictDup 5 7 8 11)
theorem t175214_ok : checkTreeNode 12 85 13 [1,10,0,5,4,12,3,0,7,6,2] [] [] t175214 = true := by
  decide +kernel
def t175213 : CertTree := (.dual 8 [(1,p 0x5ca41c88e62873103186)] [])
theorem t175213_ok : checkTreeNode 12 85 13 [1,10,12,5,4,0,3,0,7,6,2] [] [] t175213 = true := by
  decide +kernel
def t175212 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t175212_ok : checkTreeNode 12 85 13 [1,10,0,5,4,0,3,0,7,6,2] [12] [] t175212 = true := by
  decide +kernel
def t175211 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t175211_ok : checkTreeNode 12 85 13 [1,6,0,5,4,0,3,12,11,8,2] [] [] t175211 = true := by
  decide +kernel
def t175210 : CertTree := (.conflictDup 3 6 8 11)
theorem t175210_ok : checkTreeNode 12 85 13 [1,6,0,5,4,12,3,0,11,8,2] [] [] t175210 = true := by
  decide +kernel
def t175209 : CertTree := (.conflictDup 2 5 8 11)
theorem t175209_ok : checkTreeNode 12 85 13 [1,6,12,5,4,0,3,0,11,8,2] [] [] t175209 = true := by
  decide +kernel
def t175208 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t175208_ok : checkTreeNode 12 85 13 [1,6,0,5,4,0,3,0,11,8,2] [12] [] t175208 = true := by
  decide +kernel
def t175207 : CertTree := (.branch false t195780 [(3,t195781),(5,t195782),(7,t195783)])
theorem t175207_ok : checkTreeNode 12 85 13 [1,6,5,0,4,0,3,0,9,8,2] [] [] t175207 = true := by
  dsimp only [t175207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195780_ok,t195781_ok,t195782_ok,t195783_ok]
  decide +kernel
def t141535 : CertTree := (.branch false t175220 [(3,t175221),(5,t175222),(8,t175223)])
theorem t141535_ok : checkTreeNode 12 85 12 [1,10,6,0,4,0,3,5,0,7,2] [] [] t141535 = true := by
  dsimp only [t141535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175220_ok,t175221_ok,t175222_ok,t175223_ok]
  decide +kernel
def t141534 : CertTree := (.branch false t175216 [(3,t175217),(5,t175218),(8,t175219)])
theorem t141534_ok : checkTreeNode 12 85 12 [1,6,10,0,4,0,3,5,0,9,2] [] [] t141534 = true := by
  dsimp only [t141534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175216_ok,t175217_ok,t175218_ok,t175219_ok]
  decide +kernel
def t141533 : CertTree := (.branch false t175212 [(2,t175213),(5,t175214),(7,t175215)])
theorem t141533_ok : checkTreeNode 12 85 12 [1,10,0,5,4,0,3,0,7,6,2] [] [] t141533 = true := by
  dsimp only [t141533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175212_ok,t175213_ok,t175214_ok,t175215_ok]
  decide +kernel
def t141532 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t141532_ok : checkTreeNode 12 85 12 [1,7,0,5,4,0,3,11,6,10,2] [] [] t141532 = true := by
  decide +kernel
def t141531 : CertTree := (.conflictDup 4 7 8 11)
theorem t141531_ok : checkTreeNode 12 85 12 [1,7,0,5,4,11,3,0,6,10,2] [] [] t141531 = true := by
  decide +kernel
def t141530 : CertTree := (.conflictDup 1 3 8 11)
theorem t141530_ok : checkTreeNode 12 85 12 [1,7,11,5,4,0,3,0,6,10,2] [] [] t141530 = true := by
  decide +kernel
def t141529 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141529_ok : checkTreeNode 12 85 12 [1,7,0,5,4,0,3,0,6,10,2] [11] [] t141529 = true := by
  decide +kernel
def t141528 : CertTree := (.branch false t175208 [(2,t175209),(5,t175210),(7,t175211)])
theorem t141528_ok : checkTreeNode 12 85 12 [1,6,0,5,4,0,3,0,11,8,2] [] [] t141528 = true := by
  dsimp only [t141528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175208_ok,t175209_ok,t175210_ok,t175211_ok]
  decide +kernel
def t141527 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t141527_ok : checkTreeNode 12 85 12 [1,6,0,5,4,0,3,11,0,8,2] [] [] t141527 = true := by
  decide +kernel
def t141526 : CertTree := (.dual 9996 [(208,p 0x5d72d0712830841442083c718838c2),(625,p 0x5d72d0712830841442083c518828c2)] [])
theorem t141526_ok : checkTreeNode 12 85 12 [1,6,0,5,4,11,3,0,0,8,2] [] [] t141526 = true := by
  decide +kernel
def t141525 : CertTree := (.dual 9 [(1,p 0x175ca41c89062873103186)] [])
theorem t141525_ok : checkTreeNode 12 85 12 [1,6,11,5,4,0,3,0,0,8,2] [] [] t141525 = true := by
  decide +kernel
def t141524 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141524_ok : checkTreeNode 12 85 12 [1,6,0,5,4,0,3,0,0,8,2] [11] [] t141524 = true := by
  decide +kernel
def t141523 : CertTree := (.dual 5001 [(469,p 0x44831439882c518828c2),(156,p 0x44831439882c318818c2)] [])
theorem t141523_ok : checkTreeNode 12 85 12 [1,6,0,5,4,0,3,11,8,10,2] [] [] t141523 = true := by
  decide +kernel
def t141522 : CertTree := (.conflictDup 3 6 8 11)
theorem t141522_ok : checkTreeNode 12 85 12 [1,6,0,5,4,11,3,0,8,10,2] [] [] t141522 = true := by
  decide +kernel
def t141521 : CertTree := (.conflictDup 2 5 8 11)
theorem t141521_ok : checkTreeNode 12 85 12 [1,6,11,5,4,0,3,0,8,10,2] [] [] t141521 = true := by
  decide +kernel
def t141520 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141520_ok : checkTreeNode 12 85 12 [1,6,0,5,4,0,3,0,8,10,2] [11] [] t141520 = true := by
  decide +kernel
def t141519 : CertTree := (.advance 0 3 t175207)
theorem t141519_ok : checkTreeNode 12 85 12 [1,6,5,0,4,0,3,0,9,8,2] [] [] t141519 = true := by
  dsimp only [t141519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175207_ok]
  decide +kernel
def t102580 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t102580_ok : checkTreeNode 12 85 11 [1,0,6,0,4,0,3,5,10,7,2] [] [] t102580 = true := by
  decide +kernel
def t102579 : CertTree := (.dual 13 [(1,p 0x5cb4a05a4e2d261292911c83162882)] [])
theorem t102579_ok : checkTreeNode 12 85 11 [1,0,6,0,4,10,3,5,0,7,2] [] [] t102579 = true := by
  decide +kernel
def t102578 : CertTree := (.dual 10002 [(818,p 0x5cb4a05a4e44831439881cc3162882),(91,p 0x172d281693911cc5162882),(455,p 0xb92940f18c5122082)] [])
theorem t102578_ok : checkTreeNode 12 85 11 [1,0,6,10,4,0,3,5,0,7,2] [] [] t102578 = true := by
  decide +kernel
def t102577 : CertTree := (.advance 0 2 t141535)
theorem t102577_ok : checkTreeNode 12 85 11 [1,10,6,0,4,0,3,5,0,7,2] [] [] t102577 = true := by
  dsimp only [t102577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141535_ok]
  decide +kernel
def t102576 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t102576_ok : checkTreeNode 12 85 11 [1,0,6,0,4,0,3,5,0,7,2] [10] [] t102576 = true := by
  decide +kernel
def t102575 : CertTree := (.dual 10001 [(833,p 0x890628d2c418820c2),(834,p 0x88e628b2c318818c2)] [])
theorem t102575_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,3,5,10,9,2] [] [] t102575 = true := by
  decide +kernel
def t102574 : CertTree := (.dual 10006 [(270,p 0x5cb4a05a4e2d261692913c618830c2),(271,p 0x5cb4a05a4e2d2614929134618830c2),(1081,p 0x992940b1c318818c2)] [])
theorem t102574_ok : checkTreeNode 12 85 11 [1,6,0,0,4,10,3,5,0,9,2] [] [] t102574 = true := by
  decide +kernel
def t102573 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t102573_ok : checkTreeNode 12 85 11 [1,6,0,10,4,0,3,5,0,9,2] [] [] t102573 = true := by
  decide +kernel
def t102572 : CertTree := (.advance 9 11 t141534)
theorem t102572_ok : checkTreeNode 12 85 11 [1,6,10,0,4,0,3,5,0,9,2] [] [] t102572 = true := by
  dsimp only [t102572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141534_ok]
  decide +kernel
def t102571 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t102571_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,3,5,0,9,2] [10] [] t102571 = true := by
  decide +kernel
def t102570 : CertTree := (.conflictDup 6 8 8 10)
theorem t102570_ok : checkTreeNode 12 85 11 [1,0,0,5,4,0,3,10,7,6,2] [] [] t102570 = true := by
  decide +kernel
def t102569 : CertTree := (.conflictDup 5 7 8 10)
theorem t102569_ok : checkTreeNode 12 85 11 [1,0,0,5,4,10,3,0,7,6,2] [] [] t102569 = true := by
  decide +kernel
def t102568 : CertTree := (.conflictDup 2 4 8 11)
theorem t102568_ok : checkTreeNode 12 85 11 [1,0,10,5,4,0,3,0,7,6,2] [] [] t102568 = true := by
  decide +kernel
def t102567 : CertTree := (.advance 0 2 t141533)
theorem t102567_ok : checkTreeNode 12 85 11 [1,10,0,5,4,0,3,0,7,6,2] [] [] t102567 = true := by
  dsimp only [t102567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141533_ok]
  decide +kernel
def t102566 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t102566_ok : checkTreeNode 12 85 11 [1,0,0,5,4,0,3,0,7,6,2] [10] [] t102566 = true := by
  decide +kernel
def t102565 : CertTree := (.branch false t141529 [(2,t141530),(5,t141531),(7,t141532)])
theorem t102565_ok : checkTreeNode 12 85 11 [1,7,0,5,4,0,3,0,6,10,2] [] [] t102565 = true := by
  dsimp only [t102565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141529_ok,t141530_ok,t141531_ok,t141532_ok]
  decide +kernel
def t102564 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t102564_ok : checkTreeNode 12 85 11 [1,7,0,5,4,0,3,10,6,0,2] [] [] t102564 = true := by
  decide +kernel
def t102563 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t102563_ok : checkTreeNode 12 85 11 [1,7,0,5,4,10,3,0,6,0,2] [] [] t102563 = true := by
  decide +kernel
def t102562 : CertTree := (.dual 8 [(1,p 0x172d492e520e4473143988),(1,p 0xa528318c)] [])
theorem t102562_ok : checkTreeNode 12 85 11 [1,7,10,5,4,0,3,0,6,0,2] [] [] t102562 = true := by
  decide +kernel
def t102561 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t102561_ok : checkTreeNode 12 85 11 [1,7,0,5,4,0,3,0,6,0,2] [10] [] t102561 = true := by
  decide +kernel
def t102560 : CertTree := (.branch false t141524 [(2,t141525),(5,t141526),(7,t141527),(8,t141528)])
theorem t102560_ok : checkTreeNode 12 85 11 [1,6,0,5,4,0,3,0,0,8,2] [] [] t102560 = true := by
  dsimp only [t102560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141524_ok,t141525_ok,t141526_ok,t141527_ok,t141528_ok]
  decide +kernel
def t102559 : CertTree := (.branch false t141520 [(2,t141521),(5,t141522),(7,t141523)])
theorem t102559_ok : checkTreeNode 12 85 11 [1,6,0,5,4,0,3,0,8,10,2] [] [] t102559 = true := by
  dsimp only [t102559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141520_ok,t141521_ok,t141522_ok,t141523_ok]
  decide +kernel
def t102558 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t102558_ok : checkTreeNode 12 85 11 [1,6,0,5,4,0,3,10,8,0,2] [] [] t102558 = true := by
  decide +kernel
def t102557 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t102557_ok : checkTreeNode 12 85 11 [1,6,0,5,4,10,3,0,8,0,2] [] [] t102557 = true := by
  decide +kernel
def t102556 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t102556_ok : checkTreeNode 12 85 11 [1,6,10,5,4,0,3,0,8,0,2] [] [] t102556 = true := by
  decide +kernel
def t102555 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t102555_ok : checkTreeNode 12 85 11 [1,6,0,5,4,0,3,0,8,0,2] [10] [] t102555 = true := by
  decide +kernel
def t102554 : CertTree := (.conflictDup 0 3 6 8)
theorem t102554_ok : checkTreeNode 12 85 11 [1,7,5,0,4,0,3,10,6,9,2] [] [] t102554 = true := by
  decide +kernel
def t102553 : CertTree := (.conflictDup 4 7 8 11)
theorem t102553_ok : checkTreeNode 12 85 11 [1,7,5,0,4,10,3,0,6,9,2] [] [] t102553 = true := by
  decide +kernel
def t102552 : CertTree := (.conflictDup 2 4 8 10)
theorem t102552_ok : checkTreeNode 12 85 11 [1,7,5,10,4,0,3,0,6,9,2] [] [] t102552 = true := by
  decide +kernel
def t102551 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t102551_ok : checkTreeNode 12 85 11 [1,7,5,0,4,0,3,0,6,9,2] [10] [] t102551 = true := by
  decide +kernel
def t102550 : CertTree := (.conflictDup 1 3 9 11)
theorem t102550_ok : checkTreeNode 12 85 11 [1,7,5,0,4,0,3,6,0,10,2] [] [] t102550 = true := by
  decide +kernel
def t102549 : CertTree := (.dual 10000 [(1111,p 0xb96a48b5205a8e4c831468a41852082902),(556,p 0xb528398c)] [])
theorem t102549_ok : checkTreeNode 12 85 11 [1,7,5,0,4,0,3,6,10,0,2] [] [] t102549 = true := by
  decide +kernel
def t102548 : CertTree := (.conflictDup 0 3 5 7)
theorem t102548_ok : checkTreeNode 12 85 11 [1,7,5,0,4,10,3,6,0,0,2] [] [] t102548 = true := by
  decide +kernel
def t102547 : CertTree := (.dual 9998 [(357,p 0x2eb96940b49c99062873103186),(714,p 0x175cb4a05a4e4483143988),(715,p 0xb528318c)] [])
theorem t102547_ok : checkTreeNode 12 85 11 [1,7,5,10,4,0,3,6,0,0,2] [] [] t102547 = true := by
  decide +kernel
def t102546 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t102546_ok : checkTreeNode 12 85 11 [1,7,5,0,4,0,3,6,0,0,2] [10] [] t102546 = true := by
  decide +kernel
def t102545 : CertTree := (.advance 1 3 t141519)
theorem t102545_ok : checkTreeNode 12 85 11 [1,6,5,0,4,0,3,0,9,8,2] [] [] t102545 = true := by
  dsimp only [t102545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141519_ok]
  decide +kernel
def t64566 : CertTree := (.branch false t102576 [(1,t102577),(3,t102578),(5,t102579),(8,t102580)])
theorem t64566_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,3,5,0,7,2] [] [] t64566 = true := by
  dsimp only [t64566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102576_ok,t102577_ok,t102578_ok,t102579_ok,t102580_ok]
  decide +kernel
def t64565 : CertTree := (.branch false t102571 [(2,t102572),(3,t102573),(5,t102574),(8,t102575)])
theorem t64565_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,3,5,0,9,2] [] [] t64565 = true := by
  dsimp only [t64565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102571_ok,t102572_ok,t102573_ok,t102574_ok,t102575_ok]
  decide +kernel
def t64564 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c992628d2c518828c2)] [])
theorem t64564_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,3,5,9,0,2] [] [] t64564 = true := by
  decide +kernel
def t64563 : CertTree := (.dual 40 [(1,p 0x175cb4a0524e25261292913c618830c2),(7,p 0x2eb92940d1c318818c2),(2,p 0xb92948b1c318818c2)] [])
theorem t64563_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,3,5,0,0,2] [] [] t64563 = true := by
  decide +kernel
def t64562 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t64562_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,3,5,0,0,2] [] [] t64562 = true := by
  decide +kernel
def t64561 : CertTree := (.dual 10000 [(455,p 0x175cb4a05a4e4c931488c41852082902),(454,p 0x175cb4a05a4e4c931478a41852082902)] [])
theorem t64561_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,3,5,0,0,2] [] [] t64561 = true := by
  decide +kernel
def t64560 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t64560_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,3,5,0,0,2] [9] [] t64560 = true := by
  decide +kernel
def t64559 : CertTree := (.branch false t102566 [(1,t102567),(2,t102568),(5,t102569),(7,t102570)])
theorem t64559_ok : checkTreeNode 12 85 10 [1,0,0,5,4,0,3,0,7,6,2] [] [] t64559 = true := by
  dsimp only [t64559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102566_ok,t102567_ok,t102568_ok,t102569_ok,t102570_ok]
  decide +kernel
def t64558 : CertTree := (.branch false t102561 [(2,t102562),(5,t102563),(7,t102564),(9,t102565)])
theorem t64558_ok : checkTreeNode 12 85 10 [1,7,0,5,4,0,3,0,6,0,2] [] [] t64558 = true := by
  dsimp only [t64558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102561_ok,t102562_ok,t102563_ok,t102564_ok,t102565_ok]
  decide +kernel
def t64557 : CertTree := (.advance 9 11 t102560)
theorem t64557_ok : checkTreeNode 12 85 10 [1,6,0,5,4,0,3,0,0,8,2] [] [] t64557 = true := by
  dsimp only [t64557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102560_ok]
  decide +kernel
def t64556 : CertTree := (.branch false t102555 [(2,t102556),(5,t102557),(7,t102558),(9,t102559)])
theorem t64556_ok : checkTreeNode 12 85 10 [1,6,0,5,4,0,3,0,8,0,2] [] [] t64556 = true := by
  dsimp only [t64556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102555_ok,t102556_ok,t102557_ok,t102558_ok,t102559_ok]
  decide +kernel
def t64555 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t64555_ok : checkTreeNode 12 85 10 [1,0,5,0,4,0,3,9,7,6,2] [] [] t64555 = true := by
  decide +kernel
def t64554 : CertTree := (.conflictDup 4 6 8 10)
theorem t64554_ok : checkTreeNode 12 85 10 [1,0,5,0,4,9,3,0,7,6,2] [] [] t64554 = true := by
  decide +kernel
def t64553 : CertTree := (.conflictDup 3 5 8 10)
theorem t64553_ok : checkTreeNode 12 85 10 [1,0,5,9,4,0,3,0,7,6,2] [] [] t64553 = true := by
  decide +kernel
def t64552 : CertTree := (.conflictDup 0 3 8 11)
theorem t64552_ok : checkTreeNode 12 85 10 [1,9,5,0,4,0,3,0,7,6,2] [] [] t64552 = true := by
  decide +kernel
def t64551 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t64551_ok : checkTreeNode 12 85 10 [1,0,5,0,4,0,3,0,7,6,2] [9] [] t64551 = true := by
  decide +kernel
def t64550 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t64550_ok : checkTreeNode 12 85 10 [1,0,5,0,4,0,3,7,9,6,2] [] [] t64550 = true := by
  decide +kernel
def t64549 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938d10830e1882),(1731,p 0xa1082)] [])
theorem t64549_ok : checkTreeNode 12 85 10 [1,0,5,0,4,9,3,7,0,6,2] [] [] t64549 = true := by
  decide +kernel
def t64548 : CertTree := (.dual 10000 [(893,p 0x5cb4a05a4e44831439881cc3162882),(178,p 0x2e5a502d2722398a18c4162882),(358,p 0x25290e1882)] [])
theorem t64548_ok : checkTreeNode 12 85 10 [1,0,5,9,4,0,3,7,0,6,2] [] [] t64548 = true := by
  decide +kernel
def t64547 : CertTree := (.conflictDup 0 2 6 8)
theorem t64547_ok : checkTreeNode 12 85 10 [1,9,5,0,4,0,3,7,0,6,2] [] [] t64547 = true := by
  decide +kernel
def t64546 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64546_ok : checkTreeNode 12 85 10 [1,0,5,0,4,0,3,7,0,6,2] [9] [] t64546 = true := by
  decide +kernel
def t64545 : CertTree := (.branch false t102551 [(3,t102552),(5,t102553),(7,t102554)])
theorem t64545_ok : checkTreeNode 12 85 10 [1,7,5,0,4,0,3,0,6,9,2] [] [] t64545 = true := by
  dsimp only [t64545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102551_ok,t102552_ok,t102553_ok,t102554_ok]
  decide +kernel
def t64544 : CertTree := (.conflictDup 1 3 6 8)
theorem t64544_ok : checkTreeNode 12 85 10 [1,7,5,0,4,0,3,9,6,0,2] [] [] t64544 = true := by
  decide +kernel
def t64543 : CertTree := (.conflictDup 1 3 5 7)
theorem t64543_ok : checkTreeNode 12 85 10 [1,7,5,0,4,9,3,0,6,0,2] [] [] t64543 = true := by
  decide +kernel
def t64542 : CertTree := (.conflictDup 0 3 3 5)
theorem t64542_ok : checkTreeNode 12 85 10 [1,7,5,9,4,0,3,0,6,0,2] [] [] t64542 = true := by
  decide +kernel
def t64541 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64541_ok : checkTreeNode 12 85 10 [1,7,5,0,4,0,3,0,6,0,2] [9] [] t64541 = true := by
  decide +kernel
def t64540 : CertTree := (.branch false t102546 [(3,t102547),(5,t102548),(8,t102549),(9,t102550)])
theorem t64540_ok : checkTreeNode 12 85 10 [1,7,5,0,4,0,3,6,0,0,2] [] [] t64540 = true := by
  dsimp only [t64540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102546_ok,t102547_ok,t102548_ok,t102549_ok,t102550_ok]
  decide +kernel
def t64539 : CertTree := (.advance 9 11 t102545)
theorem t64539_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,3,0,9,8,2] [] [] t64539 = true := by
  dsimp only [t64539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102545_ok]
  decide +kernel
def t64538 : CertTree := (.conflictDup 0 3 6 8)
theorem t64538_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,3,9,0,8,2] [] [] t64538 = true := by
  decide +kernel
def t64537 : CertTree := (.conflictDup 0 3 5 7)
theorem t64537_ok : checkTreeNode 12 85 10 [1,6,5,0,4,9,3,0,0,8,2] [] [] t64537 = true := by
  decide +kernel
def t64536 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t64536_ok : checkTreeNode 12 85 10 [1,6,5,9,4,0,3,0,0,8,2] [] [] t64536 = true := by
  decide +kernel
def t64535 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t64535_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,3,0,0,8,2] [9] [] t64535 = true := by
  decide +kernel
def t64534 : CertTree := (.conflictDup 1 3 9 11)
theorem t64534_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,3,0,8,9,2] [] [] t64534 = true := by
  decide +kernel
def t64533 : CertTree := (.conflictDup 0 3 6 8)
theorem t64533_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,3,9,8,0,2] [] [] t64533 = true := by
  decide +kernel
def t64532 : CertTree := (.conflictDup 0 3 5 7)
theorem t64532_ok : checkTreeNode 12 85 10 [1,6,5,0,4,9,3,0,8,0,2] [] [] t64532 = true := by
  decide +kernel
def t64531 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t64531_ok : checkTreeNode 12 85 10 [1,6,5,9,4,0,3,0,8,0,2] [] [] t64531 = true := by
  decide +kernel
def t64530 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64530_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,3,0,8,0,2] [9] [] t64530 = true := by
  decide +kernel
def t34562 : CertTree := (.advance 9 11 t64566)
theorem t34562_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,3,5,0,7,2] [] [] t34562 = true := by
  dsimp only [t34562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64566_ok]
  decide +kernel
def t34561 : CertTree := (.branch false t64560 [(2,t64561),(3,t64562),(5,t64563),(8,t64564),(9,t64565)])
theorem t34561_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,3,5,0,0,2] [] [] t34561 = true := by
  dsimp only [t34561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64560_ok,t64561_ok,t64562_ok,t64563_ok,t64564_ok,t64565_ok]
  decide +kernel
def t34560 : CertTree := (.advance 3 5 t64559)
theorem t34560_ok : checkTreeNode 12 85 9 [1,0,0,5,4,0,3,0,7,6,2] [] [] t34560 = true := by
  dsimp only [t34560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64559_ok]
  decide +kernel
def t34559 : CertTree := (.advance 3 5 t64558)
theorem t34559_ok : checkTreeNode 12 85 9 [1,7,0,5,4,0,3,0,6,0,2] [] [] t34559 = true := by
  dsimp only [t34559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64558_ok]
  decide +kernel
def t34558 : CertTree := (.advance 3 5 t64557)
theorem t34558_ok : checkTreeNode 12 85 9 [1,6,0,5,4,0,3,0,0,8,2] [] [] t34558 = true := by
  dsimp only [t34558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64557_ok]
  decide +kernel
def t34557 : CertTree := (.advance 3 5 t64556)
theorem t34557_ok : checkTreeNode 12 85 9 [1,6,0,5,4,0,3,0,8,0,2] [] [] t34557 = true := by
  dsimp only [t34557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64556_ok]
  decide +kernel
def t34556 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t34556_ok : checkTreeNode 12 85 9 [1,6,0,5,4,0,3,8,0,0,2] [] [] t34556 = true := by
  decide +kernel
def t34555 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t34555_ok : checkTreeNode 12 85 9 [1,6,0,5,4,8,3,0,0,0,2] [] [] t34555 = true := by
  decide +kernel
def t34554 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t34554_ok : checkTreeNode 12 85 9 [1,6,8,5,4,0,3,0,0,0,2] [] [] t34554 = true := by
  decide +kernel
def t34553 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t34553_ok : checkTreeNode 12 85 9 [1,6,0,5,4,0,3,0,0,0,2] [8] [] t34553 = true := by
  decide +kernel
def t34552 : CertTree := (.branch false t64551 [(1,t64552),(3,t64553),(5,t64554),(7,t64555)])
theorem t34552_ok : checkTreeNode 12 85 9 [1,0,5,0,4,0,3,0,7,6,2] [] [] t34552 = true := by
  dsimp only [t34552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64551_ok,t64552_ok,t64553_ok,t64554_ok,t64555_ok]
  decide +kernel
def t34551 : CertTree := (.branch false t64546 [(1,t64547),(3,t64548),(5,t64549),(8,t64550)])
theorem t34551_ok : checkTreeNode 12 85 9 [1,0,5,0,4,0,3,7,0,6,2] [] [] t34551 = true := by
  dsimp only [t34551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64546_ok,t64547_ok,t64548_ok,t64549_ok,t64550_ok]
  decide +kernel
def t34550 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t34550_ok : checkTreeNode 12 85 9 [1,0,5,0,4,0,3,8,6,7,2] [] [] t34550 = true := by
  decide +kernel
def t34549 : CertTree := (.conflictDup 4 7 8 11)
theorem t34549_ok : checkTreeNode 12 85 9 [1,0,5,0,4,8,3,0,6,7,2] [] [] t34549 = true := by
  decide +kernel
def t34548 : CertTree := (.conflictDup 2 4 8 10)
theorem t34548_ok : checkTreeNode 12 85 9 [1,0,5,8,4,0,3,0,6,7,2] [] [] t34548 = true := by
  decide +kernel
def t34547 : CertTree := (.conflictDup 0 2 9 11)
theorem t34547_ok : checkTreeNode 12 85 9 [1,8,5,0,4,0,3,0,6,7,2] [] [] t34547 = true := by
  decide +kernel
def t34546 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t34546_ok : checkTreeNode 12 85 9 [1,0,5,0,4,0,3,0,6,7,2] [8] [] t34546 = true := by
  decide +kernel
def t34545 : CertTree := (.branch false t64541 [(3,t64542),(5,t64543),(7,t64544),(9,t64545)])
theorem t34545_ok : checkTreeNode 12 85 9 [1,7,5,0,4,0,3,0,6,0,2] [] [] t34545 = true := by
  dsimp only [t34545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64541_ok,t64542_ok,t64543_ok,t64544_ok,t64545_ok]
  decide +kernel
def t34544 : CertTree := (.advance 6 8 t64540)
theorem t34544_ok : checkTreeNode 12 85 9 [1,7,5,0,4,0,3,6,0,0,2] [] [] t34544 = true := by
  dsimp only [t34544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64540_ok]
  decide +kernel
def t34543 : CertTree := (.branch false t64535 [(3,t64536),(5,t64537),(7,t64538),(8,t64539)])
theorem t34543_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,3,0,0,8,2] [] [] t34543 = true := by
  dsimp only [t34543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64535_ok,t64536_ok,t64537_ok,t64538_ok,t64539_ok]
  decide +kernel
def t34542 : CertTree := (.branch false t64530 [(3,t64531),(5,t64532),(7,t64533),(9,t64534)])
theorem t34542_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,3,0,8,0,2] [] [] t34542 = true := by
  dsimp only [t34542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64530_ok,t64531_ok,t64532_ok,t64533_ok,t64534_ok]
  decide +kernel
def t34541 : CertTree := (.conflictDup 1 3 6 8)
theorem t34541_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,3,8,0,0,2] [] [] t34541 = true := by
  decide +kernel
def t34540 : CertTree := (.conflictDup 1 3 5 7)
theorem t34540_ok : checkTreeNode 12 85 9 [1,6,5,0,4,8,3,0,0,0,2] [] [] t34540 = true := by
  decide +kernel
def t34539 : CertTree := (.conflictDup 0 3 3 5)
theorem t34539_ok : checkTreeNode 12 85 9 [1,6,5,8,4,0,3,0,0,0,2] [] [] t34539 = true := by
  decide +kernel
def t34538 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t34538_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,3,0,0,0,2] [8] [] t34538 = true := by
  decide +kernel
def t17486 : CertTree := (.advance 6 8 t34562)
theorem t17486_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,3,5,0,7,2] [] [] t17486 = true := by
  dsimp only [t17486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34562_ok]
  decide +kernel
def t17485 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t17485_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,3,5,7,0,2] [] [] t17485 = true := by
  decide +kernel
def t17484 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t17484_ok : checkTreeNode 12 85 8 [1,0,6,0,4,7,3,5,0,0,2] [] [] t17484 = true := by
  decide +kernel
def t17483 : CertTree := (.dual 10002 [(531,p 0x175cb4a05a4e4c8314398818c3162882),(439,p 0x175cb4a04a4e447314398818c3162882),(151,p 0x5d729281a318a18c40a1082),(19,p 0x5d725281a318a18c40a1082),(15,p 0x5d525281a318a18c40a1082),(19,p 0x1729291a318a18c40a1082),(351,p 0x2e525218c60a1082),(215,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t17483_ok : checkTreeNode 12 85 8 [1,0,6,7,4,0,3,5,0,0,2] [] [] t17483 = true := by
  decide +kernel
def t17482 : CertTree := (.conflictDup 0 2 6 8)
theorem t17482_ok : checkTreeNode 12 85 8 [1,7,6,0,4,0,3,5,0,0,2] [] [] t17482 = true := by
  decide +kernel
def t17481 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t17481_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,3,5,0,0,2] [7] [] t17481 = true := by
  decide +kernel
def t17480 : CertTree := (.advance 6 8 t34561)
theorem t17480_ok : checkTreeNode 12 85 8 [1,6,0,0,4,0,3,5,0,0,2] [] [] t17480 = true := by
  dsimp only [t17480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34561_ok]
  decide +kernel
def t17479 : CertTree := (.advance 9 11 t34560)
theorem t17479_ok : checkTreeNode 12 85 8 [1,0,0,5,4,0,3,0,7,6,2] [] [] t17479 = true := by
  dsimp only [t17479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34560_ok]
  decide +kernel
def t17478 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t17478_ok : checkTreeNode 12 85 8 [1,0,0,5,4,0,3,7,0,6,2] [] [] t17478 = true := by
  decide +kernel
def t17477 : CertTree := (.dual 10005 [(417,p 0xbae5a0e2d0616828841079a3082),(277,p 0x1744841c48e1882),(278,p 0x5c842038a1082),(2084,p 0x4c842038a1082),(1111,p 0x18c6)] [])
theorem t17477_ok : checkTreeNode 12 85 8 [1,0,0,5,4,7,3,0,0,6,2] [] [] t17477 = true := by
  decide +kernel
def t17476 : CertTree := (.dual 10001 [(156,p 0xbae5a0e44831439881cc3162882),(313,p 0xbae5a0e44731439881cc3162882),(312,p 0xbae520e447314398818c3162882),(157,p 0xbae520e447314318818c3162882),(156,p 0xbae4a0e447314318818c3162882),(156,p 0xbae420e3c7314318818c3162882)] [])
theorem t17476_ok : checkTreeNode 12 85 8 [1,0,7,5,4,0,3,0,0,6,2] [] [] t17476 = true := by
  decide +kernel
def t17475 : CertTree := (.conflictDup 0 2 9 11)
theorem t17475_ok : checkTreeNode 12 85 8 [1,7,0,5,4,0,3,0,0,6,2] [] [] t17475 = true := by
  decide +kernel
def t17474 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t17474_ok : checkTreeNode 12 85 8 [1,0,0,5,4,0,3,0,0,6,2] [7] [] t17474 = true := by
  decide +kernel
def t17473 : CertTree := (.conflictDup 3 5 9 11)
theorem t17473_ok : checkTreeNode 12 85 8 [1,0,0,5,4,0,3,0,6,7,2] [] [] t17473 = true := by
  decide +kernel
def t17472 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c99062873106962882)] [])
theorem t17472_ok : checkTreeNode 12 85 8 [1,0,0,5,4,0,3,7,6,0,2] [] [] t17472 = true := by
  decide +kernel
def t17471 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t17471_ok : checkTreeNode 12 85 8 [1,0,0,5,4,7,3,0,6,0,2] [] [] t17471 = true := by
  decide +kernel
def t17470 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t17470_ok : checkTreeNode 12 85 8 [1,0,7,5,4,0,3,0,6,0,2] [] [] t17470 = true := by
  decide +kernel
def t17469 : CertTree := (.advance 0 2 t34559)
theorem t17469_ok : checkTreeNode 12 85 8 [1,7,0,5,4,0,3,0,6,0,2] [] [] t17469 = true := by
  dsimp only [t17469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34559_ok]
  decide +kernel
def t17468 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t17468_ok : checkTreeNode 12 85 8 [1,0,0,5,4,0,3,0,6,0,2] [7] [] t17468 = true := by
  decide +kernel
def t17467 : CertTree := (.branch false t34553 [(2,t34554),(5,t34555),(7,t34556),(8,t34557),(9,t34558)])
theorem t17467_ok : checkTreeNode 12 85 8 [1,6,0,5,4,0,3,0,0,0,2] [] [] t17467 = true := by
  dsimp only [t17467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34553_ok,t34554_ok,t34555_ok,t34556_ok,t34557_ok,t34558_ok]
  decide +kernel
def t17466 : CertTree := (.advance 9 11 t34552)
theorem t17466_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,3,0,7,6,2] [] [] t17466 = true := by
  dsimp only [t17466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34552_ok]
  decide +kernel
def t17465 : CertTree := (.advance 9 11 t34551)
theorem t17465_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,3,7,0,6,2] [] [] t17465 = true := by
  dsimp only [t17465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34551_ok]
  decide +kernel
def t17464 : CertTree := (.dual 10000 [(245,p 0xbae5a0e2d0616829120831e3882),(147,p 0xbae5a0e2d0612828f1c83162882),(588,p 0x5d1210710830b10830e1882),(295,p 0x2e890838b10830e1882),(588,p 0x2e890838910830e1882)] [])
theorem t17464_ok : checkTreeNode 12 85 8 [1,0,5,0,4,7,3,0,0,6,2] [] [] t17464 = true := by
  decide +kernel
def t17463 : CertTree := (.dual 10001 [(156,p 0xbae5a0e44831439881cc3162882),(313,p 0xbae5a0e44731439881cc3162882),(312,p 0xbae520e447314398818c3162882),(157,p 0xbae520e447314318818c3162882),(156,p 0xbae4a0e447314318818c3162882),(156,p 0xbae420e3c7314318818c3162882)] [])
theorem t17463_ok : checkTreeNode 12 85 8 [1,0,5,7,4,0,3,0,0,6,2] [] [] t17463 = true := by
  decide +kernel
def t17462 : CertTree := (.conflictDup 0 2 9 11)
theorem t17462_ok : checkTreeNode 12 85 8 [1,7,5,0,4,0,3,0,0,6,2] [] [] t17462 = true := by
  decide +kernel
def t17461 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t17461_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,3,0,0,6,2] [7] [] t17461 = true := by
  decide +kernel
def t17460 : CertTree := (.branch false t34546 [(1,t34547),(3,t34548),(5,t34549),(7,t34550)])
theorem t17460_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,3,0,6,7,2] [] [] t17460 = true := by
  dsimp only [t17460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34546_ok,t34547_ok,t34548_ok,t34549_ok,t34550_ok]
  decide +kernel
def t17459 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t17459_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,3,7,6,0,2] [] [] t17459 = true := by
  decide +kernel
def t17458 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t17458_ok : checkTreeNode 12 85 8 [1,0,5,0,4,7,3,0,6,0,2] [] [] t17458 = true := by
  decide +kernel
def t17457 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t17457_ok : checkTreeNode 12 85 8 [1,0,5,7,4,0,3,0,6,0,2] [] [] t17457 = true := by
  decide +kernel
def t17456 : CertTree := (.advance 0 2 t34545)
theorem t17456_ok : checkTreeNode 12 85 8 [1,7,5,0,4,0,3,0,6,0,2] [] [] t17456 = true := by
  dsimp only [t17456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34545_ok]
  decide +kernel
def t17455 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t17455_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,3,0,6,0,2] [7] [] t17455 = true := by
  decide +kernel
def t17454 : CertTree := (.conflictDup 6 8 9 11)
theorem t17454_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,3,6,0,7,2] [] [] t17454 = true := by
  decide +kernel
def t17453 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t17453_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,3,6,7,0,2] [] [] t17453 = true := by
  decide +kernel
def t17452 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t17452_ok : checkTreeNode 12 85 8 [1,0,5,0,4,7,3,6,0,0,2] [] [] t17452 = true := by
  decide +kernel
def t17451 : CertTree := (.dual 10002 [(531,p 0x175cb4a05a4e4c8314398818c3162882),(439,p 0x175cb4a04a4e447314398818c3162882),(151,p 0x5d729281a318a18c40a1082),(19,p 0x5d725281a318a18c40a1082),(15,p 0x5d525281a318a18c40a1082),(19,p 0x1729291a318a18c40a1082),(351,p 0x2e525218c60a1082),(215,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t17451_ok : checkTreeNode 12 85 8 [1,0,5,7,4,0,3,6,0,0,2] [] [] t17451 = true := by
  decide +kernel
def t17450 : CertTree := (.advance 0 2 t34544)
theorem t17450_ok : checkTreeNode 12 85 8 [1,7,5,0,4,0,3,6,0,0,2] [] [] t17450 = true := by
  dsimp only [t17450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34544_ok]
  decide +kernel
def t17449 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t17449_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,3,6,0,0,2] [7] [] t17449 = true := by
  decide +kernel
def t17448 : CertTree := (.branch false t34538 [(3,t34539),(5,t34540),(7,t34541),(8,t34542),(9,t34543)])
theorem t17448_ok : checkTreeNode 12 85 8 [1,6,5,0,4,0,3,0,0,0,2] [] [] t17448 = true := by
  dsimp only [t17448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34538_ok,t34539_ok,t34540_ok,t34541_ok,t34542_ok,t34543_ok]
  decide +kernel
def t8150 : CertTree := (.conflictDup 6 8 9 11)
theorem t8150_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,3,5,0,6,2] [] [] t8150 = true := by
  decide +kernel
def t8149 : CertTree := (.dual 10002 [(93,p 0x2e5a922d4816a39324c51e6962882),(561,p 0x2e5a922d4816a39320c51e6962882),(94,p 0x2e5a922d4816a39320c51e5962882),(327,p 0xb96a48f1cc51638e1882),(514,p 0xb96a48d18c51638e1882),(93,p 0xb96a48d18c51638a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t8149_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,3,5,6,0,2] [] [] t8149 = true := by
  decide +kernel
def t8148 : CertTree := (.dual 9998 [(294,p 0x2eb96940b49c524c29252279a3082),(294,p 0x2eb96940a49c4a4c25251e69a3082),(588,p 0x5d725281a38e1882),(883,p 0x5c94a438a1082),(882,p 0x5294)] [])
theorem t8148_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,3,5,0,0,2] [] [] t8148 = true := by
  decide +kernel
def t8147 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c99062873106962882)] [])
theorem t8147_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,3,5,0,0,2] [] [] t8147 = true := by
  decide +kernel
def t8146 : CertTree := (.branch false t17481 [(1,t17482),(3,t17483),(5,t17484),(8,t17485),(9,t17486)])
theorem t8146_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,3,5,0,0,2] [] [] t8146 = true := by
  dsimp only [t8146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17481_ok,t17482_ok,t17483_ok,t17484_ok,t17485_ok,t17486_ok]
  decide +kernel
def t8145 : CertTree := (.advance 0 2 t17480)
theorem t8145_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,3,5,0,0,2] [] [] t8145 = true := by
  dsimp only [t8145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17480_ok]
  decide +kernel
def t8144 : CertTree := (.dual 48 [(2,p 0x5d72d2816939320c51e6962882),(1,p 0x5d72d281293911cc51a5922082),(2,p 0x2eb9694111cc51a4922082),(3,p 0xb96948f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t8144_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,3,5,0,0,2] [6] [] t8144 = true := by
  decide +kernel
def t8143 : CertTree := (.branch false t17474 [(1,t17475),(2,t17476),(5,t17477),(7,t17478),(8,t17479)])
theorem t8143_ok : checkTreeNode 12 85 7 [1,0,0,5,4,0,3,0,0,6,2] [] [] t8143 = true := by
  dsimp only [t8143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17474_ok,t17475_ok,t17476_ok,t17477_ok,t17478_ok,t17479_ok]
  decide +kernel
def t8142 : CertTree := (.branch false t17468 [(1,t17469),(2,t17470),(5,t17471),(7,t17472),(9,t17473)])
theorem t8142_ok : checkTreeNode 12 85 7 [1,0,0,5,4,0,3,0,6,0,2] [] [] t8142 = true := by
  dsimp only [t8142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17468_ok,t17469_ok,t17470_ok,t17471_ok,t17472_ok,t17473_ok]
  decide +kernel
def t8141 : CertTree := (.conflictDup 3 5 6 8)
theorem t8141_ok : checkTreeNode 12 85 7 [1,0,0,5,4,0,3,6,0,0,2] [] [] t8141 = true := by
  decide +kernel
def t8140 : CertTree := (.conflictDup 3 5 5 7)
theorem t8140_ok : checkTreeNode 12 85 7 [1,0,0,5,4,6,3,0,0,0,2] [] [] t8140 = true := by
  decide +kernel
def t8139 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e4c831439881cc3162882),(430,p 0x2ebae5a0e4c8314398818c3162882),(117,p 0x2ebae5a0e448314398818c3162882),(78,p 0xbaeb9683911cc5122082),(860,p 0xbae890838f18c50e1882),(195,p 0x2e9a2420e1cc60e1882),(234,p 0x5294)] [])
theorem t8139_ok : checkTreeNode 12 85 7 [1,0,6,5,4,0,3,0,0,0,2] [] [] t8139 = true := by
  decide +kernel
def t8138 : CertTree := (.advance 0 2 t17467)
theorem t8138_ok : checkTreeNode 12 85 7 [1,6,0,5,4,0,3,0,0,0,2] [] [] t8138 = true := by
  dsimp only [t8138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17467_ok]
  decide +kernel
def t8137 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873106962882),(1,p 0x5d75c941c88e62863105922082),(2,p 0x5d75c841c88e62863104922082),(3,p 0x2eba2420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t8137_ok : checkTreeNode 12 85 7 [1,0,0,5,4,0,3,0,0,0,2] [6] [] t8137 = true := by
  decide +kernel
def t8136 : CertTree := (.branch false t17461 [(1,t17462),(3,t17463),(5,t17464),(7,t17465),(8,t17466)])
theorem t8136_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,3,0,0,6,2] [] [] t8136 = true := by
  dsimp only [t8136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17461_ok,t17462_ok,t17463_ok,t17464_ok,t17465_ok,t17466_ok]
  decide +kernel
def t8135 : CertTree := (.branch false t17455 [(1,t17456),(3,t17457),(5,t17458),(7,t17459),(9,t17460)])
theorem t8135_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,3,0,6,0,2] [] [] t8135 = true := by
  dsimp only [t8135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17455_ok,t17456_ok,t17457_ok,t17458_ok,t17459_ok,t17460_ok]
  decide +kernel
def t8134 : CertTree := (.branch false t17449 [(1,t17450),(3,t17451),(5,t17452),(8,t17453),(9,t17454)])
theorem t8134_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,3,6,0,0,2] [] [] t8134 = true := by
  dsimp only [t8134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17449_ok,t17450_ok,t17451_ok,t17452_ok,t17453_ok,t17454_ok]
  decide +kernel
def t8133 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t8133_ok : checkTreeNode 12 85 7 [1,0,5,0,4,6,3,0,0,0,2] [] [] t8133 = true := by
  decide +kernel
def t8132 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e4c831439881cc3162882),(430,p 0x2ebae5a0e4c8314398818c3162882),(117,p 0x2ebae5a0e448314398818c3162882),(78,p 0xbaeb9683911cc5122082),(860,p 0xbae890838f18c50e1882),(195,p 0x2e9a2420e1cc60e1882),(234,p 0x5294)] [])
theorem t8132_ok : checkTreeNode 12 85 7 [1,0,5,6,4,0,3,0,0,0,2] [] [] t8132 = true := by
  decide +kernel
def t8131 : CertTree := (.advance 0 2 t17448)
theorem t8131_ok : checkTreeNode 12 85 7 [1,6,5,0,4,0,3,0,0,0,2] [] [] t8131 = true := by
  dsimp only [t8131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17448_ok]
  decide +kernel
def t8130 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t8130_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,3,0,0,0,2] [6] [] t8130 = true := by
  decide +kernel
def t3089 : CertTree := (.branch false t8144 [(1,t8145),(2,t8146),(3,t8147),(5,t8148),(8,t8149),(9,t8150)])
theorem t3089_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,3,5,0,0,2] [] [] t3089 = true := by
  dsimp only [t3089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8144_ok,t8145_ok,t8146_ok,t8147_ok,t8148_ok,t8149_ok,t8150_ok]
  decide +kernel
def t3088 : CertTree := (.dual 9998 [(185,p 0x5d75cb41c5a0c2d052e8a24082),(185,p 0x5d75cb41c5a0c2d052279e3882),(1297,p 0x175d121071638e1882)] [])
theorem t3088_ok : checkTreeNode 12 85 6 [1,0,0,0,4,5,3,0,0,0,2] [] [] t3088 = true := by
  decide +kernel
def t3087 : CertTree := (.branch false t8137 [(1,t8138),(2,t8139),(5,t8140),(7,t8141),(8,t8142),(9,t8143)])
theorem t3087_ok : checkTreeNode 12 85 6 [1,0,0,5,4,0,3,0,0,0,2] [] [] t3087 = true := by
  dsimp only [t3087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8137_ok,t8138_ok,t8139_ok,t8140_ok,t8141_ok,t8142_ok,t8143_ok]
  decide +kernel
def t3086 : CertTree := (.branch false t8130 [(1,t8131),(3,t8132),(5,t8133),(7,t8134),(8,t8135),(9,t8136)])
theorem t3086_ok : checkTreeNode 12 85 6 [1,0,5,0,4,0,3,0,0,0,2] [] [] t3086 = true := by
  dsimp only [t3086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8130_ok,t8131_ok,t8132_ok,t8133_ok,t8134_ok,t8135_ok,t8136_ok]
  decide +kernel
end Pure12L85
