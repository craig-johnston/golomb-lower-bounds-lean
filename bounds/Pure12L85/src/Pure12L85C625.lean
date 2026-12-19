import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t107411 : CertTree := (.conflictDup 4 7 7 10)
theorem t107411_ok : checkTreeNode 12 85 11 [2,1,0,0,4,8,10,7,6,9,5] [] [] t107411 = true := by
  decide +kernel
def t107410 : CertTree := (.conflictDup 3 5 9 11)
theorem t107410_ok : checkTreeNode 12 85 11 [2,1,0,10,4,8,0,7,6,9,5] [] [] t107410 = true := by
  decide +kernel
def t107409 : CertTree := (.conflictDup 0 3 7 9)
theorem t107409_ok : checkTreeNode 12 85 11 [2,1,10,0,4,8,0,7,6,9,5] [] [] t107409 = true := by
  decide +kernel
def t107408 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107408_ok : checkTreeNode 12 85 11 [2,1,0,0,4,8,0,7,6,9,5] [10] [] t107408 = true := by
  decide +kernel
def t107407 : CertTree := (.conflictDup 6 8 8 11)
theorem t107407_ok : checkTreeNode 12 85 11 [2,1,0,0,4,7,10,9,6,8,5] [] [] t107407 = true := by
  decide +kernel
def t107406 : CertTree := (.conflictDup 3 5 8 10)
theorem t107406_ok : checkTreeNode 12 85 11 [2,1,0,10,4,7,0,9,6,8,5] [] [] t107406 = true := by
  decide +kernel
def t107405 : CertTree := (.conflictDup 0 3 9 11)
theorem t107405_ok : checkTreeNode 12 85 11 [2,1,10,0,4,7,0,9,6,8,5] [] [] t107405 = true := by
  decide +kernel
def t107404 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107404_ok : checkTreeNode 12 85 11 [2,1,0,0,4,7,0,9,6,8,5] [10] [] t107404 = true := by
  decide +kernel
def t69375 : CertTree := (.dual 9 [(1,p 0x992628d2c518828c2)] [])
theorem t69375_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,9,8,6,7,5] [] [] t69375 = true := by
  decide +kernel
def t69374 : CertTree := (.conflictDup 4 6 8 10)
theorem t69374_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,0,8,6,7,5] [] [] t69374 = true := by
  decide +kernel
def t69373 : CertTree := (.conflictDup 3 5 8 10)
theorem t69373_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,0,8,6,7,5] [] [] t69373 = true := by
  decide +kernel
def t69372 : CertTree := (.conflictDup 0 3 9 11)
theorem t69372_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,0,8,6,7,5] [] [] t69372 = true := by
  decide +kernel
def t69371 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t69371_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,0,8,6,7,5] [9] [] t69371 = true := by
  decide +kernel
def t69370 : CertTree := (.dual 9 [(1,p 0x992628d2c518828c2)] [])
theorem t69370_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,8,9,6,7,5] [] [] t69370 = true := by
  decide +kernel
def t69369 : CertTree := (.conflictDup 4 6 8 10)
theorem t69369_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,8,0,6,7,5] [] [] t69369 = true := by
  decide +kernel
def t69368 : CertTree := (.conflictDup 3 5 8 10)
theorem t69368_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,8,0,6,7,5] [] [] t69368 = true := by
  decide +kernel
def t69367 : CertTree := (.conflictDup 0 3 9 11)
theorem t69367_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,8,0,6,7,5] [] [] t69367 = true := by
  decide +kernel
def t69366 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69366_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,8,0,6,7,5] [9] [] t69366 = true := by
  decide +kernel
def t69365 : CertTree := (.branch false t107408 [(2,t107409),(3,t107410),(6,t107411)])
theorem t69365_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,0,7,6,9,5] [] [] t69365 = true := by
  dsimp only [t69365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107408_ok,t107409_ok,t107410_ok,t107411_ok]
  decide +kernel
def t69364 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t69364_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,9,7,6,0,5] [] [] t69364 = true := by
  decide +kernel
def t69363 : CertTree := (.conflictDup 3 5 7 9)
theorem t69363_ok : checkTreeNode 12 85 10 [2,1,0,9,4,8,0,7,6,0,5] [] [] t69363 = true := by
  decide +kernel
def t69362 : CertTree := (.conflictDup 0 3 4 6)
theorem t69362_ok : checkTreeNode 12 85 10 [2,1,9,0,4,8,0,7,6,0,5] [] [] t69362 = true := by
  decide +kernel
def t69361 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t69361_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,0,7,6,0,5] [9] [] t69361 = true := by
  decide +kernel
def t69360 : CertTree := (.dual 9 [(1,p 0x992628d2c518828c2)] [])
theorem t69360_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,7,9,6,8,5] [] [] t69360 = true := by
  decide +kernel
def t69359 : CertTree := (.conflictDup 4 6 9 11)
theorem t69359_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,7,0,6,8,5] [] [] t69359 = true := by
  decide +kernel
def t69358 : CertTree := (.conflictDup 3 5 9 11)
theorem t69358_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,7,0,6,8,5] [] [] t69358 = true := by
  decide +kernel
def t69357 : CertTree := (.dual 9999 [(588,p 0x2a4a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] [])
theorem t69357_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,7,0,6,8,5] [] [] t69357 = true := by
  decide +kernel
def t69356 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69356_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,7,0,6,8,5] [9] [] t69356 = true := by
  decide +kernel
def t69355 : CertTree := (.branch false t107404 [(2,t107405),(3,t107406),(6,t107407)])
theorem t69355_ok : checkTreeNode 12 85 10 [2,1,0,0,4,7,0,9,6,8,5] [] [] t69355 = true := by
  dsimp only [t69355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107404_ok,t107405_ok,t107406_ok,t107407_ok]
  decide +kernel
def t69354 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t69354_ok : checkTreeNode 12 85 10 [2,1,0,0,4,7,9,0,6,8,5] [] [] t69354 = true := by
  decide +kernel
def t69353 : CertTree := (.conflictDup 3 5 9 11)
theorem t69353_ok : checkTreeNode 12 85 10 [2,1,0,9,4,7,0,0,6,8,5] [] [] t69353 = true := by
  decide +kernel
def t69352 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t69352_ok : checkTreeNode 12 85 10 [2,1,9,0,4,7,0,0,6,8,5] [] [] t69352 = true := by
  decide +kernel
def t69351 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t69351_ok : checkTreeNode 12 85 10 [2,1,0,0,4,7,0,0,6,8,5] [9] [] t69351 = true := by
  decide +kernel
def t69350 : CertTree := (.conflictDup 7 9 9 11)
theorem t69350_ok : checkTreeNode 12 85 10 [2,1,0,0,4,7,0,8,6,9,5] [] [] t69350 = true := by
  decide +kernel
def t69349 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t69349_ok : checkTreeNode 12 85 10 [2,1,0,0,4,7,9,8,6,0,5] [] [] t69349 = true := by
  decide +kernel
def t69348 : CertTree := (.dual 9997 [(833,p 0xb96a48b520a92730939439c834618830c2),(834,p 0xb52839ce)] [])
theorem t69348_ok : checkTreeNode 12 85 10 [2,1,0,9,4,7,0,8,6,0,5] [] [] t69348 = true := by
  decide +kernel
def t69347 : CertTree := (.dual 11 [(1,p 0xb96a48b520992730839468c41852082902),(1,p 0xb94a48739c2108),(2,p 0xa52839ce)] [])
theorem t69347_ok : checkTreeNode 12 85 10 [2,1,9,0,4,7,0,8,6,0,5] [] [] t69347 = true := by
  decide +kernel
def t69346 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t69346_ok : checkTreeNode 12 85 10 [2,1,0,0,4,7,0,8,6,0,5] [9] [] t69346 = true := by
  decide +kernel
def t37155 : CertTree := (.branch false t69371 [(2,t69372),(3,t69373),(5,t69374),(6,t69375)])
theorem t37155_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,8,6,7,5] [] [] t37155 = true := by
  dsimp only [t37155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69371_ok,t69372_ok,t69373_ok,t69374_ok,t69375_ok]
  decide +kernel
def t37154 : CertTree := (.branch false t69366 [(2,t69367),(3,t69368),(5,t69369),(7,t69370)])
theorem t37154_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,8,0,6,7,5] [] [] t37154 = true := by
  dsimp only [t37154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69366_ok,t69367_ok,t69368_ok,t69369_ok,t69370_ok]
  decide +kernel
def t37153 : CertTree := (.conflictDup 4 6 9 11)
theorem t37153_ok : checkTreeNode 12 85 9 [2,1,0,0,4,8,0,0,6,7,5] [] [] t37153 = true := by
  decide +kernel
def t37152 : CertTree := (.conflictDup 3 5 9 11)
theorem t37152_ok : checkTreeNode 12 85 9 [2,1,0,8,4,0,0,0,6,7,5] [] [] t37152 = true := by
  decide +kernel
def t37151 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t37151_ok : checkTreeNode 12 85 9 [2,1,8,0,4,0,0,0,6,7,5] [] [] t37151 = true := by
  decide +kernel
def t37150 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t37150_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,0,6,7,5] [8] [] t37150 = true := by
  decide +kernel
def t37149 : CertTree := (.conflictDup 7 9 9 11)
theorem t37149_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,7,6,8,5] [] [] t37149 = true := by
  decide +kernel
def t37148 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t37148_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,8,7,6,0,5] [] [] t37148 = true := by
  decide +kernel
def t37147 : CertTree := (.branch false t69361 [(2,t69362),(3,t69363),(6,t69364),(9,t69365)])
theorem t37147_ok : checkTreeNode 12 85 9 [2,1,0,0,4,8,0,7,6,0,5] [] [] t37147 = true := by
  dsimp only [t37147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69361_ok,t69362_ok,t69363_ok,t69364_ok,t69365_ok]
  decide +kernel
def t37146 : CertTree := (.dual 84 [(3,p 0x172d4916a4174c9314418834618830c2),(3,p 0x172d4916a4174c8314398834518828c2),(2,p 0x172d4916a41344731431882c518828c2)] [])
theorem t37146_ok : checkTreeNode 12 85 9 [2,1,0,8,4,0,0,7,6,0,5] [] [] t37146 = true := by
  decide +kernel
def t37145 : CertTree := (.dual 9 [(1,p 0x172d4916a41344731468a41852082902),(3,p 0x294a1e318c)] [])
theorem t37145_ok : checkTreeNode 12 85 9 [2,1,8,0,4,0,0,7,6,0,5] [] [] t37145 = true := by
  decide +kernel
def t37144 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t37144_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,7,6,0,5] [8] [] t37144 = true := by
  decide +kernel
def t37143 : CertTree := (.branch false t69356 [(2,t69357),(3,t69358),(5,t69359),(7,t69360)])
theorem t37143_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,7,0,6,8,5] [] [] t37143 = true := by
  dsimp only [t37143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69356_ok,t69357_ok,t69358_ok,t69359_ok,t69360_ok]
  decide +kernel
def t37142 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t37142_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,7,8,6,0,5] [] [] t37142 = true := by
  decide +kernel
def t37141 : CertTree := (.dual 10003 [(667,p 0x172d492e5a0e250612828f34618830c2),(666,p 0x5cb524990838b1c318818c2)] [])
theorem t37141_ok : checkTreeNode 12 85 9 [2,1,0,0,4,8,7,0,6,0,5] [] [] t37141 = true := by
  decide +kernel
def t37140 : CertTree := (.dual 10003 [(769,p 0x172d492e5a0e4c8314398834518828c2),(257,p 0x172d492a4a0e44731439882c518828c2),(512,p 0xa528318c)] [])
theorem t37140_ok : checkTreeNode 12 85 9 [2,1,0,8,4,0,7,0,6,0,5] [] [] t37140 = true := by
  decide +kernel
def t37139 : CertTree := (.dual 8 [(1,p 0x172d492a4a0e44731458a41852082902),(2,p 0x14a508420318c),(1,p 0xa528318c)] [])
theorem t37139_ok : checkTreeNode 12 85 9 [2,1,8,0,4,0,7,0,6,0,5] [] [] t37139 = true := by
  decide +kernel
def t37138 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t37138_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,7,0,6,0,5] [8] [] t37138 = true := by
  decide +kernel
def t37137 : CertTree := (.branch false t69351 [(2,t69352),(3,t69353),(6,t69354),(7,t69355)])
theorem t37137_ok : checkTreeNode 12 85 9 [2,1,0,0,4,7,0,0,6,8,5] [] [] t37137 = true := by
  dsimp only [t37137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69351_ok,t69352_ok,t69353_ok,t69354_ok,t69355_ok]
  decide +kernel
def t37136 : CertTree := (.branch false t69346 [(2,t69347),(3,t69348),(6,t69349),(9,t69350)])
theorem t37136_ok : checkTreeNode 12 85 9 [2,1,0,0,4,7,0,8,6,0,5] [] [] t37136 = true := by
  dsimp only [t37136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69346_ok,t69347_ok,t69348_ok,t69349_ok,t69350_ok]
  decide +kernel
def t37135 : CertTree := (.dual 10003 [(115,p 0x172d492e5a0e2d061682933c718838c2),(345,p 0x172d492e5a0e29061282913c718838c2),(1034,p 0x5cb524990838b1c318818c2)] [])
theorem t37135_ok : checkTreeNode 12 85 9 [2,1,0,0,4,7,8,0,6,0,5] [] [] t37135 = true := by
  decide +kernel
def t37134 : CertTree := (.dual 10005 [(312,p 0x172d492eb92730839439c834618830c2),(313,p 0x172d492eb92730839439c834518828c2),(313,p 0x172d492ea92730839439c834518828c2)] [])
theorem t37134_ok : checkTreeNode 12 85 9 [2,1,0,8,4,7,0,0,6,0,5] [] [] t37134 = true := by
  decide +kernel
def t37133 : CertTree := (.conflictDup 0 3 4 6)
theorem t37133_ok : checkTreeNode 12 85 9 [2,1,8,0,4,7,0,0,6,0,5] [] [] t37133 = true := by
  decide +kernel
def t37132 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t37132_ok : checkTreeNode 12 85 9 [2,1,0,0,4,7,0,0,6,0,5] [8] [] t37132 = true := by
  decide +kernel
def t18699 : CertTree := (.branch false t37150 [(2,t37151),(3,t37152),(5,t37153),(6,t37154),(7,t37155)])
theorem t18699_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,0,0,6,7,5] [] [] t18699 = true := by
  dsimp only [t18699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37150_ok,t37151_ok,t37152_ok,t37153_ok,t37154_ok,t37155_ok]
  decide +kernel
def t18698 : CertTree := (.branch false t37144 [(2,t37145),(3,t37146),(5,t37147),(6,t37148),(9,t37149)])
theorem t18698_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,0,7,6,0,5] [] [] t18698 = true := by
  dsimp only [t18698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37144_ok,t37145_ok,t37146_ok,t37147_ok,t37148_ok,t37149_ok]
  decide +kernel
def t18697 : CertTree := (.branch false t37138 [(2,t37139),(3,t37140),(5,t37141),(7,t37142),(9,t37143)])
theorem t18697_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,7,0,6,0,5] [] [] t18697 = true := by
  dsimp only [t18697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37138_ok,t37139_ok,t37140_ok,t37141_ok,t37142_ok,t37143_ok]
  decide +kernel
def t18696 : CertTree := (.branch false t37132 [(2,t37133),(3,t37134),(6,t37135),(7,t37136),(9,t37137)])
theorem t18696_ok : checkTreeNode 12 85 8 [2,1,0,0,4,7,0,0,6,0,5] [] [] t18696 = true := by
  dsimp only [t18696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37132_ok,t37133_ok,t37134_ok,t37135_ok,t37136_ok,t37137_ok]
  decide +kernel
def t18695 : CertTree := (.dual 10003 [(323,p 0x2e5a925d74c9314418834618830c2),(322,p 0x2e5a925d74c8314398834518828c2),(323,p 0x2e5a925d344731439882c518828c2)] [])
theorem t18695_ok : checkTreeNode 12 85 8 [2,1,0,7,4,0,0,0,6,0,5] [] [] t18695 = true := by
  decide +kernel
def t18694 : CertTree := (.dual 10 [(1,p 0x2e5a9255344731468a41852082902),(1,p 0x16a5113c63182108),(3,p 0xa52889e318c)] [])
theorem t18694_ok : checkTreeNode 12 85 8 [2,1,7,0,4,0,0,0,6,0,5] [] [] t18694 = true := by
  decide +kernel
def t18693 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t18693_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,0,0,6,0,5] [7] [] t18693 = true := by
  decide +kernel
def t8698 : CertTree := (.branch false t18693 [(2,t18694),(3,t18695),(5,t18696),(6,t18697),(7,t18698),(9,t18699)])
theorem t8698_ok : checkTreeNode 12 85 7 [2,1,0,0,4,0,0,0,6,0,5] [] [] t8698 = true := by
  dsimp only [t8698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18693_ok,t18694_ok,t18695_ok,t18696_ok,t18697_ok,t18698_ok,t18699_ok]
  decide +kernel
end Pure12L85
