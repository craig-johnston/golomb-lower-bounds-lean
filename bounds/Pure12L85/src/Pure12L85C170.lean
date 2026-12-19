import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t85240 : CertTree := (.conflictDup 1 3 6 8)
theorem t85240_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,3,10,9,7,4] [] [] t85240 = true := by
  decide +kernel
def t85239 : CertTree := (.conflictDup 1 3 5 7)
theorem t85239_ok : checkTreeNode 12 85 11 [1,5,8,0,2,10,3,0,9,7,4] [] [] t85239 = true := by
  decide +kernel
def t85238 : CertTree := (.conflictDup 2 5 8 11)
theorem t85238_ok : checkTreeNode 12 85 11 [1,5,8,10,2,0,3,0,9,7,4] [] [] t85238 = true := by
  decide +kernel
def t85237 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85237_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,3,0,9,7,4] [10] [] t85237 = true := by
  decide +kernel
def t85236 : CertTree := (.dual 9 [(1,p 0x4c931468a41852082902)] [])
theorem t85236_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,3,9,10,7,4] [] [] t85236 = true := by
  decide +kernel
def t85235 : CertTree := (.conflictDup 4 6 6 8)
theorem t85235_ok : checkTreeNode 12 85 11 [1,5,8,0,2,10,3,9,0,7,4] [] [] t85235 = true := by
  decide +kernel
def t85234 : CertTree := (.conflictDup 3 5 6 8)
theorem t85234_ok : checkTreeNode 12 85 11 [1,5,8,10,2,0,3,9,0,7,4] [] [] t85234 = true := by
  decide +kernel
def t85233 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t85233_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,3,9,0,7,4] [10] [] t85233 = true := by
  decide +kernel
def t85232 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t85232_ok : checkTreeNode 12 85 11 [1,5,0,9,2,0,3,10,7,8,4] [] [] t85232 = true := by
  decide +kernel
def t85231 : CertTree := (.conflictDup 4 6 9 11)
theorem t85231_ok : checkTreeNode 12 85 11 [1,5,0,9,2,10,3,0,7,8,4] [] [] t85231 = true := by
  decide +kernel
def t85230 : CertTree := (.conflictDup 2 4 8 11)
theorem t85230_ok : checkTreeNode 12 85 11 [1,5,10,9,2,0,3,0,7,8,4] [] [] t85230 = true := by
  decide +kernel
def t85229 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t85229_ok : checkTreeNode 12 85 11 [1,5,0,9,2,0,3,0,7,8,4] [10] [] t85229 = true := by
  decide +kernel
def t49343 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t49343_ok : checkTreeNode 12 85 10 [1,7,0,0,2,0,3,9,5,6,4] [] [] t49343 = true := by
  decide +kernel
def t49342 : CertTree := (.conflictDup 4 6 8 10)
theorem t49342_ok : checkTreeNode 12 85 10 [1,7,0,0,2,9,3,0,5,6,4] [] [] t49342 = true := by
  decide +kernel
def t49341 : CertTree := (.conflictDup 3 5 8 10)
theorem t49341_ok : checkTreeNode 12 85 10 [1,7,0,9,2,0,3,0,5,6,4] [] [] t49341 = true := by
  decide +kernel
def t49340 : CertTree := (.dual 4 [(1,p 0x992838f1cc5162906)] [])
theorem t49340_ok : checkTreeNode 12 85 10 [1,7,9,0,2,0,3,0,5,6,4] [] [] t49340 = true := by
  decide +kernel
def t49339 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49339_ok : checkTreeNode 12 85 10 [1,7,0,0,2,0,3,0,5,6,4] [9] [] t49339 = true := by
  decide +kernel
def t49338 : CertTree := (.conflictDup 6 8 9 11)
theorem t49338_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,3,9,5,8,4] [] [] t49338 = true := by
  decide +kernel
def t49337 : CertTree := (.conflictDup 5 7 9 11)
theorem t49337_ok : checkTreeNode 12 85 10 [1,6,0,0,2,9,3,0,5,8,4] [] [] t49337 = true := by
  decide +kernel
def t49336 : CertTree := (.dual 10004 [(577,p 0x2e5a0e4c931439883c518828c2),(192,p 0x2e5a0e4c8314398834518828c2),(193,p 0x2a4a0e3c731439882c518828c2)] [])
theorem t49336_ok : checkTreeNode 12 85 10 [1,6,0,9,2,0,3,0,5,8,4] [] [] t49336 = true := by
  decide +kernel
def t49335 : CertTree := (.dual 4 [(1,p 0x992838f1cc5162906)] [])
theorem t49335_ok : checkTreeNode 12 85 10 [1,6,9,0,2,0,3,0,5,8,4] [] [] t49335 = true := by
  decide +kernel
def t49334 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49334_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,3,0,5,8,4] [9] [] t49334 = true := by
  decide +kernel
def t49333 : CertTree := (.dual 4 [(1,p 0x992838f1cc5162906)] [])
theorem t49333_ok : checkTreeNode 12 85 10 [1,7,5,0,2,0,3,0,9,6,4] [] [] t49333 = true := by
  decide +kernel
def t49332 : CertTree := (.conflictDup 1 3 6 8)
theorem t49332_ok : checkTreeNode 12 85 10 [1,7,5,0,2,0,3,9,0,6,4] [] [] t49332 = true := by
  decide +kernel
def t49331 : CertTree := (.conflictDup 1 3 5 7)
theorem t49331_ok : checkTreeNode 12 85 10 [1,7,5,0,2,9,3,0,0,6,4] [] [] t49331 = true := by
  decide +kernel
def t49330 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t49330_ok : checkTreeNode 12 85 10 [1,7,5,9,2,0,3,0,0,6,4] [] [] t49330 = true := by
  decide +kernel
def t49329 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t49329_ok : checkTreeNode 12 85 10 [1,7,5,0,2,0,3,0,0,6,4] [9] [] t49329 = true := by
  decide +kernel
def t49328 : CertTree := (.dual 33 [(2,p 0x990628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78e628b1c318818c2)] [])
theorem t49328_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,3,9,8,7,4] [] [] t49328 = true := by
  decide +kernel
def t49327 : CertTree := (.conflictDup 4 6 9 11)
theorem t49327_ok : checkTreeNode 12 85 10 [1,5,0,0,2,9,3,0,8,7,4] [] [] t49327 = true := by
  decide +kernel
def t49326 : CertTree := (.conflictDup 3 5 9 11)
theorem t49326_ok : checkTreeNode 12 85 10 [1,5,0,9,2,0,3,0,8,7,4] [] [] t49326 = true := by
  decide +kernel
def t49325 : CertTree := (.conflictDup 0 3 8 10)
theorem t49325_ok : checkTreeNode 12 85 10 [1,5,9,0,2,0,3,0,8,7,4] [] [] t49325 = true := by
  decide +kernel
def t49324 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49324_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,3,0,8,7,4] [9] [] t49324 = true := by
  decide +kernel
def t49323 : CertTree := (.branch false t85237 [(3,t85238),(5,t85239),(7,t85240)])
theorem t49323_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,3,0,9,7,4] [] [] t49323 = true := by
  dsimp only [t49323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85237_ok,t85238_ok,t85239_ok,t85240_ok]
  decide +kernel
def t49322 : CertTree := (.branch false t85233 [(3,t85234),(5,t85235),(8,t85236)])
theorem t49322_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,3,9,0,7,4] [] [] t49322 = true := by
  dsimp only [t49322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85233_ok,t85234_ok,t85235_ok,t85236_ok]
  decide +kernel
def t49321 : CertTree := (.conflictDup 4 6 9 11)
theorem t49321_ok : checkTreeNode 12 85 10 [1,5,8,0,2,9,3,0,0,7,4] [] [] t49321 = true := by
  decide +kernel
def t49320 : CertTree := (.conflictDup 3 5 9 11)
theorem t49320_ok : checkTreeNode 12 85 10 [1,5,8,9,2,0,3,0,0,7,4] [] [] t49320 = true := by
  decide +kernel
def t49319 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t49319_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,3,0,0,7,4] [9] [] t49319 = true := by
  decide +kernel
def t49318 : CertTree := (.conflictDup 6 8 9 11)
theorem t49318_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,3,9,7,8,4] [] [] t49318 = true := by
  decide +kernel
def t49317 : CertTree := (.conflictDup 5 7 9 11)
theorem t49317_ok : checkTreeNode 12 85 10 [1,5,0,0,2,9,3,0,7,8,4] [] [] t49317 = true := by
  decide +kernel
def t49316 : CertTree := (.branch false t85229 [(2,t85230),(5,t85231),(7,t85232)])
theorem t49316_ok : checkTreeNode 12 85 10 [1,5,0,9,2,0,3,0,7,8,4] [] [] t49316 = true := by
  dsimp only [t49316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85229_ok,t85230_ok,t85231_ok,t85232_ok]
  decide +kernel
def t49315 : CertTree := (.conflictDup 0 3 8 10)
theorem t49315_ok : checkTreeNode 12 85 10 [1,5,9,0,2,0,3,0,7,8,4] [] [] t49315 = true := by
  decide +kernel
def t49314 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49314_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,3,0,7,8,4] [9] [] t49314 = true := by
  decide +kernel
def t49313 : CertTree := (.conflictDup 1 3 9 11)
theorem t49313_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,3,0,7,9,4] [] [] t49313 = true := by
  decide +kernel
def t49312 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t49312_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,3,9,7,0,4] [] [] t49312 = true := by
  decide +kernel
def t49311 : CertTree := (.conflictDup 0 3 4 7)
theorem t49311_ok : checkTreeNode 12 85 10 [1,5,8,0,2,9,3,0,7,0,4] [] [] t49311 = true := by
  decide +kernel
def t49310 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t49310_ok : checkTreeNode 12 85 10 [1,5,8,9,2,0,3,0,7,0,4] [] [] t49310 = true := by
  decide +kernel
def t49309 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49309_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,3,0,7,0,4] [9] [] t49309 = true := by
  decide +kernel
def t49308 : CertTree := (.conflictDup 0 3 9 11)
theorem t49308_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,3,0,8,9,4] [] [] t49308 = true := by
  decide +kernel
def t49307 : CertTree := (.conflictDup 1 3 6 8)
theorem t49307_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,3,9,8,0,4] [] [] t49307 = true := by
  decide +kernel
def t49306 : CertTree := (.conflictDup 1 3 5 7)
theorem t49306_ok : checkTreeNode 12 85 10 [1,5,7,0,2,9,3,0,8,0,4] [] [] t49306 = true := by
  decide +kernel
def t49305 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t49305_ok : checkTreeNode 12 85 10 [1,5,7,9,2,0,3,0,8,0,4] [] [] t49305 = true := by
  decide +kernel
def t49304 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49304_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,3,0,8,0,4] [9] [] t49304 = true := by
  decide +kernel
def t25453 : CertTree := (.branch false t49339 [(2,t49340),(3,t49341),(5,t49342),(7,t49343)])
theorem t25453_ok : checkTreeNode 12 85 9 [1,7,0,0,2,0,3,0,5,6,4] [] [] t25453 = true := by
  dsimp only [t25453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49339_ok,t49340_ok,t49341_ok,t49342_ok,t49343_ok]
  decide +kernel
def t25452 : CertTree := (.branch false t49334 [(2,t49335),(3,t49336),(5,t49337),(7,t49338)])
theorem t25452_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,3,0,5,8,4] [] [] t25452 = true := by
  dsimp only [t25452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49334_ok,t49335_ok,t49336_ok,t49337_ok,t49338_ok]
  decide +kernel
def t25451 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25451_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,3,8,5,0,4] [] [] t25451 = true := by
  decide +kernel
def t25450 : CertTree := (.dual 10002 [(217,p 0x172d492e5a0e2d061682933c718838c2),(218,p 0x172d492e5a0e29061482933c618830c2),(1304,p 0x5cb524890838b1c318818c2)] [])
theorem t25450_ok : checkTreeNode 12 85 9 [1,6,0,0,2,8,3,0,5,0,4] [] [] t25450 = true := by
  decide +kernel
def t25449 : CertTree := (.dual 4999 [(345,p 0x172d492e5a0e4c8314398834518828c2),(172,p 0x172d492e4a0e44731439882c518828c2),(345,p 0xa528318c),(862,p 0x5294)] [])
theorem t25449_ok : checkTreeNode 12 85 9 [1,6,0,8,2,0,3,0,5,0,4] [] [] t25449 = true := by
  decide +kernel
def t25448 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t25448_ok : checkTreeNode 12 85 9 [1,6,8,0,2,0,3,0,5,0,4] [] [] t25448 = true := by
  decide +kernel
def t25447 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t25447_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,3,0,5,0,4] [8] [] t25447 = true := by
  decide +kernel
def t25446 : CertTree := (.branch false t49329 [(3,t49330),(5,t49331),(7,t49332),(8,t49333)])
theorem t25446_ok : checkTreeNode 12 85 9 [1,7,5,0,2,0,3,0,0,6,4] [] [] t25446 = true := by
  dsimp only [t25446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49329_ok,t49330_ok,t49331_ok,t49332_ok,t49333_ok]
  decide +kernel
def t25445 : CertTree := (.conflictDup 0 3 9 11)
theorem t25445_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,3,0,0,8,4] [] [] t25445 = true := by
  decide +kernel
def t25444 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t25444_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,3,0,8,0,4] [] [] t25444 = true := by
  decide +kernel
def t25443 : CertTree := (.conflictDup 1 3 6 8)
theorem t25443_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,3,8,0,0,4] [] [] t25443 = true := by
  decide +kernel
def t25442 : CertTree := (.conflictDup 1 3 5 7)
theorem t25442_ok : checkTreeNode 12 85 9 [1,6,5,0,2,8,3,0,0,0,4] [] [] t25442 = true := by
  decide +kernel
def t25441 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t25441_ok : checkTreeNode 12 85 9 [1,6,5,8,2,0,3,0,0,0,4] [] [] t25441 = true := by
  decide +kernel
def t25440 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t25440_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,3,0,0,0,4] [8] [] t25440 = true := by
  decide +kernel
def t25439 : CertTree := (.branch false t49324 [(2,t49325),(3,t49326),(5,t49327),(7,t49328)])
theorem t25439_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,3,0,8,7,4] [] [] t25439 = true := by
  dsimp only [t25439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49324_ok,t49325_ok,t49326_ok,t49327_ok,t49328_ok]
  decide +kernel
def t25438 : CertTree := (.conflictDup 6 8 9 11)
theorem t25438_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,3,8,0,7,4] [] [] t25438 = true := by
  decide +kernel
def t25437 : CertTree := (.conflictDup 5 7 9 11)
theorem t25437_ok : checkTreeNode 12 85 9 [1,5,0,0,2,8,3,0,0,7,4] [] [] t25437 = true := by
  decide +kernel
def t25436 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t25436_ok : checkTreeNode 12 85 9 [1,5,0,8,2,0,3,0,0,7,4] [] [] t25436 = true := by
  decide +kernel
def t25435 : CertTree := (.branch false t49319 [(3,t49320),(5,t49321),(7,t49322),(8,t49323)])
theorem t25435_ok : checkTreeNode 12 85 9 [1,5,8,0,2,0,3,0,0,7,4] [] [] t25435 = true := by
  dsimp only [t25435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49319_ok,t49320_ok,t49321_ok,t49322_ok,t49323_ok]
  decide +kernel
def t25434 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t25434_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,3,0,0,7,4] [8] [] t25434 = true := by
  decide +kernel
def t25433 : CertTree := (.branch false t49314 [(2,t49315),(3,t49316),(5,t49317),(7,t49318)])
theorem t25433_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,3,0,7,8,4] [] [] t25433 = true := by
  dsimp only [t25433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49314_ok,t49315_ok,t49316_ok,t49317_ok,t49318_ok]
  decide +kernel
def t25432 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25432_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,3,8,7,0,4] [] [] t25432 = true := by
  decide +kernel
def t25431 : CertTree := (.dual 10002 [(217,p 0x172d492e5a0e2d061682933c718838c2),(218,p 0x172d492e5a0e29061482933c618830c2),(1304,p 0x5cb524890838b1c318818c2)] [])
theorem t25431_ok : checkTreeNode 12 85 9 [1,5,0,0,2,8,3,0,7,0,4] [] [] t25431 = true := by
  decide +kernel
def t25430 : CertTree := (.dual 4999 [(345,p 0x172d492e5a0e4c8314398834518828c2),(172,p 0x172d492e4a0e44731439882c518828c2),(345,p 0xa528318c),(862,p 0x5294)] [])
theorem t25430_ok : checkTreeNode 12 85 9 [1,5,0,8,2,0,3,0,7,0,4] [] [] t25430 = true := by
  decide +kernel
def t25429 : CertTree := (.branch false t49309 [(3,t49310),(5,t49311),(7,t49312),(9,t49313)])
theorem t25429_ok : checkTreeNode 12 85 9 [1,5,8,0,2,0,3,0,7,0,4] [] [] t25429 = true := by
  dsimp only [t25429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49309_ok,t49310_ok,t49311_ok,t49312_ok,t49313_ok]
  decide +kernel
def t25428 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t25428_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,3,0,7,0,4] [8] [] t25428 = true := by
  decide +kernel
def t25427 : CertTree := (.conflictDup 1 3 9 11)
theorem t25427_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,3,0,0,8,4] [] [] t25427 = true := by
  decide +kernel
def t25426 : CertTree := (.branch false t49304 [(3,t49305),(5,t49306),(7,t49307),(9,t49308)])
theorem t25426_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,3,0,8,0,4] [] [] t25426 = true := by
  dsimp only [t25426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49304_ok,t49305_ok,t49306_ok,t49307_ok,t49308_ok]
  decide +kernel
def t25425 : CertTree := (.dual 11 [(1,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x5c94a4318c)] [])
theorem t25425_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,3,8,0,0,4] [] [] t25425 = true := by
  decide +kernel
def t25424 : CertTree := (.conflictDup 0 3 4 7)
theorem t25424_ok : checkTreeNode 12 85 9 [1,5,7,0,2,8,3,0,0,0,4] [] [] t25424 = true := by
  decide +kernel
def t25423 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t25423_ok : checkTreeNode 12 85 9 [1,5,7,8,2,0,3,0,0,0,4] [] [] t25423 = true := by
  decide +kernel
def t25422 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t25422_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,3,0,0,0,4] [8] [] t25422 = true := by
  decide +kernel
def t12462 : CertTree := (.conflictDup 6 8 9 11)
theorem t12462_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,3,7,5,6,4] [] [] t12462 = true := by
  decide +kernel
def t12461 : CertTree := (.conflictDup 5 7 9 11)
theorem t12461_ok : checkTreeNode 12 85 8 [1,0,0,0,2,7,3,0,5,6,4] [] [] t12461 = true := by
  decide +kernel
def t12460 : CertTree := (.dual 20 [(1,p 0x5cb41c99062873106962882),(1,p 0x5cb41c88e62873106962882),(2,p 0x18c60a1082)] [])
theorem t12460_ok : checkTreeNode 12 85 8 [1,0,0,7,2,0,3,0,5,6,4] [] [] t12460 = true := by
  decide +kernel
def t12459 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12459_ok : checkTreeNode 12 85 8 [1,0,7,0,2,0,3,0,5,6,4] [] [] t12459 = true := by
  decide +kernel
def t12458 : CertTree := (.advance 0 2 t25453)
theorem t12458_ok : checkTreeNode 12 85 8 [1,7,0,0,2,0,3,0,5,6,4] [] [] t12458 = true := by
  dsimp only [t12458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25453_ok]
  decide +kernel
def t12457 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12457_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,3,0,5,6,4] [7] [] t12457 = true := by
  decide +kernel
def t12456 : CertTree := (.branch false t25447 [(2,t25448),(3,t25449),(5,t25450),(7,t25451),(9,t25452)])
theorem t12456_ok : checkTreeNode 12 85 8 [1,6,0,0,2,0,3,0,5,0,4] [] [] t12456 = true := by
  dsimp only [t12456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25447_ok,t25448_ok,t25449_ok,t25450_ok,t25451_ok,t25452_ok]
  decide +kernel
def t12455 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12455_ok : checkTreeNode 12 85 8 [1,0,5,0,2,0,3,0,7,6,4] [] [] t12455 = true := by
  decide +kernel
def t12454 : CertTree := (.conflictDup 6 8 9 11)
theorem t12454_ok : checkTreeNode 12 85 8 [1,0,5,0,2,0,3,7,0,6,4] [] [] t12454 = true := by
  decide +kernel
def t12453 : CertTree := (.conflictDup 5 7 9 11)
theorem t12453_ok : checkTreeNode 12 85 8 [1,0,5,0,2,7,3,0,0,6,4] [] [] t12453 = true := by
  decide +kernel
def t12452 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t12452_ok : checkTreeNode 12 85 8 [1,0,5,7,2,0,3,0,0,6,4] [] [] t12452 = true := by
  decide +kernel
def t12451 : CertTree := (.advance 0 2 t25446)
theorem t12451_ok : checkTreeNode 12 85 8 [1,7,5,0,2,0,3,0,0,6,4] [] [] t12451 = true := by
  dsimp only [t12451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25446_ok]
  decide +kernel
def t12450 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12450_ok : checkTreeNode 12 85 8 [1,0,5,0,2,0,3,0,0,6,4] [7] [] t12450 = true := by
  decide +kernel
def t12449 : CertTree := (.branch false t25440 [(3,t25441),(5,t25442),(7,t25443),(8,t25444),(9,t25445)])
theorem t12449_ok : checkTreeNode 12 85 8 [1,6,5,0,2,0,3,0,0,0,4] [] [] t12449 = true := by
  dsimp only [t12449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25440_ok,t25441_ok,t25442_ok,t25443_ok,t25444_ok,t25445_ok]
  decide +kernel
def t12448 : CertTree := (.branch false t25434 [(2,t25435),(3,t25436),(5,t25437),(7,t25438),(8,t25439)])
theorem t12448_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,3,0,0,7,4] [] [] t12448 = true := by
  dsimp only [t12448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25434_ok,t25435_ok,t25436_ok,t25437_ok,t25438_ok,t25439_ok]
  decide +kernel
def t12447 : CertTree := (.branch false t25428 [(2,t25429),(3,t25430),(5,t25431),(7,t25432),(9,t25433)])
theorem t12447_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,3,0,7,0,4] [] [] t12447 = true := by
  dsimp only [t12447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25428_ok,t25429_ok,t25430_ok,t25431_ok,t25432_ok,t25433_ok]
  decide +kernel
def t12446 : CertTree := (.dual 10003 [(455,p 0x2eb96940b49c992628f34518828c2),(454,p 0x2eb96940a49c890628d2c518828c2),(455,p 0x175494a078e628b1c318818c2)] [])
theorem t12446_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,3,7,0,0,4] [] [] t12446 = true := by
  decide +kernel
def t12445 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d061482933c718838c2),(1250,p 0xbae890838b1c318818c2)] [])
theorem t12445_ok : checkTreeNode 12 85 8 [1,5,0,0,2,7,3,0,0,0,4] [] [] t12445 = true := by
  decide +kernel
def t12444 : CertTree := (.dual 10003 [(625,p 0x2ebae5a0e4c8314418834518828c2),(417,p 0x2ebaa4a0e44731439882c518828c2),(208,p 0x5c94a4318c),(1042,p 0x2a4a52)] [])
theorem t12444_ok : checkTreeNode 12 85 8 [1,5,0,7,2,0,3,0,0,0,4] [] [] t12444 = true := by
  decide +kernel
def t12443 : CertTree := (.branch false t25422 [(3,t25423),(5,t25424),(7,t25425),(8,t25426),(9,t25427)])
theorem t12443_ok : checkTreeNode 12 85 8 [1,5,7,0,2,0,3,0,0,0,4] [] [] t12443 = true := by
  dsimp only [t12443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25422_ok,t25423_ok,t25424_ok,t25425_ok,t25426_ok,t25427_ok]
  decide +kernel
def t12442 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t12442_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,3,0,0,0,4] [7] [] t12442 = true := by
  decide +kernel
def t5306 : CertTree := (.branch false t12457 [(1,t12458),(2,t12459),(3,t12460),(5,t12461),(7,t12462)])
theorem t5306_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,3,0,5,6,4] [] [] t5306 = true := by
  dsimp only [t5306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12457_ok,t12458_ok,t12459_ok,t12460_ok,t12461_ok,t12462_ok]
  decide +kernel
def t5305 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t5305_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,3,6,5,0,4] [] [] t5305 = true := by
  decide +kernel
def t5304 : CertTree := (.dual 9999 [(392,p 0x2e5a925cb41c5a0c25052279e3882),(294,p 0x2e5a925cb41c5a0c25051e6922082),(687,p 0x1729491238a1082),(1078,p 0xa52838a1082)] [])
theorem t5304_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,3,0,5,0,4] [] [] t5304 = true := by
  decide +kernel
def t5303 : CertTree := (.dual 10001 [(631,p 0x2e5a925cb41c99062873106962882),(270,p 0x2e5a925ca41c88e62873105962882),(180,p 0x2e5a9254941c78e62873105922082),(721,p 0x2e529218c60a1082)] [])
theorem t5303_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,3,0,5,0,4] [] [] t5303 = true := by
  decide +kernel
def t5302 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t5302_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,3,0,5,0,4] [] [] t5302 = true := by
  decide +kernel
def t5301 : CertTree := (.advance 0 2 t12456)
theorem t5301_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,3,0,5,0,4] [] [] t5301 = true := by
  dsimp only [t5301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12456_ok]
  decide +kernel
def t5300 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t5300_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,3,0,5,0,4] [6] [] t5300 = true := by
  decide +kernel
def t5299 : CertTree := (.branch false t12450 [(1,t12451),(3,t12452),(5,t12453),(7,t12454),(8,t12455)])
theorem t5299_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,3,0,0,6,4] [] [] t5299 = true := by
  dsimp only [t5299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12450_ok,t12451_ok,t12452_ok,t12453_ok,t12454_ok,t12455_ok]
  decide +kernel
def t5298 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t5298_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,3,0,6,0,4] [] [] t5298 = true := by
  decide +kernel
def t5297 : CertTree := (.dual 10000 [(217,p 0x2eb96940b49c990628f1883162882),(761,p 0x2eb96940b49c990628d1883162882),(218,p 0xb92948f18c50e1882),(326,p 0x5a9418c60e1882)] [])
theorem t5297_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,3,6,0,0,4] [] [] t5297 = true := by
  decide +kernel
def t5296 : CertTree := (.dual 10002 [(336,p 0x2ebae5a0e290614828f1c831a3082),(201,p 0x2ebae520e250612828f18831a3082),(537,p 0xbaea90838d14830e1882),(604,p 0x5d321080e1082),(335,p 0x5d321080a1082),(672,p 0x5294)] [])
theorem t5296_ok : checkTreeNode 12 85 7 [1,0,5,0,2,6,3,0,0,0,4] [] [] t5296 = true := by
  decide +kernel
def t5295 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t5295_ok : checkTreeNode 12 85 7 [1,0,5,6,2,0,3,0,0,0,4] [] [] t5295 = true := by
  decide +kernel
def t5294 : CertTree := (.advance 0 2 t12449)
theorem t5294_ok : checkTreeNode 12 85 7 [1,6,5,0,2,0,3,0,0,0,4] [] [] t5294 = true := by
  dsimp only [t5294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12449_ok]
  decide +kernel
def t5293 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t5293_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,3,0,0,0,4] [6] [] t5293 = true := by
  decide +kernel
def t5292 : CertTree := (.branch false t12442 [(2,t12443),(3,t12444),(5,t12445),(7,t12446),(8,t12447),(9,t12448)])
theorem t5292_ok : checkTreeNode 12 85 7 [1,5,0,0,2,0,3,0,0,0,4] [] [] t5292 = true := by
  dsimp only [t5292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12442_ok,t12443_ok,t12444_ok,t12445_ok,t12446_ok,t12447_ok,t12448_ok]
  decide +kernel
def t1888 : CertTree := (.branch false t5300 [(1,t5301),(2,t5302),(3,t5303),(5,t5304),(7,t5305),(9,t5306)])
theorem t1888_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,3,0,5,0,4] [] [] t1888 = true := by
  dsimp only [t1888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5300_ok,t5301_ok,t5302_ok,t5303_ok,t5304_ok,t5305_ok,t5306_ok]
  decide +kernel
def t1887 : CertTree := (.dual 10002 [(57,p 0x5d72d281693972cc5228a24082),(227,p 0x5d72d2816939324c51e6962882),(398,p 0x5d72d2816939324c51e5962882),(227,p 0x5d72d2816939320c51e5962882),(114,p 0x5a9418c61238a1082),(966,p 0xb52838a1082),(113,p 0x2d4a0a1082)] [])
theorem t1887_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,3,5,0,0,4] [] [] t1887 = true := by
  decide +kernel
def t1886 : CertTree := (.dual 10003 [(365,p 0x5d75cb41c5a0c29052279a3082),(208,p 0x5d75c941c4a0c21051e69a3082),(104,p 0x2eba6420e21061a48e1882),(469,p 0x5d725081a38e1882),(937,p 0x174c842038a1082),(105,p 0xa5281084),(468,p 0x5294)] [])
theorem t1886_ok : checkTreeNode 12 85 6 [1,0,0,0,2,5,3,0,0,0,4] [] [] t1886 = true := by
  decide +kernel
def t1885 : CertTree := (.dual 10000 [(75,p 0x5d75cb41c990628831079a3082),(634,p 0x5d75cb41c89062883106962882),(261,p 0x5d75ca41c88e62873106962882),(37,p 0x175c842078e628631048a1082),(336,p 0x2e525218c60a1082),(672,p 0x1725290a1082)] [])
theorem t1885_ok : checkTreeNode 12 85 6 [1,0,0,5,2,0,3,0,0,0,4] [] [] t1885 = true := by
  decide +kernel
def t1884 : CertTree := (.branch false t5293 [(1,t5294),(3,t5295),(5,t5296),(7,t5297),(8,t5298),(9,t5299)])
theorem t1884_ok : checkTreeNode 12 85 6 [1,0,5,0,2,0,3,0,0,0,4] [] [] t1884 = true := by
  dsimp only [t1884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5293_ok,t5294_ok,t5295_ok,t5296_ok,t5297_ok,t5298_ok,t5299_ok]
  decide +kernel
def t1883 : CertTree := (.advance 0 2 t5292)
theorem t1883_ok : checkTreeNode 12 85 6 [1,5,0,0,2,0,3,0,0,0,4] [] [] t1883 = true := by
  dsimp only [t1883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5292_ok]
  decide +kernel
end Pure12L85
