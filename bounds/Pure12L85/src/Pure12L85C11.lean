import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210251 : CertTree := (.conflictDup 3 6 7 11)
theorem t210251_ok : checkTreeNode 12 85 17 [1,7,11,12,2,15,5,16,3,6,4] [] [] t210251 = true := by
  decide +kernel
def t210250 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210250_ok : checkTreeNode 12 85 17 [1,7,11,12,2,15,5,0,3,6,4] [16] [] t210250 = true := by
  decide +kernel
def t208387 : CertTree := (.conflictDup 1 3 7 9)
theorem t208387_ok : checkTreeNode 12 85 16 [1,7,11,12,2,0,5,15,3,6,4] [] [] t208387 = true := by
  decide +kernel
def t208386 : CertTree := (.branch false t210250 [(7,t210251)])
theorem t208386_ok : checkTreeNode 12 85 16 [1,7,11,12,2,15,5,0,3,6,4] [] [] t208386 = true := by
  dsimp only [t208386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210250_ok,t210251_ok]
  decide +kernel
def t208385 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t208385_ok : checkTreeNode 12 85 16 [1,7,11,12,2,0,5,0,3,6,4] [15] [] t208385 = true := by
  decide +kernel
def t202089 : CertTree := (.branch false t208385 [(5,t208386),(7,t208387)])
theorem t202089_ok : checkTreeNode 12 85 15 [1,7,11,12,2,0,5,0,3,6,4] [] [] t202089 = true := by
  dsimp only [t202089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208385_ok,t208386_ok,t208387_ok]
  decide +kernel
def t187883 : CertTree := (.advance 3 5 t202089)
theorem t187883_ok : checkTreeNode 12 85 14 [1,7,11,12,2,0,5,0,3,6,4] [] [] t187883 = true := by
  dsimp only [t187883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202089_ok]
  decide +kernel
def t160583 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t160583_ok : checkTreeNode 12 85 13 [1,7,11,0,2,0,5,12,3,6,4] [] [] t160583 = true := by
  decide +kernel
def t160582 : CertTree := (.conflictDup 0 3 4 7)
theorem t160582_ok : checkTreeNode 12 85 13 [1,7,11,0,2,12,5,0,3,6,4] [] [] t160582 = true := by
  decide +kernel
def t160581 : CertTree := (.advance 8 11 t187883)
theorem t160581_ok : checkTreeNode 12 85 13 [1,7,11,12,2,0,5,0,3,6,4] [] [] t160581 = true := by
  dsimp only [t160581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187883_ok]
  decide +kernel
def t160580 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t160580_ok : checkTreeNode 12 85 13 [1,7,11,0,2,0,5,0,3,6,4] [12] [] t160580 = true := by
  decide +kernel
def t122269 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122269_ok : checkTreeNode 12 85 12 [1,7,0,0,2,0,5,11,3,6,4] [] [] t122269 = true := by
  decide +kernel
def t122268 : CertTree := (.conflictDup 4 6 8 11)
theorem t122268_ok : checkTreeNode 12 85 12 [1,7,0,0,2,11,5,0,3,6,4] [] [] t122268 = true := by
  decide +kernel
def t122267 : CertTree := (.conflictDup 3 5 8 11)
theorem t122267_ok : checkTreeNode 12 85 12 [1,7,0,11,2,0,5,0,3,6,4] [] [] t122267 = true := by
  decide +kernel
def t122266 : CertTree := (.branch false t160580 [(3,t160581),(5,t160582),(7,t160583)])
theorem t122266_ok : checkTreeNode 12 85 12 [1,7,11,0,2,0,5,0,3,6,4] [] [] t122266 = true := by
  dsimp only [t122266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160580_ok,t160581_ok,t160582_ok,t160583_ok]
  decide +kernel
def t122265 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t122265_ok : checkTreeNode 12 85 12 [1,7,0,0,2,0,5,0,3,6,4] [11] [] t122265 = true := by
  decide +kernel
def t122264 : CertTree := (.dual 10 [(1,p 0x4c8314398834518828c2)] [])
theorem t122264_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,7,11,3,9,4] [] [] t122264 = true := by
  decide +kernel
def t122263 : CertTree := (.conflictDup 4 6 9 11)
theorem t122263_ok : checkTreeNode 12 85 12 [1,5,0,8,2,11,7,0,3,9,4] [] [] t122263 = true := by
  decide +kernel
def t122262 : CertTree := (.conflictDup 1 3 8 11)
theorem t122262_ok : checkTreeNode 12 85 12 [1,5,11,8,2,0,7,0,3,9,4] [] [] t122262 = true := by
  decide +kernel
def t122261 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122261_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,7,0,3,9,4] [11] [] t122261 = true := by
  decide +kernel
def t85303 : CertTree := (.branch false t122265 [(2,t122266),(3,t122267),(5,t122268),(7,t122269)])
theorem t85303_ok : checkTreeNode 12 85 11 [1,7,0,0,2,0,5,0,3,6,4] [] [] t85303 = true := by
  dsimp only [t85303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122265_ok,t122266_ok,t122267_ok,t122268_ok,t122269_ok]
  decide +kernel
def t85302 : CertTree := (.branch false t122261 [(2,t122262),(5,t122263),(7,t122264)])
theorem t85302_ok : checkTreeNode 12 85 11 [1,5,0,8,2,0,7,0,3,9,4] [] [] t85302 = true := by
  dsimp only [t85302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122261_ok,t122262_ok,t122263_ok,t122264_ok]
  decide +kernel
def t85301 : CertTree := (.conflictDup 6 8 8 11)
theorem t85301_ok : checkTreeNode 12 85 11 [1,7,0,0,2,0,4,10,3,6,5] [] [] t85301 = true := by
  decide +kernel
def t85300 : CertTree := (.conflictDup 5 7 8 11)
theorem t85300_ok : checkTreeNode 12 85 11 [1,7,0,0,2,10,4,0,3,6,5] [] [] t85300 = true := by
  decide +kernel
def t85299 : CertTree := (.dual 5001 [(403,p 0x2e5a0e4c8314398834518828c2),(81,p 0x2e520e3c731439882c518828c2),(242,p 0x34631418c6)] [])
theorem t85299_ok : checkTreeNode 12 85 11 [1,7,0,10,2,0,4,0,3,6,5] [] [] t85299 = true := by
  decide +kernel
def t85298 : CertTree := (.dual 8 [(1,p 0xa92838f1cc5162906),(1,p 0x990838f1cc5162906)] [])
theorem t85298_ok : checkTreeNode 12 85 11 [1,7,10,0,2,0,4,0,3,6,5] [] [] t85298 = true := by
  decide +kernel
def t85297 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t85297_ok : checkTreeNode 12 85 11 [1,7,0,0,2,0,4,0,3,6,5] [10] [] t85297 = true := by
  decide +kernel
def t49399 : CertTree := (.advance 9 11 t85303)
theorem t49399_ok : checkTreeNode 12 85 10 [1,7,0,0,2,0,5,0,3,6,4] [] [] t49399 = true := by
  dsimp only [t49399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85303_ok]
  decide +kernel
def t49398 : CertTree := (.conflictDup 7 9 9 11)
theorem t49398_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,5,9,3,8,4] [] [] t49398 = true := by
  decide +kernel
def t49397 : CertTree := (.conflictDup 4 6 8 10)
theorem t49397_ok : checkTreeNode 12 85 10 [1,6,0,0,2,9,5,0,3,8,4] [] [] t49397 = true := by
  decide +kernel
def t49396 : CertTree := (.conflictDup 3 5 8 10)
theorem t49396_ok : checkTreeNode 12 85 10 [1,6,0,9,2,0,5,0,3,8,4] [] [] t49396 = true := by
  decide +kernel
def t49395 : CertTree := (.conflictDup 1 3 8 11)
theorem t49395_ok : checkTreeNode 12 85 10 [1,6,9,0,2,0,5,0,3,8,4] [] [] t49395 = true := by
  decide +kernel
def t49394 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49394_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,5,0,3,8,4] [9] [] t49394 = true := by
  decide +kernel
def t49393 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t49393_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,8,9,3,7,4] [] [] t49393 = true := by
  decide +kernel
def t49392 : CertTree := (.conflictDup 4 6 9 11)
theorem t49392_ok : checkTreeNode 12 85 10 [1,5,0,0,2,9,8,0,3,7,4] [] [] t49392 = true := by
  decide +kernel
def t49391 : CertTree := (.conflictDup 3 5 9 11)
theorem t49391_ok : checkTreeNode 12 85 10 [1,5,0,9,2,0,8,0,3,7,4] [] [] t49391 = true := by
  decide +kernel
def t49390 : CertTree := (.conflictDup 1 3 8 11)
theorem t49390_ok : checkTreeNode 12 85 10 [1,5,9,0,2,0,8,0,3,7,4] [] [] t49390 = true := by
  decide +kernel
def t49389 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49389_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,8,0,3,7,4] [9] [] t49389 = true := by
  decide +kernel
def t49388 : CertTree := (.conflictDup 7 9 9 11)
theorem t49388_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,7,9,3,8,4] [] [] t49388 = true := by
  decide +kernel
def t49387 : CertTree := (.conflictDup 4 6 8 10)
theorem t49387_ok : checkTreeNode 12 85 10 [1,5,0,0,2,9,7,0,3,8,4] [] [] t49387 = true := by
  decide +kernel
def t49386 : CertTree := (.conflictDup 3 5 8 10)
theorem t49386_ok : checkTreeNode 12 85 10 [1,5,0,9,2,0,7,0,3,8,4] [] [] t49386 = true := by
  decide +kernel
def t49385 : CertTree := (.conflictDup 0 3 8 11)
theorem t49385_ok : checkTreeNode 12 85 10 [1,5,9,0,2,0,7,0,3,8,4] [] [] t49385 = true := by
  decide +kernel
def t49384 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49384_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,7,0,3,8,4] [9] [] t49384 = true := by
  decide +kernel
def t49383 : CertTree := (.advance 3 5 t85302)
theorem t49383_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,7,0,3,9,4] [] [] t49383 = true := by
  dsimp only [t49383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85302_ok]
  decide +kernel
def t49382 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t49382_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,7,9,3,0,4] [] [] t49382 = true := by
  decide +kernel
def t49381 : CertTree := (.dual 10004 [(455,p 0xb96a4972d071683094144a083c718838c2),(454,p 0x2e5a9254941c420c2c418820c2)] [])
theorem t49381_ok : checkTreeNode 12 85 10 [1,5,0,8,2,9,7,0,3,0,4] [] [] t49381 = true := by
  decide +kernel
def t49380 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t49380_ok : checkTreeNode 12 85 10 [1,5,9,8,2,0,7,0,3,0,4] [] [] t49380 = true := by
  decide +kernel
def t49379 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t49379_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,7,0,3,0,4] [9] [] t49379 = true := by
  decide +kernel
def t49378 : CertTree := (.conflictDup 1 3 9 11)
theorem t49378_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,7,0,3,9,4] [] [] t49378 = true := by
  decide +kernel
def t49377 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t49377_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,7,9,3,0,4] [] [] t49377 = true := by
  decide +kernel
def t49376 : CertTree := (.dual 20 [(1,p 0xb96a4972d0712830841478c41852082902),(3,p 0xb96a4932107162106)] [])
theorem t49376_ok : checkTreeNode 12 85 10 [1,5,8,0,2,9,7,0,3,0,4] [] [] t49376 = true := by
  decide +kernel
def t49375 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t49375_ok : checkTreeNode 12 85 10 [1,5,8,9,2,0,7,0,3,0,4] [] [] t49375 = true := by
  decide +kernel
def t49374 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49374_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,7,0,3,0,4] [9] [] t49374 = true := by
  decide +kernel
def t49373 : CertTree := (.conflictDup 0 3 9 11)
theorem t49373_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,8,0,3,9,4] [] [] t49373 = true := by
  decide +kernel
def t49372 : CertTree := (.conflictDup 1 3 7 9)
theorem t49372_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,8,9,3,0,4] [] [] t49372 = true := by
  decide +kernel
def t49371 : CertTree := (.dual 20 [(1,p 0xb96a4972d0712830841478c41852082902),(3,p 0xb96a4932107162106)] [])
theorem t49371_ok : checkTreeNode 12 85 10 [1,5,7,0,2,9,8,0,3,0,4] [] [] t49371 = true := by
  decide +kernel
def t49370 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t49370_ok : checkTreeNode 12 85 10 [1,5,7,9,2,0,8,0,3,0,4] [] [] t49370 = true := by
  decide +kernel
def t49369 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49369_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,8,0,3,0,4] [9] [] t49369 = true := by
  decide +kernel
def t49368 : CertTree := (.branch false t85297 [(2,t85298),(3,t85299),(5,t85300),(7,t85301)])
theorem t49368_ok : checkTreeNode 12 85 10 [1,7,0,0,2,0,4,0,3,6,5] [] [] t49368 = true := by
  dsimp only [t49368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85297_ok,t85298_ok,t85299_ok,t85300_ok,t85301_ok]
  decide +kernel
def t25524 : CertTree := (.advance 8 10 t49399)
theorem t25524_ok : checkTreeNode 12 85 9 [1,7,0,0,2,0,5,0,3,6,4] [] [] t25524 = true := by
  dsimp only [t25524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49399_ok]
  decide +kernel
def t25523 : CertTree := (.branch false t49394 [(2,t49395),(3,t49396),(5,t49397),(7,t49398)])
theorem t25523_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,5,0,3,8,4] [] [] t25523 = true := by
  dsimp only [t25523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49394_ok,t49395_ok,t49396_ok,t49397_ok,t49398_ok]
  decide +kernel
def t25522 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25522_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,5,8,3,0,4] [] [] t25522 = true := by
  decide +kernel
def t25521 : CertTree := (.dual 10005 [(182,p 0x172d492e5a0e2d061482933c718838c2),(182,p 0x172d492e5a0e250612828f3c618830c2),(727,p 0x5cb524992838d1c318818c2),(182,p 0x172d4912840d1c318818c2),(727,p 0x172d4912840b1c318818c2)] [])
theorem t25521_ok : checkTreeNode 12 85 9 [1,6,0,0,2,8,5,0,3,0,4] [] [] t25521 = true := by
  decide +kernel
def t25520 : CertTree := (.dual 4999 [(345,p 0x172d492e5a0e4c8314398834518828c2),(172,p 0x172d492e4a0e44731439882c518828c2),(345,p 0xa528318c),(862,p 0x5294)] [])
theorem t25520_ok : checkTreeNode 12 85 9 [1,6,0,8,2,0,5,0,3,0,4] [] [] t25520 = true := by
  decide +kernel
def t25519 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t25519_ok : checkTreeNode 12 85 9 [1,6,8,0,2,0,5,0,3,0,4] [] [] t25519 = true := by
  decide +kernel
def t25518 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t25518_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,5,0,3,0,4] [8] [] t25518 = true := by
  decide +kernel
def t25517 : CertTree := (.conflictDup 0 3 9 11)
theorem t25517_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,0,0,3,8,4] [] [] t25517 = true := by
  decide +kernel
def t25516 : CertTree := (.conflictDup 1 3 7 9)
theorem t25516_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,0,8,3,0,4] [] [] t25516 = true := by
  decide +kernel
def t25515 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t25515_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,8,0,3,0,4] [] [] t25515 = true := by
  decide +kernel
def t25514 : CertTree := (.dual 10003 [(174,p 0x172d492eb92730939478c41862083102),(261,p 0x172d492ea92730939478c41862083102),(174,p 0x172d492ea92730939468c41852082902),(174,p 0x172d492698e73073942908),(1043,p 0xb96a4933c73982908),(174,p 0xb96a4933c73982108)] [])
theorem t25514_ok : checkTreeNode 12 85 9 [1,6,5,0,2,8,0,0,3,0,4] [] [] t25514 = true := by
  decide +kernel
def t25513 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t25513_ok : checkTreeNode 12 85 9 [1,6,5,8,2,0,0,0,3,0,4] [] [] t25513 = true := by
  decide +kernel
def t25512 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t25512_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,0,0,3,0,4] [8] [] t25512 = true := by
  decide +kernel
def t25511 : CertTree := (.conflictDup 7 9 9 11)
theorem t25511_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,8,3,7,4] [] [] t25511 = true := by
  decide +kernel
def t25510 : CertTree := (.branch false t49389 [(2,t49390),(3,t49391),(5,t49392),(7,t49393)])
theorem t25510_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,8,0,3,7,4] [] [] t25510 = true := by
  dsimp only [t25510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49389_ok,t49390_ok,t49391_ok,t49392_ok,t49393_ok]
  decide +kernel
def t25509 : CertTree := (.conflictDup 4 6 8 10)
theorem t25509_ok : checkTreeNode 12 85 9 [1,5,0,0,2,8,0,0,3,7,4] [] [] t25509 = true := by
  decide +kernel
def t25508 : CertTree := (.conflictDup 3 5 8 10)
theorem t25508_ok : checkTreeNode 12 85 9 [1,5,0,8,2,0,0,0,3,7,4] [] [] t25508 = true := by
  decide +kernel
def t25507 : CertTree := (.conflictDup 0 3 8 11)
theorem t25507_ok : checkTreeNode 12 85 9 [1,5,8,0,2,0,0,0,3,7,4] [] [] t25507 = true := by
  decide +kernel
def t25506 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t25506_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,0,3,7,4] [8] [] t25506 = true := by
  decide +kernel
def t25505 : CertTree := (.branch false t49384 [(2,t49385),(3,t49386),(5,t49387),(7,t49388)])
theorem t25505_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,7,0,3,8,4] [] [] t25505 = true := by
  dsimp only [t25505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49384_ok,t49385_ok,t49386_ok,t49387_ok,t49388_ok]
  decide +kernel
def t25504 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25504_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,7,8,3,0,4] [] [] t25504 = true := by
  decide +kernel
def t25503 : CertTree := (.dual 10005 [(182,p 0x172d492e5a0e2d061482933c718838c2),(182,p 0x172d492e5a0e250612828f3c618830c2),(727,p 0x5cb524992838d1c318818c2),(182,p 0x172d4912840d1c318818c2),(727,p 0x172d4912840b1c318818c2)] [])
theorem t25503_ok : checkTreeNode 12 85 9 [1,5,0,0,2,8,7,0,3,0,4] [] [] t25503 = true := by
  decide +kernel
def t25502 : CertTree := (.branch false t49379 [(2,t49380),(5,t49381),(7,t49382),(9,t49383)])
theorem t25502_ok : checkTreeNode 12 85 9 [1,5,0,8,2,0,7,0,3,0,4] [] [] t25502 = true := by
  dsimp only [t25502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49379_ok,t49380_ok,t49381_ok,t49382_ok,t49383_ok]
  decide +kernel
def t25501 : CertTree := (.branch false t49374 [(3,t49375),(5,t49376),(7,t49377),(9,t49378)])
theorem t25501_ok : checkTreeNode 12 85 9 [1,5,8,0,2,0,7,0,3,0,4] [] [] t25501 = true := by
  dsimp only [t25501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49374_ok,t49375_ok,t49376_ok,t49377_ok,t49378_ok]
  decide +kernel
def t25500 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t25500_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,7,0,3,0,4] [8] [] t25500 = true := by
  decide +kernel
def t25499 : CertTree := (.dual 10000 [(1538,p 0x5511ce60e728d1c318818c2),(770,p 0x4cf1ce60e728d1c318818c2),(769,p 0x98e738b1c318818c2),(769,p 0x111ce71618c6)] [])
theorem t25499_ok : checkTreeNode 12 85 9 [1,5,0,0,2,7,0,0,3,8,4] [] [] t25499 = true := by
  decide +kernel
def t25498 : CertTree := (.dual 10003 [(575,p 0x172d4916a41728e612728f34618830c2),(345,p 0x172d4916a4131ce60e728d24318818c2),(114,p 0xb96a48a52088e730b1c318818c2),(345,p 0x2e5a9229480e738b1c318818c2),(115,p 0x172d490e738b1c318818c2)] [])
theorem t25498_ok : checkTreeNode 12 85 9 [1,5,0,0,2,7,0,8,3,0,4] [] [] t25498 = true := by
  decide +kernel
def t25497 : CertTree := (.dual 10005 [(182,p 0x172d492e5a0e2d061482933c718838c2),(182,p 0x172d492e5a0e250612828f3c618830c2),(727,p 0x5cb524992838d1c318818c2),(182,p 0x172d4912840d1c318818c2),(727,p 0x172d4912840b1c318818c2)] [])
theorem t25497_ok : checkTreeNode 12 85 9 [1,5,0,0,2,7,8,0,3,0,4] [] [] t25497 = true := by
  decide +kernel
def t25496 : CertTree := (.dual 11 [(1,p 0x172d492ea92730739439c834518828c2),(1,p 0xb96a4933c739818c6)] [])
theorem t25496_ok : checkTreeNode 12 85 9 [1,5,0,8,2,7,0,0,3,0,4] [] [] t25496 = true := by
  decide +kernel
def t25495 : CertTree := (.dual 10003 [(174,p 0x172d492eb92730939478c41862083102),(261,p 0x172d492ea92730939478c41862083102),(174,p 0x172d492ea92730939468c41852082902),(174,p 0x172d492698e73073942908),(1043,p 0xb96a4933c73982908),(174,p 0xb96a4933c73982108)] [])
theorem t25495_ok : checkTreeNode 12 85 9 [1,5,8,0,2,7,0,0,3,0,4] [] [] t25495 = true := by
  decide +kernel
def t25494 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t25494_ok : checkTreeNode 12 85 9 [1,5,0,0,2,7,0,0,3,0,4] [8] [] t25494 = true := by
  decide +kernel
def t25493 : CertTree := (.conflictDup 1 3 9 11)
theorem t25493_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,0,0,3,8,4] [] [] t25493 = true := by
  decide +kernel
def t25492 : CertTree := (.dual 10001 [(833,p 0x172d4916a4154c931468c41852082902),(834,p 0x172d4914a4113463142908)] [])
theorem t25492_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,0,8,3,0,4] [] [] t25492 = true := by
  decide +kernel
def t25491 : CertTree := (.branch false t49369 [(3,t49370),(5,t49371),(7,t49372),(9,t49373)])
theorem t25491_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,8,0,3,0,4] [] [] t25491 = true := by
  dsimp only [t25491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49369_ok,t49370_ok,t49371_ok,t49372_ok,t49373_ok]
  decide +kernel
def t25490 : CertTree := (.dual 10003 [(174,p 0x172d492eb92730939478c41862083102),(261,p 0x172d492ea92730939478c41862083102),(174,p 0x172d492ea92730939468c41852082902),(174,p 0x172d492698e73073942908),(1043,p 0xb96a4933c73982908),(174,p 0xb96a4933c73982108)] [])
theorem t25490_ok : checkTreeNode 12 85 9 [1,5,7,0,2,8,0,0,3,0,4] [] [] t25490 = true := by
  decide +kernel
def t25489 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t25489_ok : checkTreeNode 12 85 9 [1,5,7,8,2,0,0,0,3,0,4] [] [] t25489 = true := by
  decide +kernel
def t25488 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t25488_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,0,0,3,0,4] [8] [] t25488 = true := by
  decide +kernel
def t25487 : CertTree := (.advance 8 10 t49368)
theorem t25487_ok : checkTreeNode 12 85 9 [1,7,0,0,2,0,4,0,3,6,5] [] [] t25487 = true := by
  dsimp only [t25487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49368_ok]
  decide +kernel
def t12523 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t12523_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,6,7,3,5,4] [] [] t12523 = true := by
  decide +kernel
def t12522 : CertTree := (.conflictDup 4 6 9 11)
theorem t12522_ok : checkTreeNode 12 85 8 [1,0,0,0,2,7,6,0,3,5,4] [] [] t12522 = true := by
  decide +kernel
def t12521 : CertTree := (.conflictDup 3 5 9 11)
theorem t12521_ok : checkTreeNode 12 85 8 [1,0,0,7,2,0,6,0,3,5,4] [] [] t12521 = true := by
  decide +kernel
def t12520 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12520_ok : checkTreeNode 12 85 8 [1,0,7,0,2,0,6,0,3,5,4] [] [] t12520 = true := by
  decide +kernel
def t12519 : CertTree := (.conflictDup 0 2 8 10)
theorem t12519_ok : checkTreeNode 12 85 8 [1,7,0,0,2,0,6,0,3,5,4] [] [] t12519 = true := by
  decide +kernel
def t12518 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12518_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,6,0,3,5,4] [7] [] t12518 = true := by
  decide +kernel
def t12517 : CertTree := (.conflictDup 7 9 9 11)
theorem t12517_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,5,7,3,6,4] [] [] t12517 = true := by
  decide +kernel
def t12516 : CertTree := (.conflictDup 4 6 8 10)
theorem t12516_ok : checkTreeNode 12 85 8 [1,0,0,0,2,7,5,0,3,6,4] [] [] t12516 = true := by
  decide +kernel
def t12515 : CertTree := (.conflictDup 3 5 8 10)
theorem t12515_ok : checkTreeNode 12 85 8 [1,0,0,7,2,0,5,0,3,6,4] [] [] t12515 = true := by
  decide +kernel
def t12514 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12514_ok : checkTreeNode 12 85 8 [1,0,7,0,2,0,5,0,3,6,4] [] [] t12514 = true := by
  decide +kernel
def t12513 : CertTree := (.advance 0 2 t25524)
theorem t12513_ok : checkTreeNode 12 85 8 [1,7,0,0,2,0,5,0,3,6,4] [] [] t12513 = true := by
  dsimp only [t12513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25524_ok]
  decide +kernel
def t12512 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12512_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,5,0,3,6,4] [7] [] t12512 = true := by
  decide +kernel
def t12511 : CertTree := (.branch false t25518 [(2,t25519),(3,t25520),(5,t25521),(7,t25522),(9,t25523)])
theorem t12511_ok : checkTreeNode 12 85 8 [1,6,0,0,2,0,5,0,3,0,4] [] [] t12511 = true := by
  dsimp only [t12511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25518_ok,t25519_ok,t25520_ok,t25521_ok,t25522_ok,t25523_ok]
  decide +kernel
def t12510 : CertTree := (.branch false t25512 [(3,t25513),(5,t25514),(6,t25515),(7,t25516),(9,t25517)])
theorem t12510_ok : checkTreeNode 12 85 8 [1,6,5,0,2,0,0,0,3,0,4] [] [] t12510 = true := by
  dsimp only [t12510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25512_ok,t25513_ok,t25514_ok,t25515_ok,t25516_ok,t25517_ok]
  decide +kernel
def t12509 : CertTree := (.branch false t25506 [(2,t25507),(3,t25508),(5,t25509),(6,t25510),(7,t25511)])
theorem t12509_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,0,0,3,7,4] [] [] t12509 = true := by
  dsimp only [t12509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25506_ok,t25507_ok,t25508_ok,t25509_ok,t25510_ok,t25511_ok]
  decide +kernel
def t12508 : CertTree := (.dual 13 [(1,p 0x2e5a922d482e992628f34518828c2),(1,p 0x2e5a9229481e68c628b1c318818c2)] [])
theorem t12508_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,0,7,3,0,4] [] [] t12508 = true := by
  decide +kernel
def t12507 : CertTree := (.branch false t25500 [(2,t25501),(3,t25502),(5,t25503),(7,t25504),(9,t25505)])
theorem t12507_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,7,0,3,0,4] [] [] t12507 = true := by
  dsimp only [t12507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25500_ok,t25501_ok,t25502_ok,t25503_ok,t25504_ok,t25505_ok]
  decide +kernel
def t12506 : CertTree := (.branch false t25494 [(2,t25495),(3,t25496),(6,t25497),(7,t25498),(9,t25499)])
theorem t12506_ok : checkTreeNode 12 85 8 [1,5,0,0,2,7,0,0,3,0,4] [] [] t12506 = true := by
  dsimp only [t12506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25494_ok,t25495_ok,t25496_ok,t25497_ok,t25498_ok,t25499_ok]
  decide +kernel
def t12505 : CertTree := (.dual 5000 [(246,p 0x2e5a925d74c9314398834518828c2),(273,p 0x2e5a925d33c731439882c518828c2),(82,p 0x2e5a924cf34631418c6),(246,p 0x172d492279a318a),(82,p 0xa52839ce)] [])
theorem t12505_ok : checkTreeNode 12 85 8 [1,5,0,7,2,0,0,0,3,0,4] [] [] t12505 = true := by
  decide +kernel
def t12504 : CertTree := (.branch false t25488 [(3,t25489),(5,t25490),(6,t25491),(7,t25492),(9,t25493)])
theorem t12504_ok : checkTreeNode 12 85 8 [1,5,7,0,2,0,0,0,3,0,4] [] [] t12504 = true := by
  dsimp only [t12504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25488_ok,t25489_ok,t25490_ok,t25491_ok,t25492_ok,t25493_ok]
  decide +kernel
def t12503 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t12503_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,0,0,3,0,4] [7] [] t12503 = true := by
  decide +kernel
def t12502 : CertTree := (.conflictDup 6 8 9 11)
theorem t12502_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,4,7,3,6,5] [] [] t12502 = true := by
  decide +kernel
def t12501 : CertTree := (.conflictDup 5 7 9 11)
theorem t12501_ok : checkTreeNode 12 85 8 [1,0,0,0,2,7,4,0,3,6,5] [] [] t12501 = true := by
  decide +kernel
def t12500 : CertTree := (.conflictDup 3 5 8 10)
theorem t12500_ok : checkTreeNode 12 85 8 [1,0,0,7,2,0,4,0,3,6,5] [] [] t12500 = true := by
  decide +kernel
def t12499 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12499_ok : checkTreeNode 12 85 8 [1,0,7,0,2,0,4,0,3,6,5] [] [] t12499 = true := by
  decide +kernel
def t12498 : CertTree := (.advance 0 2 t25487)
theorem t12498_ok : checkTreeNode 12 85 8 [1,7,0,0,2,0,4,0,3,6,5] [] [] t12498 = true := by
  dsimp only [t12498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25487_ok]
  decide +kernel
def t12497 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12497_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,4,0,3,6,5] [7] [] t12497 = true := by
  decide +kernel
def t5364 : CertTree := (.conflictDup 7 9 9 11)
theorem t5364_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,6,3,5,4] [] [] t5364 = true := by
  decide +kernel
def t5363 : CertTree := (.branch false t12518 [(1,t12519),(2,t12520),(3,t12521),(5,t12522),(7,t12523)])
theorem t5363_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,6,0,3,5,4] [] [] t5363 = true := by
  dsimp only [t5363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12518_ok,t12519_ok,t12520_ok,t12521_ok,t12522_ok,t12523_ok]
  decide +kernel
def t5362 : CertTree := (.conflictDup 4 6 8 10)
theorem t5362_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,0,0,3,5,4] [] [] t5362 = true := by
  decide +kernel
def t5361 : CertTree := (.conflictDup 3 5 8 10)
theorem t5361_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,0,0,3,5,4] [] [] t5361 = true := by
  decide +kernel
def t5360 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t5360_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,0,0,3,5,4] [] [] t5360 = true := by
  decide +kernel
def t5359 : CertTree := (.dual 2 [(1,p 0x133cd18c51618c6),(1,p 0x739c18c6)] [])
theorem t5359_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,0,0,3,5,4] [] [] t5359 = true := by
  decide +kernel
def t5358 : CertTree := (.dual 48 [(2,p 0x175d320c51e6962882),(1,p 0x174d11cc51a5922082),(2,p 0x174511cc51a4922082),(3,p 0x1144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t5358_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,0,3,5,4] [6] [] t5358 = true := by
  decide +kernel
def t5357 : CertTree := (.branch false t12512 [(1,t12513),(2,t12514),(3,t12515),(5,t12516),(7,t12517)])
theorem t5357_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,5,0,3,6,4] [] [] t5357 = true := by
  dsimp only [t5357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12512_ok,t12513_ok,t12514_ok,t12515_ok,t12516_ok,t12517_ok]
  decide +kernel
def t5356 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t5356_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,5,6,3,0,4] [] [] t5356 = true := by
  decide +kernel
def t5355 : CertTree := (.dual 10005 [(347,p 0x2e5a925cb41c5a0c25051e69a3082),(209,p 0x2e5a925c941c4a0c25051e69a3082),(833,p 0x2e5a9229081a38e1882),(278,p 0x2e5a9225081238e1882)] [])
theorem t5355_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,5,0,3,0,4] [] [] t5355 = true := by
  decide +kernel
def t5354 : CertTree := (.dual 10001 [(631,p 0x2e5a925cb41c99062873106962882),(270,p 0x2e5a925ca41c88e62873105962882),(180,p 0x2e5a9254941c78e62873105922082),(721,p 0x2e529218c60a1082)] [])
theorem t5354_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,5,0,3,0,4] [] [] t5354 = true := by
  decide +kernel
def t5353 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t5353_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,5,0,3,0,4] [] [] t5353 = true := by
  decide +kernel
def t5352 : CertTree := (.advance 0 2 t12511)
theorem t5352_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,5,0,3,0,4] [] [] t5352 = true := by
  dsimp only [t5352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12511_ok]
  decide +kernel
def t5351 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t5351_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,5,0,3,0,4] [6] [] t5351 = true := by
  decide +kernel
def t5350 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t5350_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,0,3,6,4] [] [] t5350 = true := by
  decide +kernel
def t5349 : CertTree := (.dual 10002 [(106,p 0x2e5a922d482a992628d1883162882),(1064,p 0x2e5a922d482688e628d1483122082),(373,p 0x2e5a922d482688e628b14830e1882),(319,p 0x5a943cd18c50e1882)] [])
theorem t5349_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,6,3,0,4] [] [] t5349 = true := by
  decide +kernel
def t5348 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t5348_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,6,0,3,0,4] [] [] t5348 = true := by
  decide +kernel
def t5347 : CertTree := (.dual 10003 [(556,p 0x2e5a925d524e612728d1883162882),(277,p 0x2e5a925d31ce60e728d14830e1882),(556,p 0x2e5a924cf1ce60e728d14830e1882),(278,p 0xb96a4933c739839ca10840e1882),(277,p 0x2e5a924cf1ce60e1882)] [])
theorem t5347_ok : checkTreeNode 12 85 7 [1,0,5,0,2,6,0,0,3,0,4] [] [] t5347 = true := by
  decide +kernel
def t5346 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t5346_ok : checkTreeNode 12 85 7 [1,0,5,6,2,0,0,0,3,0,4] [] [] t5346 = true := by
  decide +kernel
def t5345 : CertTree := (.advance 0 2 t12510)
theorem t5345_ok : checkTreeNode 12 85 7 [1,6,5,0,2,0,0,0,3,0,4] [] [] t5345 = true := by
  dsimp only [t5345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12510_ok]
  decide +kernel
def t5344 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t5344_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,0,3,0,4] [6] [] t5344 = true := by
  decide +kernel
def t5343 : CertTree := (.branch false t12503 [(2,t12504),(3,t12505),(5,t12506),(6,t12507),(7,t12508),(9,t12509)])
theorem t5343_ok : checkTreeNode 12 85 7 [1,5,0,0,2,0,0,0,3,0,4] [] [] t5343 = true := by
  dsimp only [t5343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12503_ok,t12504_ok,t12505_ok,t12506_ok,t12507_ok,t12508_ok,t12509_ok]
  decide +kernel
def t5342 : CertTree := (.branch false t12497 [(1,t12498),(2,t12499),(3,t12500),(5,t12501),(7,t12502)])
theorem t5342_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,4,0,3,6,5] [] [] t5342 = true := by
  dsimp only [t5342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12497_ok,t12498_ok,t12499_ok,t12500_ok,t12501_ok,t12502_ok]
  decide +kernel
def t5341 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t5341_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,4,6,3,0,5] [] [] t5341 = true := by
  decide +kernel
def t5340 : CertTree := (.dual 10005 [(347,p 0x2e5a925cb41c5a0c25051e69a3082),(209,p 0x2e5a925c941c4a0c25051e69a3082),(833,p 0x2e5a9229081a38e1882),(278,p 0x2e5a9225081238e1882)] [])
theorem t5340_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,4,0,3,0,5] [] [] t5340 = true := by
  decide +kernel
def t5339 : CertTree := (.dual 10001 [(631,p 0x2e5a925cb41c99062873106962882),(270,p 0x2e5a925ca41c88e62873105962882),(180,p 0x2e5a9254941c78e62873105922082),(721,p 0x2e529218c60a1082)] [])
theorem t5339_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,4,0,3,0,5] [] [] t5339 = true := by
  decide +kernel
def t5338 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t5338_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,4,0,3,0,5] [] [] t5338 = true := by
  decide +kernel
def t5337 : CertTree := (.dual 10000 [(714,p 0x2e5a925cb41c990628f34518828c2),(715,p 0x2e5a924c841c78e628b24318818c2),(1428,p 0x5294)] [])
theorem t5337_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,4,0,3,0,5] [] [] t5337 = true := by
  decide +kernel
def t5336 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t5336_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,4,0,3,0,5] [6] [] t5336 = true := by
  decide +kernel
def t1921 : CertTree := (.branch false t5358 [(1,t5359),(2,t5360),(3,t5361),(5,t5362),(6,t5363),(7,t5364)])
theorem t1921_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,0,3,5,4] [] [] t1921 = true := by
  dsimp only [t1921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5358_ok,t5359_ok,t5360_ok,t5361_ok,t5362_ok,t5363_ok,t5364_ok]
  decide +kernel
def t1920 : CertTree := (.dual 10001 [(164,p 0x5cb5245a9055324c51a6962882),(984,p 0x5cb5245a904d11cc51a5922082),(491,p 0x5cb5245a904cf1cc51a38e1882)] [])
theorem t1920_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,5,3,0,4] [] [] t1920 = true := by
  decide +kernel
def t1919 : CertTree := (.branch false t5351 [(1,t5352),(2,t5353),(3,t5354),(5,t5355),(7,t5356),(9,t5357)])
theorem t1919_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,5,0,3,0,4] [] [] t1919 = true := by
  dsimp only [t1919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5351_ok,t5352_ok,t5353_ok,t5354_ok,t5355_ok,t5356_ok,t5357_ok]
  decide +kernel
def t1918 : CertTree := (.dual 10006 [(167,p 0x5cb524bae59cc2ce51e69a3082),(389,p 0x5cb524baa49cc24e51e69a3082),(833,p 0x5cb524a9e39cc1ce51a38e1882),(278,p 0x2e5a924cf1ce61238e1882)] [])
theorem t1918_ok : checkTreeNode 12 85 6 [1,0,0,0,2,5,0,0,3,0,4] [] [] t1918 = true := by
  decide +kernel
def t1917 : CertTree := (.dual 10004 [(455,p 0x5cb524bae99062873106962882),(606,p 0x5cb524ba688e62873105962882),(101,p 0xb96a4933cd18c50a1082),(353,p 0xb96a4913cd18c50a1082),(101,p 0x2e5a9244f18c60a1082),(101,p 0x2e529244f18c60a1082),(101,p 0x16a50f18c60a1082)] [])
theorem t1917_ok : checkTreeNode 12 85 6 [1,0,0,5,2,0,0,0,3,0,4] [] [] t1917 = true := by
  decide +kernel
def t1916 : CertTree := (.branch false t5344 [(1,t5345),(3,t5346),(5,t5347),(6,t5348),(7,t5349),(9,t5350)])
theorem t1916_ok : checkTreeNode 12 85 6 [1,0,5,0,2,0,0,0,3,0,4] [] [] t1916 = true := by
  dsimp only [t1916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5344_ok,t5345_ok,t5346_ok,t5347_ok,t5348_ok,t5349_ok,t5350_ok]
  decide +kernel
def t1915 : CertTree := (.advance 0 2 t5343)
theorem t1915_ok : checkTreeNode 12 85 6 [1,5,0,0,2,0,0,0,3,0,4] [] [] t1915 = true := by
  dsimp only [t1915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5343_ok]
  decide +kernel
def t1914 : CertTree := (.dual 48 [(2,p 0xb96a4975d320c51e6962882),(1,p 0xb96a4974d11cc51a5922082),(2,p 0xb96a4974511cc51a4922082),(3,p 0xb96a49144f18c51638e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t1914_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,0,3,0,4] [5] [] t1914 = true := by
  decide +kernel
def t1913 : CertTree := (.branch false t5336 [(1,t5337),(2,t5338),(3,t5339),(5,t5340),(7,t5341),(9,t5342)])
theorem t1913_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,4,0,3,0,5] [] [] t1913 = true := by
  dsimp only [t1913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5336_ok,t5337_ok,t5338_ok,t5339_ok,t5340_ok,t5341_ok,t5342_ok]
  decide +kernel
def t1912 : CertTree := (.dual 9999 [(288,p 0xb96b50b5a4b96839320c51e6962882),(385,p 0xb96b50b5a4b9683931cc51e5962882),(385,p 0xb96b50b5a4992838f1cc51648e1882),(480,p 0xb96b50b5a4990838f1cc51648e1882),(193,p 0x172d6a16b48f18c51638a1082),(384,p 0x2d6b0a1082)] [])
theorem t1912_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,4,0,3,5,0] [] [] t1912 = true := by
  decide +kernel
def t1911 : CertTree := (.dual 48 [(2,p 0xbae5a922d4816a39320c51e6962882),(1,p 0x5d72d4916a4111cc51a5922082),(2,p 0x5d72d4916a4111cc51a4922082),(3,p 0x2eb96a48f18c51638e1882),(1,p 0x5cb528318c10840a1082),(15,p 0x5ad6)] [])
theorem t1911_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,4,5,3,0,0] [] [] t1911 = true := by
  decide +kernel
def t1910 : CertTree := (.dual 10000 [(288,p 0xbae5a925cb41c4a0c21051e6962882),(385,p 0x5d72d492e5a0e25061e5962882),(385,p 0x2eb96a49325071648e1882),(480,p 0x2eb96a49321071648e1882),(193,p 0x5d72d491638a1082),(384,p 0x17294a0a1082)] [])
theorem t1910_ok : checkTreeNode 12 85 6 [1,0,0,0,2,5,4,0,3,0,0] [] [] t1910 = true := by
  decide +kernel
def t1909 : CertTree := (.dual 10000 [(288,p 0xbae5a925cb41c99062873106962882),(385,p 0xbae5a925cb41c98e62873105962882),(385,p 0x5d72d49264a0e3c731448e1882),(480,p 0x5d72d4926420e3c731448e1882),(193,p 0xbae5a923c631438a1082),(384,p 0x17294a0a1082)] [])
theorem t1909_ok : checkTreeNode 12 85 6 [1,0,0,5,2,0,4,0,3,0,0] [] [] t1909 = true := by
  decide +kernel
def t1908 : CertTree := (.dual 10000 [(288,p 0xbae5a925cb41c990628f1883162882),(385,p 0xbae5a925cb41c98e628f1483162882),(385,p 0xbae5a924c941c78e628b10830e1882),(480,p 0xbae5a924c841c78e628b10830e1882),(193,p 0x5d72d491e318a14840a1082),(384,p 0x17294a0a1082)] [])
theorem t1908_ok : checkTreeNode 12 85 6 [1,0,5,0,2,0,4,0,3,0,0] [] [] t1908 = true := by
  decide +kernel
def t1907 : CertTree := (.dual 10000 [(833,p 0xbae5a925ca41c890628f2c518828c2),(834,p 0xbae5a924c841c78e628b1c318818c2),(833,p 0x2e5294)] [])
theorem t1907_ok : checkTreeNode 12 85 6 [1,5,0,0,2,0,4,0,3,0,0] [] [] t1907 = true := by
  decide +kernel
def t1906 : CertTree := (.dual 48 [(2,p 0x175cb524b96839320c51e6962882),(1,p 0x175cb524b9283911cc51a5922082),(2,p 0x175cb524b9083911cc51a4922082),(3,p 0x175cb524890838f18c51638e1882),(1,p 0xb96a508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t1906_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,4,0,3,0,0] [5] [] t1906 = true := by
  decide +kernel
def t535 : CertTree := (.branch false t1914 [(1,t1915),(2,t1916),(3,t1917),(5,t1918),(6,t1919),(7,t1920),(9,t1921)])
theorem t535_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,0,0,3,0,4] [] [] t535 = true := by
  dsimp only [t535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1914_ok,t1915_ok,t1916_ok,t1917_ok,t1918_ok,t1919_ok,t1920_ok,t1921_ok]
  decide +kernel
def t534 : CertTree := (.dual 10001 [(1045,p 0x172d6a16b49754f1cc51a58e1882),(298,p 0x172d6a16b49544f1cc51658e1882),(150,p 0x172d6a16b4933cf1cc51658e1882),(298,p 0x172d6a16b4933cf1cc51638e1882),(224,p 0x172d6a16b4913cd18c51638e1882),(373,p 0x172d6a16b4913cd18c51638a1082),(597,p 0x172d6a16b48f18c61638a1082)] [])
theorem t534_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,0,0,3,4,0] [] [] t534 = true := by
  decide +kernel
def t533 : CertTree := (.dual 10003 [(357,p 0x175cb5245a905d320c51a5922082),(1072,p 0x175cb5245a904d11cc51a5922082),(357,p 0xb94a50d18c50a1082),(357,p 0x17294a0a1082)] [])
theorem t533_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,0,4,3,0,0] [] [] t533 = true := by
  decide +kernel
def t532 : CertTree := (.branch false t1906 [(1,t1907),(2,t1908),(3,t1909),(5,t1910),(7,t1911),(9,t1912),(10,t1913)])
theorem t532_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,4,0,3,0,0] [] [] t532 = true := by
  dsimp only [t532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1906_ok,t1907_ok,t1908_ok,t1909_ok,t1910_ok,t1911_ok,t1912_ok,t1913_ok]
  decide +kernel
def t531 : CertTree := (.dual 9998 [(294,p 0x175cb524bae51cc28e52279a3082),(294,p 0x175cb524baa49cc24e51e69a3082),(294,p 0x175cb5249a239cc1ce51a38e1882),(294,p 0x175cb52499e39cc1ce51a38e1882),(883,p 0xb96a50842038a1082),(882,p 0x2e5294)] [])
theorem t531_ok : checkTreeNode 12 85 5 [1,0,0,0,2,4,0,0,3,0,0] [] [] t531 = true := by
  decide +kernel
def t530 : CertTree := (.dual 10002 [(531,p 0x175cb524bae99062873106962882),(439,p 0x175cb524ba688e62873106962882),(151,p 0x175cb524a9e68c628631048a1082),(19,p 0x5d72d492679a318a18c40a1082),(15,p 0x5d729492679a318a18c40a1082),(19,p 0x5d729492279a318a18c40a1082),(351,p 0xbae529244f18c60a1082),(195,p 0x2e5a9444f18c60a1082),(20,p 0xb96a50f18c60a1082),(317,p 0x2e5a941ce70a1082),(34,p 0x172d4a0a1082)] [])
theorem t530_ok : checkTreeNode 12 85 5 [1,0,0,4,2,0,0,0,3,0,0] [] [] t530 = true := by
  decide +kernel
def t529 : CertTree := (.dual 400 [(18,p 0x175cb524baa990628d1883162882),(2,p 0x175cb524ba688e628d1883162882),(1,p 0x175cb524aa678e628b1483162882),(2,p 0x175cb524aa678e628b1483122082),(27,p 0x175cb524aa678e628b14830e1882),(24,p 0x175cb52499e78e628b10830e1882),(4,p 0x2eb96a4933cd18c50e1882)] [])
theorem t529_ok : checkTreeNode 12 85 5 [1,0,4,0,2,0,0,0,3,0,0] [] [] t529 = true := by
  decide +kernel
def t528 : CertTree := (.dual 9999 [(526,p 0x175cb524bae992628f34518828c2),(263,p 0x175cb524baa88e628f2c518828c2),(395,p 0x175cb52499e78e628b1c318818c2),(395,p 0x175cb52499e68c628b1c318818c2),(789,p 0x2e5294),(3158,p 0x5ad6)] [])
theorem t528_ok : checkTreeNode 12 85 5 [1,4,0,0,2,0,0,0,3,0,0] [] [] t528 = true := by
  decide +kernel
def t527 : CertTree := (.dual 48 [(2,p 0x2eb96a4975d320c51e6962882),(1,p 0x2eb96a4974d11cc51a5922082),(2,p 0x2eb96a4974511cc51a4922082),(3,p 0x2eb96a49144f18c51638e1882),(1,p 0x5cb52889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t527_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,0,0,3,0,0] [4] [] t527 = true := by
  decide +kernel
def t100 : CertTree := (.dual 48 [(2,p 0x5d75d75c939889e6962882),(1,p 0x5d75d74c839879a5922082),(2,p 0x5d75d744839879a4922082),(3,p 0x5d75d144739869638e1882),(1,p 0x5cb52888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t100_ok : checkTreeNode 12 85 4 [1,0,0,0,0,2,0,0,0,0,0] [3] [] t100 = true := by
  decide +kernel
def t97 : CertTree := (.branch false t527 [(1,t528),(2,t529),(3,t530),(5,t531),(6,t532),(7,t533),(9,t534),(10,t535)])
theorem t97_ok : checkTreeNode 12 85 4 [1,0,0,0,2,0,0,0,3,0,0] [] [] t97 = true := by
  dsimp only [t97, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t527_ok,t528_ok,t529_ok,t530_ok,t531_ok,t532_ok,t533_ok,t534_ok,t535_ok]
  decide +kernel
end Pure12L85
