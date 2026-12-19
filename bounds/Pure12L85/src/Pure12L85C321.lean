import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t195275 : CertTree := (.conflictDup 1 3 5 8)
theorem t195275_ok : checkTreeNode 12 85 14 [1,11,9,5,0,3,4,13,10,6,2] [] [] t195275 = true := by
  decide +kernel
def t195274 : CertTree := (.conflictDup 3 5 8 11)
theorem t195274_ok : checkTreeNode 12 85 14 [1,11,9,5,13,3,4,0,10,6,2] [] [] t195274 = true := by
  decide +kernel
def t195273 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t195273_ok : checkTreeNode 12 85 14 [1,11,9,5,0,3,4,0,10,6,2] [13] [] t195273 = true := by
  decide +kernel
def t195272 : CertTree := (.conflictDup 1 3 8 11)
theorem t195272_ok : checkTreeNode 12 85 14 [1,9,12,5,0,3,4,11,13,6,2] [] [] t195272 = true := by
  decide +kernel
def t195271 : CertTree := (.conflictDup 3 5 5 8)
theorem t195271_ok : checkTreeNode 12 85 14 [1,9,12,5,13,3,4,11,0,6,2] [] [] t195271 = true := by
  decide +kernel
def t195270 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195270_ok : checkTreeNode 12 85 14 [1,9,12,5,0,3,4,11,0,6,2] [13] [] t195270 = true := by
  decide +kernel
def t195269 : CertTree := (.conflictDup 5 8 8 11)
theorem t195269_ok : checkTreeNode 12 85 14 [1,10,5,9,0,3,4,13,12,6,2] [] [] t195269 = true := by
  decide +kernel
def t195268 : CertTree := (.conflictDup 4 7 8 11)
theorem t195268_ok : checkTreeNode 12 85 14 [1,10,5,9,13,3,4,0,12,6,2] [] [] t195268 = true := by
  decide +kernel
def t195267 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t195267_ok : checkTreeNode 12 85 14 [1,10,5,9,0,3,4,0,12,6,2] [13] [] t195267 = true := by
  decide +kernel
def t174313 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t174313_ok : checkTreeNode 12 85 13 [1,10,0,5,0,3,4,12,9,6,2] [] [] t174313 = true := by
  decide +kernel
def t174312 : CertTree := (.conflictDup 3 5 8 11)
theorem t174312_ok : checkTreeNode 12 85 13 [1,10,0,5,12,3,4,0,9,6,2] [] [] t174312 = true := by
  decide +kernel
def t174311 : CertTree := (.conflictDup 2 4 8 11)
theorem t174311_ok : checkTreeNode 12 85 13 [1,10,12,5,0,3,4,0,9,6,2] [] [] t174311 = true := by
  decide +kernel
def t174310 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174310_ok : checkTreeNode 12 85 13 [1,10,0,5,0,3,4,0,9,6,2] [12] [] t174310 = true := by
  decide +kernel
def t174309 : CertTree := (.branch false t195273 [(4,t195274),(7,t195275)])
theorem t174309_ok : checkTreeNode 12 85 13 [1,11,9,5,0,3,4,0,10,6,2] [] [] t174309 = true := by
  dsimp only [t174309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195273_ok,t195274_ok,t195275_ok]
  decide +kernel
def t174308 : CertTree := (.conflictDup 0 3 8 11)
theorem t174308_ok : checkTreeNode 12 85 13 [1,10,9,5,0,3,4,0,12,6,2] [] [] t174308 = true := by
  decide +kernel
def t174307 : CertTree := (.conflictDup 1 3 5 8)
theorem t174307_ok : checkTreeNode 12 85 13 [1,10,9,5,0,3,4,12,0,6,2] [] [] t174307 = true := by
  decide +kernel
def t174306 : CertTree := (.conflictDup 1 3 4 7)
theorem t174306_ok : checkTreeNode 12 85 13 [1,10,9,5,12,3,4,0,0,6,2] [] [] t174306 = true := by
  decide +kernel
def t174305 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t174305_ok : checkTreeNode 12 85 13 [1,10,9,5,0,3,4,0,0,6,2] [12] [] t174305 = true := by
  decide +kernel
def t174304 : CertTree := (.conflictDup 5 8 8 11)
theorem t174304_ok : checkTreeNode 12 85 13 [1,9,0,5,0,3,4,12,11,6,2] [] [] t174304 = true := by
  decide +kernel
def t174303 : CertTree := (.conflictDup 4 7 8 11)
theorem t174303_ok : checkTreeNode 12 85 13 [1,9,0,5,12,3,4,0,11,6,2] [] [] t174303 = true := by
  decide +kernel
def t174302 : CertTree := (.conflictDup 2 4 8 10)
theorem t174302_ok : checkTreeNode 12 85 13 [1,9,12,5,0,3,4,0,11,6,2] [] [] t174302 = true := by
  decide +kernel
def t174301 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174301_ok : checkTreeNode 12 85 13 [1,9,0,5,0,3,4,0,11,6,2] [12] [] t174301 = true := by
  decide +kernel
def t174300 : CertTree := (.conflictDup 5 8 8 10)
theorem t174300_ok : checkTreeNode 12 85 13 [1,9,0,5,0,3,4,11,12,6,2] [] [] t174300 = true := by
  decide +kernel
def t174299 : CertTree := (.conflictDup 4 6 6 8)
theorem t174299_ok : checkTreeNode 12 85 13 [1,9,0,5,12,3,4,11,0,6,2] [] [] t174299 = true := by
  decide +kernel
def t174298 : CertTree := (.branch false t195270 [(4,t195271),(8,t195272)])
theorem t174298_ok : checkTreeNode 12 85 13 [1,9,12,5,0,3,4,11,0,6,2] [] [] t174298 = true := by
  dsimp only [t174298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195270_ok,t195271_ok,t195272_ok]
  decide +kernel
def t174297 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174297_ok : checkTreeNode 12 85 13 [1,9,0,5,0,3,4,11,0,6,2] [12] [] t174297 = true := by
  decide +kernel
def t174296 : CertTree := (.conflictDup 1 3 8 11)
theorem t174296_ok : checkTreeNode 12 85 13 [1,9,11,5,0,3,4,0,12,6,2] [] [] t174296 = true := by
  decide +kernel
def t174295 : CertTree := (.conflictDup 2 4 6 8)
theorem t174295_ok : checkTreeNode 12 85 13 [1,9,11,5,0,3,4,12,0,6,2] [] [] t174295 = true := by
  decide +kernel
def t174294 : CertTree := (.conflictDup 1 3 3 6)
theorem t174294_ok : checkTreeNode 12 85 13 [1,9,11,5,12,3,4,0,0,6,2] [] [] t174294 = true := by
  decide +kernel
def t174293 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t174293_ok : checkTreeNode 12 85 13 [1,9,11,5,0,3,4,0,0,6,2] [12] [] t174293 = true := by
  decide +kernel
def t174292 : CertTree := (.branch false t195267 [(4,t195268),(7,t195269)])
theorem t174292_ok : checkTreeNode 12 85 13 [1,10,5,9,0,3,4,0,12,6,2] [] [] t174292 = true := by
  dsimp only [t174292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195267_ok,t195268_ok,t195269_ok]
  decide +kernel
def t174291 : CertTree := (.conflictDup 0 3 6 8)
theorem t174291_ok : checkTreeNode 12 85 13 [1,10,5,9,0,3,4,12,0,6,2] [] [] t174291 = true := by
  decide +kernel
def t174290 : CertTree := (.conflictDup 1 3 4 6)
theorem t174290_ok : checkTreeNode 12 85 13 [1,10,5,9,12,3,4,0,0,6,2] [] [] t174290 = true := by
  decide +kernel
def t174289 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t174289_ok : checkTreeNode 12 85 13 [1,10,5,9,0,3,4,0,0,6,2] [12] [] t174289 = true := by
  decide +kernel
def t140359 : CertTree := (.conflictDup 6 8 8 10)
theorem t140359_ok : checkTreeNode 12 85 12 [1,8,0,6,0,3,4,11,5,10,2] [] [] t140359 = true := by
  decide +kernel
def t140358 : CertTree := (.conflictDup 3 5 8 11)
theorem t140358_ok : checkTreeNode 12 85 12 [1,8,0,6,11,3,4,0,5,10,2] [] [] t140358 = true := by
  decide +kernel
def t140357 : CertTree := (.conflictDup 2 4 8 11)
theorem t140357_ok : checkTreeNode 12 85 12 [1,8,11,6,0,3,4,0,5,10,2] [] [] t140357 = true := by
  decide +kernel
def t140356 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140356_ok : checkTreeNode 12 85 12 [1,8,0,6,0,3,4,0,5,10,2] [11] [] t140356 = true := by
  decide +kernel
def t140355 : CertTree := (.conflictDup 2 4 8 10)
theorem t140355_ok : checkTreeNode 12 85 12 [1,8,6,10,0,3,4,0,5,11,2] [] [] t140355 = true := by
  decide +kernel
def t140354 : CertTree := (.conflictDup 2 4 7 9)
theorem t140354_ok : checkTreeNode 12 85 12 [1,8,6,10,0,3,4,11,5,0,2] [] [] t140354 = true := by
  decide +kernel
def t140353 : CertTree := (.conflictDup 1 3 4 6)
theorem t140353_ok : checkTreeNode 12 85 12 [1,8,6,10,11,3,4,0,5,0,2] [] [] t140353 = true := by
  decide +kernel
def t140352 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t140352_ok : checkTreeNode 12 85 12 [1,8,6,10,0,3,4,0,5,0,2] [11] [] t140352 = true := by
  decide +kernel
def t140351 : CertTree := (.branch false t174310 [(2,t174311),(4,t174312),(7,t174313)])
theorem t140351_ok : checkTreeNode 12 85 12 [1,10,0,5,0,3,4,0,9,6,2] [] [] t140351 = true := by
  dsimp only [t140351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174310_ok,t174311_ok,t174312_ok,t174313_ok]
  decide +kernel
def t140350 : CertTree := (.conflictDup 5 8 8 11)
theorem t140350_ok : checkTreeNode 12 85 12 [1,0,9,5,0,3,4,11,10,6,2] [] [] t140350 = true := by
  decide +kernel
def t140349 : CertTree := (.conflictDup 4 7 8 11)
theorem t140349_ok : checkTreeNode 12 85 12 [1,0,9,5,11,3,4,0,10,6,2] [] [] t140349 = true := by
  decide +kernel
def t140348 : CertTree := (.advance 0 2 t174309)
theorem t140348_ok : checkTreeNode 12 85 12 [1,11,9,5,0,3,4,0,10,6,2] [] [] t140348 = true := by
  dsimp only [t140348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174309_ok]
  decide +kernel
def t140347 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t140347_ok : checkTreeNode 12 85 12 [1,0,9,5,0,3,4,0,10,6,2] [11] [] t140347 = true := by
  decide +kernel
def t140346 : CertTree := (.branch false t174305 [(4,t174306),(7,t174307),(8,t174308)])
theorem t140346_ok : checkTreeNode 12 85 12 [1,10,9,5,0,3,4,0,0,6,2] [] [] t140346 = true := by
  dsimp only [t140346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174305_ok,t174306_ok,t174307_ok,t174308_ok]
  decide +kernel
def t140345 : CertTree := (.branch false t174301 [(2,t174302),(4,t174303),(7,t174304)])
theorem t140345_ok : checkTreeNode 12 85 12 [1,9,0,5,0,3,4,0,11,6,2] [] [] t140345 = true := by
  dsimp only [t140345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174301_ok,t174302_ok,t174303_ok,t174304_ok]
  decide +kernel
def t140344 : CertTree := (.branch false t174297 [(2,t174298),(4,t174299),(8,t174300)])
theorem t140344_ok : checkTreeNode 12 85 12 [1,9,0,5,0,3,4,11,0,6,2] [] [] t140344 = true := by
  dsimp only [t140344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174297_ok,t174298_ok,t174299_ok,t174300_ok]
  decide +kernel
def t140343 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2)] [])
theorem t140343_ok : checkTreeNode 12 85 12 [1,9,0,5,11,3,4,0,0,6,2] [] [] t140343 = true := by
  decide +kernel
def t140342 : CertTree := (.branch false t174293 [(4,t174294),(7,t174295),(8,t174296)])
theorem t140342_ok : checkTreeNode 12 85 12 [1,9,11,5,0,3,4,0,0,6,2] [] [] t140342 = true := by
  dsimp only [t140342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174293_ok,t174294_ok,t174295_ok,t174296_ok]
  decide +kernel
def t140341 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140341_ok : checkTreeNode 12 85 12 [1,9,0,5,0,3,4,0,0,6,2] [11] [] t140341 = true := by
  decide +kernel
def t140340 : CertTree := (.conflictDup 5 8 8 11)
theorem t140340_ok : checkTreeNode 12 85 12 [1,0,5,9,0,3,4,11,10,6,2] [] [] t140340 = true := by
  decide +kernel
def t140339 : CertTree := (.conflictDup 4 7 8 11)
theorem t140339_ok : checkTreeNode 12 85 12 [1,0,5,9,11,3,4,0,10,6,2] [] [] t140339 = true := by
  decide +kernel
def t140338 : CertTree := (.conflictDup 1 3 8 10)
theorem t140338_ok : checkTreeNode 12 85 12 [1,11,5,9,0,3,4,0,10,6,2] [] [] t140338 = true := by
  decide +kernel
def t140337 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t140337_ok : checkTreeNode 12 85 12 [1,0,5,9,0,3,4,0,10,6,2] [11] [] t140337 = true := by
  decide +kernel
def t140336 : CertTree := (.branch false t174289 [(4,t174290),(7,t174291),(8,t174292)])
theorem t140336_ok : checkTreeNode 12 85 12 [1,10,5,9,0,3,4,0,0,6,2] [] [] t140336 = true := by
  dsimp only [t140336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174289_ok,t174290_ok,t174291_ok,t174292_ok]
  decide +kernel
def t101513 : CertTree := (.branch false t140356 [(2,t140357),(4,t140358),(7,t140359)])
theorem t101513_ok : checkTreeNode 12 85 11 [1,8,0,6,0,3,4,0,5,10,2] [] [] t101513 = true := by
  dsimp only [t101513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140356_ok,t140357_ok,t140358_ok,t140359_ok]
  decide +kernel
def t101512 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t101512_ok : checkTreeNode 12 85 11 [1,8,0,6,0,3,4,10,5,0,2] [] [] t101512 = true := by
  decide +kernel
def t101511 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t101511_ok : checkTreeNode 12 85 11 [1,8,0,6,10,3,4,0,5,0,2] [] [] t101511 = true := by
  decide +kernel
def t101510 : CertTree := (.dual 6 [(1,p 0x172d49264a0e25061e3948)] [])
theorem t101510_ok : checkTreeNode 12 85 11 [1,8,10,6,0,3,4,0,5,0,2] [] [] t101510 = true := by
  decide +kernel
def t101509 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t101509_ok : checkTreeNode 12 85 11 [1,8,0,6,0,3,4,0,5,0,2] [10] [] t101509 = true := by
  decide +kernel
def t101508 : CertTree := (.conflictDup 0 3 8 10)
theorem t101508_ok : checkTreeNode 12 85 11 [1,8,6,0,0,3,4,0,5,10,2] [] [] t101508 = true := by
  decide +kernel
def t101507 : CertTree := (.conflictDup 0 3 7 9)
theorem t101507_ok : checkTreeNode 12 85 11 [1,8,6,0,0,3,4,10,5,0,2] [] [] t101507 = true := by
  decide +kernel
def t101506 : CertTree := (.dual 9998 [(517,p 0xb96a4972d0716830941478e41872083902),(517,p 0x172d4926420e2106122106),(690,p 0xb96a4884202108)] [])
theorem t101506_ok : checkTreeNode 12 85 11 [1,8,6,0,10,3,4,0,5,0,2] [] [] t101506 = true := by
  decide +kernel
def t101505 : CertTree := (.branch false t140352 [(4,t140353),(7,t140354),(9,t140355)])
theorem t101505_ok : checkTreeNode 12 85 11 [1,8,6,10,0,3,4,0,5,0,2] [] [] t101505 = true := by
  dsimp only [t101505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140352_ok,t140353_ok,t140354_ok,t140355_ok]
  decide +kernel
def t101504 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t101504_ok : checkTreeNode 12 85 11 [1,8,6,0,0,3,4,0,5,0,2] [10] [] t101504 = true := by
  decide +kernel
def t101503 : CertTree := (.conflictDup 5 8 8 11)
theorem t101503_ok : checkTreeNode 12 85 11 [1,0,0,5,0,3,4,10,9,6,2] [] [] t101503 = true := by
  decide +kernel
def t101502 : CertTree := (.conflictDup 4 7 8 11)
theorem t101502_ok : checkTreeNode 12 85 11 [1,0,0,5,10,3,4,0,9,6,2] [] [] t101502 = true := by
  decide +kernel
def t101501 : CertTree := (.conflictDup 2 4 8 10)
theorem t101501_ok : checkTreeNode 12 85 11 [1,0,10,5,0,3,4,0,9,6,2] [] [] t101501 = true := by
  decide +kernel
def t101500 : CertTree := (.advance 0 2 t140351)
theorem t101500_ok : checkTreeNode 12 85 11 [1,10,0,5,0,3,4,0,9,6,2] [] [] t101500 = true := by
  dsimp only [t101500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140351_ok]
  decide +kernel
def t101499 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t101499_ok : checkTreeNode 12 85 11 [1,0,0,5,0,3,4,0,9,6,2] [10] [] t101499 = true := by
  decide +kernel
def t101498 : CertTree := (.branch false t140347 [(1,t140348),(4,t140349),(7,t140350)])
theorem t101498_ok : checkTreeNode 12 85 11 [1,0,9,5,0,3,4,0,10,6,2] [] [] t101498 = true := by
  dsimp only [t101498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140347_ok,t140348_ok,t140349_ok,t140350_ok]
  decide +kernel
def t101497 : CertTree := (.conflictDup 2 4 6 8)
theorem t101497_ok : checkTreeNode 12 85 11 [1,0,9,5,0,3,4,10,0,6,2] [] [] t101497 = true := by
  decide +kernel
def t101496 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t101496_ok : checkTreeNode 12 85 11 [1,0,9,5,10,3,4,0,0,6,2] [] [] t101496 = true := by
  decide +kernel
def t101495 : CertTree := (.advance 0 2 t140346)
theorem t101495_ok : checkTreeNode 12 85 11 [1,10,9,5,0,3,4,0,0,6,2] [] [] t101495 = true := by
  dsimp only [t101495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140346_ok]
  decide +kernel
def t101494 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t101494_ok : checkTreeNode 12 85 11 [1,0,9,5,0,3,4,0,0,6,2] [10] [] t101494 = true := by
  decide +kernel
def t101493 : CertTree := (.branch false t140341 [(2,t140342),(4,t140343),(7,t140344),(8,t140345)])
theorem t101493_ok : checkTreeNode 12 85 11 [1,9,0,5,0,3,4,0,0,6,2] [] [] t101493 = true := by
  dsimp only [t101493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140341_ok,t140342_ok,t140343_ok,t140344_ok,t140345_ok]
  decide +kernel
def t101492 : CertTree := (.conflictDup 5 8 8 11)
theorem t101492_ok : checkTreeNode 12 85 11 [1,0,5,0,0,3,4,10,9,6,2] [] [] t101492 = true := by
  decide +kernel
def t101491 : CertTree := (.conflictDup 4 7 8 11)
theorem t101491_ok : checkTreeNode 12 85 11 [1,0,5,0,10,3,4,0,9,6,2] [] [] t101491 = true := by
  decide +kernel
def t101490 : CertTree := (.conflictDup 2 4 8 10)
theorem t101490_ok : checkTreeNode 12 85 11 [1,0,5,10,0,3,4,0,9,6,2] [] [] t101490 = true := by
  decide +kernel
def t101489 : CertTree := (.conflictDup 1 3 8 10)
theorem t101489_ok : checkTreeNode 12 85 11 [1,10,5,0,0,3,4,0,9,6,2] [] [] t101489 = true := by
  decide +kernel
def t101488 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t101488_ok : checkTreeNode 12 85 11 [1,0,5,0,0,3,4,0,9,6,2] [10] [] t101488 = true := by
  decide +kernel
def t101487 : CertTree := (.branch false t140337 [(1,t140338),(4,t140339),(7,t140340)])
theorem t101487_ok : checkTreeNode 12 85 11 [1,0,5,9,0,3,4,0,10,6,2] [] [] t101487 = true := by
  dsimp only [t101487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140337_ok,t140338_ok,t140339_ok,t140340_ok]
  decide +kernel
def t101486 : CertTree := (.conflictDup 2 4 6 8)
theorem t101486_ok : checkTreeNode 12 85 11 [1,0,5,9,0,3,4,10,0,6,2] [] [] t101486 = true := by
  decide +kernel
def t101485 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t101485_ok : checkTreeNode 12 85 11 [1,0,5,9,10,3,4,0,0,6,2] [] [] t101485 = true := by
  decide +kernel
def t101484 : CertTree := (.advance 0 2 t140336)
theorem t101484_ok : checkTreeNode 12 85 11 [1,10,5,9,0,3,4,0,0,6,2] [] [] t101484 = true := by
  dsimp only [t101484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140336_ok]
  decide +kernel
def t101483 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t101483_ok : checkTreeNode 12 85 11 [1,0,5,9,0,3,4,0,0,6,2] [10] [] t101483 = true := by
  decide +kernel
def t101482 : CertTree := (.conflictDup 5 8 8 11)
theorem t101482_ok : checkTreeNode 12 85 11 [1,0,5,8,0,3,4,10,6,9,2] [] [] t101482 = true := by
  decide +kernel
def t101481 : CertTree := (.conflictDup 4 7 8 11)
theorem t101481_ok : checkTreeNode 12 85 11 [1,0,5,8,10,3,4,0,6,9,2] [] [] t101481 = true := by
  decide +kernel
def t101480 : CertTree := (.conflictDup 0 2 9 11)
theorem t101480_ok : checkTreeNode 12 85 11 [1,10,5,8,0,3,4,0,6,9,2] [] [] t101480 = true := by
  decide +kernel
def t101479 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t101479_ok : checkTreeNode 12 85 11 [1,0,5,8,0,3,4,0,6,9,2] [10] [] t101479 = true := by
  decide +kernel
def t101478 : CertTree := (.dual 2 [(1,p 0x44841c6922106)] [])
theorem t101478_ok : checkTreeNode 12 85 11 [1,8,5,0,0,3,4,0,6,10,2] [] [] t101478 = true := by
  decide +kernel
def t101477 : CertTree := (.conflictDup 0 3 6 8)
theorem t101477_ok : checkTreeNode 12 85 11 [1,8,5,0,0,3,4,10,6,0,2] [] [] t101477 = true := by
  decide +kernel
def t101476 : CertTree := (.conflictDup 1 3 4 6)
theorem t101476_ok : checkTreeNode 12 85 11 [1,8,5,0,10,3,4,0,6,0,2] [] [] t101476 = true := by
  decide +kernel
def t101475 : CertTree := (.dual 4 [(1,p 0x172d4926420e21061e2948)] [])
theorem t101475_ok : checkTreeNode 12 85 11 [1,8,5,10,0,3,4,0,6,0,2] [] [] t101475 = true := by
  decide +kernel
def t101474 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t101474_ok : checkTreeNode 12 85 11 [1,8,5,0,0,3,4,0,6,0,2] [10] [] t101474 = true := by
  decide +kernel
def t63521 : CertTree := (.conflictDup 6 8 8 10)
theorem t63521_ok : checkTreeNode 12 85 10 [1,0,0,6,0,3,4,9,5,8,2] [] [] t63521 = true := by
  decide +kernel
def t63520 : CertTree := (.conflictDup 3 5 8 11)
theorem t63520_ok : checkTreeNode 12 85 10 [1,0,0,6,9,3,4,0,5,8,2] [] [] t63520 = true := by
  decide +kernel
def t63519 : CertTree := (.conflictDup 2 4 8 11)
theorem t63519_ok : checkTreeNode 12 85 10 [1,0,9,6,0,3,4,0,5,8,2] [] [] t63519 = true := by
  decide +kernel
def t63518 : CertTree := (.conflictDup 0 2 9 11)
theorem t63518_ok : checkTreeNode 12 85 10 [1,9,0,6,0,3,4,0,5,8,2] [] [] t63518 = true := by
  decide +kernel
def t63517 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t63517_ok : checkTreeNode 12 85 10 [1,0,0,6,0,3,4,0,5,8,2] [9] [] t63517 = true := by
  decide +kernel
def t63516 : CertTree := (.conflictDup 2 4 8 10)
theorem t63516_ok : checkTreeNode 12 85 10 [1,0,8,6,0,3,4,0,5,9,2] [] [] t63516 = true := by
  decide +kernel
def t63515 : CertTree := (.conflictDup 2 4 7 9)
theorem t63515_ok : checkTreeNode 12 85 10 [1,0,8,6,0,3,4,9,5,0,2] [] [] t63515 = true := by
  decide +kernel
def t63514 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t63514_ok : checkTreeNode 12 85 10 [1,0,8,6,9,3,4,0,5,0,2] [] [] t63514 = true := by
  decide +kernel
def t63513 : CertTree := (.dual 10003 [(556,p 0x2e5a924c941c4a0c3c72903146),(1111,p 0x172d49264a0e25061e3148),(3333,p 0x5294)] [])
theorem t63513_ok : checkTreeNode 12 85 10 [1,9,8,6,0,3,4,0,5,0,2] [] [] t63513 = true := by
  decide +kernel
def t63512 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t63512_ok : checkTreeNode 12 85 10 [1,0,8,6,0,3,4,0,5,0,2] [9] [] t63512 = true := by
  decide +kernel
def t63511 : CertTree := (.branch false t101509 [(2,t101510),(4,t101511),(7,t101512),(9,t101513)])
theorem t63511_ok : checkTreeNode 12 85 10 [1,8,0,6,0,3,4,0,5,0,2] [] [] t63511 = true := by
  dsimp only [t63511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101509_ok,t101510_ok,t101511_ok,t101512_ok,t101513_ok]
  decide +kernel
def t63510 : CertTree := (.conflictDup 6 8 8 10)
theorem t63510_ok : checkTreeNode 12 85 10 [1,0,6,0,0,3,4,9,5,8,2] [] [] t63510 = true := by
  decide +kernel
def t63509 : CertTree := (.dual 10000 [(312,p 0x2e5a0e2d0612828f1c831a3082),(313,p 0x2e5a0e2d0612828f1c83122082),(1250,p 0x10840910830e1882)] [])
theorem t63509_ok : checkTreeNode 12 85 10 [1,0,6,0,9,3,4,0,5,8,2] [] [] t63509 = true := by
  decide +kernel
def t63508 : CertTree := (.conflictDup 2 4 8 11)
theorem t63508_ok : checkTreeNode 12 85 10 [1,0,6,9,0,3,4,0,5,8,2] [] [] t63508 = true := by
  decide +kernel
def t63507 : CertTree := (.conflictDup 0 2 9 11)
theorem t63507_ok : checkTreeNode 12 85 10 [1,9,6,0,0,3,4,0,5,8,2] [] [] t63507 = true := by
  decide +kernel
def t63506 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t63506_ok : checkTreeNode 12 85 10 [1,0,6,0,0,3,4,0,5,8,2] [9] [] t63506 = true := by
  decide +kernel
def t63505 : CertTree := (.conflictDup 2 4 8 10)
theorem t63505_ok : checkTreeNode 12 85 10 [1,0,6,8,0,3,4,0,5,9,2] [] [] t63505 = true := by
  decide +kernel
def t63504 : CertTree := (.conflictDup 2 4 7 9)
theorem t63504_ok : checkTreeNode 12 85 10 [1,0,6,8,0,3,4,9,5,0,2] [] [] t63504 = true := by
  decide +kernel
def t63503 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t63503_ok : checkTreeNode 12 85 10 [1,0,6,8,9,3,4,0,5,0,2] [] [] t63503 = true := by
  decide +kernel
def t63502 : CertTree := (.dual 10003 [(556,p 0x2e5a924c941c4a0c3c72903146),(1111,p 0x172d49264a0e25061e3148),(3333,p 0x5294)] [])
theorem t63502_ok : checkTreeNode 12 85 10 [1,9,6,8,0,3,4,0,5,0,2] [] [] t63502 = true := by
  decide +kernel
def t63501 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t63501_ok : checkTreeNode 12 85 10 [1,0,6,8,0,3,4,0,5,0,2] [9] [] t63501 = true := by
  decide +kernel
def t63500 : CertTree := (.branch false t101504 [(3,t101505),(4,t101506),(7,t101507),(9,t101508)])
theorem t63500_ok : checkTreeNode 12 85 10 [1,8,6,0,0,3,4,0,5,0,2] [] [] t63500 = true := by
  dsimp only [t63500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101504_ok,t101505_ok,t101506_ok,t101507_ok,t101508_ok]
  decide +kernel
def t63499 : CertTree := (.branch false t101499 [(1,t101500),(2,t101501),(4,t101502),(7,t101503)])
theorem t63499_ok : checkTreeNode 12 85 10 [1,0,0,5,0,3,4,0,9,6,2] [] [] t63499 = true := by
  dsimp only [t63499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101499_ok,t101500_ok,t101501_ok,t101502_ok,t101503_ok]
  decide +kernel
def t63498 : CertTree := (.dual 9997 [(476,p 0xb96940b49c5a4c44829079a3082),(357,p 0xb96940b49c5a4c4472905922082),(1310,p 0x38a1082)] [])
theorem t63498_ok : checkTreeNode 12 85 10 [1,0,0,5,0,3,4,9,0,6,2] [] [] t63498 = true := by
  decide +kernel
def t63497 : CertTree := (.dual 10004 [(667,p 0xbae5a0e250610828841079a3082),(222,p 0x1744841c48a1082),(667,p 0x1744841c38a1082),(222,p 0x5c842038a1082)] [])
theorem t63497_ok : checkTreeNode 12 85 10 [1,0,0,5,9,3,4,0,0,6,2] [] [] t63497 = true := by
  decide +kernel
def t63496 : CertTree := (.branch false t101494 [(1,t101495),(4,t101496),(7,t101497),(8,t101498)])
theorem t63496_ok : checkTreeNode 12 85 10 [1,0,9,5,0,3,4,0,0,6,2] [] [] t63496 = true := by
  dsimp only [t63496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101494_ok,t101495_ok,t101496_ok,t101497_ok,t101498_ok]
  decide +kernel
def t63495 : CertTree := (.advance 0 2 t101493)
theorem t63495_ok : checkTreeNode 12 85 10 [1,9,0,5,0,3,4,0,0,6,2] [] [] t63495 = true := by
  dsimp only [t63495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101493_ok]
  decide +kernel
def t63494 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t63494_ok : checkTreeNode 12 85 10 [1,0,0,5,0,3,4,0,0,6,2] [9] [] t63494 = true := by
  decide +kernel
def t63493 : CertTree := (.conflictDup 5 8 8 11)
theorem t63493_ok : checkTreeNode 12 85 10 [1,0,0,5,0,3,4,9,6,8,2] [] [] t63493 = true := by
  decide +kernel
def t63492 : CertTree := (.conflictDup 4 7 8 11)
theorem t63492_ok : checkTreeNode 12 85 10 [1,0,0,5,9,3,4,0,6,8,2] [] [] t63492 = true := by
  decide +kernel
def t63491 : CertTree := (.conflictDup 2 4 8 10)
theorem t63491_ok : checkTreeNode 12 85 10 [1,0,9,5,0,3,4,0,6,8,2] [] [] t63491 = true := by
  decide +kernel
def t63490 : CertTree := (.conflictDup 0 2 9 11)
theorem t63490_ok : checkTreeNode 12 85 10 [1,9,0,5,0,3,4,0,6,8,2] [] [] t63490 = true := by
  decide +kernel
def t63489 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t63489_ok : checkTreeNode 12 85 10 [1,0,0,5,0,3,4,0,6,8,2] [9] [] t63489 = true := by
  decide +kernel
def t63488 : CertTree := (.dual 8 [(1,p 0x2e4a0e25061e394818a3122082),(1,p 0xa1082)] [])
theorem t63488_ok : checkTreeNode 12 85 10 [1,0,6,5,0,3,4,0,9,8,2] [] [] t63488 = true := by
  decide +kernel
def t63487 : CertTree := (.dual 10000 [(392,p 0x5cb4a05a4e2d262241481ca31a3082),(686,p 0x5ca4a04a4e25261e314814a3122082),(491,p 0x25290e1882)] [])
theorem t63487_ok : checkTreeNode 12 85 10 [1,0,6,5,0,3,4,9,0,8,2] [] [] t63487 = true := by
  decide +kernel
def t63486 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t63486_ok : checkTreeNode 12 85 10 [1,0,6,5,9,3,4,0,0,8,2] [] [] t63486 = true := by
  decide +kernel
def t63485 : CertTree := (.conflictDup 0 2 9 11)
theorem t63485_ok : checkTreeNode 12 85 10 [1,9,6,5,0,3,4,0,0,8,2] [] [] t63485 = true := by
  decide +kernel
def t63484 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t63484_ok : checkTreeNode 12 85 10 [1,0,6,5,0,3,4,0,0,8,2] [9] [] t63484 = true := by
  decide +kernel
def t63483 : CertTree := (.branch false t101488 [(1,t101489),(3,t101490),(4,t101491),(7,t101492)])
theorem t63483_ok : checkTreeNode 12 85 10 [1,0,5,0,0,3,4,0,9,6,2] [] [] t63483 = true := by
  dsimp only [t63483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101488_ok,t101489_ok,t101490_ok,t101491_ok,t101492_ok]
  decide +kernel
def t63482 : CertTree := (.dual 10000 [(714,p 0xb96940b49c5a4c44f1c83122082),(715,p 0x4a523c910830e1882),(714,p 0x4a522c910830e1882)] [])
theorem t63482_ok : checkTreeNode 12 85 10 [1,0,5,0,0,3,4,9,0,6,2] [] [] t63482 = true := by
  decide +kernel
def t63481 : CertTree := (.dual 10005 [(417,p 0xbae5a0e2d061682911c831e3882),(416,p 0x5d1210710830b10830e1882),(417,p 0x5d1210710830910830e1882),(417,p 0xb90840910830e1882)] [])
theorem t63481_ok : checkTreeNode 12 85 10 [1,0,5,0,9,3,4,0,0,6,2] [] [] t63481 = true := by
  decide +kernel
def t63480 : CertTree := (.branch false t101483 [(1,t101484),(4,t101485),(7,t101486),(8,t101487)])
theorem t63480_ok : checkTreeNode 12 85 10 [1,0,5,9,0,3,4,0,0,6,2] [] [] t63480 = true := by
  dsimp only [t63480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101483_ok,t101484_ok,t101485_ok,t101486_ok,t101487_ok]
  decide +kernel
def t63479 : CertTree := (.dual 10000 [(3333,p 0x2e89083884187922106),(3334,p 0x2108)] [])
theorem t63479_ok : checkTreeNode 12 85 10 [1,9,5,0,0,3,4,0,0,6,2] [] [] t63479 = true := by
  decide +kernel
def t63478 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t63478_ok : checkTreeNode 12 85 10 [1,0,5,0,0,3,4,0,0,6,2] [9] [] t63478 = true := by
  decide +kernel
def t63477 : CertTree := (.conflictDup 5 8 8 11)
theorem t63477_ok : checkTreeNode 12 85 10 [1,0,5,0,0,3,4,9,6,8,2] [] [] t63477 = true := by
  decide +kernel
def t63476 : CertTree := (.conflictDup 4 7 8 11)
theorem t63476_ok : checkTreeNode 12 85 10 [1,0,5,0,9,3,4,0,6,8,2] [] [] t63476 = true := by
  decide +kernel
def t63475 : CertTree := (.conflictDup 2 4 8 10)
theorem t63475_ok : checkTreeNode 12 85 10 [1,0,5,9,0,3,4,0,6,8,2] [] [] t63475 = true := by
  decide +kernel
def t63474 : CertTree := (.conflictDup 0 2 9 11)
theorem t63474_ok : checkTreeNode 12 85 10 [1,9,5,0,0,3,4,0,6,8,2] [] [] t63474 = true := by
  decide +kernel
def t63473 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t63473_ok : checkTreeNode 12 85 10 [1,0,5,0,0,3,4,0,6,8,2] [9] [] t63473 = true := by
  decide +kernel
def t63472 : CertTree := (.branch false t101479 [(1,t101480),(4,t101481),(7,t101482)])
theorem t63472_ok : checkTreeNode 12 85 10 [1,0,5,8,0,3,4,0,6,9,2] [] [] t63472 = true := by
  dsimp only [t63472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101479_ok,t101480_ok,t101481_ok,t101482_ok]
  decide +kernel
def t63471 : CertTree := (.conflictDup 2 4 6 8)
theorem t63471_ok : checkTreeNode 12 85 10 [1,0,5,8,0,3,4,9,6,0,2] [] [] t63471 = true := by
  decide +kernel
def t63470 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t63470_ok : checkTreeNode 12 85 10 [1,0,5,8,9,3,4,0,6,0,2] [] [] t63470 = true := by
  decide +kernel
def t63469 : CertTree := (.dual 5 [(1,p 0x172d49264a0e21061e3148)] [])
theorem t63469_ok : checkTreeNode 12 85 10 [1,9,5,8,0,3,4,0,6,0,2] [] [] t63469 = true := by
  decide +kernel
def t63468 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t63468_ok : checkTreeNode 12 85 10 [1,0,5,8,0,3,4,0,6,0,2] [9] [] t63468 = true := by
  decide +kernel
def t63467 : CertTree := (.branch false t101474 [(3,t101475),(4,t101476),(7,t101477),(9,t101478)])
theorem t63467_ok : checkTreeNode 12 85 10 [1,8,5,0,0,3,4,0,6,0,2] [] [] t63467 = true := by
  dsimp only [t63467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101474_ok,t101475_ok,t101476_ok,t101477_ok,t101478_ok]
  decide +kernel
def t63466 : CertTree := (.dual 8 [(1,p 0x2e4a0e25061e394818a3122082),(1,p 0xa1082)] [])
theorem t63466_ok : checkTreeNode 12 85 10 [1,0,5,6,0,3,4,0,9,8,2] [] [] t63466 = true := by
  decide +kernel
def t63465 : CertTree := (.dual 10000 [(392,p 0x5cb4a05a4e2d262241481ca31a3082),(686,p 0x5ca4a04a4e25261e314814a3122082),(491,p 0x25290e1882)] [])
theorem t63465_ok : checkTreeNode 12 85 10 [1,0,5,6,0,3,4,9,0,8,2] [] [] t63465 = true := by
  decide +kernel
def t63464 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t63464_ok : checkTreeNode 12 85 10 [1,0,5,6,9,3,4,0,0,8,2] [] [] t63464 = true := by
  decide +kernel
def t63463 : CertTree := (.conflictDup 0 2 9 11)
theorem t63463_ok : checkTreeNode 12 85 10 [1,9,5,6,0,3,4,0,0,8,2] [] [] t63463 = true := by
  decide +kernel
def t63462 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t63462_ok : checkTreeNode 12 85 10 [1,0,5,6,0,3,4,0,0,8,2] [9] [] t63462 = true := by
  decide +kernel
def t33900 : CertTree := (.branch false t63517 [(1,t63518),(2,t63519),(4,t63520),(7,t63521)])
theorem t33900_ok : checkTreeNode 12 85 9 [1,0,0,6,0,3,4,0,5,8,2] [] [] t33900 = true := by
  dsimp only [t33900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63517_ok,t63518_ok,t63519_ok,t63520_ok,t63521_ok]
  decide +kernel
def t33899 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t33899_ok : checkTreeNode 12 85 9 [1,0,0,6,0,3,4,8,5,0,2] [] [] t33899 = true := by
  decide +kernel
def t33898 : CertTree := (.dual 9998 [(294,p 0x172d492e5a0e290614828841079a3082),(294,p 0xb96a497290712830941469a3082),(294,p 0x2e5a924c841c38e1882),(294,p 0xb96a48942038e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t33898_ok : checkTreeNode 12 85 9 [1,0,0,6,8,3,4,0,5,0,2] [] [] t33898 = true := by
  decide +kernel
def t33897 : CertTree := (.branch false t63512 [(1,t63513),(4,t63514),(7,t63515),(9,t63516)])
theorem t33897_ok : checkTreeNode 12 85 9 [1,0,8,6,0,3,4,0,5,0,2] [] [] t33897 = true := by
  dsimp only [t33897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63512_ok,t63513_ok,t63514_ok,t63515_ok,t63516_ok]
  decide +kernel
def t33896 : CertTree := (.advance 0 2 t63511)
theorem t33896_ok : checkTreeNode 12 85 9 [1,8,0,6,0,3,4,0,5,0,2] [] [] t33896 = true := by
  dsimp only [t33896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63511_ok]
  decide +kernel
def t33895 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t33895_ok : checkTreeNode 12 85 9 [1,0,0,6,0,3,4,0,5,0,2] [8] [] t33895 = true := by
  decide +kernel
def t33894 : CertTree := (.branch false t63506 [(1,t63507),(3,t63508),(4,t63509),(7,t63510)])
theorem t33894_ok : checkTreeNode 12 85 9 [1,0,6,0,0,3,4,0,5,8,2] [] [] t33894 = true := by
  dsimp only [t33894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63506_ok,t63507_ok,t63508_ok,t63509_ok,t63510_ok]
  decide +kernel
def t33893 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t33893_ok : checkTreeNode 12 85 9 [1,0,6,0,0,3,4,8,5,0,2] [] [] t33893 = true := by
  decide +kernel
def t33892 : CertTree := (.dual 10006 [(556,p 0x172d492e5a0e2d0612828f1c831a3082),(1111,p 0x172d4922420e14840e1882)] [])
theorem t33892_ok : checkTreeNode 12 85 9 [1,0,6,0,8,3,4,0,5,0,2] [] [] t33892 = true := by
  decide +kernel
def t33891 : CertTree := (.branch false t63501 [(1,t63502),(4,t63503),(7,t63504),(9,t63505)])
theorem t33891_ok : checkTreeNode 12 85 9 [1,0,6,8,0,3,4,0,5,0,2] [] [] t33891 = true := by
  dsimp only [t33891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63501_ok,t63502_ok,t63503_ok,t63504_ok,t63505_ok]
  decide +kernel
def t33890 : CertTree := (.advance 0 2 t63500)
theorem t33890_ok : checkTreeNode 12 85 9 [1,8,6,0,0,3,4,0,5,0,2] [] [] t33890 = true := by
  dsimp only [t33890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63500_ok]
  decide +kernel
def t33889 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t33889_ok : checkTreeNode 12 85 9 [1,0,6,0,0,3,4,0,5,0,2] [8] [] t33889 = true := by
  decide +kernel
def t33888 : CertTree := (.branch false t63494 [(1,t63495),(2,t63496),(4,t63497),(7,t63498),(8,t63499)])
theorem t33888_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,4,0,0,6,2] [] [] t33888 = true := by
  dsimp only [t33888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63494_ok,t63495_ok,t63496_ok,t63497_ok,t63498_ok,t63499_ok]
  decide +kernel
def t33887 : CertTree := (.branch false t63489 [(1,t63490),(2,t63491),(4,t63492),(7,t63493)])
theorem t33887_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,4,0,6,8,2] [] [] t33887 = true := by
  dsimp only [t33887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63489_ok,t63490_ok,t63491_ok,t63492_ok,t63493_ok]
  decide +kernel
def t33886 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t33886_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,4,8,6,0,2] [] [] t33886 = true := by
  decide +kernel
def t33885 : CertTree := (.dual 9998 [(294,p 0x172d492e5a0e290614828841079a3082),(294,p 0xb96a497290712830941469a3082),(294,p 0x2e5a924c841c38e1882),(294,p 0xb96a48942038e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t33885_ok : checkTreeNode 12 85 9 [1,0,0,5,8,3,4,0,6,0,2] [] [] t33885 = true := by
  decide +kernel
def t33884 : CertTree := (.dual 8 [(1,p 0x172d492e4a0e25061e394818a3122082),(1,p 0x2d4a0a1082)] [])
theorem t33884_ok : checkTreeNode 12 85 9 [1,0,8,5,0,3,4,0,6,0,2] [] [] t33884 = true := by
  decide +kernel
def t33883 : CertTree := (.dual 10002 [(1667,p 0x172d49264a0e25061e394824418820c2),(3333,p 0x5294)] [])
theorem t33883_ok : checkTreeNode 12 85 9 [1,8,0,5,0,3,4,0,6,0,2] [] [] t33883 = true := by
  decide +kernel
def t33882 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t33882_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,4,0,6,0,2] [8] [] t33882 = true := by
  decide +kernel
def t33881 : CertTree := (.branch false t63484 [(1,t63485),(4,t63486),(7,t63487),(8,t63488)])
theorem t33881_ok : checkTreeNode 12 85 9 [1,0,6,5,0,3,4,0,0,8,2] [] [] t33881 = true := by
  dsimp only [t33881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63484_ok,t63485_ok,t63486_ok,t63487_ok,t63488_ok]
  decide +kernel
def t33880 : CertTree := (.dual 10002 [(857,p 0x172d492e520e25061e394818a3122082),(143,p 0x172d49264a0e25061e394818a3122082),(143,p 0x172d49264a0e21061e394818a3122082),(143,p 0x172d49264a0e21061e314814a3122082),(1143,p 0x2d4a0a1082)] [])
theorem t33880_ok : checkTreeNode 12 85 9 [1,0,6,5,0,3,4,0,8,0,2] [] [] t33880 = true := by
  decide +kernel
def t33879 : CertTree := (.dual 10004 [(323,p 0x175cb4a05a4e2d2622414820a31a3082),(806,p 0x175ca4a04a4e25261e314814a3122082),(484,p 0x1725290e1882)] [])
theorem t33879_ok : checkTreeNode 12 85 9 [1,0,6,5,0,3,4,8,0,0,2] [] [] t33879 = true := by
  decide +kernel
def t33878 : CertTree := (.conflictDup 2 4 4 6)
theorem t33878_ok : checkTreeNode 12 85 9 [1,0,6,5,8,3,4,0,0,0,2] [] [] t33878 = true := by
  decide +kernel
def t33877 : CertTree := (.dual 10001 [(1429,p 0x2eba64a0e21061e3148),(714,p 0x175d121071a2948),(714,p 0x5d344841c294a)] [])
theorem t33877_ok : checkTreeNode 12 85 9 [1,8,6,5,0,3,4,0,0,0,2] [] [] t33877 = true := by
  decide +kernel
def t33876 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394818a3162882),(1,p 0x2ebae4a0e21061e314814a3122082),(2,p 0x175d7210710830f18a4122082),(3,p 0xbae890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t33876_ok : checkTreeNode 12 85 9 [1,0,6,5,0,3,4,0,0,0,2] [8] [] t33876 = true := by
  decide +kernel
def t33875 : CertTree := (.branch false t63478 [(1,t63479),(3,t63480),(4,t63481),(7,t63482),(8,t63483)])
theorem t33875_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,4,0,0,6,2] [] [] t33875 = true := by
  dsimp only [t33875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63478_ok,t63479_ok,t63480_ok,t63481_ok,t63482_ok,t63483_ok]
  decide +kernel
def t33874 : CertTree := (.branch false t63473 [(1,t63474),(3,t63475),(4,t63476),(7,t63477)])
theorem t33874_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,4,0,6,8,2] [] [] t33874 = true := by
  dsimp only [t33874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63473_ok,t63474_ok,t63475_ok,t63476_ok,t63477_ok]
  decide +kernel
def t33873 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t33873_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,4,8,6,0,2] [] [] t33873 = true := by
  decide +kernel
def t33872 : CertTree := (.dual 10006 [(556,p 0x172d492e5a0e2d0612828f1c831a3082),(1111,p 0x172d4922420e14840e1882)] [])
theorem t33872_ok : checkTreeNode 12 85 9 [1,0,5,0,8,3,4,0,6,0,2] [] [] t33872 = true := by
  decide +kernel
def t33871 : CertTree := (.branch false t63468 [(1,t63469),(4,t63470),(7,t63471),(9,t63472)])
theorem t33871_ok : checkTreeNode 12 85 9 [1,0,5,8,0,3,4,0,6,0,2] [] [] t33871 = true := by
  dsimp only [t33871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63468_ok,t63469_ok,t63470_ok,t63471_ok,t63472_ok]
  decide +kernel
def t33870 : CertTree := (.advance 0 2 t63467)
theorem t33870_ok : checkTreeNode 12 85 9 [1,8,5,0,0,3,4,0,6,0,2] [] [] t33870 = true := by
  dsimp only [t33870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63467_ok]
  decide +kernel
def t33869 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t33869_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,4,0,6,0,2] [8] [] t33869 = true := by
  decide +kernel
def t33868 : CertTree := (.branch false t63462 [(1,t63463),(4,t63464),(7,t63465),(8,t63466)])
theorem t33868_ok : checkTreeNode 12 85 9 [1,0,5,6,0,3,4,0,0,8,2] [] [] t33868 = true := by
  dsimp only [t33868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63462_ok,t63463_ok,t63464_ok,t63465_ok,t63466_ok]
  decide +kernel
def t33867 : CertTree := (.dual 10002 [(857,p 0x172d492e520e25061e394818a3122082),(143,p 0x172d49264a0e25061e394818a3122082),(143,p 0x172d49264a0e21061e394818a3122082),(143,p 0x172d49264a0e21061e314814a3122082),(1143,p 0x2d4a0a1082)] [])
theorem t33867_ok : checkTreeNode 12 85 9 [1,0,5,6,0,3,4,0,8,0,2] [] [] t33867 = true := by
  decide +kernel
def t33866 : CertTree := (.dual 10004 [(323,p 0x175cb4a05a4e2d2622414820a31a3082),(806,p 0x175ca4a04a4e25261e314814a3122082),(484,p 0x1725290e1882)] [])
theorem t33866_ok : checkTreeNode 12 85 9 [1,0,5,6,0,3,4,8,0,0,2] [] [] t33866 = true := by
  decide +kernel
def t33865 : CertTree := (.conflictDup 2 4 4 6)
theorem t33865_ok : checkTreeNode 12 85 9 [1,0,5,6,8,3,4,0,0,0,2] [] [] t33865 = true := by
  decide +kernel
def t33864 : CertTree := (.dual 10001 [(1429,p 0x2eba64a0e21061e3148),(714,p 0x175d121071a2948),(714,p 0x5d344841c294a)] [])
theorem t33864_ok : checkTreeNode 12 85 9 [1,8,5,6,0,3,4,0,0,0,2] [] [] t33864 = true := by
  decide +kernel
def t33863 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394818a3162882),(1,p 0x2ebae4a0e21061e314814a3122082),(2,p 0x175d7210710830f18a4122082),(3,p 0xbae890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t33863_ok : checkTreeNode 12 85 9 [1,0,5,6,0,3,4,0,0,0,2] [8] [] t33863 = true := by
  decide +kernel
def t17057 : CertTree := (.branch false t33895 [(1,t33896),(2,t33897),(4,t33898),(7,t33899),(9,t33900)])
theorem t17057_ok : checkTreeNode 12 85 8 [1,0,0,6,0,3,4,0,5,0,2] [] [] t17057 = true := by
  dsimp only [t17057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33895_ok,t33896_ok,t33897_ok,t33898_ok,t33899_ok,t33900_ok]
  decide +kernel
def t17056 : CertTree := (.branch false t33889 [(1,t33890),(3,t33891),(4,t33892),(7,t33893),(9,t33894)])
theorem t17056_ok : checkTreeNode 12 85 8 [1,0,6,0,0,3,4,0,5,0,2] [] [] t17056 = true := by
  dsimp only [t17056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33889_ok,t33890_ok,t33891_ok,t33892_ok,t33893_ok,t33894_ok]
  decide +kernel
def t17055 : CertTree := (.advance 9 11 t33888)
theorem t17055_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,4,0,0,6,2] [] [] t17055 = true := by
  dsimp only [t17055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33888_ok]
  decide +kernel
def t17054 : CertTree := (.branch false t33882 [(1,t33883),(2,t33884),(4,t33885),(7,t33886),(9,t33887)])
theorem t17054_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,4,0,6,0,2] [] [] t17054 = true := by
  dsimp only [t17054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33882_ok,t33883_ok,t33884_ok,t33885_ok,t33886_ok,t33887_ok]
  decide +kernel
def t17053 : CertTree := (.branch false t33876 [(1,t33877),(4,t33878),(7,t33879),(8,t33880),(9,t33881)])
theorem t17053_ok : checkTreeNode 12 85 8 [1,0,6,5,0,3,4,0,0,0,2] [] [] t17053 = true := by
  dsimp only [t17053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33876_ok,t33877_ok,t33878_ok,t33879_ok,t33880_ok,t33881_ok]
  decide +kernel
def t17052 : CertTree := (.advance 9 11 t33875)
theorem t17052_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,4,0,0,6,2] [] [] t17052 = true := by
  dsimp only [t17052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33875_ok]
  decide +kernel
def t17051 : CertTree := (.branch false t33869 [(1,t33870),(3,t33871),(4,t33872),(7,t33873),(9,t33874)])
theorem t17051_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,4,0,6,0,2] [] [] t17051 = true := by
  dsimp only [t17051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33869_ok,t33870_ok,t33871_ok,t33872_ok,t33873_ok,t33874_ok]
  decide +kernel
def t17050 : CertTree := (.branch false t33863 [(1,t33864),(4,t33865),(7,t33866),(8,t33867),(9,t33868)])
theorem t17050_ok : checkTreeNode 12 85 8 [1,0,5,6,0,3,4,0,0,0,2] [] [] t17050 = true := by
  dsimp only [t17050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33863_ok,t33864_ok,t33865_ok,t33866_ok,t33867_ok,t33868_ok]
  decide +kernel
def t7949 : CertTree := (.dual 9998 [(714,p 0xb96838b41889e7922082),(715,p 0x842059238a1082),(2142,p 0x59238a1082),(715,p 0x18c6)] [])
theorem t7949_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,4,0,5,6,2] [] [] t7949 = true := by
  decide +kernel
def t7948 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c89e6962882),(1,p 0xb96a48b52079a5922082),(2,p 0xb96a48b52079a4922082),(3,p 0x5cb52469638e1882),(1,p 0x16a50b10840a1082)] [])
theorem t7948_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,4,6,5,0,2] [] [] t7948 = true := by
  decide +kernel
def t7947 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t7947_ok : checkTreeNode 12 85 7 [1,0,0,0,6,3,4,0,5,0,2] [] [] t7947 = true := by
  decide +kernel
def t7946 : CertTree := (.advance 5 7 t17057)
theorem t7946_ok : checkTreeNode 12 85 7 [1,0,0,6,0,3,4,0,5,0,2] [] [] t7946 = true := by
  dsimp only [t7946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17057_ok]
  decide +kernel
def t7945 : CertTree := (.advance 5 7 t17056)
theorem t7945_ok : checkTreeNode 12 85 7 [1,0,6,0,0,3,4,0,5,0,2] [] [] t7945 = true := by
  dsimp only [t7945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17056_ok]
  decide +kernel
def t7944 : CertTree := (.conflictDup 0 2 5 7)
theorem t7944_ok : checkTreeNode 12 85 7 [1,6,0,0,0,3,4,0,5,0,2] [] [] t7944 = true := by
  decide +kernel
def t7943 : CertTree := (.dual 48 [(2,p 0x5cb524b96838941889e6962882),(1,p 0x5cb524b92838841879a5922082),(2,p 0x5cb524b90838841879a4922082),(3,p 0x2e5a9244841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t7943_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,4,0,5,0,2] [6] [] t7943 = true := by
  decide +kernel
def t7942 : CertTree := (.advance 5 7 t17055)
theorem t7942_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,4,0,0,6,2] [] [] t7942 = true := by
  dsimp only [t7942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17055_ok]
  decide +kernel
def t7941 : CertTree := (.advance 5 7 t17054)
theorem t7941_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,4,0,6,0,2] [] [] t7941 = true := by
  dsimp only [t7941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17054_ok]
  decide +kernel
def t7940 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t7940_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,4,6,0,0,2] [] [] t7940 = true := by
  decide +kernel
def t7939 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e290614828841079a3082),(294,p 0x175d7290712830941469a3082),(294,p 0x5d74c841c38e1882),(294,p 0x175c942038e1882),(883,p 0x174c842038a1082),(882,p 0x5294)] [])
theorem t7939_ok : checkTreeNode 12 85 7 [1,0,0,5,6,3,4,0,0,0,2] [] [] t7939 = true := by
  decide +kernel
def t7938 : CertTree := (.advance 5 7 t17053)
theorem t7938_ok : checkTreeNode 12 85 7 [1,0,6,5,0,3,4,0,0,0,2] [] [] t7938 = true := by
  dsimp only [t7938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17053_ok]
  decide +kernel
def t7937 : CertTree := (.conflictDup 0 2 5 7)
theorem t7937_ok : checkTreeNode 12 85 7 [1,6,0,5,0,3,4,0,0,0,2] [] [] t7937 = true := by
  decide +kernel
def t7936 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c4472906962882),(1,p 0x5d75c941c420c3c62905922082),(2,p 0x5d75c841c420c3c62904922082),(3,p 0x2eba2420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t7936_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,4,0,0,0,2] [6] [] t7936 = true := by
  decide +kernel
def t7935 : CertTree := (.advance 5 7 t17052)
theorem t7935_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,4,0,0,6,2] [] [] t7935 = true := by
  dsimp only [t7935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17052_ok]
  decide +kernel
def t7934 : CertTree := (.advance 5 7 t17051)
theorem t7934_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,4,0,6,0,2] [] [] t7934 = true := by
  dsimp only [t7934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17051_ok]
  decide +kernel
def t7933 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t7933_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,4,6,0,0,2] [] [] t7933 = true := by
  decide +kernel
def t7932 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t7932_ok : checkTreeNode 12 85 7 [1,0,5,0,6,3,4,0,0,0,2] [] [] t7932 = true := by
  decide +kernel
def t7931 : CertTree := (.advance 5 7 t17050)
theorem t7931_ok : checkTreeNode 12 85 7 [1,0,5,6,0,3,4,0,0,0,2] [] [] t7931 = true := by
  dsimp only [t7931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17050_ok]
  decide +kernel
def t7930 : CertTree := (.conflictDup 0 2 5 7)
theorem t7930_ok : checkTreeNode 12 85 7 [1,6,5,0,0,3,4,0,0,0,2] [] [] t7930 = true := by
  decide +kernel
def t7929 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f1883162882),(1,p 0x5d75c941c420c3cd1483122082),(2,p 0x5d75c841c420c3cd1083122082),(3,p 0xbae890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t7929_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,4,0,0,0,2] [6] [] t7929 = true := by
  decide +kernel
def t3043 : CertTree := (.dual 48 [(2,p 0xbae5a505c939889e6962882),(1,p 0xbae5a504c839879a5922082),(2,p 0xbae5a5044839879a4922082),(3,p 0x2e5a5244739869638e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t3043_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,4,0,0,2] [5] [] t3043 = true := by
  decide +kernel
def t3042 : CertTree := (.conflictDup 5 7 9 11)
theorem t3042_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,4,0,0,5,2] [] [] t3042 = true := by
  decide +kernel
def t3041 : CertTree := (.branch false t7943 [(1,t7944),(2,t7945),(3,t7946),(4,t7947),(7,t7948),(9,t7949)])
theorem t3041_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,4,0,5,0,2] [] [] t3041 = true := by
  dsimp only [t3041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7943_ok,t7944_ok,t7945_ok,t7946_ok,t7947_ok,t7948_ok,t7949_ok]
  decide +kernel
def t3040 : CertTree := (.dual 9998 [(375,p 0x5d72d2816938b4989a279a3082),(312,p 0x5d72d2816938b49889e6922082),(250,p 0x5cb4a469638e1882),(438,p 0x5c94a459238e1882),(187,p 0x1725291238e1882),(438,p 0x5a9410840a1082)] [])
theorem t3040_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,4,5,0,0,2] [] [] t3040 = true := by
  decide +kernel
def t3039 : CertTree := (.dual 9998 [(185,p 0x5d75cb41c5a0c2d052e8a24082),(185,p 0x5d75cb41c5a0c2d052279e3882),(1297,p 0x175d121071638e1882)] [])
theorem t3039_ok : checkTreeNode 12 85 6 [1,0,0,0,5,3,4,0,0,0,2] [] [] t3039 = true := by
  decide +kernel
def t3038 : CertTree := (.branch false t7936 [(1,t7937),(2,t7938),(4,t7939),(7,t7940),(8,t7941),(9,t7942)])
theorem t3038_ok : checkTreeNode 12 85 6 [1,0,0,5,0,3,4,0,0,0,2] [] [] t3038 = true := by
  dsimp only [t3038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7936_ok,t7937_ok,t7938_ok,t7939_ok,t7940_ok,t7941_ok,t7942_ok]
  decide +kernel
def t3037 : CertTree := (.branch false t7929 [(1,t7930),(3,t7931),(4,t7932),(7,t7933),(8,t7934),(9,t7935)])
theorem t3037_ok : checkTreeNode 12 85 6 [1,0,5,0,0,3,4,0,0,0,2] [] [] t3037 = true := by
  dsimp only [t3037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7929_ok,t7930_ok,t7931_ok,t7932_ok,t7933_ok,t7934_ok,t7935_ok]
  decide +kernel
end Pure12L85
