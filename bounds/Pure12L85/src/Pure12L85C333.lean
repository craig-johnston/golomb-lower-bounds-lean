import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t195668 : CertTree := (.conflictDup 4 7 8 11)
theorem t195668_ok : checkTreeNode 12 85 14 [1,6,4,0,8,9,3,0,5,13,2] [] [] t195668 = true := by
  decide +kernel
def t195667 : CertTree := (.dual 8 [(1,p 0x5cb52458a41842082102),(1,p 0x172d49122106)] [])
theorem t195667_ok : checkTreeNode 12 85 14 [1,6,4,0,8,9,3,13,5,0,2] [] [] t195667 = true := by
  decide +kernel
def t195666 : CertTree := (.conflictDup 2 4 4 6)
theorem t195666_ok : checkTreeNode 12 85 14 [1,6,4,13,8,9,3,0,5,0,2] [] [] t195666 = true := by
  decide +kernel
def t195665 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t195665_ok : checkTreeNode 12 85 14 [1,6,4,0,8,9,3,0,5,0,2] [13] [] t195665 = true := by
  decide +kernel
def t175057 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t175057_ok : checkTreeNode 12 85 13 [1,0,4,0,9,7,3,12,5,6,2] [] [] t175057 = true := by
  decide +kernel
def t175056 : CertTree := (.conflictDup 2 4 4 6)
theorem t175056_ok : checkTreeNode 12 85 13 [1,0,4,12,9,7,3,0,5,6,2] [] [] t175056 = true := by
  decide +kernel
def t175055 : CertTree := (.conflictDup 0 2 8 11)
theorem t175055_ok : checkTreeNode 12 85 13 [1,12,4,0,9,7,3,0,5,6,2] [] [] t175055 = true := by
  decide +kernel
def t175054 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t175054_ok : checkTreeNode 12 85 13 [1,0,4,0,9,7,3,0,5,6,2] [12] [] t175054 = true := by
  decide +kernel
def t175053 : CertTree := (.branch false t195665 [(3,t195666),(7,t195667),(9,t195668)])
theorem t175053_ok : checkTreeNode 12 85 13 [1,6,4,0,8,9,3,0,5,0,2] [] [] t175053 = true := by
  dsimp only [t175053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195665_ok,t195666_ok,t195667_ok,t195668_ok]
  decide +kernel
def t141330 : CertTree := (.branch false t175054 [(1,t175055),(3,t175056),(7,t175057)])
theorem t141330_ok : checkTreeNode 12 85 12 [1,0,4,0,9,7,3,0,5,6,2] [] [] t141330 = true := by
  dsimp only [t141330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175054_ok,t175055_ok,t175056_ok,t175057_ok]
  decide +kernel
def t141329 : CertTree := (.advance 5 7 t175053)
theorem t141329_ok : checkTreeNode 12 85 12 [1,6,4,0,8,9,3,0,5,0,2] [] [] t141329 = true := by
  dsimp only [t141329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175053_ok]
  decide +kernel
def t102326 : CertTree := (.advance 8 10 t141330)
theorem t102326_ok : checkTreeNode 12 85 11 [1,0,4,0,9,7,3,0,5,6,2] [] [] t102326 = true := by
  dsimp only [t102326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141330_ok]
  decide +kernel
def t102325 : CertTree := (.conflictDup 6 8 8 11)
theorem t102325_ok : checkTreeNode 12 85 11 [1,0,4,0,7,9,3,10,5,6,2] [] [] t102325 = true := by
  decide +kernel
def t102324 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t102324_ok : checkTreeNode 12 85 11 [1,0,4,10,7,9,3,0,5,6,2] [] [] t102324 = true := by
  decide +kernel
def t102323 : CertTree := (.conflictDup 0 2 8 10)
theorem t102323_ok : checkTreeNode 12 85 11 [1,10,4,0,7,9,3,0,5,6,2] [] [] t102323 = true := by
  decide +kernel
def t102322 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t102322_ok : checkTreeNode 12 85 11 [1,0,4,0,7,9,3,0,5,6,2] [10] [] t102322 = true := by
  decide +kernel
def t102321 : CertTree := (.advance 0 3 t141329)
theorem t102321_ok : checkTreeNode 12 85 11 [1,6,4,0,8,9,3,0,5,0,2] [] [] t102321 = true := by
  dsimp only [t102321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141329_ok]
  decide +kernel
def t64302 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t64302_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,3,9,5,6,2] [] [] t64302 = true := by
  decide +kernel
def t64301 : CertTree := (.advance 5 7 t102326)
theorem t64301_ok : checkTreeNode 12 85 10 [1,0,4,0,9,7,3,0,5,6,2] [] [] t64301 = true := by
  dsimp only [t64301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102326_ok]
  decide +kernel
def t64300 : CertTree := (.conflictDup 2 4 8 11)
theorem t64300_ok : checkTreeNode 12 85 10 [1,0,4,9,0,7,3,0,5,6,2] [] [] t64300 = true := by
  decide +kernel
def t64299 : CertTree := (.conflictDup 1 3 8 11)
theorem t64299_ok : checkTreeNode 12 85 10 [1,9,4,0,0,7,3,0,5,6,2] [] [] t64299 = true := by
  decide +kernel
def t64298 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t64298_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,3,0,5,6,2] [9] [] t64298 = true := by
  decide +kernel
def t64297 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64297_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,3,9,5,6,2] [] [] t64297 = true := by
  decide +kernel
def t64296 : CertTree := (.branch false t102322 [(1,t102323),(3,t102324),(7,t102325)])
theorem t64296_ok : checkTreeNode 12 85 10 [1,0,4,0,7,9,3,0,5,6,2] [] [] t64296 = true := by
  dsimp only [t64296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102322_ok,t102323_ok,t102324_ok,t102325_ok]
  decide +kernel
def t64295 : CertTree := (.conflictDup 2 4 8 11)
theorem t64295_ok : checkTreeNode 12 85 10 [1,0,4,9,7,0,3,0,5,6,2] [] [] t64295 = true := by
  decide +kernel
def t64294 : CertTree := (.conflictDup 1 3 8 11)
theorem t64294_ok : checkTreeNode 12 85 10 [1,9,4,0,7,0,3,0,5,6,2] [] [] t64294 = true := by
  decide +kernel
def t64293 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t64293_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,3,0,5,6,2] [9] [] t64293 = true := by
  decide +kernel
def t64292 : CertTree := (.conflictDup 1 3 9 11)
theorem t64292_ok : checkTreeNode 12 85 10 [1,7,4,0,6,0,3,0,5,9,2] [] [] t64292 = true := by
  decide +kernel
def t64291 : CertTree := (.conflictDup 0 3 6 8)
theorem t64291_ok : checkTreeNode 12 85 10 [1,7,4,0,6,0,3,9,5,0,2] [] [] t64291 = true := by
  decide +kernel
def t64290 : CertTree := (.conflictDup 0 3 5 7)
theorem t64290_ok : checkTreeNode 12 85 10 [1,7,4,0,6,9,3,0,5,0,2] [] [] t64290 = true := by
  decide +kernel
def t64289 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t64289_ok : checkTreeNode 12 85 10 [1,7,4,9,6,0,3,0,5,0,2] [] [] t64289 = true := by
  decide +kernel
def t64288 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64288_ok : checkTreeNode 12 85 10 [1,7,4,0,6,0,3,0,5,0,2] [9] [] t64288 = true := by
  decide +kernel
def t64287 : CertTree := (.conflictDup 0 3 9 11)
theorem t64287_ok : checkTreeNode 12 85 10 [1,6,4,0,8,0,3,0,5,9,2] [] [] t64287 = true := by
  decide +kernel
def t64286 : CertTree := (.dual 10001 [(147,p 0xb96a48b5205a8e4c931478c41852082902),(882,p 0xb96a48b5205a8e4c831458a41852082902),(442,p 0xb96a4911cc5162106)] [])
theorem t64286_ok : checkTreeNode 12 85 10 [1,6,4,0,8,0,3,9,5,0,2] [] [] t64286 = true := by
  decide +kernel
def t64285 : CertTree := (.advance 1 3 t102321)
theorem t64285_ok : checkTreeNode 12 85 10 [1,6,4,0,8,9,3,0,5,0,2] [] [] t64285 = true := by
  dsimp only [t64285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102321_ok]
  decide +kernel
def t64284 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t64284_ok : checkTreeNode 12 85 10 [1,6,4,9,8,0,3,0,5,0,2] [] [] t64284 = true := by
  decide +kernel
def t64283 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64283_ok : checkTreeNode 12 85 10 [1,6,4,0,8,0,3,0,5,0,2] [9] [] t64283 = true := by
  decide +kernel
def t34384 : CertTree := (.branch false t64298 [(1,t64299),(3,t64300),(4,t64301),(7,t64302)])
theorem t34384_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,3,0,5,6,2] [] [] t34384 = true := by
  dsimp only [t34384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64298_ok,t64299_ok,t64300_ok,t64301_ok,t64302_ok]
  decide +kernel
def t34383 : CertTree := (.branch false t64293 [(1,t64294),(3,t64295),(5,t64296),(7,t64297)])
theorem t34383_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,3,0,5,6,2] [] [] t34383 = true := by
  dsimp only [t34383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64293_ok,t64294_ok,t64295_ok,t64296_ok,t64297_ok]
  decide +kernel
def t34382 : CertTree := (.dual 10 [(1,p 0x2e5a0e25061e39481ca3122082),(1,p 0x14a50e1882)] [])
theorem t34382_ok : checkTreeNode 12 85 9 [1,0,4,7,0,6,3,0,5,8,2] [] [] t34382 = true := by
  decide +kernel
def t34381 : CertTree := (.conflictDup 2 4 6 8)
theorem t34381_ok : checkTreeNode 12 85 9 [1,0,4,7,0,6,3,8,5,0,2] [] [] t34381 = true := by
  decide +kernel
def t34380 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t34380_ok : checkTreeNode 12 85 9 [1,0,4,7,8,6,3,0,5,0,2] [] [] t34380 = true := by
  decide +kernel
def t34379 : CertTree := (.conflictDup 0 2 5 7)
theorem t34379_ok : checkTreeNode 12 85 9 [1,8,4,7,0,6,3,0,5,0,2] [] [] t34379 = true := by
  decide +kernel
def t34378 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t34378_ok : checkTreeNode 12 85 9 [1,0,4,7,0,6,3,0,5,0,2] [8] [] t34378 = true := by
  decide +kernel
def t34377 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t34377_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,3,8,5,7,2] [] [] t34377 = true := by
  decide +kernel
def t34376 : CertTree := (.conflictDup 4 6 8 11)
theorem t34376_ok : checkTreeNode 12 85 9 [1,0,4,0,6,8,3,0,5,7,2] [] [] t34376 = true := by
  decide +kernel
def t34375 : CertTree := (.conflictDup 3 5 8 11)
theorem t34375_ok : checkTreeNode 12 85 9 [1,0,4,8,6,0,3,0,5,7,2] [] [] t34375 = true := by
  decide +kernel
def t34374 : CertTree := (.conflictDup 0 2 9 11)
theorem t34374_ok : checkTreeNode 12 85 9 [1,8,4,0,6,0,3,0,5,7,2] [] [] t34374 = true := by
  decide +kernel
def t34373 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t34373_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,3,0,5,7,2] [8] [] t34373 = true := by
  decide +kernel
def t34372 : CertTree := (.branch false t64288 [(3,t64289),(5,t64290),(7,t64291),(9,t64292)])
theorem t34372_ok : checkTreeNode 12 85 9 [1,7,4,0,6,0,3,0,5,0,2] [] [] t34372 = true := by
  dsimp only [t34372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64288_ok,t64289_ok,t64290_ok,t64291_ok,t64292_ok]
  decide +kernel
def t34371 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t34371_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,3,8,5,7,2] [] [] t34371 = true := by
  decide +kernel
def t34370 : CertTree := (.dual 10 [(1,p 0x2e5a0e25061e39481ca3122082),(1,p 0x14a50e1882)] [])
theorem t34370_ok : checkTreeNode 12 85 9 [1,0,4,6,0,8,3,0,5,7,2] [] [] t34370 = true := by
  decide +kernel
def t34369 : CertTree := (.conflictDup 3 5 8 11)
theorem t34369_ok : checkTreeNode 12 85 9 [1,0,4,6,8,0,3,0,5,7,2] [] [] t34369 = true := by
  decide +kernel
def t34368 : CertTree := (.conflictDup 0 2 9 11)
theorem t34368_ok : checkTreeNode 12 85 9 [1,8,4,6,0,0,3,0,5,7,2] [] [] t34368 = true := by
  decide +kernel
def t34367 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t34367_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,3,0,5,7,2] [8] [] t34367 = true := by
  decide +kernel
def t34366 : CertTree := (.conflictDup 1 3 9 11)
theorem t34366_ok : checkTreeNode 12 85 9 [1,6,4,0,0,0,3,0,5,8,2] [] [] t34366 = true := by
  decide +kernel
def t34365 : CertTree := (.conflictDup 0 3 6 8)
theorem t34365_ok : checkTreeNode 12 85 9 [1,6,4,0,0,0,3,8,5,0,2] [] [] t34365 = true := by
  decide +kernel
def t34364 : CertTree := (.conflictDup 0 3 5 7)
theorem t34364_ok : checkTreeNode 12 85 9 [1,6,4,0,0,8,3,0,5,0,2] [] [] t34364 = true := by
  decide +kernel
def t34363 : CertTree := (.branch false t64283 [(3,t64284),(5,t64285),(7,t64286),(9,t64287)])
theorem t34363_ok : checkTreeNode 12 85 9 [1,6,4,0,8,0,3,0,5,0,2] [] [] t34363 = true := by
  dsimp only [t34363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64283_ok,t64284_ok,t64285_ok,t64286_ok,t64287_ok]
  decide +kernel
def t34362 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t34362_ok : checkTreeNode 12 85 9 [1,6,4,8,0,0,3,0,5,0,2] [] [] t34362 = true := by
  decide +kernel
def t34361 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t34361_ok : checkTreeNode 12 85 9 [1,6,4,0,0,0,3,0,5,0,2] [8] [] t34361 = true := by
  decide +kernel
def t17365 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t17365_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,3,7,5,6,2] [] [] t17365 = true := by
  decide +kernel
def t17364 : CertTree := (.advance 9 11 t34384)
theorem t17364_ok : checkTreeNode 12 85 8 [1,0,4,0,0,7,3,0,5,6,2] [] [] t17364 = true := by
  dsimp only [t17364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34384_ok]
  decide +kernel
def t17363 : CertTree := (.advance 9 11 t34383)
theorem t17363_ok : checkTreeNode 12 85 8 [1,0,4,0,7,0,3,0,5,6,2] [] [] t17363 = true := by
  dsimp only [t17363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34383_ok]
  decide +kernel
def t17362 : CertTree := (.conflictDup 2 4 8 10)
theorem t17362_ok : checkTreeNode 12 85 8 [1,0,4,7,0,0,3,0,5,6,2] [] [] t17362 = true := by
  decide +kernel
def t17361 : CertTree := (.conflictDup 0 2 9 11)
theorem t17361_ok : checkTreeNode 12 85 8 [1,7,4,0,0,0,3,0,5,6,2] [] [] t17361 = true := by
  decide +kernel
def t17360 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t17360_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,3,0,5,6,2] [7] [] t17360 = true := by
  decide +kernel
def t17359 : CertTree := (.conflictDup 5 7 9 11)
theorem t17359_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,3,0,5,7,2] [] [] t17359 = true := by
  decide +kernel
def t17358 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t17358_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,3,7,5,0,2] [] [] t17358 = true := by
  decide +kernel
def t17357 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t17357_ok : checkTreeNode 12 85 8 [1,0,4,0,7,6,3,0,5,0,2] [] [] t17357 = true := by
  decide +kernel
def t17356 : CertTree := (.branch false t34378 [(1,t34379),(4,t34380),(7,t34381),(9,t34382)])
theorem t17356_ok : checkTreeNode 12 85 8 [1,0,4,7,0,6,3,0,5,0,2] [] [] t17356 = true := by
  dsimp only [t17356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34378_ok,t34379_ok,t34380_ok,t34381_ok,t34382_ok]
  decide +kernel
def t17355 : CertTree := (.dual 10003 [(143,p 0x172d492e5a0e2d062678e41872083902),(1143,p 0x172d49264a0e21061e58841842082102),(95,p 0x5cb52499283884187922106),(905,p 0x2e5a9244841c7922106)] [])
theorem t17355_ok : checkTreeNode 12 85 8 [1,7,4,0,0,6,3,0,5,0,2] [] [] t17355 = true := by
  decide +kernel
def t17354 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t17354_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,3,0,5,0,2] [7] [] t17354 = true := by
  decide +kernel
def t17353 : CertTree := (.branch false t34373 [(1,t34374),(3,t34375),(5,t34376),(7,t34377)])
theorem t17353_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,3,0,5,7,2] [] [] t17353 = true := by
  dsimp only [t17353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34373_ok,t34374_ok,t34375_ok,t34376_ok,t34377_ok]
  decide +kernel
def t17352 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t17352_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,3,7,5,0,2] [] [] t17352 = true := by
  decide +kernel
def t17351 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t17351_ok : checkTreeNode 12 85 8 [1,0,4,0,6,7,3,0,5,0,2] [] [] t17351 = true := by
  decide +kernel
def t17350 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t17350_ok : checkTreeNode 12 85 8 [1,0,4,7,6,0,3,0,5,0,2] [] [] t17350 = true := by
  decide +kernel
def t17349 : CertTree := (.advance 0 2 t34372)
theorem t17349_ok : checkTreeNode 12 85 8 [1,7,4,0,6,0,3,0,5,0,2] [] [] t17349 = true := by
  dsimp only [t17349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34372_ok]
  decide +kernel
def t17348 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t17348_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,3,0,5,0,2] [7] [] t17348 = true := by
  decide +kernel
def t17347 : CertTree := (.branch false t34367 [(1,t34368),(4,t34369),(5,t34370),(7,t34371)])
theorem t17347_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,3,0,5,7,2] [] [] t17347 = true := by
  dsimp only [t17347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34367_ok,t34368_ok,t34369_ok,t34370_ok,t34371_ok]
  decide +kernel
def t17346 : CertTree := (.conflictDup 2 4 6 8)
theorem t17346_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,3,7,5,0,2] [] [] t17346 = true := by
  decide +kernel
def t17345 : CertTree := (.conflictDup 2 4 5 7)
theorem t17345_ok : checkTreeNode 12 85 8 [1,0,4,6,0,7,3,0,5,0,2] [] [] t17345 = true := by
  decide +kernel
def t17344 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t17344_ok : checkTreeNode 12 85 8 [1,0,4,6,7,0,3,0,5,0,2] [] [] t17344 = true := by
  decide +kernel
def t17343 : CertTree := (.dual 2 [(1,p 0x5a9444841c7962948)] [])
theorem t17343_ok : checkTreeNode 12 85 8 [1,7,4,6,0,0,3,0,5,0,2] [] [] t17343 = true := by
  decide +kernel
def t17342 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394818a3162882),(1,p 0x2e5a925c941c89e314814a3122082),(2,p 0x172d492e420e44f18a4122082),(3,p 0x172d4922420e3cd14a40e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t17342_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,3,0,5,0,2] [7] [] t17342 = true := by
  decide +kernel
def t17341 : CertTree := (.branch false t34361 [(3,t34362),(4,t34363),(5,t34364),(7,t34365),(9,t34366)])
theorem t17341_ok : checkTreeNode 12 85 8 [1,6,4,0,0,0,3,0,5,0,2] [] [] t17341 = true := by
  dsimp only [t17341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34361_ok,t34362_ok,t34363_ok,t34364_ok,t34365_ok,t34366_ok]
  decide +kernel
def t8078 : CertTree := (.branch false t17360 [(1,t17361),(3,t17362),(4,t17363),(5,t17364),(7,t17365)])
theorem t8078_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,3,0,5,6,2] [] [] t8078 = true := by
  dsimp only [t8078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17360_ok,t17361_ok,t17362_ok,t17363_ok,t17364_ok,t17365_ok]
  decide +kernel
def t8077 : CertTree := (.dual 9998 [(526,p 0x2e5a922d4816a39344f1883162882),(181,p 0x2e5a922d4816a39344b1483162882),(115,p 0x2e5a922d4816a39344b1483122082),(181,p 0x2e5a922d4816a39144b1483122082),(148,p 0x16a5112c910830e1882),(148,p 0x5a9444b10840e1882),(543,p 0x5a9434b10840a1082),(148,p 0x16a50d14a50a1082)] [])
theorem t8077_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,3,6,5,0,2] [] [] t8077 = true := by
  decide +kernel
def t8076 : CertTree := (.branch false t17354 [(1,t17355),(3,t17356),(4,t17357),(7,t17358),(9,t17359)])
theorem t8076_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,3,0,5,0,2] [] [] t8076 = true := by
  dsimp only [t8076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17354_ok,t17355_ok,t17356_ok,t17357_ok,t17358_ok,t17359_ok]
  decide +kernel
def t8075 : CertTree := (.branch false t17348 [(1,t17349),(3,t17350),(5,t17351),(7,t17352),(9,t17353)])
theorem t8075_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,3,0,5,0,2] [] [] t8075 = true := by
  dsimp only [t8075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17348_ok,t17349_ok,t17350_ok,t17351_ok,t17352_ok,t17353_ok]
  decide +kernel
def t8074 : CertTree := (.branch false t17342 [(1,t17343),(4,t17344),(5,t17345),(7,t17346),(9,t17347)])
theorem t8074_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,3,0,5,0,2] [] [] t8074 = true := by
  dsimp only [t8074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17342_ok,t17343_ok,t17344_ok,t17345_ok,t17346_ok,t17347_ok]
  decide +kernel
def t8073 : CertTree := (.advance 0 2 t17341)
theorem t8073_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,3,0,5,0,2] [] [] t8073 = true := by
  dsimp only [t8073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17341_ok]
  decide +kernel
def t8072 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t8072_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,3,0,5,0,2] [6] [] t8072 = true := by
  decide +kernel
def t3074 : CertTree := (.branch false t8072 [(1,t8073),(3,t8074),(4,t8075),(5,t8076),(7,t8077),(9,t8078)])
theorem t3074_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,3,0,5,0,2] [] [] t3074 = true := by
  dsimp only [t3074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8072_ok,t8073_ok,t8074_ok,t8075_ok,t8076_ok,t8077_ok,t8078_ok]
  decide +kernel
end Pure12L85
