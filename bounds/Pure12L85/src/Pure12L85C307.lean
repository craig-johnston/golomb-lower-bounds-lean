import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205333 : CertTree := (.conflictDup 3 6 7 11)
theorem t205333_ok : checkTreeNode 12 85 15 [1,0,8,12,3,10,6,14,4,5,2] [] [] t205333 = true := by
  decide +kernel
def t205332 : CertTree := (.conflictDup 0 2 3 5)
theorem t205332_ok : checkTreeNode 12 85 15 [1,14,8,12,3,10,6,0,4,5,2] [] [] t205332 = true := by
  decide +kernel
def t205331 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t205331_ok : checkTreeNode 12 85 15 [1,0,8,12,3,10,6,0,4,5,2] [14] [] t205331 = true := by
  decide +kernel
def t194758 : CertTree := (.branch false t205331 [(1,t205332),(7,t205333)])
theorem t194758_ok : checkTreeNode 12 85 14 [1,0,8,12,3,10,6,0,4,5,2] [] [] t194758 = true := by
  dsimp only [t194758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205331_ok,t205332_ok,t205333_ok]
  decide +kernel
def t173402 : CertTree := (.conflictDup 5 7 7 9)
theorem t173402_ok : checkTreeNode 12 85 13 [1,0,8,0,3,10,6,12,4,5,2] [] [] t173402 = true := by
  decide +kernel
def t173401 : CertTree := (.advance 4 6 t194758)
theorem t173401_ok : checkTreeNode 12 85 13 [1,0,8,12,3,10,6,0,4,5,2] [] [] t173401 = true := by
  dsimp only [t173401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194758_ok]
  decide +kernel
def t173400 : CertTree := (.conflictDup 0 2 4 6)
theorem t173400_ok : checkTreeNode 12 85 13 [1,12,8,0,3,10,6,0,4,5,2] [] [] t173400 = true := by
  decide +kernel
def t173399 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t173399_ok : checkTreeNode 12 85 13 [1,0,8,0,3,10,6,0,4,5,2] [12] [] t173399 = true := by
  decide +kernel
def t173398 : CertTree := (.conflictDup 2 5 7 10)
theorem t173398_ok : checkTreeNode 12 85 13 [1,0,8,10,3,0,6,12,4,5,2] [] [] t173398 = true := by
  decide +kernel
def t173397 : CertTree := (.conflictDup 2 4 5 7)
theorem t173397_ok : checkTreeNode 12 85 13 [1,0,8,10,3,12,6,0,4,5,2] [] [] t173397 = true := by
  decide +kernel
def t173396 : CertTree := (.conflictDup 0 2 3 5)
theorem t173396_ok : checkTreeNode 12 85 13 [1,12,8,10,3,0,6,0,4,5,2] [] [] t173396 = true := by
  decide +kernel
def t173395 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t173395_ok : checkTreeNode 12 85 13 [1,0,8,10,3,0,6,0,4,5,2] [12] [] t173395 = true := by
  decide +kernel
def t173394 : CertTree := (.conflictDup 4 7 7 10)
theorem t173394_ok : checkTreeNode 12 85 13 [1,0,6,0,3,10,8,12,4,5,2] [] [] t173394 = true := by
  decide +kernel
def t173393 : CertTree := (.conflictDup 2 4 5 7)
theorem t173393_ok : checkTreeNode 12 85 13 [1,0,6,12,3,10,8,0,4,5,2] [] [] t173393 = true := by
  decide +kernel
def t173392 : CertTree := (.conflictDup 1 3 5 7)
theorem t173392_ok : checkTreeNode 12 85 13 [1,12,6,0,3,10,8,0,4,5,2] [] [] t173392 = true := by
  decide +kernel
def t173391 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t173391_ok : checkTreeNode 12 85 13 [1,0,6,0,3,10,8,0,4,5,2] [12] [] t173391 = true := by
  decide +kernel
def t173390 : CertTree := (.conflictDup 3 6 7 10)
theorem t173390_ok : checkTreeNode 12 85 13 [1,6,0,10,3,8,0,5,4,12,2] [] [] t173390 = true := by
  decide +kernel
def t173389 : CertTree := (.conflictDup 3 6 6 9)
theorem t173389_ok : checkTreeNode 12 85 13 [1,6,0,10,3,8,12,5,4,0,2] [] [] t173389 = true := by
  decide +kernel
def t173388 : CertTree := (.dual 10000 [(1250,p 0x5cb5245a9054839841ca),(1250,p 0x5294)] [])
theorem t173388_ok : checkTreeNode 12 85 13 [1,6,12,10,3,8,0,5,4,0,2] [] [] t173388 = true := by
  decide +kernel
def t173387 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t173387_ok : checkTreeNode 12 85 13 [1,6,0,10,3,8,0,5,4,0,2] [12] [] t173387 = true := by
  decide +kernel
def t173386 : CertTree := (.conflictDup 1 3 8 10)
theorem t173386_ok : checkTreeNode 12 85 13 [1,6,10,0,3,8,0,5,4,12,2] [] [] t173386 = true := by
  decide +kernel
def t173385 : CertTree := (.conflictDup 0 3 6 8)
theorem t173385_ok : checkTreeNode 12 85 13 [1,6,10,0,3,8,12,5,4,0,2] [] [] t173385 = true := by
  decide +kernel
def t173384 : CertTree := (.dual 10002 [(357,p 0x5cb5245a905c939841ca),(1072,p 0x5cb5245a904c839839ca),(714,p 0x5294)] [])
theorem t173384_ok : checkTreeNode 12 85 13 [1,6,10,12,3,8,0,5,4,0,2] [] [] t173384 = true := by
  decide +kernel
def t173383 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t173383_ok : checkTreeNode 12 85 13 [1,6,10,0,3,8,0,5,4,0,2] [12] [] t173383 = true := by
  decide +kernel
def t173382 : CertTree := (.conflictDup 3 6 7 10)
theorem t173382_ok : checkTreeNode 12 85 13 [1,6,0,8,3,10,0,5,4,12,2] [] [] t173382 = true := by
  decide +kernel
def t173381 : CertTree := (.conflictDup 3 6 6 9)
theorem t173381_ok : checkTreeNode 12 85 13 [1,6,0,8,3,10,12,5,4,0,2] [] [] t173381 = true := by
  decide +kernel
def t173380 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t173380_ok : checkTreeNode 12 85 13 [1,6,12,8,3,10,0,5,4,0,2] [] [] t173380 = true := by
  decide +kernel
def t173379 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t173379_ok : checkTreeNode 12 85 13 [1,6,0,8,3,10,0,5,4,0,2] [12] [] t173379 = true := by
  decide +kernel
def t139211 : CertTree := (.branch false t173399 [(1,t173400),(3,t173401),(7,t173402)])
theorem t139211_ok : checkTreeNode 12 85 12 [1,0,8,0,3,10,6,0,4,5,2] [] [] t139211 = true := by
  dsimp only [t139211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173399_ok,t173400_ok,t173401_ok,t173402_ok]
  decide +kernel
def t139210 : CertTree := (.branch false t173395 [(1,t173396),(5,t173397),(7,t173398)])
theorem t139210_ok : checkTreeNode 12 85 12 [1,0,8,10,3,0,6,0,4,5,2] [] [] t139210 = true := by
  dsimp only [t139210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173395_ok,t173396_ok,t173397_ok,t173398_ok]
  decide +kernel
def t139209 : CertTree := (.branch false t173391 [(1,t173392),(3,t173393),(7,t173394)])
theorem t139209_ok : checkTreeNode 12 85 12 [1,0,6,0,3,10,8,0,4,5,2] [] [] t139209 = true := by
  dsimp only [t139209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173391_ok,t173392_ok,t173393_ok,t173394_ok]
  decide +kernel
def t139208 : CertTree := (.branch false t173387 [(2,t173388),(6,t173389),(9,t173390)])
theorem t139208_ok : checkTreeNode 12 85 12 [1,6,0,10,3,8,0,5,4,0,2] [] [] t139208 = true := by
  dsimp only [t139208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173387_ok,t173388_ok,t173389_ok,t173390_ok]
  decide +kernel
def t139207 : CertTree := (.branch false t173383 [(3,t173384),(6,t173385),(9,t173386)])
theorem t139207_ok : checkTreeNode 12 85 12 [1,6,10,0,3,8,0,5,4,0,2] [] [] t139207 = true := by
  dsimp only [t139207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173383_ok,t173384_ok,t173385_ok,t173386_ok]
  decide +kernel
def t139206 : CertTree := (.branch false t173379 [(2,t173380),(6,t173381),(9,t173382)])
theorem t139206_ok : checkTreeNode 12 85 12 [1,6,0,8,3,10,0,5,4,0,2] [] [] t139206 = true := by
  dsimp only [t139206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173379_ok,t173380_ok,t173381_ok,t173382_ok]
  decide +kernel
def t139205 : CertTree := (.conflictDup 4 6 9 11)
theorem t139205_ok : checkTreeNode 12 85 12 [1,6,8,0,3,10,0,5,4,11,2] [] [] t139205 = true := by
  decide +kernel
def t139204 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t139204_ok : checkTreeNode 12 85 12 [1,6,8,0,3,10,11,5,4,0,2] [] [] t139204 = true := by
  decide +kernel
def t139203 : CertTree := (.conflictDup 1 3 3 5)
theorem t139203_ok : checkTreeNode 12 85 12 [1,6,8,11,3,10,0,5,4,0,2] [] [] t139203 = true := by
  decide +kernel
def t139202 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t139202_ok : checkTreeNode 12 85 12 [1,6,8,0,3,10,0,5,4,0,2] [11] [] t139202 = true := by
  decide +kernel
def t139201 : CertTree := (.conflictDup 6 8 8 11)
theorem t139201_ok : checkTreeNode 12 85 12 [1,7,0,6,3,0,5,11,4,10,2] [] [] t139201 = true := by
  decide +kernel
def t139200 : CertTree := (.conflictDup 5 7 8 11)
theorem t139200_ok : checkTreeNode 12 85 12 [1,7,0,6,3,11,5,0,4,10,2] [] [] t139200 = true := by
  decide +kernel
def t139199 : CertTree := (.dual 6 [(1,p 0x2e4a0e3c73143988)] [])
theorem t139199_ok : checkTreeNode 12 85 12 [1,7,11,6,3,0,5,0,4,10,2] [] [] t139199 = true := by
  decide +kernel
def t139198 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t139198_ok : checkTreeNode 12 85 12 [1,7,0,6,3,0,5,0,4,10,2] [11] [] t139198 = true := by
  decide +kernel
def t139197 : CertTree := (.conflictDup 1 3 7 9)
theorem t139197_ok : checkTreeNode 12 85 12 [1,6,9,0,3,0,5,11,4,8,2] [] [] t139197 = true := by
  decide +kernel
def t139196 : CertTree := (.conflictDup 4 6 8 11)
theorem t139196_ok : checkTreeNode 12 85 12 [1,6,9,0,3,11,5,0,4,8,2] [] [] t139196 = true := by
  decide +kernel
def t139195 : CertTree := (.conflictDup 3 5 8 11)
theorem t139195_ok : checkTreeNode 12 85 12 [1,6,9,11,3,0,5,0,4,8,2] [] [] t139195 = true := by
  decide +kernel
def t139194 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t139194_ok : checkTreeNode 12 85 12 [1,6,9,0,3,0,5,0,4,8,2] [11] [] t139194 = true := by
  decide +kernel
def t100533 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t100533_ok : checkTreeNode 12 85 11 [1,0,8,0,3,0,6,10,4,5,2] [] [] t100533 = true := by
  decide +kernel
def t100532 : CertTree := (.advance 8 11 t139211)
theorem t100532_ok : checkTreeNode 12 85 11 [1,0,8,0,3,10,6,0,4,5,2] [] [] t100532 = true := by
  dsimp only [t100532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139211_ok]
  decide +kernel
def t100531 : CertTree := (.advance 8 11 t139210)
theorem t100531_ok : checkTreeNode 12 85 11 [1,0,8,10,3,0,6,0,4,5,2] [] [] t100531 = true := by
  dsimp only [t100531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139210_ok]
  decide +kernel
def t100530 : CertTree := (.conflictDup 0 2 8 11)
theorem t100530_ok : checkTreeNode 12 85 11 [1,10,8,0,3,0,6,0,4,5,2] [] [] t100530 = true := by
  decide +kernel
def t100529 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t100529_ok : checkTreeNode 12 85 11 [1,0,8,0,3,0,6,0,4,5,2] [10] [] t100529 = true := by
  decide +kernel
def t100528 : CertTree := (.dual 10000 [(234,p 0xb8e628f1883122082),(351,p 0x78e628d1483122082),(351,p 0x78e628d14830e1882),(204,p 0x78e628d10830e1882),(410,p 0x78c628b10830e1882),(146,p 0x78c628b10830a1082),(29,p 0x1e318a14840a1082),(1140,p 0x318c10840a1082)] [])
theorem t100528_ok : checkTreeNode 12 85 11 [1,0,6,0,3,0,8,10,4,5,2] [] [] t100528 = true := by
  decide +kernel
def t100527 : CertTree := (.advance 8 11 t139209)
theorem t100527_ok : checkTreeNode 12 85 11 [1,0,6,0,3,10,8,0,4,5,2] [] [] t100527 = true := by
  dsimp only [t100527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139209_ok]
  decide +kernel
def t100526 : CertTree := (.dual 10001 [(833,p 0x2e5a0e3c7314398818c3162882),(834,p 0x1521071e398a18c40e1882)] [])
theorem t100526_ok : checkTreeNode 12 85 11 [1,0,6,10,3,0,8,0,4,5,2] [] [] t100526 = true := by
  decide +kernel
def t100525 : CertTree := (.conflictDup 0 2 8 11)
theorem t100525_ok : checkTreeNode 12 85 11 [1,10,6,0,3,0,8,0,4,5,2] [] [] t100525 = true := by
  decide +kernel
def t100524 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t100524_ok : checkTreeNode 12 85 11 [1,0,6,0,3,0,8,0,4,5,2] [10] [] t100524 = true := by
  decide +kernel
def t100523 : CertTree := (.dual 10000 [(1667,p 0x98e730d1c318818c2),(1666,p 0x10738b1c318818c2),(1667,p 0x2108)] [])
theorem t100523_ok : checkTreeNode 12 85 11 [1,6,0,0,3,8,0,5,4,10,2] [] [] t100523 = true := by
  decide +kernel
def t100522 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t100522_ok : checkTreeNode 12 85 11 [1,6,0,0,3,8,10,5,4,0,2] [] [] t100522 = true := by
  decide +kernel
def t100521 : CertTree := (.advance 4 6 t139208)
theorem t100521_ok : checkTreeNode 12 85 11 [1,6,0,10,3,8,0,5,4,0,2] [] [] t100521 = true := by
  dsimp only [t100521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139208_ok]
  decide +kernel
def t100520 : CertTree := (.advance 4 6 t139207)
theorem t100520_ok : checkTreeNode 12 85 11 [1,6,10,0,3,8,0,5,4,0,2] [] [] t100520 = true := by
  dsimp only [t100520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139207_ok]
  decide +kernel
def t100519 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t100519_ok : checkTreeNode 12 85 11 [1,6,0,0,3,8,0,5,4,0,2] [10] [] t100519 = true := by
  decide +kernel
def t100518 : CertTree := (.dual 5 [(1,p 0x13346314318824318818c2),(1,p 0x1134631418c6)] [])
theorem t100518_ok : checkTreeNode 12 85 11 [1,6,0,8,3,0,0,5,4,10,2] [] [] t100518 = true := by
  decide +kernel
def t100517 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t100517_ok : checkTreeNode 12 85 11 [1,6,0,8,3,0,10,5,4,0,2] [] [] t100517 = true := by
  decide +kernel
def t100516 : CertTree := (.advance 3 5 t139206)
theorem t100516_ok : checkTreeNode 12 85 11 [1,6,0,8,3,10,0,5,4,0,2] [] [] t100516 = true := by
  dsimp only [t100516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139206_ok]
  decide +kernel
def t100515 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t100515_ok : checkTreeNode 12 85 11 [1,6,10,8,3,0,0,5,4,0,2] [] [] t100515 = true := by
  decide +kernel
def t100514 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t100514_ok : checkTreeNode 12 85 11 [1,6,0,8,3,0,0,5,4,0,2] [10] [] t100514 = true := by
  decide +kernel
def t100513 : CertTree := (.conflictDup 1 3 8 10)
theorem t100513_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,0,5,4,10,2] [] [] t100513 = true := by
  decide +kernel
def t100512 : CertTree := (.conflictDup 0 3 6 8)
theorem t100512_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,10,5,4,0,2] [] [] t100512 = true := by
  decide +kernel
def t100511 : CertTree := (.branch false t139202 [(3,t139203),(6,t139204),(9,t139205)])
theorem t100511_ok : checkTreeNode 12 85 11 [1,6,8,0,3,10,0,5,4,0,2] [] [] t100511 = true := by
  dsimp only [t100511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139202_ok,t139203_ok,t139204_ok,t139205_ok]
  decide +kernel
def t100510 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t100510_ok : checkTreeNode 12 85 11 [1,6,8,10,3,0,0,5,4,0,2] [] [] t100510 = true := by
  decide +kernel
def t100509 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t100509_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,0,5,4,0,2] [10] [] t100509 = true := by
  decide +kernel
def t100508 : CertTree := (.branch false t139198 [(2,t139199),(5,t139200),(7,t139201)])
theorem t100508_ok : checkTreeNode 12 85 11 [1,7,0,6,3,0,5,0,4,10,2] [] [] t100508 = true := by
  dsimp only [t100508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139198_ok,t139199_ok,t139200_ok,t139201_ok]
  decide +kernel
def t100507 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t100507_ok : checkTreeNode 12 85 11 [1,7,0,6,3,0,5,10,4,0,2] [] [] t100507 = true := by
  decide +kernel
def t100506 : CertTree := (.dual 13 [(1,p 0xb96a4972d0712830941442083c618830c2)] [])
theorem t100506_ok : checkTreeNode 12 85 11 [1,7,0,6,3,10,5,0,4,0,2] [] [] t100506 = true := by
  decide +kernel
def t100505 : CertTree := (.dual 8 [(1,p 0x172d492e520e4473143988),(1,p 0xa528318c)] [])
theorem t100505_ok : checkTreeNode 12 85 11 [1,7,10,6,3,0,5,0,4,0,2] [] [] t100505 = true := by
  decide +kernel
def t100504 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t100504_ok : checkTreeNode 12 85 11 [1,7,0,6,3,0,5,0,4,0,2] [10] [] t100504 = true := by
  decide +kernel
def t100503 : CertTree := (.branch false t139194 [(3,t139195),(5,t139196),(7,t139197)])
theorem t100503_ok : checkTreeNode 12 85 11 [1,6,9,0,3,0,5,0,4,8,2] [] [] t100503 = true := by
  dsimp only [t100503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139194_ok,t139195_ok,t139196_ok,t139197_ok]
  decide +kernel
def t100502 : CertTree := (.conflictDup 4 6 9 11)
theorem t100502_ok : checkTreeNode 12 85 11 [1,6,0,8,3,9,5,0,4,10,2] [] [] t100502 = true := by
  decide +kernel
def t100501 : CertTree := (.conflictDup 5 7 7 9)
theorem t100501_ok : checkTreeNode 12 85 11 [1,6,0,8,3,9,5,10,4,0,2] [] [] t100501 = true := by
  decide +kernel
def t100500 : CertTree := (.conflictDup 0 3 4 7)
theorem t100500_ok : checkTreeNode 12 85 11 [1,6,10,8,3,9,5,0,4,0,2] [] [] t100500 = true := by
  decide +kernel
def t100499 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t100499_ok : checkTreeNode 12 85 11 [1,6,0,8,3,9,5,0,4,0,2] [10] [] t100499 = true := by
  decide +kernel
def t62657 : CertTree := (.branch false t100529 [(1,t100530),(3,t100531),(5,t100532),(7,t100533)])
theorem t62657_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,6,0,4,5,2] [] [] t62657 = true := by
  dsimp only [t62657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100529_ok,t100530_ok,t100531_ok,t100532_ok,t100533_ok]
  decide +kernel
def t62656 : CertTree := (.branch false t100524 [(1,t100525),(3,t100526),(5,t100527),(7,t100528)])
theorem t62656_ok : checkTreeNode 12 85 10 [1,0,6,0,3,0,8,0,4,5,2] [] [] t62656 = true := by
  dsimp only [t62656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100524_ok,t100525_ok,t100526_ok,t100527_ok,t100528_ok]
  decide +kernel
def t62655 : CertTree := (.branch false t100519 [(2,t100520),(3,t100521),(6,t100522),(9,t100523)])
theorem t62655_ok : checkTreeNode 12 85 10 [1,6,0,0,3,8,0,5,4,0,2] [] [] t62655 = true := by
  dsimp only [t62655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100519_ok,t100520_ok,t100521_ok,t100522_ok,t100523_ok]
  decide +kernel
def t62654 : CertTree := (.branch false t100514 [(2,t100515),(5,t100516),(6,t100517),(9,t100518)])
theorem t62654_ok : checkTreeNode 12 85 10 [1,6,0,8,3,0,0,5,4,0,2] [] [] t62654 = true := by
  dsimp only [t62654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100514_ok,t100515_ok,t100516_ok,t100517_ok,t100518_ok]
  decide +kernel
def t62653 : CertTree := (.branch false t100509 [(3,t100510),(5,t100511),(6,t100512),(9,t100513)])
theorem t62653_ok : checkTreeNode 12 85 10 [1,6,8,0,3,0,0,5,4,0,2] [] [] t62653 = true := by
  dsimp only [t62653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100509_ok,t100510_ok,t100511_ok,t100512_ok,t100513_ok]
  decide +kernel
def t62652 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62652_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,5,9,4,6,2] [] [] t62652 = true := by
  decide +kernel
def t62651 : CertTree := (.conflictDup 4 6 8 11)
theorem t62651_ok : checkTreeNode 12 85 10 [1,0,7,0,3,9,5,0,4,6,2] [] [] t62651 = true := by
  decide +kernel
def t62650 : CertTree := (.conflictDup 3 5 8 11)
theorem t62650_ok : checkTreeNode 12 85 10 [1,0,7,9,3,0,5,0,4,6,2] [] [] t62650 = true := by
  decide +kernel
def t62649 : CertTree := (.conflictDup 0 2 8 10)
theorem t62649_ok : checkTreeNode 12 85 10 [1,9,7,0,3,0,5,0,4,6,2] [] [] t62649 = true := by
  decide +kernel
def t62648 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t62648_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,5,0,4,6,2] [9] [] t62648 = true := by
  decide +kernel
def t62647 : CertTree := (.branch false t100504 [(2,t100505),(5,t100506),(7,t100507),(9,t100508)])
theorem t62647_ok : checkTreeNode 12 85 10 [1,7,0,6,3,0,5,0,4,0,2] [] [] t62647 = true := by
  dsimp only [t62647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100504_ok,t100505_ok,t100506_ok,t100507_ok,t100508_ok]
  decide +kernel
def t62646 : CertTree := (.conflictDup 1 3 8 10)
theorem t62646_ok : checkTreeNode 12 85 10 [1,7,6,0,3,0,5,0,4,9,2] [] [] t62646 = true := by
  decide +kernel
def t62645 : CertTree := (.conflictDup 1 3 7 9)
theorem t62645_ok : checkTreeNode 12 85 10 [1,7,6,0,3,0,5,9,4,0,2] [] [] t62645 = true := by
  decide +kernel
def t62644 : CertTree := (.conflictDup 0 3 5 7)
theorem t62644_ok : checkTreeNode 12 85 10 [1,7,6,0,3,9,5,0,4,0,2] [] [] t62644 = true := by
  decide +kernel
def t62643 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t62643_ok : checkTreeNode 12 85 10 [1,7,6,9,3,0,5,0,4,0,2] [] [] t62643 = true := by
  decide +kernel
def t62642 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t62642_ok : checkTreeNode 12 85 10 [1,7,6,0,3,0,5,0,4,0,2] [9] [] t62642 = true := by
  decide +kernel
def t62641 : CertTree := (.conflictDup 6 8 8 11)
theorem t62641_ok : checkTreeNode 12 85 10 [1,6,0,0,3,0,5,9,4,8,2] [] [] t62641 = true := by
  decide +kernel
def t62640 : CertTree := (.conflictDup 5 7 8 11)
theorem t62640_ok : checkTreeNode 12 85 10 [1,6,0,0,3,9,5,0,4,8,2] [] [] t62640 = true := by
  decide +kernel
def t62639 : CertTree := (.conflictDup 3 5 8 10)
theorem t62639_ok : checkTreeNode 12 85 10 [1,6,0,9,3,0,5,0,4,8,2] [] [] t62639 = true := by
  decide +kernel
def t62638 : CertTree := (.advance 9 11 t100503)
theorem t62638_ok : checkTreeNode 12 85 10 [1,6,9,0,3,0,5,0,4,8,2] [] [] t62638 = true := by
  dsimp only [t62638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100503_ok]
  decide +kernel
def t62637 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t62637_ok : checkTreeNode 12 85 10 [1,6,0,0,3,0,5,0,4,8,2] [9] [] t62637 = true := by
  decide +kernel
def t62636 : CertTree := (.conflictDup 4 6 9 11)
theorem t62636_ok : checkTreeNode 12 85 10 [1,6,0,0,3,8,5,0,4,9,2] [] [] t62636 = true := by
  decide +kernel
def t62635 : CertTree := (.conflictDup 5 7 7 9)
theorem t62635_ok : checkTreeNode 12 85 10 [1,6,0,0,3,8,5,9,4,0,2] [] [] t62635 = true := by
  decide +kernel
def t62634 : CertTree := (.dual 10005 [(417,p 0xb96a4972d0716830b4144a083c718838c2),(833,p 0x172d4926420e24318818c2),(417,p 0x5cb52418c6)] [])
theorem t62634_ok : checkTreeNode 12 85 10 [1,6,0,9,3,8,5,0,4,0,2] [] [] t62634 = true := by
  decide +kernel
def t62633 : CertTree := (.conflictDup 0 3 4 7)
theorem t62633_ok : checkTreeNode 12 85 10 [1,6,9,0,3,8,5,0,4,0,2] [] [] t62633 = true := by
  decide +kernel
def t62632 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t62632_ok : checkTreeNode 12 85 10 [1,6,0,0,3,8,5,0,4,0,2] [9] [] t62632 = true := by
  decide +kernel
def t62631 : CertTree := (.conflictDup 3 5 9 11)
theorem t62631_ok : checkTreeNode 12 85 10 [1,6,0,8,3,0,5,0,4,9,2] [] [] t62631 = true := by
  decide +kernel
def t62630 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t62630_ok : checkTreeNode 12 85 10 [1,6,0,8,3,0,5,9,4,0,2] [] [] t62630 = true := by
  decide +kernel
def t62629 : CertTree := (.branch false t100499 [(2,t100500),(7,t100501),(9,t100502)])
theorem t62629_ok : checkTreeNode 12 85 10 [1,6,0,8,3,9,5,0,4,0,2] [] [] t62629 = true := by
  dsimp only [t62629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100499_ok,t100500_ok,t100501_ok,t100502_ok]
  decide +kernel
def t62628 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t62628_ok : checkTreeNode 12 85 10 [1,6,9,8,3,0,5,0,4,0,2] [] [] t62628 = true := by
  decide +kernel
def t62627 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t62627_ok : checkTreeNode 12 85 10 [1,6,0,8,3,0,5,0,4,0,2] [9] [] t62627 = true := by
  decide +kernel
def t62626 : CertTree := (.conflictDup 0 3 8 11)
theorem t62626_ok : checkTreeNode 12 85 10 [1,6,8,0,3,0,5,0,4,9,2] [] [] t62626 = true := by
  decide +kernel
def t62625 : CertTree := (.conflictDup 1 3 6 8)
theorem t62625_ok : checkTreeNode 12 85 10 [1,6,8,0,3,0,5,9,4,0,2] [] [] t62625 = true := by
  decide +kernel
def t62624 : CertTree := (.conflictDup 1 3 5 7)
theorem t62624_ok : checkTreeNode 12 85 10 [1,6,8,0,3,9,5,0,4,0,2] [] [] t62624 = true := by
  decide +kernel
def t62623 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t62623_ok : checkTreeNode 12 85 10 [1,6,8,9,3,0,5,0,4,0,2] [] [] t62623 = true := by
  decide +kernel
def t62622 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t62622_ok : checkTreeNode 12 85 10 [1,6,8,0,3,0,5,0,4,0,2] [9] [] t62622 = true := by
  decide +kernel
def t33398 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t33398_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,6,8,4,5,2] [] [] t33398 = true := by
  decide +kernel
def t33397 : CertTree := (.conflictDup 4 6 8 11)
theorem t33397_ok : checkTreeNode 12 85 9 [1,0,0,0,3,8,6,0,4,5,2] [] [] t33397 = true := by
  decide +kernel
def t33396 : CertTree := (.conflictDup 3 5 8 11)
theorem t33396_ok : checkTreeNode 12 85 9 [1,0,0,8,3,0,6,0,4,5,2] [] [] t33396 = true := by
  decide +kernel
def t33395 : CertTree := (.advance 8 10 t62657)
theorem t33395_ok : checkTreeNode 12 85 9 [1,0,8,0,3,0,6,0,4,5,2] [] [] t33395 = true := by
  dsimp only [t33395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62657_ok]
  decide +kernel
def t33394 : CertTree := (.conflictDup 0 2 8 10)
theorem t33394_ok : checkTreeNode 12 85 9 [1,8,0,0,3,0,6,0,4,5,2] [] [] t33394 = true := by
  decide +kernel
def t33393 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t33393_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,6,0,4,5,2] [8] [] t33393 = true := by
  decide +kernel
def t33392 : CertTree := (.dual 50 [(1,p 0x2678e628d1483122082),(6,p 0x2678e628d14830e1882),(1,p 0x2278c628d14830e1882),(3,p 0x89e318a14840e1882),(1,p 0x79a318a14840e1882)] [])
theorem t33392_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,0,8,4,5,2] [] [] t33392 = true := by
  decide +kernel
def t33391 : CertTree := (.advance 8 10 t62656)
theorem t33391_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,8,0,4,5,2] [] [] t33391 = true := by
  dsimp only [t33391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62656_ok]
  decide +kernel
def t33390 : CertTree := (.conflictDup 4 6 8 11)
theorem t33390_ok : checkTreeNode 12 85 9 [1,0,6,0,3,8,0,0,4,5,2] [] [] t33390 = true := by
  decide +kernel
def t33389 : CertTree := (.conflictDup 3 5 8 11)
theorem t33389_ok : checkTreeNode 12 85 9 [1,0,6,8,3,0,0,0,4,5,2] [] [] t33389 = true := by
  decide +kernel
def t33388 : CertTree := (.conflictDup 0 2 8 10)
theorem t33388_ok : checkTreeNode 12 85 9 [1,8,6,0,3,0,0,0,4,5,2] [] [] t33388 = true := by
  decide +kernel
def t33387 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t33387_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,0,0,4,5,2] [8] [] t33387 = true := by
  decide +kernel
def t33386 : CertTree := (.dual 4 [(1,p 0x2668c628b1c318818c2),(1,p 0x3cd18c51618c6)] [])
theorem t33386_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,0,5,4,8,2] [] [] t33386 = true := by
  decide +kernel
def t33385 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t33385_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,8,5,4,0,2] [] [] t33385 = true := by
  decide +kernel
def t33384 : CertTree := (.advance 7 9 t62655)
theorem t33384_ok : checkTreeNode 12 85 9 [1,6,0,0,3,8,0,5,4,0,2] [] [] t33384 = true := by
  dsimp only [t33384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62655_ok]
  decide +kernel
def t33383 : CertTree := (.advance 7 9 t62654)
theorem t33383_ok : checkTreeNode 12 85 9 [1,6,0,8,3,0,0,5,4,0,2] [] [] t33383 = true := by
  dsimp only [t33383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62654_ok]
  decide +kernel
def t33382 : CertTree := (.advance 7 9 t62653)
theorem t33382_ok : checkTreeNode 12 85 9 [1,6,8,0,3,0,0,5,4,0,2] [] [] t33382 = true := by
  dsimp only [t33382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62653_ok]
  decide +kernel
def t33381 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t33381_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,0,5,4,0,2] [8] [] t33381 = true := by
  decide +kernel
def t33380 : CertTree := (.branch false t62648 [(1,t62649),(3,t62650),(5,t62651),(7,t62652)])
theorem t33380_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,5,0,4,6,2] [] [] t33380 = true := by
  dsimp only [t33380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62648_ok,t62649_ok,t62650_ok,t62651_ok,t62652_ok]
  decide +kernel
def t33379 : CertTree := (.advance 3 5 t62647)
theorem t33379_ok : checkTreeNode 12 85 9 [1,7,0,6,3,0,5,0,4,0,2] [] [] t33379 = true := by
  dsimp only [t33379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62647_ok]
  decide +kernel
def t33378 : CertTree := (.conflictDup 6 8 8 11)
theorem t33378_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,5,8,4,7,2] [] [] t33378 = true := by
  decide +kernel
def t33377 : CertTree := (.conflictDup 5 7 8 11)
theorem t33377_ok : checkTreeNode 12 85 9 [1,0,6,0,3,8,5,0,4,7,2] [] [] t33377 = true := by
  decide +kernel
def t33376 : CertTree := (.conflictDup 3 5 8 10)
theorem t33376_ok : checkTreeNode 12 85 9 [1,0,6,8,3,0,5,0,4,7,2] [] [] t33376 = true := by
  decide +kernel
def t33375 : CertTree := (.conflictDup 0 2 9 11)
theorem t33375_ok : checkTreeNode 12 85 9 [1,8,6,0,3,0,5,0,4,7,2] [] [] t33375 = true := by
  decide +kernel
def t33374 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t33374_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,5,0,4,7,2] [8] [] t33374 = true := by
  decide +kernel
def t33373 : CertTree := (.branch false t62642 [(3,t62643),(5,t62644),(7,t62645),(9,t62646)])
theorem t33373_ok : checkTreeNode 12 85 9 [1,7,6,0,3,0,5,0,4,0,2] [] [] t33373 = true := by
  dsimp only [t33373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62642_ok,t62643_ok,t62644_ok,t62645_ok,t62646_ok]
  decide +kernel
def t33372 : CertTree := (.branch false t62637 [(2,t62638),(3,t62639),(5,t62640),(7,t62641)])
theorem t33372_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,5,0,4,8,2] [] [] t33372 = true := by
  dsimp only [t33372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62637_ok,t62638_ok,t62639_ok,t62640_ok,t62641_ok]
  decide +kernel
def t33371 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t33371_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,5,8,4,0,2] [] [] t33371 = true := by
  decide +kernel
def t33370 : CertTree := (.branch false t62632 [(2,t62633),(3,t62634),(7,t62635),(9,t62636)])
theorem t33370_ok : checkTreeNode 12 85 9 [1,6,0,0,3,8,5,0,4,0,2] [] [] t33370 = true := by
  dsimp only [t33370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62632_ok,t62633_ok,t62634_ok,t62635_ok,t62636_ok]
  decide +kernel
def t33369 : CertTree := (.branch false t62627 [(2,t62628),(5,t62629),(7,t62630),(9,t62631)])
theorem t33369_ok : checkTreeNode 12 85 9 [1,6,0,8,3,0,5,0,4,0,2] [] [] t33369 = true := by
  dsimp only [t33369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62627_ok,t62628_ok,t62629_ok,t62630_ok,t62631_ok]
  decide +kernel
def t33368 : CertTree := (.branch false t62622 [(3,t62623),(5,t62624),(7,t62625),(9,t62626)])
theorem t33368_ok : checkTreeNode 12 85 9 [1,6,8,0,3,0,5,0,4,0,2] [] [] t33368 = true := by
  dsimp only [t33368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62622_ok,t62623_ok,t62624_ok,t62625_ok,t62626_ok]
  decide +kernel
def t33367 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t33367_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,5,0,4,0,2] [8] [] t33367 = true := by
  decide +kernel
def t16794 : CertTree := (.branch false t33393 [(1,t33394),(2,t33395),(3,t33396),(5,t33397),(7,t33398)])
theorem t16794_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,6,0,4,5,2] [] [] t16794 = true := by
  dsimp only [t16794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33393_ok,t33394_ok,t33395_ok,t33396_ok,t33397_ok,t33398_ok]
  decide +kernel
def t16793 : CertTree := (.branch false t33387 [(1,t33388),(3,t33389),(5,t33390),(6,t33391),(7,t33392)])
theorem t16793_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,0,0,4,5,2] [] [] t16793 = true := by
  dsimp only [t16793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33387_ok,t33388_ok,t33389_ok,t33390_ok,t33391_ok,t33392_ok]
  decide +kernel
def t16792 : CertTree := (.branch false t33381 [(2,t33382),(3,t33383),(5,t33384),(6,t33385),(9,t33386)])
theorem t16792_ok : checkTreeNode 12 85 8 [1,6,0,0,3,0,0,5,4,0,2] [] [] t16792 = true := by
  dsimp only [t16792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33381_ok,t33382_ok,t33383_ok,t33384_ok,t33385_ok,t33386_ok]
  decide +kernel
def t16791 : CertTree := (.conflictDup 6 8 8 11)
theorem t16791_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,5,7,4,6,2] [] [] t16791 = true := by
  decide +kernel
def t16790 : CertTree := (.conflictDup 5 7 8 11)
theorem t16790_ok : checkTreeNode 12 85 8 [1,0,0,0,3,7,5,0,4,6,2] [] [] t16790 = true := by
  decide +kernel
def t16789 : CertTree := (.conflictDup 3 5 8 10)
theorem t16789_ok : checkTreeNode 12 85 8 [1,0,0,7,3,0,5,0,4,6,2] [] [] t16789 = true := by
  decide +kernel
def t16788 : CertTree := (.advance 9 11 t33380)
theorem t16788_ok : checkTreeNode 12 85 8 [1,0,7,0,3,0,5,0,4,6,2] [] [] t16788 = true := by
  dsimp only [t16788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33380_ok]
  decide +kernel
def t16787 : CertTree := (.conflictDup 0 2 9 11)
theorem t16787_ok : checkTreeNode 12 85 8 [1,7,0,0,3,0,5,0,4,6,2] [] [] t16787 = true := by
  decide +kernel
def t16786 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t16786_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,5,0,4,6,2] [7] [] t16786 = true := by
  decide +kernel
def t16785 : CertTree := (.conflictDup 3 5 9 11)
theorem t16785_ok : checkTreeNode 12 85 8 [1,0,0,6,3,0,5,0,4,7,2] [] [] t16785 = true := by
  decide +kernel
def t16784 : CertTree := (.dual 10002 [(93,p 0x172d4916a40b51c99262873106962882),(561,p 0x172d4916a40b51c99062873106962882),(94,p 0x172d4916a40b51c99062873105962882),(327,p 0x2e5a923c731438e1882),(514,p 0x2e5a9234631438e1882),(93,p 0x2e5a9234631438a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t16784_ok : checkTreeNode 12 85 8 [1,0,0,6,3,0,5,7,4,0,2] [] [] t16784 = true := by
  decide +kernel
def t16783 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t16783_ok : checkTreeNode 12 85 8 [1,0,0,6,3,7,5,0,4,0,2] [] [] t16783 = true := by
  decide +kernel
def t16782 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t16782_ok : checkTreeNode 12 85 8 [1,0,7,6,3,0,5,0,4,0,2] [] [] t16782 = true := by
  decide +kernel
def t16781 : CertTree := (.advance 0 2 t33379)
theorem t16781_ok : checkTreeNode 12 85 8 [1,7,0,6,3,0,5,0,4,0,2] [] [] t16781 = true := by
  dsimp only [t16781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33379_ok]
  decide +kernel
def t16780 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t16780_ok : checkTreeNode 12 85 8 [1,0,0,6,3,0,5,0,4,0,2] [7] [] t16780 = true := by
  decide +kernel
def t16779 : CertTree := (.branch false t33374 [(1,t33375),(3,t33376),(5,t33377),(7,t33378)])
theorem t16779_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,5,0,4,7,2] [] [] t16779 = true := by
  dsimp only [t16779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33374_ok,t33375_ok,t33376_ok,t33377_ok,t33378_ok]
  decide +kernel
def t16778 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16778_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,5,7,4,0,2] [] [] t16778 = true := by
  decide +kernel
def t16777 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16777_ok : checkTreeNode 12 85 8 [1,0,6,0,3,7,5,0,4,0,2] [] [] t16777 = true := by
  decide +kernel
def t16776 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t16776_ok : checkTreeNode 12 85 8 [1,0,6,7,3,0,5,0,4,0,2] [] [] t16776 = true := by
  decide +kernel
def t16775 : CertTree := (.advance 0 2 t33373)
theorem t16775_ok : checkTreeNode 12 85 8 [1,7,6,0,3,0,5,0,4,0,2] [] [] t16775 = true := by
  dsimp only [t16775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33373_ok]
  decide +kernel
def t16774 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t16774_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,5,0,4,0,2] [7] [] t16774 = true := by
  decide +kernel
def t16773 : CertTree := (.branch false t33367 [(2,t33368),(3,t33369),(5,t33370),(7,t33371),(9,t33372)])
theorem t16773_ok : checkTreeNode 12 85 8 [1,6,0,0,3,0,5,0,4,0,2] [] [] t16773 = true := by
  dsimp only [t16773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33367_ok,t33368_ok,t33369_ok,t33370_ok,t33371_ok,t33372_ok]
  decide +kernel
def t7812 : CertTree := (.dual 50 [(2,p 0x5d320c51e6962882),(2,p 0x4d11cc51a5922082),(1,p 0x44f18c51a38e1882),(4,p 0x44f18c51638e1882),(1,p 0x3cd18c51638a1082)] [])
theorem t7812_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,0,6,4,5,2] [] [] t7812 = true := by
  decide +kernel
def t7811 : CertTree := (.advance 9 11 t16794)
theorem t7811_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,6,0,4,5,2] [] [] t7811 = true := by
  dsimp only [t7811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16794_ok]
  decide +kernel
def t7810 : CertTree := (.conflictDup 4 6 8 10)
theorem t7810_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,0,0,4,5,2] [] [] t7810 = true := by
  decide +kernel
def t7809 : CertTree := (.conflictDup 3 5 8 10)
theorem t7809_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,0,0,4,5,2] [] [] t7809 = true := by
  decide +kernel
def t7808 : CertTree := (.advance 9 11 t16793)
theorem t7808_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,0,0,4,5,2] [] [] t7808 = true := by
  dsimp only [t7808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16793_ok]
  decide +kernel
def t7807 : CertTree := (.conflictDup 0 2 9 11)
theorem t7807_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,0,0,4,5,2] [] [] t7807 = true := by
  decide +kernel
def t7806 : CertTree := (.dual 48 [(2,p 0x175d320c51e6962882),(1,p 0x174d11cc51a5922082),(2,p 0x174511cc51a4922082),(3,p 0x1144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t7806_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,0,0,4,5,2] [6] [] t7806 = true := by
  decide +kernel
def t7805 : CertTree := (.dual 50 [(2,p 0x5d320c51e6962882),(2,p 0x4d11cc51a5922082),(1,p 0x44f18c51a38e1882),(4,p 0x44f18c51638e1882),(1,p 0x3cd18c51638a1082)] [])
theorem t7805_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,0,5,4,6,2] [] [] t7805 = true := by
  decide +kernel
def t7804 : CertTree := (.dual 10002 [(93,p 0x2e5a922d4816a39324c51e6962882),(561,p 0x2e5a922d4816a39320c51e6962882),(94,p 0x2e5a922d4816a39320c51e5962882),(327,p 0xb96a48f1cc51638e1882),(514,p 0xb96a48d18c51638e1882),(93,p 0xb96a48d18c51638a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t7804_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,6,5,4,0,2] [] [] t7804 = true := by
  decide +kernel
def t7803 : CertTree := (.conflictDup 4 6 7 9)
theorem t7803_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,0,5,4,0,2] [] [] t7803 = true := by
  decide +kernel
def t7802 : CertTree := (.conflictDup 3 5 7 9)
theorem t7802_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,0,5,4,0,2] [] [] t7802 = true := by
  decide +kernel
def t7801 : CertTree := (.dual 9998 [(417,p 0x2e5a922d482e992628d1883162882),(416,p 0x2e5a922d482a992628d1883162882),(417,p 0x2e5a922d482268c628b10830e1882),(208,p 0xb96a48b52089a318a14840e1882),(417,p 0x18c60a1082)] [])
theorem t7801_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,0,5,4,0,2] [] [] t7801 = true := by
  decide +kernel
def t7800 : CertTree := (.advance 0 2 t16792)
theorem t7800_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,0,5,4,0,2] [] [] t7800 = true := by
  dsimp only [t7800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16792_ok]
  decide +kernel
def t7799 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d320c51e6962882),(1,p 0x5cb5245a904d11cc51a5922082),(2,p 0x5cb5245a904511cc51a4922082),(3,p 0x2e5a9244f18c51638e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t7799_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,0,5,4,0,2] [6] [] t7799 = true := by
  decide +kernel
def t7798 : CertTree := (.branch false t16786 [(1,t16787),(2,t16788),(3,t16789),(5,t16790),(7,t16791)])
theorem t7798_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,5,0,4,6,2] [] [] t7798 = true := by
  dsimp only [t7798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16786_ok,t16787_ok,t16788_ok,t16789_ok,t16790_ok,t16791_ok]
  decide +kernel
def t7797 : CertTree := (.dual 10002 [(93,p 0x2e5a922d4816a39324c51e6962882),(561,p 0x2e5a922d4816a39320c51e6962882),(94,p 0x2e5a922d4816a39320c51e5962882),(327,p 0xb96a48f1cc51638e1882),(514,p 0xb96a48d18c51638e1882),(93,p 0xb96a48d18c51638a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t7797_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,5,6,4,0,2] [] [] t7797 = true := by
  decide +kernel
def t7796 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t7796_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,5,0,4,0,2] [] [] t7796 = true := by
  decide +kernel
def t7795 : CertTree := (.branch false t16780 [(1,t16781),(2,t16782),(5,t16783),(7,t16784),(9,t16785)])
theorem t7795_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,5,0,4,0,2] [] [] t7795 = true := by
  dsimp only [t7795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16780_ok,t16781_ok,t16782_ok,t16783_ok,t16784_ok,t16785_ok]
  decide +kernel
def t7794 : CertTree := (.branch false t16774 [(1,t16775),(3,t16776),(5,t16777),(7,t16778),(9,t16779)])
theorem t7794_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,5,0,4,0,2] [] [] t7794 = true := by
  dsimp only [t7794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16774_ok,t16775_ok,t16776_ok,t16777_ok,t16778_ok,t16779_ok]
  decide +kernel
def t7793 : CertTree := (.advance 0 2 t16773)
theorem t7793_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,5,0,4,0,2] [] [] t7793 = true := by
  dsimp only [t7793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16773_ok]
  decide +kernel
def t7792 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t7792_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,5,0,4,0,2] [6] [] t7792 = true := by
  decide +kernel
def t3003 : CertTree := (.conflictDup 0 2 9 11)
theorem t3003_ok : checkTreeNode 12 85 6 [1,5,0,0,3,0,0,0,0,4,2] [] [] t3003 = true := by
  decide +kernel
def t3002 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e6962882),(1,p 0x5d74d11cc51a5922082),(2,p 0x5d74511cc51a4922082),(3,p 0x5d144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t3002_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,0,0,4,2] [5] [] t3002 = true := by
  decide +kernel
def t3001 : CertTree := (.branch false t7806 [(1,t7807),(2,t7808),(3,t7809),(5,t7810),(6,t7811),(7,t7812)])
theorem t3001_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,0,4,5,2] [] [] t3001 = true := by
  dsimp only [t3001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7806_ok,t7807_ok,t7808_ok,t7809_ok,t7810_ok,t7811_ok,t7812_ok]
  decide +kernel
def t3000 : CertTree := (.branch false t7799 [(1,t7800),(2,t7801),(3,t7802),(5,t7803),(6,t7804),(9,t7805)])
theorem t3000_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,5,4,0,2] [] [] t3000 = true := by
  dsimp only [t3000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7799_ok,t7800_ok,t7801_ok,t7802_ok,t7803_ok,t7804_ok,t7805_ok]
  decide +kernel
def t2999 : CertTree := (.branch false t7792 [(1,t7793),(2,t7794),(3,t7795),(5,t7796),(7,t7797),(9,t7798)])
theorem t2999_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,5,0,4,0,2] [] [] t2999 = true := by
  dsimp only [t2999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7792_ok,t7793_ok,t7794_ok,t7795_ok,t7796_ok,t7797_ok,t7798_ok]
  decide +kernel
end Pure12L85
