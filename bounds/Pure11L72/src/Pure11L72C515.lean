import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t223403 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t223403_ok : checkTreeNode 11 72 15 [1,11,0,4,5,14,3,7,6,2] [] [] t223403 = true := by
  decide +kernel
def t223402 : CertTree := (.conflictDup 2 4 6 10)
theorem t223402_ok : checkTreeNode 11 72 15 [1,11,14,4,5,0,3,7,6,2] [] [] t223402 = true := by
  decide +kernel
def t223401 : CertTree := (.dual 1 [(1,p 0x739818c6)] [])
theorem t223401_ok : checkTreeNode 11 72 15 [1,11,0,4,5,0,3,7,6,2] [14] [] t223401 = true := by
  decide +kernel
def t223400 : CertTree := (.conflictDup 3 6 6 8)
theorem t223400_ok : checkTreeNode 11 72 15 [1,6,0,4,5,8,3,14,10,2] [] [] t223400 = true := by
  decide +kernel
def t223399 : CertTree := (.conflictDup 1 3 3 7)
theorem t223399_ok : checkTreeNode 11 72 15 [1,6,14,4,5,8,3,0,10,2] [] [] t223399 = true := by
  decide +kernel
def t223398 : CertTree := (.dual 9 [(1,p 0xa948388418420a2c518828c2)] [])
theorem t223398_ok : checkTreeNode 11 72 15 [1,6,0,4,5,8,3,0,10,2] [14] [] t223398 = true := by
  decide +kernel
def t214374 : CertTree := (.conflictDup 3 6 7 9)
theorem t214374_ok : checkTreeNode 11 72 14 [1,10,0,4,8,6,3,13,5,2] [] [] t214374 = true := by
  decide +kernel
def t214373 : CertTree := (.conflictDup 2 4 4 7)
theorem t214373_ok : checkTreeNode 11 72 14 [1,10,13,4,8,6,3,0,5,2] [] [] t214373 = true := by
  decide +kernel
def t214372 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t214372_ok : checkTreeNode 11 72 14 [1,10,0,4,8,6,3,0,5,2] [13] [] t214372 = true := by
  decide +kernel
def t214371 : CertTree := (.conflictDup 1 3 7 9)
theorem t214371_ok : checkTreeNode 11 72 14 [1,10,8,4,0,6,3,13,5,2] [] [] t214371 = true := by
  decide +kernel
def t214370 : CertTree := (.conflictDup 1 4 4 7)
theorem t214370_ok : checkTreeNode 11 72 14 [1,10,8,4,13,6,3,0,5,2] [] [] t214370 = true := by
  decide +kernel
def t214369 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t214369_ok : checkTreeNode 11 72 14 [1,10,8,4,0,6,3,0,5,2] [13] [] t214369 = true := by
  decide +kernel
def t214368 : CertTree := (.conflictDup 0 4 7 10)
theorem t214368_ok : checkTreeNode 11 72 14 [1,11,6,4,0,5,3,13,7,2] [] [] t214368 = true := by
  decide +kernel
def t214367 : CertTree := (.conflictDup 1 4 4 7)
theorem t214367_ok : checkTreeNode 11 72 14 [1,11,6,4,13,5,3,0,7,2] [] [] t214367 = true := by
  decide +kernel
def t214366 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t214366_ok : checkTreeNode 11 72 14 [1,11,6,4,0,5,3,0,7,2] [13] [] t214366 = true := by
  decide +kernel
def t214365 : CertTree := (.branch false t223401 [(2,t223402),(5,t223403)])
theorem t214365_ok : checkTreeNode 11 72 14 [1,11,0,4,5,0,3,7,6,2] [] [] t214365 = true := by
  dsimp only [t214365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223401_ok,t223402_ok,t223403_ok]
  decide +kernel
def t214364 : CertTree := (.conflictDup 4 6 7 9)
theorem t214364_ok : checkTreeNode 11 72 14 [1,6,0,4,5,13,3,8,10,2] [] [] t214364 = true := by
  decide +kernel
def t214363 : CertTree := (.conflictDup 0 3 7 10)
theorem t214363_ok : checkTreeNode 11 72 14 [1,6,13,4,5,0,3,8,10,2] [] [] t214363 = true := by
  decide +kernel
def t214362 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t214362_ok : checkTreeNode 11 72 14 [1,6,0,4,5,0,3,8,10,2] [13] [] t214362 = true := by
  decide +kernel
def t214361 : CertTree := (.branch false t223398 [(2,t223399),(7,t223400)])
theorem t214361_ok : checkTreeNode 11 72 14 [1,6,0,4,5,8,3,0,10,2] [] [] t214361 = true := by
  dsimp only [t214361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223398_ok,t223399_ok,t223400_ok]
  decide +kernel
def t196093 : CertTree := (.branch false t214372 [(2,t214373),(7,t214374)])
theorem t196093_ok : checkTreeNode 11 72 13 [1,10,0,4,8,6,3,0,5,2] [] [] t196093 = true := by
  dsimp only [t196093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214372_ok,t214373_ok,t214374_ok]
  decide +kernel
def t196092 : CertTree := (.branch false t214369 [(4,t214370),(7,t214371)])
theorem t196092_ok : checkTreeNode 11 72 13 [1,10,8,4,0,6,3,0,5,2] [] [] t196092 = true := by
  dsimp only [t196092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214369_ok,t214370_ok,t214371_ok]
  decide +kernel
def t196091 : CertTree := (.conflictDup 2 5 7 10)
theorem t196091_ok : checkTreeNode 11 72 13 [1,0,9,4,6,8,3,12,5,2] [] [] t196091 = true := by
  decide +kernel
def t196090 : CertTree := (.conflictDup 1 3 3 7)
theorem t196090_ok : checkTreeNode 11 72 13 [1,12,9,4,6,8,3,0,5,2] [] [] t196090 = true := by
  decide +kernel
def t196089 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t196089_ok : checkTreeNode 11 72 13 [1,0,9,4,6,8,3,0,5,2] [12] [] t196089 = true := by
  decide +kernel
def t196088 : CertTree := (.conflictDup 4 6 7 10)
theorem t196088_ok : checkTreeNode 11 72 13 [1,8,0,4,6,12,3,11,5,2] [] [] t196088 = true := by
  decide +kernel
def t196087 : CertTree := (.conflictDup 2 4 7 9)
theorem t196087_ok : checkTreeNode 11 72 13 [1,8,12,4,6,0,3,11,5,2] [] [] t196087 = true := by
  decide +kernel
def t196086 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t196086_ok : checkTreeNode 11 72 13 [1,8,0,4,6,0,3,11,5,2] [12] [] t196086 = true := by
  decide +kernel
def t196085 : CertTree := (.conflictDup 4 6 7 9)
theorem t196085_ok : checkTreeNode 11 72 13 [1,8,0,4,6,11,3,12,5,2] [] [] t196085 = true := by
  decide +kernel
def t196084 : CertTree := (.conflictDup 1 3 4 7)
theorem t196084_ok : checkTreeNode 11 72 13 [1,8,12,4,6,11,3,0,5,2] [] [] t196084 = true := by
  decide +kernel
def t196083 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t196083_ok : checkTreeNode 11 72 13 [1,8,0,4,6,11,3,0,5,2] [12] [] t196083 = true := by
  decide +kernel
def t196082 : CertTree := (.conflictDup 1 3 7 10)
theorem t196082_ok : checkTreeNode 11 72 13 [1,8,11,4,6,0,3,12,5,2] [] [] t196082 = true := by
  decide +kernel
def t196081 : CertTree := (.conflictDup 2 4 5 7)
theorem t196081_ok : checkTreeNode 11 72 13 [1,8,11,4,6,12,3,0,5,2] [] [] t196081 = true := by
  decide +kernel
def t196080 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t196080_ok : checkTreeNode 11 72 13 [1,8,11,4,6,0,3,0,5,2] [12] [] t196080 = true := by
  decide +kernel
def t196079 : CertTree := (.conflictDup 2 5 7 10)
theorem t196079_ok : checkTreeNode 11 72 13 [1,0,6,4,9,8,3,12,5,2] [] [] t196079 = true := by
  decide +kernel
def t196078 : CertTree := (.conflictDup 0 2 3 5)
theorem t196078_ok : checkTreeNode 11 72 13 [1,12,6,4,9,8,3,0,5,2] [] [] t196078 = true := by
  decide +kernel
def t196077 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t196077_ok : checkTreeNode 11 72 13 [1,0,6,4,9,8,3,0,5,2] [12] [] t196077 = true := by
  decide +kernel
def t196076 : CertTree := (.conflictDup 3 5 7 10)
theorem t196076_ok : checkTreeNode 11 72 13 [1,6,0,4,12,10,3,5,9,2] [] [] t196076 = true := by
  decide +kernel
def t196075 : CertTree := (.conflictDup 2 4 7 10)
theorem t196075_ok : checkTreeNode 11 72 13 [1,6,12,4,0,10,3,5,9,2] [] [] t196075 = true := by
  decide +kernel
def t196074 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t196074_ok : checkTreeNode 11 72 13 [1,6,0,4,0,10,3,5,9,2] [12] [] t196074 = true := by
  decide +kernel
def t196073 : CertTree := (.conflictDup 4 7 7 10)
theorem t196073_ok : checkTreeNode 11 72 13 [1,0,6,4,12,5,3,11,7,2] [] [] t196073 = true := by
  decide +kernel
def t196072 : CertTree := (.conflictDup 1 3 7 9)
theorem t196072_ok : checkTreeNode 11 72 13 [1,12,6,4,0,5,3,11,7,2] [] [] t196072 = true := by
  decide +kernel
def t196071 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t196071_ok : checkTreeNode 11 72 13 [1,0,6,4,0,5,3,11,7,2] [12] [] t196071 = true := by
  decide +kernel
def t196070 : CertTree := (.conflictDup 2 5 7 10)
theorem t196070_ok : checkTreeNode 11 72 13 [1,0,6,4,11,5,3,12,7,2] [] [] t196070 = true := by
  decide +kernel
def t196069 : CertTree := (.conflictDup 0 3 4 7)
theorem t196069_ok : checkTreeNode 11 72 13 [1,12,6,4,11,5,3,0,7,2] [] [] t196069 = true := by
  decide +kernel
def t196068 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t196068_ok : checkTreeNode 11 72 13 [1,0,6,4,11,5,3,0,7,2] [12] [] t196068 = true := by
  decide +kernel
def t196067 : CertTree := (.branch false t214366 [(4,t214367),(7,t214368)])
theorem t196067_ok : checkTreeNode 11 72 13 [1,11,6,4,0,5,3,0,7,2] [] [] t196067 = true := by
  dsimp only [t196067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214366_ok,t214367_ok,t214368_ok]
  decide +kernel
def t196066 : CertTree := (.conflictDup 3 6 7 10)
theorem t196066_ok : checkTreeNode 11 72 13 [1,6,0,4,12,5,3,10,9,2] [] [] t196066 = true := by
  decide +kernel
def t196065 : CertTree := (.conflictDup 0 3 7 9)
theorem t196065_ok : checkTreeNode 11 72 13 [1,6,12,4,0,5,3,10,9,2] [] [] t196065 = true := by
  decide +kernel
def t196064 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t196064_ok : checkTreeNode 11 72 13 [1,6,0,4,0,5,3,10,9,2] [12] [] t196064 = true := by
  decide +kernel
def t196063 : CertTree := (.conflictDup 4 6 6 8)
theorem t196063_ok : checkTreeNode 11 72 13 [1,6,0,4,10,5,3,12,9,2] [] [] t196063 = true := by
  decide +kernel
def t196062 : CertTree := (.conflictDup 1 3 4 7)
theorem t196062_ok : checkTreeNode 11 72 13 [1,6,12,4,10,5,3,0,9,2] [] [] t196062 = true := by
  decide +kernel
def t196061 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t196061_ok : checkTreeNode 11 72 13 [1,6,0,4,10,5,3,0,9,2] [12] [] t196061 = true := by
  decide +kernel
def t196060 : CertTree := (.conflictDup 0 4 7 9)
theorem t196060_ok : checkTreeNode 11 72 13 [1,6,10,4,0,5,3,12,9,2] [] [] t196060 = true := by
  decide +kernel
def t196059 : CertTree := (.conflictDup 1 4 4 7)
theorem t196059_ok : checkTreeNode 11 72 13 [1,6,10,4,12,5,3,0,9,2] [] [] t196059 = true := by
  decide +kernel
def t196058 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t196058_ok : checkTreeNode 11 72 13 [1,6,10,4,0,5,3,0,9,2] [12] [] t196058 = true := by
  decide +kernel
def t196057 : CertTree := (.advance 7 9 t214365)
theorem t196057_ok : checkTreeNode 11 72 13 [1,11,0,4,5,0,3,7,6,2] [] [] t196057 = true := by
  dsimp only [t196057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214365_ok]
  decide +kernel
def t196056 : CertTree := (.conflictDup 3 6 7 10)
theorem t196056_ok : checkTreeNode 11 72 13 [1,6,0,4,5,12,3,11,8,2] [] [] t196056 = true := by
  decide +kernel
def t196055 : CertTree := (.conflictDup 2 5 7 10)
theorem t196055_ok : checkTreeNode 11 72 13 [1,6,12,4,5,0,3,11,8,2] [] [] t196055 = true := by
  decide +kernel
def t196054 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t196054_ok : checkTreeNode 11 72 13 [1,6,0,4,5,0,3,11,8,2] [12] [] t196054 = true := by
  decide +kernel
def t196053 : CertTree := (.conflictDup 3 6 7 9)
theorem t196053_ok : checkTreeNode 11 72 13 [1,6,0,4,5,11,3,12,8,2] [] [] t196053 = true := by
  decide +kernel
def t196052 : CertTree := (.conflictDup 0 3 4 7)
theorem t196052_ok : checkTreeNode 11 72 13 [1,6,12,4,5,11,3,0,8,2] [] [] t196052 = true := by
  decide +kernel
def t196051 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t196051_ok : checkTreeNode 11 72 13 [1,6,0,4,5,11,3,0,8,2] [12] [] t196051 = true := by
  decide +kernel
def t196050 : CertTree := (.conflictDup 0 4 7 10)
theorem t196050_ok : checkTreeNode 11 72 13 [1,6,11,4,5,0,3,12,8,2] [] [] t196050 = true := by
  decide +kernel
def t196049 : CertTree := (.conflictDup 2 4 5 7)
theorem t196049_ok : checkTreeNode 11 72 13 [1,6,11,4,5,12,3,0,8,2] [] [] t196049 = true := by
  decide +kernel
def t196048 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t196048_ok : checkTreeNode 11 72 13 [1,6,11,4,5,0,3,0,8,2] [12] [] t196048 = true := by
  decide +kernel
def t196047 : CertTree := (.branch false t214362 [(2,t214363),(5,t214364)])
theorem t196047_ok : checkTreeNode 11 72 13 [1,6,0,4,5,0,3,8,10,2] [] [] t196047 = true := by
  dsimp only [t196047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214362_ok,t214363_ok,t214364_ok]
  decide +kernel
def t196046 : CertTree := (.conflictDup 3 7 7 10)
theorem t196046_ok : checkTreeNode 11 72 13 [1,6,0,4,5,10,3,8,12,2] [] [] t196046 = true := by
  decide +kernel
def t196045 : CertTree := (.conflictDup 2 5 5 8)
theorem t196045_ok : checkTreeNode 11 72 13 [1,6,12,4,5,10,3,8,0,2] [] [] t196045 = true := by
  decide +kernel
def t196044 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t196044_ok : checkTreeNode 11 72 13 [1,6,0,4,5,10,3,8,0,2] [12] [] t196044 = true := by
  decide +kernel
def t196043 : CertTree := (.conflictDup 2 4 8 10)
theorem t196043_ok : checkTreeNode 11 72 13 [1,6,10,4,5,0,3,8,12,2] [] [] t196043 = true := by
  decide +kernel
def t196042 : CertTree := (.conflictDup 1 4 4 7)
theorem t196042_ok : checkTreeNode 11 72 13 [1,6,10,4,5,12,3,8,0,2] [] [] t196042 = true := by
  decide +kernel
def t196041 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t196041_ok : checkTreeNode 11 72 13 [1,6,10,4,5,0,3,8,0,2] [12] [] t196041 = true := by
  decide +kernel
def t196040 : CertTree := (.advance 4 6 t214361)
theorem t196040_ok : checkTreeNode 11 72 13 [1,6,0,4,5,8,3,0,10,2] [] [] t196040 = true := by
  dsimp only [t196040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214361_ok]
  decide +kernel
def t167417 : CertTree := (.advance 3 5 t196093)
theorem t167417_ok : checkTreeNode 11 72 12 [1,10,0,4,8,6,3,0,5,2] [] [] t167417 = true := by
  dsimp only [t167417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196093_ok]
  decide +kernel
def t167416 : CertTree := (.conflictDup 4 6 7 9)
theorem t167416_ok : checkTreeNode 11 72 12 [1,0,8,4,10,6,3,11,5,2] [] [] t167416 = true := by
  decide +kernel
def t167415 : CertTree := (.conflictDup 1 3 4 7)
theorem t167415_ok : checkTreeNode 11 72 12 [1,11,8,4,10,6,3,0,5,2] [] [] t167415 = true := by
  decide +kernel
def t167414 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t167414_ok : checkTreeNode 11 72 12 [1,0,8,4,10,6,3,0,5,2] [11] [] t167414 = true := by
  decide +kernel
def t167413 : CertTree := (.advance 2 4 t196092)
theorem t167413_ok : checkTreeNode 11 72 12 [1,10,8,4,0,6,3,0,5,2] [] [] t167413 = true := by
  dsimp only [t167413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196092_ok]
  decide +kernel
def t167412 : CertTree := (.branch false t196089 [(1,t196090),(7,t196091)])
theorem t167412_ok : checkTreeNode 11 72 12 [1,0,9,4,6,8,3,0,5,2] [] [] t167412 = true := by
  dsimp only [t167412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196089_ok,t196090_ok,t196091_ok]
  decide +kernel
def t167411 : CertTree := (.branch false t196086 [(2,t196087),(5,t196088)])
theorem t167411_ok : checkTreeNode 11 72 12 [1,8,0,4,6,0,3,11,5,2] [] [] t167411 = true := by
  dsimp only [t167411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196086_ok,t196087_ok,t196088_ok]
  decide +kernel
def t167410 : CertTree := (.branch false t196083 [(2,t196084),(7,t196085)])
theorem t167410_ok : checkTreeNode 11 72 12 [1,8,0,4,6,11,3,0,5,2] [] [] t167410 = true := by
  dsimp only [t167410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196083_ok,t196084_ok,t196085_ok]
  decide +kernel
def t167409 : CertTree := (.branch false t196080 [(5,t196081),(7,t196082)])
theorem t167409_ok : checkTreeNode 11 72 12 [1,8,11,4,6,0,3,0,5,2] [] [] t167409 = true := by
  dsimp only [t167409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196080_ok,t196081_ok,t196082_ok]
  decide +kernel
def t167408 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t167408_ok : checkTreeNode 11 72 12 [1,8,0,4,6,0,3,0,5,2] [11] [] t167408 = true := by
  decide +kernel
def t167407 : CertTree := (.branch false t196077 [(1,t196078),(7,t196079)])
theorem t167407_ok : checkTreeNode 11 72 12 [1,0,6,4,9,8,3,0,5,2] [] [] t167407 = true := by
  dsimp only [t167407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196077_ok,t196078_ok,t196079_ok]
  decide +kernel
def t167406 : CertTree := (.conflictDup 1 4 7 10)
theorem t167406_ok : checkTreeNode 11 72 12 [1,8,6,4,0,0,3,11,5,2] [] [] t167406 = true := by
  decide +kernel
def t167405 : CertTree := (.conflictDup 1 3 5 7)
theorem t167405_ok : checkTreeNode 11 72 12 [1,8,6,4,0,11,3,0,5,2] [] [] t167405 = true := by
  decide +kernel
def t167404 : CertTree := (.conflictDup 0 3 3 5)
theorem t167404_ok : checkTreeNode 11 72 12 [1,8,6,4,11,0,3,0,5,2] [] [] t167404 = true := by
  decide +kernel
def t167403 : CertTree := (.dual 9998 [(667,p 0x1529072678e520528c2944),(666,p 0xa9483913c72902946)] [])
theorem t167403_ok : checkTreeNode 11 72 12 [1,8,6,4,0,0,3,0,5,2] [11] [] t167403 = true := by
  decide +kernel
def t167402 : CertTree := (.branch false t196074 [(2,t196075),(4,t196076)])
theorem t167402_ok : checkTreeNode 11 72 12 [1,6,0,4,0,10,3,5,9,2] [] [] t167402 = true := by
  dsimp only [t167402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196074_ok,t196075_ok,t196076_ok]
  decide +kernel
def t167401 : CertTree := (.conflictDup 4 6 6 9)
theorem t167401_ok : checkTreeNode 11 72 12 [1,6,0,4,10,9,3,5,11,2] [] [] t167401 = true := by
  decide +kernel
def t167400 : CertTree := (.conflictDup 1 3 5 8)
theorem t167400_ok : checkTreeNode 11 72 12 [1,6,11,4,10,9,3,5,0,2] [] [] t167400 = true := by
  decide +kernel
def t167399 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167399_ok : checkTreeNode 11 72 12 [1,6,0,4,10,9,3,5,0,2] [11] [] t167399 = true := by
  decide +kernel
def t167398 : CertTree := (.conflictDup 4 6 6 10)
theorem t167398_ok : checkTreeNode 11 72 12 [1,6,0,4,9,11,3,5,10,2] [] [] t167398 = true := by
  decide +kernel
def t167397 : CertTree := (.conflictDup 1 3 7 10)
theorem t167397_ok : checkTreeNode 11 72 12 [1,6,11,4,9,0,3,5,10,2] [] [] t167397 = true := by
  decide +kernel
def t167396 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t167396_ok : checkTreeNode 11 72 12 [1,6,0,4,9,0,3,5,10,2] [11] [] t167396 = true := by
  decide +kernel
def t167395 : CertTree := (.conflictDup 3 5 8 10)
theorem t167395_ok : checkTreeNode 11 72 12 [1,6,10,4,9,0,3,5,11,2] [] [] t167395 = true := by
  decide +kernel
def t167394 : CertTree := (.conflictDup 2 4 5 7)
theorem t167394_ok : checkTreeNode 11 72 12 [1,6,10,4,9,11,3,5,0,2] [] [] t167394 = true := by
  decide +kernel
def t167393 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167393_ok : checkTreeNode 11 72 12 [1,6,10,4,9,0,3,5,0,2] [11] [] t167393 = true := by
  decide +kernel
def t167392 : CertTree := (.conflictDup 2 4 8 10)
theorem t167392_ok : checkTreeNode 11 72 12 [1,6,9,4,10,0,3,5,11,2] [] [] t167392 = true := by
  decide +kernel
def t167391 : CertTree := (.conflictDup 1 4 5 8)
theorem t167391_ok : checkTreeNode 11 72 12 [1,6,9,4,10,11,3,5,0,2] [] [] t167391 = true := by
  decide +kernel
def t167390 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167390_ok : checkTreeNode 11 72 12 [1,6,9,4,10,0,3,5,0,2] [11] [] t167390 = true := by
  decide +kernel
def t167389 : CertTree := (.branch false t196071 [(1,t196072),(4,t196073)])
theorem t167389_ok : checkTreeNode 11 72 12 [1,0,6,4,0,5,3,11,7,2] [] [] t167389 = true := by
  dsimp only [t167389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196071_ok,t196072_ok,t196073_ok]
  decide +kernel
def t167388 : CertTree := (.branch false t196068 [(1,t196069),(7,t196070)])
theorem t167388_ok : checkTreeNode 11 72 12 [1,0,6,4,11,5,3,0,7,2] [] [] t167388 = true := by
  dsimp only [t167388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196068_ok,t196069_ok,t196070_ok]
  decide +kernel
def t167387 : CertTree := (.advance 0 2 t196067)
theorem t167387_ok : checkTreeNode 11 72 12 [1,11,6,4,0,5,3,0,7,2] [] [] t167387 = true := by
  dsimp only [t167387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196067_ok]
  decide +kernel
def t167386 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t167386_ok : checkTreeNode 11 72 12 [1,0,6,4,0,5,3,0,7,2] [11] [] t167386 = true := by
  decide +kernel
def t167385 : CertTree := (.branch false t196064 [(2,t196065),(4,t196066)])
theorem t167385_ok : checkTreeNode 11 72 12 [1,6,0,4,0,5,3,10,9,2] [] [] t167385 = true := by
  dsimp only [t167385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196064_ok,t196065_ok,t196066_ok]
  decide +kernel
def t167384 : CertTree := (.branch false t196061 [(2,t196062),(7,t196063)])
theorem t167384_ok : checkTreeNode 11 72 12 [1,6,0,4,10,5,3,0,9,2] [] [] t167384 = true := by
  dsimp only [t167384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196061_ok,t196062_ok,t196063_ok]
  decide +kernel
def t167383 : CertTree := (.branch false t196058 [(4,t196059),(7,t196060)])
theorem t167383_ok : checkTreeNode 11 72 12 [1,6,10,4,0,5,3,0,9,2] [] [] t167383 = true := by
  dsimp only [t167383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196058_ok,t196059_ok,t196060_ok]
  decide +kernel
def t167382 : CertTree := (.conflictDup 3 7 7 10)
theorem t167382_ok : checkTreeNode 11 72 12 [1,6,0,4,10,5,3,9,11,2] [] [] t167382 = true := by
  decide +kernel
def t167381 : CertTree := (.conflictDup 1 3 5 8)
theorem t167381_ok : checkTreeNode 11 72 12 [1,6,11,4,10,5,3,9,0,2] [] [] t167381 = true := by
  decide +kernel
def t167380 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167380_ok : checkTreeNode 11 72 12 [1,6,0,4,10,5,3,9,0,2] [11] [] t167380 = true := by
  decide +kernel
def t167379 : CertTree := (.conflictDup 3 7 7 9)
theorem t167379_ok : checkTreeNode 11 72 12 [1,6,0,4,9,5,3,11,10,2] [] [] t167379 = true := by
  decide +kernel
def t167378 : CertTree := (.conflictDup 1 3 4 7)
theorem t167378_ok : checkTreeNode 11 72 12 [1,6,11,4,9,5,3,0,10,2] [] [] t167378 = true := by
  decide +kernel
def t167377 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c34418820c2)] [])
theorem t167377_ok : checkTreeNode 11 72 12 [1,6,0,4,9,5,3,0,10,2] [11] [] t167377 = true := by
  decide +kernel
def t167376 : CertTree := (.conflictDup 1 4 5 8)
theorem t167376_ok : checkTreeNode 11 72 12 [1,6,9,4,0,5,3,11,10,2] [] [] t167376 = true := by
  decide +kernel
def t167375 : CertTree := (.conflictDup 1 4 4 7)
theorem t167375_ok : checkTreeNode 11 72 12 [1,6,9,4,11,5,3,0,10,2] [] [] t167375 = true := by
  decide +kernel
def t167374 : CertTree := (.dual 7 [(1,p 0x54a41c420c3c72902946)] [])
theorem t167374_ok : checkTreeNode 11 72 12 [1,6,9,4,0,5,3,0,10,2] [11] [] t167374 = true := by
  decide +kernel
def t167373 : CertTree := (.conflictDup 4 6 6 9)
theorem t167373_ok : checkTreeNode 11 72 12 [1,0,0,4,5,11,3,7,6,2] [] [] t167373 = true := by
  decide +kernel
def t167372 : CertTree := (.conflictDup 2 4 7 10)
theorem t167372_ok : checkTreeNode 11 72 12 [1,0,11,4,5,0,3,7,6,2] [] [] t167372 = true := by
  decide +kernel
def t167371 : CertTree := (.advance 0 2 t196057)
theorem t167371_ok : checkTreeNode 11 72 12 [1,11,0,4,5,0,3,7,6,2] [] [] t167371 = true := by
  dsimp only [t167371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196057_ok]
  decide +kernel
def t167370 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t167370_ok : checkTreeNode 11 72 12 [1,0,0,4,5,0,3,7,6,2] [11] [] t167370 = true := by
  decide +kernel
def t167369 : CertTree := (.conflictDup 3 7 7 10)
theorem t167369_ok : checkTreeNode 11 72 12 [1,0,0,4,5,7,3,11,6,2] [] [] t167369 = true := by
  decide +kernel
def t167368 : CertTree := (.conflictDup 2 4 4 7)
theorem t167368_ok : checkTreeNode 11 72 12 [1,0,11,4,5,7,3,0,6,2] [] [] t167368 = true := by
  decide +kernel
def t167367 : CertTree := (.conflictDup 0 2 4 6)
theorem t167367_ok : checkTreeNode 11 72 12 [1,11,0,4,5,7,3,0,6,2] [] [] t167367 = true := by
  decide +kernel
def t167366 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t167366_ok : checkTreeNode 11 72 12 [1,0,0,4,5,7,3,0,6,2] [11] [] t167366 = true := by
  decide +kernel
def t167365 : CertTree := (.branch false t196054 [(2,t196055),(5,t196056)])
theorem t167365_ok : checkTreeNode 11 72 12 [1,6,0,4,5,0,3,11,8,2] [] [] t167365 = true := by
  dsimp only [t167365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196054_ok,t196055_ok,t196056_ok]
  decide +kernel
def t167364 : CertTree := (.branch false t196051 [(2,t196052),(7,t196053)])
theorem t167364_ok : checkTreeNode 11 72 12 [1,6,0,4,5,11,3,0,8,2] [] [] t167364 = true := by
  dsimp only [t167364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196051_ok,t196052_ok,t196053_ok]
  decide +kernel
def t167363 : CertTree := (.branch false t196048 [(5,t196049),(7,t196050)])
theorem t167363_ok : checkTreeNode 11 72 12 [1,6,11,4,5,0,3,0,8,2] [] [] t167363 = true := by
  dsimp only [t167363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196048_ok,t196049_ok,t196050_ok]
  decide +kernel
def t167362 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t167362_ok : checkTreeNode 11 72 12 [1,6,0,4,5,0,3,0,8,2] [11] [] t167362 = true := by
  decide +kernel
def t167361 : CertTree := (.advance 8 10 t196047)
theorem t167361_ok : checkTreeNode 11 72 12 [1,6,0,4,5,0,3,8,10,2] [] [] t167361 = true := by
  dsimp only [t167361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196047_ok]
  decide +kernel
def t167360 : CertTree := (.branch false t196044 [(2,t196045),(8,t196046)])
theorem t167360_ok : checkTreeNode 11 72 12 [1,6,0,4,5,10,3,8,0,2] [] [] t167360 = true := by
  dsimp only [t167360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196044_ok,t196045_ok,t196046_ok]
  decide +kernel
def t167359 : CertTree := (.branch false t196041 [(5,t196042),(8,t196043)])
theorem t167359_ok : checkTreeNode 11 72 12 [1,6,10,4,5,0,3,8,0,2] [] [] t167359 = true := by
  dsimp only [t167359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196041_ok,t196042_ok,t196043_ok]
  decide +kernel
def t167358 : CertTree := (.advance 8 10 t196040)
theorem t167358_ok : checkTreeNode 11 72 12 [1,6,0,4,5,8,3,0,10,2] [] [] t167358 = true := by
  dsimp only [t167358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196040_ok]
  decide +kernel
def t130829 : CertTree := (.conflictDup 4 7 7 10)
theorem t130829_ok : checkTreeNode 11 72 11 [1,0,0,4,8,6,3,10,5,2] [] [] t130829 = true := by
  decide +kernel
def t130828 : CertTree := (.conflictDup 2 4 4 6)
theorem t130828_ok : checkTreeNode 11 72 11 [1,0,10,4,8,6,3,0,5,2] [] [] t130828 = true := by
  decide +kernel
def t130827 : CertTree := (.advance 0 2 t167417)
theorem t130827_ok : checkTreeNode 11 72 11 [1,10,0,4,8,6,3,0,5,2] [] [] t130827 = true := by
  dsimp only [t130827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167417_ok]
  decide +kernel
def t130826 : CertTree := (.dual 10005 [(385,p 0x2a520e290614828a41079a3082),(1153,p 0x942048a1082),(770,p 0x842048a1082),(1154,p 0x842038a1082)] [])
theorem t130826_ok : checkTreeNode 11 72 11 [1,0,0,4,8,6,3,0,5,2] [10] [] t130826 = true := by
  decide +kernel
def t130825 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t130825_ok : checkTreeNode 11 72 11 [1,0,8,4,0,6,3,10,5,2] [] [] t130825 = true := by
  decide +kernel
def t130824 : CertTree := (.branch false t167414 [(1,t167415),(7,t167416)])
theorem t130824_ok : checkTreeNode 11 72 11 [1,0,8,4,10,6,3,0,5,2] [] [] t130824 = true := by
  dsimp only [t130824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167414_ok,t167415_ok,t167416_ok]
  decide +kernel
def t130823 : CertTree := (.advance 0 2 t167413)
theorem t130823_ok : checkTreeNode 11 72 11 [1,10,8,4,0,6,3,0,5,2] [] [] t130823 = true := by
  dsimp only [t130823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167413_ok]
  decide +kernel
def t130822 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t130822_ok : checkTreeNode 11 72 11 [1,0,8,4,0,6,3,0,5,2] [10] [] t130822 = true := by
  decide +kernel
def t130821 : CertTree := (.advance 5 7 t167412)
theorem t130821_ok : checkTreeNode 11 72 11 [1,0,9,4,6,8,3,0,5,2] [] [] t130821 = true := by
  dsimp only [t130821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167412_ok]
  decide +kernel
def t130820 : CertTree := (.branch false t167408 [(2,t167409),(5,t167410),(7,t167411)])
theorem t130820_ok : checkTreeNode 11 72 11 [1,8,0,4,6,0,3,0,5,2] [] [] t130820 = true := by
  dsimp only [t130820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167408_ok,t167409_ok,t167410_ok,t167411_ok]
  decide +kernel
def t130819 : CertTree := (.advance 5 7 t167407)
theorem t130819_ok : checkTreeNode 11 72 11 [1,0,6,4,9,8,3,0,5,2] [] [] t130819 = true := by
  dsimp only [t130819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167407_ok]
  decide +kernel
def t130818 : CertTree := (.branch false t167403 [(4,t167404),(5,t167405),(7,t167406)])
theorem t130818_ok : checkTreeNode 11 72 11 [1,8,6,4,0,0,3,0,5,2] [] [] t130818 = true := by
  dsimp only [t130818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167403_ok,t167404_ok,t167405_ok,t167406_ok]
  decide +kernel
def t130817 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t130817_ok : checkTreeNode 11 72 11 [1,0,7,4,0,6,3,5,10,2] [] [] t130817 = true := by
  decide +kernel
def t130816 : CertTree := (.conflictDup 3 5 5 8)
theorem t130816_ok : checkTreeNode 11 72 11 [1,0,7,4,10,6,3,5,0,2] [] [] t130816 = true := by
  decide +kernel
def t130815 : CertTree := (.conflictDup 0 2 2 4)
theorem t130815_ok : checkTreeNode 11 72 11 [1,10,7,4,0,6,3,5,0,2] [] [] t130815 = true := by
  decide +kernel
def t130814 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t130814_ok : checkTreeNode 11 72 11 [1,0,7,4,0,6,3,5,0,2] [10] [] t130814 = true := by
  decide +kernel
def t130813 : CertTree := (.advance 8 10 t167402)
theorem t130813_ok : checkTreeNode 11 72 11 [1,6,0,4,0,10,3,5,9,2] [] [] t130813 = true := by
  dsimp only [t130813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167402_ok]
  decide +kernel
def t130812 : CertTree := (.conflictDup 3 5 7 9)
theorem t130812_ok : checkTreeNode 11 72 11 [1,6,0,4,10,0,3,5,9,2] [] [] t130812 = true := by
  decide +kernel
def t130811 : CertTree := (.conflictDup 1 3 7 10)
theorem t130811_ok : checkTreeNode 11 72 11 [1,6,10,4,0,0,3,5,9,2] [] [] t130811 = true := by
  decide +kernel
def t130810 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t130810_ok : checkTreeNode 11 72 11 [1,6,0,4,0,0,3,5,9,2] [10] [] t130810 = true := by
  decide +kernel
def t130809 : CertTree := (.conflictDup 5 7 8 10)
theorem t130809_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,3,5,10,2] [] [] t130809 = true := by
  decide +kernel
def t130808 : CertTree := (.branch false t167399 [(2,t167400),(8,t167401)])
theorem t130808_ok : checkTreeNode 11 72 11 [1,6,0,4,10,9,3,5,0,2] [] [] t130808 = true := by
  dsimp only [t130808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167399_ok,t167400_ok,t167401_ok]
  decide +kernel
def t130807 : CertTree := (.conflictDup 0 3 5 8)
theorem t130807_ok : checkTreeNode 11 72 11 [1,6,10,4,0,9,3,5,0,2] [] [] t130807 = true := by
  decide +kernel
def t130806 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t130806_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,3,5,0,2] [10] [] t130806 = true := by
  decide +kernel
def t130805 : CertTree := (.branch false t167396 [(2,t167397),(5,t167398)])
theorem t130805_ok : checkTreeNode 11 72 11 [1,6,0,4,9,0,3,5,10,2] [] [] t130805 = true := by
  dsimp only [t130805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167396_ok,t167397_ok,t167398_ok]
  decide +kernel
def t130804 : CertTree := (.conflictDup 3 5 5 7)
theorem t130804_ok : checkTreeNode 11 72 11 [1,6,0,4,9,10,3,5,0,2] [] [] t130804 = true := by
  decide +kernel
def t130803 : CertTree := (.branch false t167393 [(5,t167394),(8,t167395)])
theorem t130803_ok : checkTreeNode 11 72 11 [1,6,10,4,9,0,3,5,0,2] [] [] t130803 = true := by
  dsimp only [t130803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167393_ok,t167394_ok,t167395_ok]
  decide +kernel
def t130802 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t130802_ok : checkTreeNode 11 72 11 [1,6,0,4,9,0,3,5,0,2] [10] [] t130802 = true := by
  decide +kernel
def t130801 : CertTree := (.conflictDup 1 3 7 9)
theorem t130801_ok : checkTreeNode 11 72 11 [1,6,9,4,0,0,3,5,10,2] [] [] t130801 = true := by
  decide +kernel
def t130800 : CertTree := (.conflictDup 2 4 5 7)
theorem t130800_ok : checkTreeNode 11 72 11 [1,6,9,4,0,10,3,5,0,2] [] [] t130800 = true := by
  decide +kernel
def t130799 : CertTree := (.branch false t167390 [(5,t167391),(8,t167392)])
theorem t130799_ok : checkTreeNode 11 72 11 [1,6,9,4,10,0,3,5,0,2] [] [] t130799 = true := by
  dsimp only [t130799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167390_ok,t167391_ok,t167392_ok]
  decide +kernel
def t130798 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t130798_ok : checkTreeNode 11 72 11 [1,6,9,4,0,0,3,5,0,2] [10] [] t130798 = true := by
  decide +kernel
def t130797 : CertTree := (.dual 9999 [(667,p 0x1e394814a3162082),(666,p 0x1e394814a3122082),(1334,p 0x1084)] [])
theorem t130797_ok : checkTreeNode 11 72 11 [1,0,7,4,0,5,3,6,10,2] [] [] t130797 = true := by
  decide +kernel
def t130796 : CertTree := (.conflictDup 3 5 5 8)
theorem t130796_ok : checkTreeNode 11 72 11 [1,0,7,4,10,5,3,6,0,2] [] [] t130796 = true := by
  decide +kernel
def t130795 : CertTree := (.conflictDup 0 2 2 4)
theorem t130795_ok : checkTreeNode 11 72 11 [1,10,7,4,0,5,3,6,0,2] [] [] t130795 = true := by
  decide +kernel
def t130794 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t130794_ok : checkTreeNode 11 72 11 [1,0,7,4,0,5,3,6,0,2] [10] [] t130794 = true := by
  decide +kernel
def t130793 : CertTree := (.branch false t167386 [(1,t167387),(4,t167388),(7,t167389)])
theorem t130793_ok : checkTreeNode 11 72 11 [1,0,6,4,0,5,3,0,7,2] [] [] t130793 = true := by
  dsimp only [t130793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167386_ok,t167387_ok,t167388_ok,t167389_ok]
  decide +kernel
def t130792 : CertTree := (.advance 8 10 t167385)
theorem t130792_ok : checkTreeNode 11 72 11 [1,6,0,4,0,5,3,10,9,2] [] [] t130792 = true := by
  dsimp only [t130792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167385_ok]
  decide +kernel
def t130791 : CertTree := (.advance 8 10 t167384)
theorem t130791_ok : checkTreeNode 11 72 11 [1,6,0,4,10,5,3,0,9,2] [] [] t130791 = true := by
  dsimp only [t130791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167384_ok]
  decide +kernel
def t130790 : CertTree := (.advance 8 10 t167383)
theorem t130790_ok : checkTreeNode 11 72 11 [1,6,10,4,0,5,3,0,9,2] [] [] t130790 = true := by
  dsimp only [t130790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167383_ok]
  decide +kernel
def t130789 : CertTree := (.dual 8 [(1,p 0x2a520e25061e39482c418820c2),(1,p 0x529418c6)] [])
theorem t130789_ok : checkTreeNode 11 72 11 [1,6,0,4,0,5,3,0,9,2] [10] [] t130789 = true := by
  decide +kernel
def t130788 : CertTree := (.conflictDup 6 8 8 10)
theorem t130788_ok : checkTreeNode 11 72 11 [1,6,0,4,0,5,3,9,10,2] [] [] t130788 = true := by
  decide +kernel
def t130787 : CertTree := (.branch false t167380 [(2,t167381),(8,t167382)])
theorem t130787_ok : checkTreeNode 11 72 11 [1,6,0,4,10,5,3,9,0,2] [] [] t130787 = true := by
  dsimp only [t130787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167380_ok,t167381_ok,t167382_ok]
  decide +kernel
def t130786 : CertTree := (.conflictDup 0 3 5 8)
theorem t130786_ok : checkTreeNode 11 72 11 [1,6,10,4,0,5,3,9,0,2] [] [] t130786 = true := by
  decide +kernel
def t130785 : CertTree := (.dual 5000 [(156,p 0x54a4a0524e292622394834518828c2),(469,p 0x54a4a0524e292622394824418820c2)] [])
theorem t130785_ok : checkTreeNode 11 72 11 [1,6,0,4,0,5,3,9,0,2] [10] [] t130785 = true := by
  decide +kernel
def t130784 : CertTree := (.branch false t167377 [(2,t167378),(7,t167379)])
theorem t130784_ok : checkTreeNode 11 72 11 [1,6,0,4,9,5,3,0,10,2] [] [] t130784 = true := by
  dsimp only [t130784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167377_ok,t167378_ok,t167379_ok]
  decide +kernel
def t130783 : CertTree := (.conflictDup 3 5 6 8)
theorem t130783_ok : checkTreeNode 11 72 11 [1,6,0,4,9,5,3,10,0,2] [] [] t130783 = true := by
  decide +kernel
def t130782 : CertTree := (.conflictDup 0 3 4 7)
theorem t130782_ok : checkTreeNode 11 72 11 [1,6,10,4,9,5,3,0,0,2] [] [] t130782 = true := by
  decide +kernel
def t130781 : CertTree := (.dual 20 [(1,p 0x555290714830a41442083c718838c2),(5,p 0x54842018c6)] [])
theorem t130781_ok : checkTreeNode 11 72 11 [1,6,0,4,9,5,3,0,0,2] [10] [] t130781 = true := by
  decide +kernel
def t130780 : CertTree := (.branch false t167374 [(4,t167375),(7,t167376)])
theorem t130780_ok : checkTreeNode 11 72 11 [1,6,9,4,0,5,3,0,10,2] [] [] t130780 = true := by
  dsimp only [t130780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167374_ok,t167375_ok,t167376_ok]
  decide +kernel
def t130779 : CertTree := (.conflictDup 2 4 6 8)
theorem t130779_ok : checkTreeNode 11 72 11 [1,6,9,4,0,5,3,10,0,2] [] [] t130779 = true := by
  decide +kernel
def t130778 : CertTree := (.conflictDup 1 3 4 6)
theorem t130778_ok : checkTreeNode 11 72 11 [1,6,9,4,10,5,3,0,0,2] [] [] t130778 = true := by
  decide +kernel
def t130777 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t130777_ok : checkTreeNode 11 72 11 [1,6,9,4,0,5,3,0,0,2] [10] [] t130777 = true := by
  decide +kernel
def t130776 : CertTree := (.branch false t167370 [(1,t167371),(2,t167372),(5,t167373)])
theorem t130776_ok : checkTreeNode 11 72 11 [1,0,0,4,5,0,3,7,6,2] [] [] t130776 = true := by
  dsimp only [t130776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167370_ok,t167371_ok,t167372_ok,t167373_ok]
  decide +kernel
def t130775 : CertTree := (.branch false t167366 [(1,t167367),(2,t167368),(7,t167369)])
theorem t130775_ok : checkTreeNode 11 72 11 [1,0,0,4,5,7,3,0,6,2] [] [] t130775 = true := by
  dsimp only [t130775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167366_ok,t167367_ok,t167368_ok,t167369_ok]
  decide +kernel
def t130774 : CertTree := (.conflictDup 2 5 7 9)
theorem t130774_ok : checkTreeNode 11 72 11 [1,0,7,4,5,0,3,10,6,2] [] [] t130774 = true := by
  decide +kernel
def t130773 : CertTree := (.dual 10003 [(714,p 0x2a520e2106162882),(715,p 0x2a520e2106122082)] [])
theorem t130773_ok : checkTreeNode 11 72 11 [1,0,7,4,5,10,3,0,6,2] [] [] t130773 = true := by
  decide +kernel
def t130772 : CertTree := (.conflictDup 0 2 2 4)
theorem t130772_ok : checkTreeNode 11 72 11 [1,10,7,4,5,0,3,0,6,2] [] [] t130772 = true := by
  decide +kernel
def t130771 : CertTree := (.dual 10000 [(385,p 0x2a520e4c731439881cc3162882),(1153,p 0x15250722318a18c4122082),(385,p 0x318c)] [])
theorem t130771_ok : checkTreeNode 11 72 11 [1,0,7,4,5,0,3,0,6,2] [10] [] t130771 = true := by
  decide +kernel
def t130770 : CertTree := (.branch false t167362 [(2,t167363),(5,t167364),(7,t167365)])
theorem t130770_ok : checkTreeNode 11 72 11 [1,6,0,4,5,0,3,0,8,2] [] [] t130770 = true := by
  dsimp only [t130770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167362_ok,t167363_ok,t167364_ok,t167365_ok]
  decide +kernel
def t130769 : CertTree := (.advance 6 8 t167361)
theorem t130769_ok : checkTreeNode 11 72 11 [1,6,0,4,5,0,3,8,10,2] [] [] t130769 = true := by
  dsimp only [t130769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167361_ok]
  decide +kernel
def t130768 : CertTree := (.advance 6 8 t167360)
theorem t130768_ok : checkTreeNode 11 72 11 [1,6,0,4,5,10,3,8,0,2] [] [] t130768 = true := by
  dsimp only [t130768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167360_ok]
  decide +kernel
def t130767 : CertTree := (.advance 6 8 t167359)
theorem t130767_ok : checkTreeNode 11 72 11 [1,6,10,4,5,0,3,8,0,2] [] [] t130767 = true := by
  dsimp only [t130767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167359_ok]
  decide +kernel
def t130766 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t130766_ok : checkTreeNode 11 72 11 [1,6,0,4,5,0,3,8,0,2] [10] [] t130766 = true := by
  decide +kernel
def t130765 : CertTree := (.advance 5 7 t167358)
theorem t130765_ok : checkTreeNode 11 72 11 [1,6,0,4,5,8,3,0,10,2] [] [] t130765 = true := by
  dsimp only [t130765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167358_ok]
  decide +kernel
def t130764 : CertTree := (.conflictDup 4 6 6 8)
theorem t130764_ok : checkTreeNode 11 72 11 [1,6,0,4,5,8,3,10,0,2] [] [] t130764 = true := by
  decide +kernel
def t130763 : CertTree := (.conflictDup 1 3 4 7)
theorem t130763_ok : checkTreeNode 11 72 11 [1,6,10,4,5,8,3,0,0,2] [] [] t130763 = true := by
  decide +kernel
def t130762 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t130762_ok : checkTreeNode 11 72 11 [1,6,0,4,5,8,3,0,0,2] [10] [] t130762 = true := by
  decide +kernel
def t91151 : CertTree := (.branch false t130826 [(1,t130827),(2,t130828),(7,t130829)])
theorem t91151_ok : checkTreeNode 11 72 10 [1,0,0,4,8,6,3,0,5,2] [] [] t91151 = true := by
  dsimp only [t91151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130826_ok,t130827_ok,t130828_ok,t130829_ok]
  decide +kernel
def t91150 : CertTree := (.branch false t130822 [(1,t130823),(4,t130824),(7,t130825)])
theorem t91150_ok : checkTreeNode 11 72 10 [1,0,8,4,0,6,3,0,5,2] [] [] t91150 = true := by
  dsimp only [t91150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130822_ok,t130823_ok,t130824_ok,t130825_ok]
  decide +kernel
def t91149 : CertTree := (.conflictDup 4 6 7 10)
theorem t91149_ok : checkTreeNode 11 72 10 [1,0,0,4,6,9,3,8,5,2] [] [] t91149 = true := by
  decide +kernel
def t91148 : CertTree := (.conflictDup 2 4 7 9)
theorem t91148_ok : checkTreeNode 11 72 10 [1,0,9,4,6,0,3,8,5,2] [] [] t91148 = true := by
  decide +kernel
def t91147 : CertTree := (.conflictDup 0 2 3 5)
theorem t91147_ok : checkTreeNode 11 72 10 [1,9,0,4,6,0,3,8,5,2] [] [] t91147 = true := by
  decide +kernel
def t91146 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t91146_ok : checkTreeNode 11 72 10 [1,0,0,4,6,0,3,8,5,2] [9] [] t91146 = true := by
  decide +kernel
def t91145 : CertTree := (.conflictDup 4 6 7 9)
theorem t91145_ok : checkTreeNode 11 72 10 [1,0,0,4,6,8,3,9,5,2] [] [] t91145 = true := by
  decide +kernel
def t91144 : CertTree := (.advance 3 5 t130821)
theorem t91144_ok : checkTreeNode 11 72 10 [1,0,9,4,6,8,3,0,5,2] [] [] t91144 = true := by
  dsimp only [t91144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130821_ok]
  decide +kernel
def t91143 : CertTree := (.conflictDup 0 2 3 5)
theorem t91143_ok : checkTreeNode 11 72 10 [1,9,0,4,6,8,3,0,5,2] [] [] t91143 = true := by
  decide +kernel
def t91142 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t91142_ok : checkTreeNode 11 72 10 [1,0,0,4,6,8,3,0,5,2] [9] [] t91142 = true := by
  decide +kernel
def t91141 : CertTree := (.conflictDup 2 4 6 8)
theorem t91141_ok : checkTreeNode 11 72 10 [1,0,8,4,6,0,3,9,5,2] [] [] t91141 = true := by
  decide +kernel
def t91140 : CertTree := (.conflictDup 2 4 5 7)
theorem t91140_ok : checkTreeNode 11 72 10 [1,0,8,4,6,9,3,0,5,2] [] [] t91140 = true := by
  decide +kernel
def t91139 : CertTree := (.conflictDup 0 2 3 5)
theorem t91139_ok : checkTreeNode 11 72 10 [1,9,8,4,6,0,3,0,5,2] [] [] t91139 = true := by
  decide +kernel
def t91138 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t91138_ok : checkTreeNode 11 72 10 [1,0,8,4,6,0,3,0,5,2] [9] [] t91138 = true := by
  decide +kernel
def t91137 : CertTree := (.advance 3 5 t130820)
theorem t91137_ok : checkTreeNode 11 72 10 [1,8,0,4,6,0,3,0,5,2] [] [] t91137 = true := by
  dsimp only [t91137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130820_ok]
  decide +kernel
def t91136 : CertTree := (.dual 10003 [(53,p 0x1e39481ca31a3082),(263,p 0x1e314818a3122082),(1000,p 0x1e314814a3122082),(263,p 0x1a314814a3122082),(158,p 0x14a50a1082)] [])
theorem t91136_ok : checkTreeNode 11 72 10 [1,0,6,4,0,9,3,8,5,2] [] [] t91136 = true := by
  decide +kernel
def t91135 : CertTree := (.conflictDup 3 5 7 9)
theorem t91135_ok : checkTreeNode 11 72 10 [1,0,6,4,9,0,3,8,5,2] [] [] t91135 = true := by
  decide +kernel
def t91134 : CertTree := (.conflictDup 1 3 7 10)
theorem t91134_ok : checkTreeNode 11 72 10 [1,9,6,4,0,0,3,8,5,2] [] [] t91134 = true := by
  decide +kernel
def t91133 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t91133_ok : checkTreeNode 11 72 10 [1,0,6,4,0,0,3,8,5,2] [9] [] t91133 = true := by
  decide +kernel
def t91132 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t91132_ok : checkTreeNode 11 72 10 [1,0,6,4,0,8,3,9,5,2] [] [] t91132 = true := by
  decide +kernel
def t91131 : CertTree := (.advance 2 4 t130819)
theorem t91131_ok : checkTreeNode 11 72 10 [1,0,6,4,9,8,3,0,5,2] [] [] t91131 = true := by
  dsimp only [t91131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130819_ok]
  decide +kernel
def t91130 : CertTree := (.conflictDup 0 2 2 4)
theorem t91130_ok : checkTreeNode 11 72 10 [1,9,6,4,0,8,3,0,5,2] [] [] t91130 = true := by
  decide +kernel
def t91129 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t91129_ok : checkTreeNode 11 72 10 [1,0,6,4,0,8,3,0,5,2] [9] [] t91129 = true := by
  decide +kernel
def t91128 : CertTree := (.conflictDup 3 5 6 8)
theorem t91128_ok : checkTreeNode 11 72 10 [1,0,6,4,8,0,3,9,5,2] [] [] t91128 = true := by
  decide +kernel
def t91127 : CertTree := (.conflictDup 3 5 5 7)
theorem t91127_ok : checkTreeNode 11 72 10 [1,0,6,4,8,9,3,0,5,2] [] [] t91127 = true := by
  decide +kernel
def t91126 : CertTree := (.conflictDup 0 2 2 4)
theorem t91126_ok : checkTreeNode 11 72 10 [1,9,6,4,8,0,3,0,5,2] [] [] t91126 = true := by
  decide +kernel
def t91125 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t91125_ok : checkTreeNode 11 72 10 [1,0,6,4,8,0,3,0,5,2] [9] [] t91125 = true := by
  decide +kernel
def t91124 : CertTree := (.advance 2 4 t130818)
theorem t91124_ok : checkTreeNode 11 72 10 [1,8,6,4,0,0,3,0,5,2] [] [] t91124 = true := by
  dsimp only [t91124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130818_ok]
  decide +kernel
def t91123 : CertTree := (.branch false t130814 [(1,t130815),(4,t130816),(8,t130817)])
theorem t91123_ok : checkTreeNode 11 72 10 [1,0,7,4,0,6,3,5,0,2] [] [] t91123 = true := by
  dsimp only [t91123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130814_ok,t130815_ok,t130816_ok,t130817_ok]
  decide +kernel
def t91122 : CertTree := (.conflictDup 2 4 8 10)
theorem t91122_ok : checkTreeNode 11 72 10 [1,0,7,4,6,0,3,5,9,2] [] [] t91122 = true := by
  decide +kernel
def t91121 : CertTree := (.conflictDup 2 5 5 8)
theorem t91121_ok : checkTreeNode 11 72 10 [1,0,7,4,6,9,3,5,0,2] [] [] t91121 = true := by
  decide +kernel
def t91120 : CertTree := (.conflictDup 0 2 3 5)
theorem t91120_ok : checkTreeNode 11 72 10 [1,9,7,4,6,0,3,5,0,2] [] [] t91120 = true := by
  decide +kernel
def t91119 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91119_ok : checkTreeNode 11 72 10 [1,0,7,4,6,0,3,5,0,2] [9] [] t91119 = true := by
  decide +kernel
def t91118 : CertTree := (.conflictDup 3 5 8 10)
theorem t91118_ok : checkTreeNode 11 72 10 [1,0,6,4,7,0,3,5,9,2] [] [] t91118 = true := by
  decide +kernel
def t91117 : CertTree := (.conflictDup 2 5 5 8)
theorem t91117_ok : checkTreeNode 11 72 10 [1,0,6,4,7,9,3,5,0,2] [] [] t91117 = true := by
  decide +kernel
def t91116 : CertTree := (.conflictDup 0 2 2 4)
theorem t91116_ok : checkTreeNode 11 72 10 [1,9,6,4,7,0,3,5,0,2] [] [] t91116 = true := by
  decide +kernel
def t91115 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91115_ok : checkTreeNode 11 72 10 [1,0,6,4,7,0,3,5,0,2] [9] [] t91115 = true := by
  decide +kernel
def t91114 : CertTree := (.branch false t130810 [(2,t130811),(4,t130812),(5,t130813)])
theorem t91114_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,3,5,9,2] [] [] t91114 = true := by
  dsimp only [t91114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130810_ok,t130811_ok,t130812_ok,t130813_ok]
  decide +kernel
def t91113 : CertTree := (.branch false t130806 [(2,t130807),(4,t130808),(8,t130809)])
theorem t91113_ok : checkTreeNode 11 72 10 [1,6,0,4,0,9,3,5,0,2] [] [] t91113 = true := by
  dsimp only [t91113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130806_ok,t130807_ok,t130808_ok,t130809_ok]
  decide +kernel
def t91112 : CertTree := (.branch false t130802 [(2,t130803),(5,t130804),(8,t130805)])
theorem t91112_ok : checkTreeNode 11 72 10 [1,6,0,4,9,0,3,5,0,2] [] [] t91112 = true := by
  dsimp only [t91112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130802_ok,t130803_ok,t130804_ok,t130805_ok]
  decide +kernel
def t91111 : CertTree := (.branch false t130798 [(4,t130799),(5,t130800),(8,t130801)])
theorem t91111_ok : checkTreeNode 11 72 10 [1,6,9,4,0,0,3,5,0,2] [] [] t91111 = true := by
  dsimp only [t91111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130798_ok,t130799_ok,t130800_ok,t130801_ok]
  decide +kernel
def t91110 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t91110_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,3,5,0,2] [9] [] t91110 = true := by
  decide +kernel
def t91109 : CertTree := (.branch false t130794 [(1,t130795),(4,t130796),(8,t130797)])
theorem t91109_ok : checkTreeNode 11 72 10 [1,0,7,4,0,5,3,6,0,2] [] [] t91109 = true := by
  dsimp only [t91109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130794_ok,t130795_ok,t130796_ok,t130797_ok]
  decide +kernel
def t91108 : CertTree := (.advance 2 4 t130793)
theorem t91108_ok : checkTreeNode 11 72 10 [1,0,6,4,0,5,3,0,7,2] [] [] t91108 = true := by
  dsimp only [t91108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130793_ok]
  decide +kernel
def t91107 : CertTree := (.branch false t130789 [(2,t130790),(4,t130791),(7,t130792)])
theorem t91107_ok : checkTreeNode 11 72 10 [1,6,0,4,0,5,3,0,9,2] [] [] t91107 = true := by
  dsimp only [t91107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130789_ok,t130790_ok,t130791_ok,t130792_ok]
  decide +kernel
def t91106 : CertTree := (.branch false t130785 [(2,t130786),(4,t130787),(8,t130788)])
theorem t91106_ok : checkTreeNode 11 72 10 [1,6,0,4,0,5,3,9,0,2] [] [] t91106 = true := by
  dsimp only [t91106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130785_ok,t130786_ok,t130787_ok,t130788_ok]
  decide +kernel
def t91105 : CertTree := (.branch false t130781 [(2,t130782),(7,t130783),(8,t130784)])
theorem t91105_ok : checkTreeNode 11 72 10 [1,6,0,4,9,5,3,0,0,2] [] [] t91105 = true := by
  dsimp only [t91105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130781_ok,t130782_ok,t130783_ok,t130784_ok]
  decide +kernel
def t91104 : CertTree := (.branch false t130777 [(4,t130778),(7,t130779),(8,t130780)])
theorem t91104_ok : checkTreeNode 11 72 10 [1,6,9,4,0,5,3,0,0,2] [] [] t91104 = true := by
  dsimp only [t91104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130777_ok,t130778_ok,t130779_ok,t130780_ok]
  decide +kernel
def t91103 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t91103_ok : checkTreeNode 11 72 10 [1,6,0,4,0,5,3,0,0,2] [9] [] t91103 = true := by
  decide +kernel
def t91102 : CertTree := (.advance 6 8 t130776)
theorem t91102_ok : checkTreeNode 11 72 10 [1,0,0,4,5,0,3,7,6,2] [] [] t91102 = true := by
  dsimp only [t91102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130776_ok]
  decide +kernel
def t91101 : CertTree := (.advance 5 7 t130775)
theorem t91101_ok : checkTreeNode 11 72 10 [1,0,0,4,5,7,3,0,6,2] [] [] t91101 = true := by
  dsimp only [t91101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130775_ok]
  decide +kernel
def t91100 : CertTree := (.branch false t130771 [(1,t130772),(5,t130773),(7,t130774)])
theorem t91100_ok : checkTreeNode 11 72 10 [1,0,7,4,5,0,3,0,6,2] [] [] t91100 = true := by
  dsimp only [t91100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130771_ok,t130772_ok,t130773_ok,t130774_ok]
  decide +kernel
def t91099 : CertTree := (.advance 8 10 t130770)
theorem t91099_ok : checkTreeNode 11 72 10 [1,6,0,4,5,0,3,0,8,2] [] [] t91099 = true := by
  dsimp only [t91099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130770_ok]
  decide +kernel
def t91098 : CertTree := (.branch false t130766 [(2,t130767),(5,t130768),(8,t130769)])
theorem t91098_ok : checkTreeNode 11 72 10 [1,6,0,4,5,0,3,8,0,2] [] [] t91098 = true := by
  dsimp only [t91098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130766_ok,t130767_ok,t130768_ok,t130769_ok]
  decide +kernel
def t91097 : CertTree := (.branch false t130762 [(2,t130763),(7,t130764),(8,t130765)])
theorem t91097_ok : checkTreeNode 11 72 10 [1,6,0,4,5,8,3,0,0,2] [] [] t91097 = true := by
  dsimp only [t91097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130762_ok,t130763_ok,t130764_ok,t130765_ok]
  decide +kernel
def t55030 : CertTree := (.dual 16 [(1,p 0x3c72904922082),(1,p 0x3c62904922082),(1,p 0x3c629048e1882)] [])
theorem t55030_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,3,8,5,2] [] [] t55030 = true := by
  decide +kernel
def t55029 : CertTree := (.advance 5 7 t91151)
theorem t55029_ok : checkTreeNode 11 72 9 [1,0,0,4,8,6,3,0,5,2] [] [] t55029 = true := by
  dsimp only [t55029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91151_ok]
  decide +kernel
def t55028 : CertTree := (.advance 5 7 t91150)
theorem t55028_ok : checkTreeNode 11 72 9 [1,0,8,4,0,6,3,0,5,2] [] [] t55028 = true := by
  dsimp only [t55028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91150_ok]
  decide +kernel
def t55027 : CertTree := (.conflictDup 0 2 5 7)
theorem t55027_ok : checkTreeNode 11 72 9 [1,8,0,4,0,6,3,0,5,2] [] [] t55027 = true := by
  decide +kernel
def t55026 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t55026_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,3,0,5,2] [8] [] t55026 = true := by
  decide +kernel
def t55025 : CertTree := (.branch false t91146 [(1,t91147),(2,t91148),(5,t91149)])
theorem t55025_ok : checkTreeNode 11 72 9 [1,0,0,4,6,0,3,8,5,2] [] [] t55025 = true := by
  dsimp only [t55025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91146_ok,t91147_ok,t91148_ok,t91149_ok]
  decide +kernel
def t55024 : CertTree := (.branch false t91142 [(1,t91143),(2,t91144),(7,t91145)])
theorem t55024_ok : checkTreeNode 11 72 9 [1,0,0,4,6,8,3,0,5,2] [] [] t55024 = true := by
  dsimp only [t55024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91142_ok,t91143_ok,t91144_ok,t91145_ok]
  decide +kernel
def t55023 : CertTree := (.branch false t91138 [(1,t91139),(5,t91140),(7,t91141)])
theorem t55023_ok : checkTreeNode 11 72 9 [1,0,8,4,6,0,3,0,5,2] [] [] t55023 = true := by
  dsimp only [t55023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91138_ok,t91139_ok,t91140_ok,t91141_ok]
  decide +kernel
def t55022 : CertTree := (.advance 0 2 t91137)
theorem t55022_ok : checkTreeNode 11 72 9 [1,8,0,4,6,0,3,0,5,2] [] [] t55022 = true := by
  dsimp only [t55022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91137_ok]
  decide +kernel
def t55021 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t55021_ok : checkTreeNode 11 72 9 [1,0,0,4,6,0,3,0,5,2] [8] [] t55021 = true := by
  decide +kernel
def t55020 : CertTree := (.branch false t91133 [(1,t91134),(4,t91135),(5,t91136)])
theorem t55020_ok : checkTreeNode 11 72 9 [1,0,6,4,0,0,3,8,5,2] [] [] t55020 = true := by
  dsimp only [t55020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91133_ok,t91134_ok,t91135_ok,t91136_ok]
  decide +kernel
def t55019 : CertTree := (.branch false t91129 [(1,t91130),(4,t91131),(7,t91132)])
theorem t55019_ok : checkTreeNode 11 72 9 [1,0,6,4,0,8,3,0,5,2] [] [] t55019 = true := by
  dsimp only [t55019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91129_ok,t91130_ok,t91131_ok,t91132_ok]
  decide +kernel
def t55018 : CertTree := (.branch false t91125 [(1,t91126),(5,t91127),(7,t91128)])
theorem t55018_ok : checkTreeNode 11 72 9 [1,0,6,4,8,0,3,0,5,2] [] [] t55018 = true := by
  dsimp only [t55018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91125_ok,t91126_ok,t91127_ok,t91128_ok]
  decide +kernel
def t55017 : CertTree := (.advance 0 2 t91124)
theorem t55017_ok : checkTreeNode 11 72 9 [1,8,6,4,0,0,3,0,5,2] [] [] t55017 = true := by
  dsimp only [t55017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91124_ok]
  decide +kernel
def t55016 : CertTree := (.dual 10000 [(385,p 0x54a41c99e39481ca3162882),(1153,p 0x54941c89a314814a3122082),(385,p 0x318c)] [])
theorem t55016_ok : checkTreeNode 11 72 9 [1,0,6,4,0,0,3,0,5,2] [8] [] t55016 = true := by
  decide +kernel
def t55015 : CertTree := (.advance 5 7 t91123)
theorem t55015_ok : checkTreeNode 11 72 9 [1,0,7,4,0,6,3,5,0,2] [] [] t55015 = true := by
  dsimp only [t55015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91123_ok]
  decide +kernel
def t55014 : CertTree := (.branch false t91119 [(1,t91120),(5,t91121),(8,t91122)])
theorem t55014_ok : checkTreeNode 11 72 9 [1,0,7,4,6,0,3,5,0,2] [] [] t55014 = true := by
  dsimp only [t55014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91119_ok,t91120_ok,t91121_ok,t91122_ok]
  decide +kernel
def t55013 : CertTree := (.branch false t91115 [(1,t91116),(5,t91117),(8,t91118)])
theorem t55013_ok : checkTreeNode 11 72 9 [1,0,6,4,7,0,3,5,0,2] [] [] t55013 = true := by
  dsimp only [t55013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91115_ok,t91116_ok,t91117_ok,t91118_ok]
  decide +kernel
def t55012 : CertTree := (.branch false t91110 [(2,t91111),(4,t91112),(5,t91113),(8,t91114)])
theorem t55012_ok : checkTreeNode 11 72 9 [1,6,0,4,0,0,3,5,0,2] [] [] t55012 = true := by
  dsimp only [t55012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91110_ok,t91111_ok,t91112_ok,t91113_ok,t91114_ok]
  decide +kernel
def t55011 : CertTree := (.advance 6 8 t91109)
theorem t55011_ok : checkTreeNode 11 72 9 [1,0,7,4,0,5,3,6,0,2] [] [] t55011 = true := by
  dsimp only [t55011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91109_ok]
  decide +kernel
def t55010 : CertTree := (.advance 8 10 t91108)
theorem t55010_ok : checkTreeNode 11 72 9 [1,0,6,4,0,5,3,0,7,2] [] [] t55010 = true := by
  dsimp only [t55010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91108_ok]
  decide +kernel
def t55009 : CertTree := (.branch false t91103 [(2,t91104),(4,t91105),(7,t91106),(8,t91107)])
theorem t55009_ok : checkTreeNode 11 72 9 [1,6,0,4,0,5,3,0,0,2] [] [] t55009 = true := by
  dsimp only [t55009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91103_ok,t91104_ok,t91105_ok,t91106_ok,t91107_ok]
  decide +kernel
def t55008 : CertTree := (.advance 3 5 t91102)
theorem t55008_ok : checkTreeNode 11 72 9 [1,0,0,4,5,0,3,7,6,2] [] [] t55008 = true := by
  dsimp only [t55008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91102_ok]
  decide +kernel
def t55007 : CertTree := (.advance 3 5 t91101)
theorem t55007_ok : checkTreeNode 11 72 9 [1,0,0,4,5,7,3,0,6,2] [] [] t55007 = true := by
  dsimp only [t55007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91101_ok]
  decide +kernel
def t55006 : CertTree := (.advance 3 5 t91100)
theorem t55006_ok : checkTreeNode 11 72 9 [1,0,7,4,5,0,3,0,6,2] [] [] t55006 = true := by
  dsimp only [t55006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91100_ok]
  decide +kernel
def t55005 : CertTree := (.advance 3 5 t91099)
theorem t55005_ok : checkTreeNode 11 72 9 [1,6,0,4,5,0,3,0,8,2] [] [] t55005 = true := by
  dsimp only [t55005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91099_ok]
  decide +kernel
def t55004 : CertTree := (.advance 3 5 t91098)
theorem t55004_ok : checkTreeNode 11 72 9 [1,6,0,4,5,0,3,8,0,2] [] [] t55004 = true := by
  dsimp only [t55004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91098_ok]
  decide +kernel
def t55003 : CertTree := (.advance 3 5 t91097)
theorem t55003_ok : checkTreeNode 11 72 9 [1,6,0,4,5,8,3,0,0,2] [] [] t55003 = true := by
  dsimp only [t55003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91097_ok]
  decide +kernel
def t55002 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188),(833,p 0x4a52)] [])
theorem t55002_ok : checkTreeNode 11 72 9 [1,6,8,4,5,0,3,0,0,2] [] [] t55002 = true := by
  decide +kernel
def t55001 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t55001_ok : checkTreeNode 11 72 9 [1,6,0,4,5,0,3,0,0,2] [8] [] t55001 = true := by
  decide +kernel
def t28380 : CertTree := (.branch false t55026 [(1,t55027),(2,t55028),(4,t55029),(7,t55030)])
theorem t28380_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,3,0,5,2] [] [] t28380 = true := by
  dsimp only [t28380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55026_ok,t55027_ok,t55028_ok,t55029_ok,t55030_ok]
  decide +kernel
def t28379 : CertTree := (.branch false t55021 [(1,t55022),(2,t55023),(5,t55024),(7,t55025)])
theorem t28379_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,3,0,5,2] [] [] t28379 = true := by
  dsimp only [t28379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55021_ok,t55022_ok,t55023_ok,t55024_ok,t55025_ok]
  decide +kernel
def t28378 : CertTree := (.branch false t55016 [(1,t55017),(4,t55018),(5,t55019),(7,t55020)])
theorem t28378_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,3,0,5,2] [] [] t28378 = true := by
  dsimp only [t28378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55016_ok,t55017_ok,t55018_ok,t55019_ok,t55020_ok]
  decide +kernel
def t28377 : CertTree := (.conflictDup 5 7 8 10)
theorem t28377_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,3,5,7,2] [] [] t28377 = true := by
  decide +kernel
def t28376 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t28376_ok : checkTreeNode 11 72 8 [1,0,0,4,7,6,3,5,0,2] [] [] t28376 = true := by
  decide +kernel
def t28375 : CertTree := (.advance 6 8 t55015)
theorem t28375_ok : checkTreeNode 11 72 8 [1,0,7,4,0,6,3,5,0,2] [] [] t28375 = true := by
  dsimp only [t28375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55015_ok]
  decide +kernel
def t28374 : CertTree := (.conflictDup 0 2 6 8)
theorem t28374_ok : checkTreeNode 11 72 8 [1,7,0,4,0,6,3,5,0,2] [] [] t28374 = true := by
  decide +kernel
def t28373 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t28373_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,3,5,0,2] [7] [] t28373 = true := by
  decide +kernel
def t28372 : CertTree := (.dual 10000 [(833,p 0x88c628631048a1082),(1667,p 0x731848a1082),(2500,p 0x631848a1082)] [])
theorem t28372_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,3,5,7,2] [] [] t28372 = true := by
  decide +kernel
def t28371 : CertTree := (.conflictDup 3 5 5 7)
theorem t28371_ok : checkTreeNode 11 72 8 [1,0,0,4,6,7,3,5,0,2] [] [] t28371 = true := by
  decide +kernel
def t28370 : CertTree := (.advance 6 8 t55014)
theorem t28370_ok : checkTreeNode 11 72 8 [1,0,7,4,6,0,3,5,0,2] [] [] t28370 = true := by
  dsimp only [t28370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55014_ok]
  decide +kernel
def t28369 : CertTree := (.conflictDup 0 2 6 8)
theorem t28369_ok : checkTreeNode 11 72 8 [1,7,0,4,6,0,3,5,0,2] [] [] t28369 = true := by
  decide +kernel
def t28368 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t28368_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,3,5,0,2] [7] [] t28368 = true := by
  decide +kernel
def t28367 : CertTree := (.dual 8 [(2,p 0x896294814a30e1882),(1,p 0x7962948)] [])
theorem t28367_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,3,5,7,2] [] [] t28367 = true := by
  decide +kernel
def t28366 : CertTree := (.conflictDup 2 4 5 7)
theorem t28366_ok : checkTreeNode 11 72 8 [1,0,6,4,0,7,3,5,0,2] [] [] t28366 = true := by
  decide +kernel
def t28365 : CertTree := (.advance 6 8 t55013)
theorem t28365_ok : checkTreeNode 11 72 8 [1,0,6,4,7,0,3,5,0,2] [] [] t28365 = true := by
  dsimp only [t28365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55013_ok]
  decide +kernel
def t28364 : CertTree := (.conflictDup 0 2 6 8)
theorem t28364_ok : checkTreeNode 11 72 8 [1,7,6,4,0,0,3,5,0,2] [] [] t28364 = true := by
  decide +kernel
def t28363 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t28363_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,3,5,0,2] [7] [] t28363 = true := by
  decide +kernel
def t28362 : CertTree := (.advance 6 8 t55012)
theorem t28362_ok : checkTreeNode 11 72 8 [1,6,0,4,0,0,3,5,0,2] [] [] t28362 = true := by
  dsimp only [t28362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55012_ok]
  decide +kernel
def t28361 : CertTree := (.conflictDup 6 8 8 10)
theorem t28361_ok : checkTreeNode 11 72 8 [1,0,0,4,0,5,3,6,7,2] [] [] t28361 = true := by
  decide +kernel
def t28360 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t28360_ok : checkTreeNode 11 72 8 [1,0,0,4,7,5,3,6,0,2] [] [] t28360 = true := by
  decide +kernel
def t28359 : CertTree := (.advance 5 7 t55011)
theorem t28359_ok : checkTreeNode 11 72 8 [1,0,7,4,0,5,3,6,0,2] [] [] t28359 = true := by
  dsimp only [t28359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55011_ok]
  decide +kernel
def t28358 : CertTree := (.conflictDup 0 2 5 7)
theorem t28358_ok : checkTreeNode 11 72 8 [1,7,0,4,0,5,3,6,0,2] [] [] t28358 = true := by
  decide +kernel
def t28357 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t28357_ok : checkTreeNode 11 72 8 [1,0,0,4,0,5,3,6,0,2] [7] [] t28357 = true := by
  decide +kernel
def t28356 : CertTree := (.advance 5 7 t55010)
theorem t28356_ok : checkTreeNode 11 72 8 [1,0,6,4,0,5,3,0,7,2] [] [] t28356 = true := by
  dsimp only [t28356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55010_ok]
  decide +kernel
def t28355 : CertTree := (.conflictDup 2 4 6 8)
theorem t28355_ok : checkTreeNode 11 72 8 [1,0,6,4,0,5,3,7,0,2] [] [] t28355 = true := by
  decide +kernel
def t28354 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t28354_ok : checkTreeNode 11 72 8 [1,0,6,4,7,5,3,0,0,2] [] [] t28354 = true := by
  decide +kernel
def t28353 : CertTree := (.conflictDup 0 2 5 7)
theorem t28353_ok : checkTreeNode 11 72 8 [1,7,6,4,0,5,3,0,0,2] [] [] t28353 = true := by
  decide +kernel
def t28352 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t28352_ok : checkTreeNode 11 72 8 [1,0,6,4,0,5,3,0,0,2] [7] [] t28352 = true := by
  decide +kernel
def t28351 : CertTree := (.advance 5 7 t55009)
theorem t28351_ok : checkTreeNode 11 72 8 [1,6,0,4,0,5,3,0,0,2] [] [] t28351 = true := by
  dsimp only [t28351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55009_ok]
  decide +kernel
def t28350 : CertTree := (.advance 8 10 t55008)
theorem t28350_ok : checkTreeNode 11 72 8 [1,0,0,4,5,0,3,7,6,2] [] [] t28350 = true := by
  dsimp only [t28350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55008_ok]
  decide +kernel
def t28349 : CertTree := (.advance 8 10 t55007)
theorem t28349_ok : checkTreeNode 11 72 8 [1,0,0,4,5,7,3,0,6,2] [] [] t28349 = true := by
  dsimp only [t28349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55007_ok]
  decide +kernel
def t28348 : CertTree := (.advance 8 10 t55006)
theorem t28348_ok : checkTreeNode 11 72 8 [1,0,7,4,5,0,3,0,6,2] [] [] t28348 = true := by
  dsimp only [t28348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55006_ok]
  decide +kernel
def t28347 : CertTree := (.conflictDup 0 2 8 10)
theorem t28347_ok : checkTreeNode 11 72 8 [1,7,0,4,5,0,3,0,6,2] [] [] t28347 = true := by
  decide +kernel
def t28346 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t28346_ok : checkTreeNode 11 72 8 [1,0,0,4,5,0,3,0,6,2] [7] [] t28346 = true := by
  decide +kernel
def t28345 : CertTree := (.conflictDup 3 5 8 10)
theorem t28345_ok : checkTreeNode 11 72 8 [1,0,6,4,5,0,3,0,7,2] [] [] t28345 = true := by
  decide +kernel
def t28344 : CertTree := (.conflictDup 2 4 6 8)
theorem t28344_ok : checkTreeNode 11 72 8 [1,0,6,4,5,0,3,7,0,2] [] [] t28344 = true := by
  decide +kernel
def t28343 : CertTree := (.conflictDup 2 4 5 7)
theorem t28343_ok : checkTreeNode 11 72 8 [1,0,6,4,5,7,3,0,0,2] [] [] t28343 = true := by
  decide +kernel
def t28342 : CertTree := (.dual 5 [(1,p 0x55321071e318a),(1,p 0x1544841c398c)] [])
theorem t28342_ok : checkTreeNode 11 72 8 [1,7,6,4,5,0,3,0,0,2] [] [] t28342 = true := by
  decide +kernel
def t28341 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t28341_ok : checkTreeNode 11 72 8 [1,0,6,4,5,0,3,0,0,2] [7] [] t28341 = true := by
  decide +kernel
def t28340 : CertTree := (.branch false t55001 [(2,t55002),(5,t55003),(7,t55004),(8,t55005)])
theorem t28340_ok : checkTreeNode 11 72 8 [1,6,0,4,5,0,3,0,0,2] [] [] t28340 = true := by
  dsimp only [t28340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55001_ok,t55002_ok,t55003_ok,t55004_ok,t55005_ok]
  decide +kernel
def t11800 : CertTree := (.dual 10000 [(833,p 0x113c529058e1882),(834,p 0xf34529048e1882),(833,p 0xf2c529048a1082),(833,p 0xf2c529038a1082)] [])
theorem t11800_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,3,6,5,2] [] [] t11800 = true := by
  decide +kernel
def t11799 : CertTree := (.advance 8 10 t28380)
theorem t11799_ok : checkTreeNode 11 72 7 [1,0,0,4,0,6,3,0,5,2] [] [] t11799 = true := by
  dsimp only [t11799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28380_ok]
  decide +kernel
def t11798 : CertTree := (.advance 8 10 t28379)
theorem t11798_ok : checkTreeNode 11 72 7 [1,0,0,4,6,0,3,0,5,2] [] [] t11798 = true := by
  dsimp only [t11798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28379_ok]
  decide +kernel
def t11797 : CertTree := (.advance 8 10 t28378)
theorem t11797_ok : checkTreeNode 11 72 7 [1,0,6,4,0,0,3,0,5,2] [] [] t11797 = true := by
  dsimp only [t11797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28378_ok]
  decide +kernel
def t11796 : CertTree := (.conflictDup 0 2 8 10)
theorem t11796_ok : checkTreeNode 11 72 7 [1,6,0,4,0,0,3,0,5,2] [] [] t11796 = true := by
  decide +kernel
def t11795 : CertTree := (.dual 10001 [(161,p 0xa9483954472906962882),(968,p 0xa9483913c62905922082),(323,p 0xa92838f3c529048e1882),(322,p 0x3c529438a1082),(484,p 0xd14a50a1082)] [])
theorem t11795_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,3,0,5,2] [6] [] t11795 = true := by
  decide +kernel
def t11794 : CertTree := (.conflictDup 6 8 8 10)
theorem t11794_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,3,5,6,2] [] [] t11794 = true := by
  decide +kernel
def t11793 : CertTree := (.branch false t28373 [(1,t28374),(2,t28375),(4,t28376),(8,t28377)])
theorem t11793_ok : checkTreeNode 11 72 7 [1,0,0,4,0,6,3,5,0,2] [] [] t11793 = true := by
  dsimp only [t11793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28373_ok,t28374_ok,t28375_ok,t28376_ok,t28377_ok]
  decide +kernel
def t11792 : CertTree := (.branch false t28368 [(1,t28369),(2,t28370),(5,t28371),(8,t28372)])
theorem t11792_ok : checkTreeNode 11 72 7 [1,0,0,4,6,0,3,5,0,2] [] [] t11792 = true := by
  dsimp only [t11792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28368_ok,t28369_ok,t28370_ok,t28371_ok,t28372_ok]
  decide +kernel
def t11791 : CertTree := (.branch false t28363 [(1,t28364),(4,t28365),(5,t28366),(8,t28367)])
theorem t11791_ok : checkTreeNode 11 72 7 [1,0,6,4,0,0,3,5,0,2] [] [] t11791 = true := by
  dsimp only [t11791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28363_ok,t28364_ok,t28365_ok,t28366_ok,t28367_ok]
  decide +kernel
def t11790 : CertTree := (.advance 0 2 t28362)
theorem t11790_ok : checkTreeNode 11 72 7 [1,6,0,4,0,0,3,5,0,2] [] [] t11790 = true := by
  dsimp only [t11790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28362_ok]
  decide +kernel
def t11789 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t11789_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,3,5,0,2] [6] [] t11789 = true := by
  decide +kernel
def t11788 : CertTree := (.conflictDup 5 7 8 10)
theorem t11788_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,3,0,6,2] [] [] t11788 = true := by
  decide +kernel
def t11787 : CertTree := (.branch false t28357 [(1,t28358),(2,t28359),(4,t28360),(8,t28361)])
theorem t11787_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,3,6,0,2] [] [] t11787 = true := by
  dsimp only [t11787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28357_ok,t28358_ok,t28359_ok,t28360_ok,t28361_ok]
  decide +kernel
def t11786 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t11786_ok : checkTreeNode 11 72 7 [1,0,0,4,6,5,3,0,0,2] [] [] t11786 = true := by
  decide +kernel
def t11785 : CertTree := (.branch false t28352 [(1,t28353),(4,t28354),(7,t28355),(8,t28356)])
theorem t11785_ok : checkTreeNode 11 72 7 [1,0,6,4,0,5,3,0,0,2] [] [] t11785 = true := by
  dsimp only [t11785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28352_ok,t28353_ok,t28354_ok,t28355_ok,t28356_ok]
  decide +kernel
def t11784 : CertTree := (.advance 0 2 t28351)
theorem t11784_ok : checkTreeNode 11 72 7 [1,6,0,4,0,5,3,0,0,2] [] [] t11784 = true := by
  dsimp only [t11784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28351_ok]
  decide +kernel
def t11783 : CertTree := (.dual 10001 [(159,p 0x1554a41c520c3c729079e3882),(952,p 0x1554a41c520c3c72906922082),(1111,p 0x25290a1082)] [])
theorem t11783_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,3,0,0,2] [6] [] t11783 = true := by
  decide +kernel
def t11782 : CertTree := (.branch false t28346 [(1,t28347),(2,t28348),(5,t28349),(7,t28350)])
theorem t11782_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,3,0,6,2] [] [] t11782 = true := by
  dsimp only [t11782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28346_ok,t28347_ok,t28348_ok,t28349_ok,t28350_ok]
  decide +kernel
def t11781 : CertTree := (.conflictDup 3 5 6 8)
theorem t11781_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,3,6,0,2] [] [] t11781 = true := by
  decide +kernel
def t11780 : CertTree := (.conflictDup 3 5 5 7)
theorem t11780_ok : checkTreeNode 11 72 7 [1,0,0,4,5,6,3,0,0,2] [] [] t11780 = true := by
  decide +kernel
def t11779 : CertTree := (.branch false t28341 [(1,t28342),(5,t28343),(7,t28344),(8,t28345)])
theorem t11779_ok : checkTreeNode 11 72 7 [1,0,6,4,5,0,3,0,0,2] [] [] t11779 = true := by
  dsimp only [t11779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28341_ok,t28342_ok,t28343_ok,t28344_ok,t28345_ok]
  decide +kernel
def t11778 : CertTree := (.advance 0 2 t28340)
theorem t11778_ok : checkTreeNode 11 72 7 [1,6,0,4,5,0,3,0,0,2] [] [] t11778 = true := by
  dsimp only [t11778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28340_ok]
  decide +kernel
def t11777 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t11777_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,3,0,0,2] [6] [] t11777 = true := by
  decide +kernel
def t3725 : CertTree := (.dual 10004 [(313,p 0x2aa94839320c51e6962882),(312,p 0x2aa94839120c51e5962882),(313,p 0x2aa9483911cc51a5922082),(625,p 0x2aa90838f1cc51638e1882),(312,p 0x29290a1082)] [])
theorem t3725_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,3,0,0,2] [5] [] t3725 = true := by
  decide +kernel
def t3724 : CertTree := (.branch false t11795 [(1,t11796),(2,t11797),(4,t11798),(5,t11799),(7,t11800)])
theorem t3724_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,3,0,5,2] [] [] t3724 = true := by
  dsimp only [t3724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11795_ok,t11796_ok,t11797_ok,t11798_ok,t11799_ok,t11800_ok]
  decide +kernel
def t3723 : CertTree := (.branch false t11789 [(1,t11790),(2,t11791),(4,t11792),(5,t11793),(8,t11794)])
theorem t3723_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,3,5,0,2] [] [] t3723 = true := by
  dsimp only [t3723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11789_ok,t11790_ok,t11791_ok,t11792_ok,t11793_ok,t11794_ok]
  decide +kernel
def t3722 : CertTree := (.branch false t11783 [(1,t11784),(2,t11785),(4,t11786),(7,t11787),(8,t11788)])
theorem t3722_ok : checkTreeNode 11 72 6 [1,0,0,4,0,5,3,0,0,2] [] [] t3722 = true := by
  dsimp only [t3722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11783_ok,t11784_ok,t11785_ok,t11786_ok,t11787_ok,t11788_ok]
  decide +kernel
def t3721 : CertTree := (.branch false t11777 [(1,t11778),(2,t11779),(5,t11780),(7,t11781),(8,t11782)])
theorem t3721_ok : checkTreeNode 11 72 6 [1,0,0,4,5,0,3,0,0,2] [] [] t3721 = true := by
  dsimp only [t3721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11777_ok,t11778_ok,t11779_ok,t11780_ok,t11781_ok,t11782_ok]
  decide +kernel
end Pure11L72
