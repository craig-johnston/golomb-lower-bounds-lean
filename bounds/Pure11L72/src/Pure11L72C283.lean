import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230529 : CertTree := (.conflictDup 4 6 7 9)
theorem t230529_ok : checkTreeNode 11 72 19 [2,9,5,1,18,3,7,13,8,4] [] [] t230529 = true := by
  decide +kernel
def t230528 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t230528_ok : checkTreeNode 11 72 19 [2,9,5,1,0,3,7,13,8,4] [18] [] t230528 = true := by
  decide +kernel
def t230246 : CertTree := (.conflictDup 2 6 6 10)
theorem t230246_ok : checkTreeNode 11 72 18 [2,6,17,1,10,3,15,7,5,4] [] [] t230246 = true := by
  decide +kernel
def t230245 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t230245_ok : checkTreeNode 11 72 18 [2,6,0,1,10,3,15,7,5,4] [17] [] t230245 = true := by
  decide +kernel
def t230244 : CertTree := (.branch false t230528 [(4,t230529)])
theorem t230244_ok : checkTreeNode 11 72 18 [2,9,5,1,0,3,7,13,8,4] [] [] t230244 = true := by
  dsimp only [t230244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230528_ok,t230529_ok]
  decide +kernel
def t229636 : CertTree := (.branch false t230245 [(2,t230246)])
theorem t229636_ok : checkTreeNode 11 72 17 [2,6,0,1,10,3,15,7,5,4] [] [] t229636 = true := by
  dsimp only [t229636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230245_ok,t230246_ok]
  decide +kernel
def t229635 : CertTree := (.advance 0 4 t230244)
theorem t229635_ok : checkTreeNode 11 72 17 [2,9,5,1,0,3,7,13,8,4] [] [] t229635 = true := by
  dsimp only [t229635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230244_ok]
  decide +kernel
def t229634 : CertTree := (.conflictDup 2 5 7 10)
theorem t229634_ok : checkTreeNode 11 72 17 [2,5,16,1,10,3,6,15,8,4] [] [] t229634 = true := by
  decide +kernel
def t229633 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229633_ok : checkTreeNode 11 72 17 [2,5,0,1,10,3,6,15,8,4] [16] [] t229633 = true := by
  decide +kernel
def t228086 : CertTree := (.advance 7 10 t229636)
theorem t228086_ok : checkTreeNode 11 72 16 [2,6,0,1,10,3,15,7,5,4] [] [] t228086 = true := by
  dsimp only [t228086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229636_ok]
  decide +kernel
def t228085 : CertTree := (.conflictDup 2 4 7 10)
theorem t228085_ok : checkTreeNode 11 72 16 [2,6,15,1,10,3,0,7,5,4] [] [] t228085 = true := by
  decide +kernel
def t228084 : CertTree := (.dual 1 [(1,p 0x739c2106)] [])
theorem t228084_ok : checkTreeNode 11 72 16 [2,6,0,1,10,3,0,7,5,4] [15] [] t228084 = true := by
  decide +kernel
def t228083 : CertTree := (.advance 0 3 t229635)
theorem t228083_ok : checkTreeNode 11 72 16 [2,9,5,1,0,3,7,13,8,4] [] [] t228083 = true := by
  dsimp only [t228083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229635_ok]
  decide +kernel
def t228082 : CertTree := (.conflictDup 0 4 7 10)
theorem t228082_ok : checkTreeNode 11 72 16 [2,5,15,1,8,3,14,13,6,4] [] [] t228082 = true := by
  decide +kernel
def t228081 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228081_ok : checkTreeNode 11 72 16 [2,5,0,1,8,3,14,13,6,4] [15] [] t228081 = true := by
  decide +kernel
def t228080 : CertTree := (.branch false t229633 [(2,t229634)])
theorem t228080_ok : checkTreeNode 11 72 16 [2,5,0,1,10,3,6,15,8,4] [] [] t228080 = true := by
  dsimp only [t228080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229633_ok,t229634_ok]
  decide +kernel
def t228079 : CertTree := (.conflictDup 1 3 3 7)
theorem t228079_ok : checkTreeNode 11 72 16 [2,5,15,1,10,3,6,0,8,4] [] [] t228079 = true := by
  decide +kernel
def t228078 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t228078_ok : checkTreeNode 11 72 16 [2,5,0,1,10,3,6,0,8,4] [15] [] t228078 = true := by
  decide +kernel
def t225034 : CertTree := (.branch false t228084 [(2,t228085),(6,t228086)])
theorem t225034_ok : checkTreeNode 11 72 15 [2,6,0,1,10,3,0,7,5,4] [] [] t225034 = true := by
  dsimp only [t225034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228084_ok,t228085_ok,t228086_ok]
  decide +kernel
def t225033 : CertTree := (.advance 1 4 t228083)
theorem t225033_ok : checkTreeNode 11 72 15 [2,9,5,1,0,3,7,13,8,4] [] [] t225033 = true := by
  dsimp only [t225033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228083_ok]
  decide +kernel
def t225032 : CertTree := (.branch false t228081 [(2,t228082)])
theorem t225032_ok : checkTreeNode 11 72 15 [2,5,0,1,8,3,14,13,6,4] [] [] t225032 = true := by
  dsimp only [t225032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228081_ok,t228082_ok]
  decide +kernel
def t225031 : CertTree := (.conflictDup 2 5 7 10)
theorem t225031_ok : checkTreeNode 11 72 15 [2,5,14,1,8,3,0,13,6,4] [] [] t225031 = true := by
  decide +kernel
def t225030 : CertTree := (.dual 1 [] [])
theorem t225030_ok : checkTreeNode 11 72 15 [2,5,0,1,8,3,0,13,6,4] [14] [] t225030 = true := by
  decide +kernel
def t225029 : CertTree := (.branch false t228078 [(2,t228079),(7,t228080)])
theorem t225029_ok : checkTreeNode 11 72 15 [2,5,0,1,10,3,6,0,8,4] [] [] t225029 = true := by
  dsimp only [t225029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228078_ok,t228079_ok,t228080_ok]
  decide +kernel
def t225028 : CertTree := (.conflictDup 2 5 7 10)
theorem t225028_ok : checkTreeNode 11 72 15 [2,5,10,1,14,3,6,13,8,4] [] [] t225028 = true := by
  decide +kernel
def t225027 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t225027_ok : checkTreeNode 11 72 15 [2,5,10,1,0,3,6,13,8,4] [14] [] t225027 = true := by
  decide +kernel
def t218280 : CertTree := (.conflictDup 0 3 7 9)
theorem t218280_ok : checkTreeNode 11 72 14 [2,10,6,1,0,3,8,13,5,4] [] [] t218280 = true := by
  decide +kernel
def t218279 : CertTree := (.conflictDup 1 3 4 6)
theorem t218279_ok : checkTreeNode 11 72 14 [2,10,6,1,13,3,8,0,5,4] [] [] t218279 = true := by
  decide +kernel
def t218278 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218278_ok : checkTreeNode 11 72 14 [2,10,6,1,0,3,8,0,5,4] [13] [] t218278 = true := by
  decide +kernel
def t218277 : CertTree := (.advance 3 6 t225034)
theorem t218277_ok : checkTreeNode 11 72 14 [2,6,0,1,10,3,0,7,5,4] [] [] t218277 = true := by
  dsimp only [t218277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225034_ok]
  decide +kernel
def t218276 : CertTree := (.conflictDup 3 7 7 10)
theorem t218276_ok : checkTreeNode 11 72 14 [2,6,0,1,11,3,7,13,5,4] [] [] t218276 = true := by
  decide +kernel
def t218275 : CertTree := (.conflictDup 0 3 4 7)
theorem t218275_ok : checkTreeNode 11 72 14 [2,6,13,1,11,3,7,0,5,4] [] [] t218275 = true := by
  decide +kernel
def t218274 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218274_ok : checkTreeNode 11 72 14 [2,6,0,1,11,3,7,0,5,4] [13] [] t218274 = true := by
  decide +kernel
def t218273 : CertTree := (.conflictDup 1 4 7 9)
theorem t218273_ok : checkTreeNode 11 72 14 [2,6,11,1,0,3,7,13,5,4] [] [] t218273 = true := by
  decide +kernel
def t218272 : CertTree := (.conflictDup 1 3 3 6)
theorem t218272_ok : checkTreeNode 11 72 14 [2,6,11,1,13,3,7,0,5,4] [] [] t218272 = true := by
  decide +kernel
def t218271 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218271_ok : checkTreeNode 11 72 14 [2,6,11,1,0,3,7,0,5,4] [13] [] t218271 = true := by
  decide +kernel
def t218270 : CertTree := (.conflictDup 4 7 7 9)
theorem t218270_ok : checkTreeNode 11 72 14 [2,7,0,1,11,3,5,13,6,4] [] [] t218270 = true := by
  decide +kernel
def t218269 : CertTree := (.conflictDup 2 4 4 6)
theorem t218269_ok : checkTreeNode 11 72 14 [2,7,13,1,11,3,5,0,6,4] [] [] t218269 = true := by
  decide +kernel
def t218268 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218268_ok : checkTreeNode 11 72 14 [2,7,0,1,11,3,5,0,6,4] [13] [] t218268 = true := by
  decide +kernel
def t218267 : CertTree := (.conflictDup 1 4 7 9)
theorem t218267_ok : checkTreeNode 11 72 14 [2,7,11,1,0,3,5,13,6,4] [] [] t218267 = true := by
  decide +kernel
def t218266 : CertTree := (.conflictDup 0 4 4 7)
theorem t218266_ok : checkTreeNode 11 72 14 [2,7,11,1,13,3,5,0,6,4] [] [] t218266 = true := by
  decide +kernel
def t218265 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218265_ok : checkTreeNode 11 72 14 [2,7,11,1,0,3,5,0,6,4] [13] [] t218265 = true := by
  decide +kernel
def t218264 : CertTree := (.advance 1 3 t225033)
theorem t218264_ok : checkTreeNode 11 72 14 [2,9,5,1,0,3,7,13,8,4] [] [] t218264 = true := by
  dsimp only [t218264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225033_ok]
  decide +kernel
def t218263 : CertTree := (.conflictDup 0 3 4 6)
theorem t218263_ok : checkTreeNode 11 72 14 [2,9,5,1,13,3,7,0,8,4] [] [] t218263 = true := by
  decide +kernel
def t218262 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218262_ok : checkTreeNode 11 72 14 [2,9,5,1,0,3,7,0,8,4] [13] [] t218262 = true := by
  decide +kernel
def t218261 : CertTree := (.branch false t225030 [(2,t225031),(6,t225032)])
theorem t218261_ok : checkTreeNode 11 72 14 [2,5,0,1,8,3,0,13,6,4] [] [] t218261 = true := by
  dsimp only [t218261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225030_ok,t225031_ok,t225032_ok]
  decide +kernel
def t218260 : CertTree := (.dual 2 [(1,p 0x842020c6)] [])
theorem t218260_ok : checkTreeNode 11 72 14 [2,5,0,1,8,3,13,0,6,4] [] [] t218260 = true := by
  decide +kernel
def t218259 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t218259_ok : checkTreeNode 11 72 14 [2,5,13,1,8,3,0,0,6,4] [] [] t218259 = true := by
  decide +kernel
def t218258 : CertTree := (.dual 2 [(1,p 0x739c20c6)] [])
theorem t218258_ok : checkTreeNode 11 72 14 [2,5,0,1,8,3,0,0,6,4] [13] [] t218258 = true := by
  decide +kernel
def t218257 : CertTree := (.conflictDup 5 7 7 9)
theorem t218257_ok : checkTreeNode 11 72 14 [2,5,0,1,8,3,13,6,10,4] [] [] t218257 = true := by
  decide +kernel
def t218256 : CertTree := (.conflictDup 2 4 8 10)
theorem t218256_ok : checkTreeNode 11 72 14 [2,5,13,1,8,3,0,6,10,4] [] [] t218256 = true := by
  decide +kernel
def t218255 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t218255_ok : checkTreeNode 11 72 14 [2,5,0,1,8,3,0,6,10,4] [13] [] t218255 = true := by
  decide +kernel
def t218254 : CertTree := (.advance 3 6 t225029)
theorem t218254_ok : checkTreeNode 11 72 14 [2,5,0,1,10,3,6,0,8,4] [] [] t218254 = true := by
  dsimp only [t218254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225029_ok]
  decide +kernel
def t218253 : CertTree := (.branch false t225027 [(4,t225028)])
theorem t218253_ok : checkTreeNode 11 72 14 [2,5,10,1,0,3,6,13,8,4] [] [] t218253 = true := by
  dsimp only [t218253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225027_ok,t225028_ok]
  decide +kernel
def t218252 : CertTree := (.conflictDup 1 4 4 6)
theorem t218252_ok : checkTreeNode 11 72 14 [2,5,10,1,13,3,6,0,8,4] [] [] t218252 = true := by
  decide +kernel
def t218251 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218251_ok : checkTreeNode 11 72 14 [2,5,10,1,0,3,6,0,8,4] [13] [] t218251 = true := by
  decide +kernel
def t204069 : CertTree := (.branch false t218278 [(4,t218279),(7,t218280)])
theorem t204069_ok : checkTreeNode 11 72 13 [2,10,6,1,0,3,8,0,5,4] [] [] t204069 = true := by
  dsimp only [t204069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218278_ok,t218279_ok,t218280_ok]
  decide +kernel
def t204068 : CertTree := (.advance 4 6 t218277)
theorem t204068_ok : checkTreeNode 11 72 13 [2,6,0,1,10,3,0,7,5,4] [] [] t204068 = true := by
  dsimp only [t204068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218277_ok]
  decide +kernel
def t204067 : CertTree := (.conflictDup 3 6 7 9)
theorem t204067_ok : checkTreeNode 11 72 13 [2,6,0,1,12,3,7,11,5,4] [] [] t204067 = true := by
  decide +kernel
def t204066 : CertTree := (.conflictDup 0 3 7 10)
theorem t204066_ok : checkTreeNode 11 72 13 [2,6,12,1,0,3,7,11,5,4] [] [] t204066 = true := by
  decide +kernel
def t204065 : CertTree := (.dual 10004 [(78,p 0x26494834618828c2),(310,p 0x1e31482c418820c2),(930,p 0x1a31482c418820c2),(232,p 0x34629020c6),(698,p 0x162948)] [])
theorem t204065_ok : checkTreeNode 11 72 13 [2,6,0,1,0,3,7,11,5,4] [12] [] t204065 = true := by
  decide +kernel
def t204064 : CertTree := (.branch false t218274 [(2,t218275),(7,t218276)])
theorem t204064_ok : checkTreeNode 11 72 13 [2,6,0,1,11,3,7,0,5,4] [] [] t204064 = true := by
  dsimp only [t204064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218274_ok,t218275_ok,t218276_ok]
  decide +kernel
def t204063 : CertTree := (.branch false t218271 [(4,t218272),(7,t218273)])
theorem t204063_ok : checkTreeNode 11 72 13 [2,6,11,1,0,3,7,0,5,4] [] [] t204063 = true := by
  dsimp only [t204063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218271_ok,t218272_ok,t218273_ok]
  decide +kernel
def t204062 : CertTree := (.branch false t218268 [(2,t218269),(7,t218270)])
theorem t204062_ok : checkTreeNode 11 72 13 [2,7,0,1,11,3,5,0,6,4] [] [] t204062 = true := by
  dsimp only [t204062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218268_ok,t218269_ok,t218270_ok]
  decide +kernel
def t204061 : CertTree := (.branch false t218265 [(4,t218266),(7,t218267)])
theorem t204061_ok : checkTreeNode 11 72 13 [2,7,11,1,0,3,5,0,6,4] [] [] t204061 = true := by
  dsimp only [t204061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218265_ok,t218266_ok,t218267_ok]
  decide +kernel
def t204060 : CertTree := (.branch false t218262 [(4,t218263),(7,t218264)])
theorem t204060_ok : checkTreeNode 11 72 13 [2,9,5,1,0,3,7,0,8,4] [] [] t204060 = true := by
  dsimp only [t204060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218262_ok,t218263_ok,t218264_ok]
  decide +kernel
def t204059 : CertTree := (.conflictDup 4 6 7 9)
theorem t204059_ok : checkTreeNode 11 72 13 [2,5,0,1,12,3,8,9,6,4] [] [] t204059 = true := by
  decide +kernel
def t204058 : CertTree := (.conflictDup 0 3 7 10)
theorem t204058_ok : checkTreeNode 11 72 13 [2,5,12,1,0,3,8,9,6,4] [] [] t204058 = true := by
  decide +kernel
def t204057 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204057_ok : checkTreeNode 11 72 13 [2,5,0,1,0,3,8,9,6,4] [12] [] t204057 = true := by
  decide +kernel
def t204056 : CertTree := (.branch false t218258 [(2,t218259),(6,t218260),(7,t218261)])
theorem t204056_ok : checkTreeNode 11 72 13 [2,5,0,1,8,3,0,0,6,4] [] [] t204056 = true := by
  dsimp only [t204056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218258_ok,t218259_ok,t218260_ok,t218261_ok]
  decide +kernel
def t204055 : CertTree := (.branch false t218255 [(2,t218256),(6,t218257)])
theorem t204055_ok : checkTreeNode 11 72 13 [2,5,0,1,8,3,0,6,10,4] [] [] t204055 = true := by
  dsimp only [t204055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218255_ok,t218256_ok,t218257_ok]
  decide +kernel
def t204054 : CertTree := (.advance 4 6 t218254)
theorem t204054_ok : checkTreeNode 11 72 13 [2,5,0,1,10,3,6,0,8,4] [] [] t204054 = true := by
  dsimp only [t204054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218254_ok]
  decide +kernel
def t204053 : CertTree := (.branch false t218251 [(4,t218252),(7,t218253)])
theorem t204053_ok : checkTreeNode 11 72 13 [2,5,10,1,0,3,6,0,8,4] [] [] t204053 = true := by
  dsimp only [t204053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218251_ok,t218252_ok,t218253_ok]
  decide +kernel
def t178441 : CertTree := (.advance 0 2 t204069)
theorem t178441_ok : checkTreeNode 11 72 12 [2,10,6,1,0,3,8,0,5,4] [] [] t178441 = true := by
  dsimp only [t178441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204069_ok]
  decide +kernel
def t178440 : CertTree := (.conflictDup 3 5 7 9)
theorem t178440_ok : checkTreeNode 11 72 12 [2,6,0,1,11,3,10,7,5,4] [] [] t178440 = true := by
  decide +kernel
def t178439 : CertTree := (.conflictDup 2 4 7 9)
theorem t178439_ok : checkTreeNode 11 72 12 [2,6,11,1,0,3,10,7,5,4] [] [] t178439 = true := by
  decide +kernel
def t178438 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178438_ok : checkTreeNode 11 72 12 [2,6,0,1,0,3,10,7,5,4] [11] [] t178438 = true := by
  decide +kernel
def t178437 : CertTree := (.advance 7 9 t204068)
theorem t178437_ok : checkTreeNode 11 72 12 [2,6,0,1,10,3,0,7,5,4] [] [] t178437 = true := by
  dsimp only [t178437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204068_ok]
  decide +kernel
def t178436 : CertTree := (.branch false t204065 [(2,t204066),(4,t204067)])
theorem t178436_ok : checkTreeNode 11 72 12 [2,6,0,1,0,3,7,11,5,4] [] [] t178436 = true := by
  dsimp only [t178436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204065_ok,t204066_ok,t204067_ok]
  decide +kernel
def t178435 : CertTree := (.advance 3 5 t204064)
theorem t178435_ok : checkTreeNode 11 72 12 [2,6,0,1,11,3,7,0,5,4] [] [] t178435 = true := by
  dsimp only [t178435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204064_ok]
  decide +kernel
def t178434 : CertTree := (.advance 2 4 t204063)
theorem t178434_ok : checkTreeNode 11 72 12 [2,6,11,1,0,3,7,0,5,4] [] [] t178434 = true := by
  dsimp only [t178434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204063_ok]
  decide +kernel
def t178433 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t178433_ok : checkTreeNode 11 72 12 [2,6,0,1,0,3,7,0,5,4] [11] [] t178433 = true := by
  decide +kernel
def t178432 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t178432_ok : checkTreeNode 11 72 12 [2,7,0,1,0,3,5,11,6,4] [] [] t178432 = true := by
  decide +kernel
def t178431 : CertTree := (.advance 3 5 t204062)
theorem t178431_ok : checkTreeNode 11 72 12 [2,7,0,1,11,3,5,0,6,4] [] [] t178431 = true := by
  dsimp only [t178431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204062_ok]
  decide +kernel
def t178430 : CertTree := (.advance 2 4 t204061)
theorem t178430_ok : checkTreeNode 11 72 12 [2,7,11,1,0,3,5,0,6,4] [] [] t178430 = true := by
  dsimp only [t178430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204061_ok]
  decide +kernel
def t178429 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t178429_ok : checkTreeNode 11 72 12 [2,7,0,1,0,3,5,0,6,4] [11] [] t178429 = true := by
  decide +kernel
def t178428 : CertTree := (.advance 8 10 t204060)
theorem t178428_ok : checkTreeNode 11 72 12 [2,9,5,1,0,3,7,0,8,4] [] [] t178428 = true := by
  dsimp only [t178428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204060_ok]
  decide +kernel
def t178427 : CertTree := (.conflictDup 4 6 7 9)
theorem t178427_ok : checkTreeNode 11 72 12 [2,5,0,1,11,3,9,8,6,4] [] [] t178427 = true := by
  decide +kernel
def t178426 : CertTree := (.conflictDup 0 3 7 10)
theorem t178426_ok : checkTreeNode 11 72 12 [2,5,11,1,0,3,9,8,6,4] [] [] t178426 = true := by
  decide +kernel
def t178425 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178425_ok : checkTreeNode 11 72 12 [2,5,0,1,0,3,9,8,6,4] [11] [] t178425 = true := by
  decide +kernel
def t178424 : CertTree := (.branch false t204057 [(2,t204058),(4,t204059)])
theorem t178424_ok : checkTreeNode 11 72 12 [2,5,0,1,0,3,8,9,6,4] [] [] t178424 = true := by
  dsimp only [t178424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204057_ok,t204058_ok,t204059_ok]
  decide +kernel
def t178423 : CertTree := (.advance 3 6 t204056)
theorem t178423_ok : checkTreeNode 11 72 12 [2,5,0,1,8,3,0,0,6,4] [] [] t178423 = true := by
  dsimp only [t178423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204056_ok]
  decide +kernel
def t178422 : CertTree := (.advance 3 6 t204055)
theorem t178422_ok : checkTreeNode 11 72 12 [2,5,0,1,8,3,0,6,10,4] [] [] t178422 = true := by
  dsimp only [t178422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204055_ok]
  decide +kernel
def t178421 : CertTree := (.conflictDup 3 5 8 10)
theorem t178421_ok : checkTreeNode 11 72 12 [2,5,0,1,11,3,6,10,8,4] [] [] t178421 = true := by
  decide +kernel
def t178420 : CertTree := (.conflictDup 2 4 8 10)
theorem t178420_ok : checkTreeNode 11 72 12 [2,5,11,1,0,3,6,10,8,4] [] [] t178420 = true := by
  decide +kernel
def t178419 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178419_ok : checkTreeNode 11 72 12 [2,5,0,1,0,3,6,10,8,4] [11] [] t178419 = true := by
  decide +kernel
def t178418 : CertTree := (.advance 8 10 t204054)
theorem t178418_ok : checkTreeNode 11 72 12 [2,5,0,1,10,3,6,0,8,4] [] [] t178418 = true := by
  dsimp only [t178418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204054_ok]
  decide +kernel
def t178417 : CertTree := (.advance 8 10 t204053)
theorem t178417_ok : checkTreeNode 11 72 12 [2,5,10,1,0,3,6,0,8,4] [] [] t178417 = true := by
  dsimp only [t178417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204053_ok]
  decide +kernel
def t144563 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t144563_ok : checkTreeNode 11 72 11 [2,0,7,1,0,3,10,6,5,4] [] [] t144563 = true := by
  decide +kernel
def t144562 : CertTree := (.conflictDup 3 5 7 9)
theorem t144562_ok : checkTreeNode 11 72 11 [2,0,7,1,10,3,0,6,5,4] [] [] t144562 = true := by
  decide +kernel
def t144561 : CertTree := (.dual 5 [(1,p 0x2641cc3462902946)] [])
theorem t144561_ok : checkTreeNode 11 72 11 [2,10,7,1,0,3,0,6,5,4] [] [] t144561 = true := by
  decide +kernel
def t144560 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t144560_ok : checkTreeNode 11 72 11 [2,0,7,1,0,3,0,6,5,4] [10] [] t144560 = true := by
  decide +kernel
def t144559 : CertTree := (.conflictDup 5 7 7 9)
theorem t144559_ok : checkTreeNode 11 72 11 [2,0,6,1,0,3,10,8,5,4] [] [] t144559 = true := by
  decide +kernel
def t144558 : CertTree := (.conflictDup 2 5 7 10)
theorem t144558_ok : checkTreeNode 11 72 11 [2,0,6,1,10,3,0,8,5,4] [] [] t144558 = true := by
  decide +kernel
def t144557 : CertTree := (.conflictDup 1 4 7 10)
theorem t144557_ok : checkTreeNode 11 72 11 [2,10,6,1,0,3,0,8,5,4] [] [] t144557 = true := by
  decide +kernel
def t144556 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t144556_ok : checkTreeNode 11 72 11 [2,0,6,1,0,3,0,8,5,4] [10] [] t144556 = true := by
  decide +kernel
def t144555 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t144555_ok : checkTreeNode 11 72 11 [2,0,6,1,0,3,8,10,5,4] [] [] t144555 = true := by
  decide +kernel
def t144554 : CertTree := (.conflictDup 3 5 5 7)
theorem t144554_ok : checkTreeNode 11 72 11 [2,0,6,1,10,3,8,0,5,4] [] [] t144554 = true := by
  decide +kernel
def t144553 : CertTree := (.advance 5 7 t178441)
theorem t144553_ok : checkTreeNode 11 72 11 [2,10,6,1,0,3,8,0,5,4] [] [] t144553 = true := by
  dsimp only [t144553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178441_ok]
  decide +kernel
def t144552 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144552_ok : checkTreeNode 11 72 11 [2,0,6,1,0,3,8,0,5,4] [10] [] t144552 = true := by
  decide +kernel
def t144551 : CertTree := (.branch false t178438 [(2,t178439),(4,t178440)])
theorem t144551_ok : checkTreeNode 11 72 11 [2,6,0,1,0,3,10,7,5,4] [] [] t144551 = true := by
  dsimp only [t144551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178438_ok,t178439_ok,t178440_ok]
  decide +kernel
def t144550 : CertTree := (.advance 3 5 t178437)
theorem t144550_ok : checkTreeNode 11 72 11 [2,6,0,1,10,3,0,7,5,4] [] [] t144550 = true := by
  dsimp only [t144550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178437_ok]
  decide +kernel
def t144549 : CertTree := (.conflictDup 1 3 7 10)
theorem t144549_ok : checkTreeNode 11 72 11 [2,6,10,1,0,3,0,7,5,4] [] [] t144549 = true := by
  decide +kernel
def t144548 : CertTree := (.dual 16 [(1,p 0x1524e61e314824418820c2),(2,p 0x1120e61a314824418818c2)] [])
theorem t144548_ok : checkTreeNode 11 72 11 [2,6,0,1,0,3,0,7,5,4] [10] [] t144548 = true := by
  decide +kernel
def t144547 : CertTree := (.branch false t178433 [(2,t178434),(4,t178435),(7,t178436)])
theorem t144547_ok : checkTreeNode 11 72 11 [2,6,0,1,0,3,7,0,5,4] [] [] t144547 = true := by
  dsimp only [t144547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178433_ok,t178434_ok,t178435_ok,t178436_ok]
  decide +kernel
def t144546 : CertTree := (.branch false t178429 [(2,t178430),(4,t178431),(7,t178432)])
theorem t144546_ok : checkTreeNode 11 72 11 [2,7,0,1,0,3,5,0,6,4] [] [] t144546 = true := by
  dsimp only [t144546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178429_ok,t178430_ok,t178431_ok,t178432_ok]
  decide +kernel
def t144545 : CertTree := (.advance 0 2 t178428)
theorem t144545_ok : checkTreeNode 11 72 11 [2,9,5,1,0,3,7,0,8,4] [] [] t144545 = true := by
  dsimp only [t144545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178428_ok]
  decide +kernel
def t144544 : CertTree := (.branch false t178425 [(2,t178426),(4,t178427)])
theorem t144544_ok : checkTreeNode 11 72 11 [2,5,0,1,0,3,9,8,6,4] [] [] t144544 = true := by
  dsimp only [t144544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178425_ok,t178426_ok,t178427_ok]
  decide +kernel
def t144543 : CertTree := (.advance 5 7 t178424)
theorem t144543_ok : checkTreeNode 11 72 11 [2,5,0,1,0,3,8,9,6,4] [] [] t144543 = true := by
  dsimp only [t144543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178424_ok]
  decide +kernel
def t144542 : CertTree := (.advance 4 6 t178423)
theorem t144542_ok : checkTreeNode 11 72 11 [2,5,0,1,8,3,0,0,6,4] [] [] t144542 = true := by
  dsimp only [t144542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178423_ok]
  decide +kernel
def t144541 : CertTree := (.conflictDup 4 6 8 10)
theorem t144541_ok : checkTreeNode 11 72 11 [2,5,0,1,10,3,8,6,9,4] [] [] t144541 = true := by
  decide +kernel
def t144540 : CertTree := (.conflictDup 1 3 7 9)
theorem t144540_ok : checkTreeNode 11 72 11 [2,5,10,1,0,3,8,6,9,4] [] [] t144540 = true := by
  decide +kernel
def t144539 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144539_ok : checkTreeNode 11 72 11 [2,5,0,1,0,3,8,6,9,4] [10] [] t144539 = true := by
  decide +kernel
def t144538 : CertTree := (.advance 4 6 t178422)
theorem t144538_ok : checkTreeNode 11 72 11 [2,5,0,1,8,3,0,6,10,4] [] [] t144538 = true := by
  dsimp only [t144538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178422_ok]
  decide +kernel
def t144537 : CertTree := (.dual 11 [(1,p 0x15292814938a498524a34618828c2)] [])
theorem t144537_ok : checkTreeNode 11 72 11 [2,5,0,1,8,3,10,6,0,4] [] [] t144537 = true := by
  decide +kernel
def t144536 : CertTree := (.conflictDup 2 4 4 6)
theorem t144536_ok : checkTreeNode 11 72 11 [2,5,10,1,8,3,0,6,0,4] [] [] t144536 = true := by
  decide +kernel
def t144535 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t144535_ok : checkTreeNode 11 72 11 [2,5,0,1,8,3,0,6,0,4] [10] [] t144535 = true := by
  decide +kernel
def t144534 : CertTree := (.branch false t178419 [(2,t178420),(4,t178421)])
theorem t144534_ok : checkTreeNode 11 72 11 [2,5,0,1,0,3,6,10,8,4] [] [] t144534 = true := by
  dsimp only [t144534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178419_ok,t178420_ok,t178421_ok]
  decide +kernel
def t144533 : CertTree := (.advance 3 5 t178418)
theorem t144533_ok : checkTreeNode 11 72 11 [2,5,0,1,10,3,6,0,8,4] [] [] t144533 = true := by
  dsimp only [t144533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178418_ok]
  decide +kernel
def t144532 : CertTree := (.advance 2 4 t178417)
theorem t144532_ok : checkTreeNode 11 72 11 [2,5,10,1,0,3,6,0,8,4] [] [] t144532 = true := by
  dsimp only [t144532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178417_ok]
  decide +kernel
def t144531 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t144531_ok : checkTreeNode 11 72 11 [2,5,0,1,0,3,6,0,8,4] [10] [] t144531 = true := by
  decide +kernel
def t144530 : CertTree := (.conflictDup 6 8 8 10)
theorem t144530_ok : checkTreeNode 11 72 11 [2,5,0,1,0,3,6,8,10,4] [] [] t144530 = true := by
  decide +kernel
def t144529 : CertTree := (.conflictDup 3 6 6 8)
theorem t144529_ok : checkTreeNode 11 72 11 [2,5,0,1,10,3,6,8,0,4] [] [] t144529 = true := by
  decide +kernel
def t144528 : CertTree := (.conflictDup 0 3 5 8)
theorem t144528_ok : checkTreeNode 11 72 11 [2,5,10,1,0,3,6,8,0,4] [] [] t144528 = true := by
  decide +kernel
def t144527 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t144527_ok : checkTreeNode 11 72 11 [2,5,0,1,0,3,6,8,0,4] [10] [] t144527 = true := by
  decide +kernel
def t105305 : CertTree := (.branch false t144560 [(1,t144561),(4,t144562),(6,t144563)])
theorem t105305_ok : checkTreeNode 11 72 10 [2,0,7,1,0,3,0,6,5,4] [] [] t105305 = true := by
  dsimp only [t105305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144560_ok,t144561_ok,t144562_ok,t144563_ok]
  decide +kernel
def t105304 : CertTree := (.branch false t144556 [(1,t144557),(4,t144558),(6,t144559)])
theorem t105304_ok : checkTreeNode 11 72 10 [2,0,6,1,0,3,0,8,5,4] [] [] t105304 = true := by
  dsimp only [t105304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144556_ok,t144557_ok,t144558_ok,t144559_ok]
  decide +kernel
def t105303 : CertTree := (.branch false t144552 [(1,t144553),(4,t144554),(7,t144555)])
theorem t105303_ok : checkTreeNode 11 72 10 [2,0,6,1,0,3,8,0,5,4] [] [] t105303 = true := by
  dsimp only [t105303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144552_ok,t144553_ok,t144554_ok,t144555_ok]
  decide +kernel
def t105302 : CertTree := (.branch false t144548 [(2,t144549),(4,t144550),(6,t144551)])
theorem t105302_ok : checkTreeNode 11 72 10 [2,6,0,1,0,3,0,7,5,4] [] [] t105302 = true := by
  dsimp only [t105302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144548_ok,t144549_ok,t144550_ok,t144551_ok]
  decide +kernel
def t105301 : CertTree := (.advance 5 7 t144547)
theorem t105301_ok : checkTreeNode 11 72 10 [2,6,0,1,0,3,7,0,5,4] [] [] t105301 = true := by
  dsimp only [t105301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144547_ok]
  decide +kernel
def t105300 : CertTree := (.conflictDup 5 7 7 9)
theorem t105300_ok : checkTreeNode 11 72 10 [2,6,0,1,0,3,9,5,7,4] [] [] t105300 = true := by
  decide +kernel
def t105299 : CertTree := (.conflictDup 4 6 7 9)
theorem t105299_ok : checkTreeNode 11 72 10 [2,6,0,1,9,3,0,5,7,4] [] [] t105299 = true := by
  decide +kernel
def t105298 : CertTree := (.conflictDup 1 4 7 10)
theorem t105298_ok : checkTreeNode 11 72 10 [2,6,9,1,0,3,0,5,7,4] [] [] t105298 = true := by
  decide +kernel
def t105297 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t105297_ok : checkTreeNode 11 72 10 [2,6,0,1,0,3,0,5,7,4] [9] [] t105297 = true := by
  decide +kernel
def t105296 : CertTree := (.advance 8 10 t144546)
theorem t105296_ok : checkTreeNode 11 72 10 [2,7,0,1,0,3,5,0,6,4] [] [] t105296 = true := by
  dsimp only [t105296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144546_ok]
  decide +kernel
def t105295 : CertTree := (.dual 10002 [(1667,p 0x1a314818a3122082)] [])
theorem t105295_ok : checkTreeNode 11 72 10 [2,0,5,1,0,3,7,9,8,4] [] [] t105295 = true := by
  decide +kernel
def t105294 : CertTree := (.conflictDup 4 6 8 10)
theorem t105294_ok : checkTreeNode 11 72 10 [2,0,5,1,9,3,7,0,8,4] [] [] t105294 = true := by
  decide +kernel
def t105293 : CertTree := (.advance 5 7 t144545)
theorem t105293_ok : checkTreeNode 11 72 10 [2,9,5,1,0,3,7,0,8,4] [] [] t105293 = true := by
  dsimp only [t105293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144545_ok]
  decide +kernel
def t105292 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105292_ok : checkTreeNode 11 72 10 [2,0,5,1,0,3,7,0,8,4] [9] [] t105292 = true := by
  decide +kernel
def t105291 : CertTree := (.advance 8 10 t144544)
theorem t105291_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,9,8,6,4] [] [] t105291 = true := by
  dsimp only [t105291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144544_ok]
  decide +kernel
def t105290 : CertTree := (.conflictDup 3 5 8 10)
theorem t105290_ok : checkTreeNode 11 72 10 [2,5,0,1,9,3,0,8,6,4] [] [] t105290 = true := by
  decide +kernel
def t105289 : CertTree := (.conflictDup 2 4 8 10)
theorem t105289_ok : checkTreeNode 11 72 10 [2,5,9,1,0,3,0,8,6,4] [] [] t105289 = true := by
  decide +kernel
def t105288 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t105288_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,0,8,6,4] [9] [] t105288 = true := by
  decide +kernel
def t105287 : CertTree := (.advance 8 10 t144543)
theorem t105287_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,8,9,6,4] [] [] t105287 = true := by
  dsimp only [t105287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144543_ok]
  decide +kernel
def t105286 : CertTree := (.conflictDup 3 5 8 10)
theorem t105286_ok : checkTreeNode 11 72 10 [2,5,0,1,9,3,8,0,6,4] [] [] t105286 = true := by
  decide +kernel
def t105285 : CertTree := (.conflictDup 2 4 8 10)
theorem t105285_ok : checkTreeNode 11 72 10 [2,5,9,1,0,3,8,0,6,4] [] [] t105285 = true := by
  decide +kernel
def t105284 : CertTree := (.dual 5 [(1,p 0x2a420e21061e314824418818c2)] [])
theorem t105284_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,8,0,6,4] [9] [] t105284 = true := by
  decide +kernel
def t105283 : CertTree := (.advance 8 10 t144542)
theorem t105283_ok : checkTreeNode 11 72 10 [2,5,0,1,8,3,0,0,6,4] [] [] t105283 = true := by
  dsimp only [t105283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144542_ok]
  decide +kernel
def t105282 : CertTree := (.conflictDup 5 7 8 10)
theorem t105282_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,9,6,8,4] [] [] t105282 = true := by
  decide +kernel
def t105281 : CertTree := (.conflictDup 4 6 8 10)
theorem t105281_ok : checkTreeNode 11 72 10 [2,5,0,1,9,3,0,6,8,4] [] [] t105281 = true := by
  decide +kernel
def t105280 : CertTree := (.conflictDup 1 3 7 9)
theorem t105280_ok : checkTreeNode 11 72 10 [2,5,9,1,0,3,0,6,8,4] [] [] t105280 = true := by
  decide +kernel
def t105279 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t105279_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,0,6,8,4] [9] [] t105279 = true := by
  decide +kernel
def t105278 : CertTree := (.branch false t144539 [(2,t144540),(4,t144541)])
theorem t105278_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,8,6,9,4] [] [] t105278 = true := by
  dsimp only [t105278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144539_ok,t144540_ok,t144541_ok]
  decide +kernel
def t105277 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t105277_ok : checkTreeNode 11 72 10 [2,5,0,1,9,3,8,6,0,4] [] [] t105277 = true := by
  decide +kernel
def t105276 : CertTree := (.conflictDup 1 3 6 8)
theorem t105276_ok : checkTreeNode 11 72 10 [2,5,9,1,0,3,8,6,0,4] [] [] t105276 = true := by
  decide +kernel
def t105275 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105275_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,8,6,0,4] [9] [] t105275 = true := by
  decide +kernel
def t105274 : CertTree := (.branch false t144535 [(2,t144536),(6,t144537),(8,t144538)])
theorem t105274_ok : checkTreeNode 11 72 10 [2,5,0,1,8,3,0,6,0,4] [] [] t105274 = true := by
  dsimp only [t105274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144535_ok,t144536_ok,t144537_ok,t144538_ok]
  decide +kernel
def t105273 : CertTree := (.branch false t144531 [(2,t144532),(4,t144533),(7,t144534)])
theorem t105273_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,6,0,8,4] [] [] t105273 = true := by
  dsimp only [t105273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144531_ok,t144532_ok,t144533_ok,t144534_ok]
  decide +kernel
def t105272 : CertTree := (.branch false t144527 [(2,t144528),(4,t144529),(8,t144530)])
theorem t105272_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,6,8,0,4] [] [] t105272 = true := by
  dsimp only [t105272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144527_ok,t144528_ok,t144529_ok,t144530_ok]
  decide +kernel
def t66251 : CertTree := (.advance 8 10 t105305)
theorem t66251_ok : checkTreeNode 11 72 9 [2,0,7,1,0,3,0,6,5,4] [] [] t66251 = true := by
  dsimp only [t66251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105305_ok]
  decide +kernel
def t66250 : CertTree := (.advance 8 10 t105304)
theorem t66250_ok : checkTreeNode 11 72 9 [2,0,6,1,0,3,0,8,5,4] [] [] t66250 = true := by
  dsimp only [t66250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105304_ok]
  decide +kernel
def t66249 : CertTree := (.advance 8 10 t105303)
theorem t66249_ok : checkTreeNode 11 72 9 [2,0,6,1,0,3,8,0,5,4] [] [] t66249 = true := by
  dsimp only [t66249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105303_ok]
  decide +kernel
def t66248 : CertTree := (.conflictDup 3 5 8 10)
theorem t66248_ok : checkTreeNode 11 72 9 [2,0,6,1,8,3,0,0,5,4] [] [] t66248 = true := by
  decide +kernel
def t66247 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148),(1,p 0x39ce)] [])
theorem t66247_ok : checkTreeNode 11 72 9 [2,8,6,1,0,3,0,0,5,4] [] [] t66247 = true := by
  decide +kernel
def t66246 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t66246_ok : checkTreeNode 11 72 9 [2,0,6,1,0,3,0,0,5,4] [8] [] t66246 = true := by
  decide +kernel
def t66245 : CertTree := (.advance 8 10 t105302)
theorem t66245_ok : checkTreeNode 11 72 9 [2,6,0,1,0,3,0,7,5,4] [] [] t66245 = true := by
  dsimp only [t66245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105302_ok]
  decide +kernel
def t66244 : CertTree := (.advance 8 10 t105301)
theorem t66244_ok : checkTreeNode 11 72 9 [2,6,0,1,0,3,7,0,5,4] [] [] t66244 = true := by
  dsimp only [t66244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105301_ok]
  decide +kernel
def t66243 : CertTree := (.conflictDup 5 7 7 9)
theorem t66243_ok : checkTreeNode 11 72 9 [2,7,0,1,0,3,8,5,6,4] [] [] t66243 = true := by
  decide +kernel
def t66242 : CertTree := (.conflictDup 4 6 7 9)
theorem t66242_ok : checkTreeNode 11 72 9 [2,7,0,1,8,3,0,5,6,4] [] [] t66242 = true := by
  decide +kernel
def t66241 : CertTree := (.conflictDup 1 3 7 10)
theorem t66241_ok : checkTreeNode 11 72 9 [2,7,8,1,0,3,0,5,6,4] [] [] t66241 = true := by
  decide +kernel
def t66240 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t66240_ok : checkTreeNode 11 72 9 [2,7,0,1,0,3,0,5,6,4] [8] [] t66240 = true := by
  decide +kernel
def t66239 : CertTree := (.branch false t105297 [(2,t105298),(4,t105299),(6,t105300)])
theorem t66239_ok : checkTreeNode 11 72 9 [2,6,0,1,0,3,0,5,7,4] [] [] t66239 = true := by
  dsimp only [t66239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105297_ok,t105298_ok,t105299_ok,t105300_ok]
  decide +kernel
def t66238 : CertTree := (.advance 0 2 t105296)
theorem t66238_ok : checkTreeNode 11 72 9 [2,7,0,1,0,3,5,0,6,4] [] [] t66238 = true := by
  dsimp only [t66238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105296_ok]
  decide +kernel
def t66237 : CertTree := (.dual 10002 [(1250,p 0x1524e61a314818a3122082),(417,p 0x111ce61a314818a3122082)] [])
theorem t66237_ok : checkTreeNode 11 72 9 [2,0,5,1,0,3,0,8,7,4] [] [] t66237 = true := by
  decide +kernel
def t66236 : CertTree := (.conflictDup 5 7 8 10)
theorem t66236_ok : checkTreeNode 11 72 9 [2,0,5,1,0,3,8,0,7,4] [] [] t66236 = true := by
  decide +kernel
def t66235 : CertTree := (.conflictDup 4 6 8 10)
theorem t66235_ok : checkTreeNode 11 72 9 [2,0,5,1,8,3,0,0,7,4] [] [] t66235 = true := by
  decide +kernel
def t66234 : CertTree := (.dual 8 [(1,p 0xaa241cc3462903146),(1,p 0x4cf1ce6162948),(1,p 0x89e39cc)] [])
theorem t66234_ok : checkTreeNode 11 72 9 [2,8,5,1,0,3,0,0,7,4] [] [] t66234 = true := by
  decide +kernel
def t66233 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t66233_ok : checkTreeNode 11 72 9 [2,0,5,1,0,3,0,0,7,4] [8] [] t66233 = true := by
  decide +kernel
def t66232 : CertTree := (.branch false t105292 [(1,t105293),(4,t105294),(7,t105295)])
theorem t66232_ok : checkTreeNode 11 72 9 [2,0,5,1,0,3,7,0,8,4] [] [] t66232 = true := by
  dsimp only [t66232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105292_ok,t105293_ok,t105294_ok,t105295_ok]
  decide +kernel
def t66231 : CertTree := (.dual 10003 [(102,p 0x54a4a0524e292622394818a3162882),(1225,p 0x54a4a0524e25261e314818a3122082),(306,p 0x525214a5122082)] [])
theorem t66231_ok : checkTreeNode 11 72 9 [2,0,5,1,0,3,7,8,0,4] [] [] t66231 = true := by
  decide +kernel
def t66230 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t66230_ok : checkTreeNode 11 72 9 [2,0,5,1,8,3,7,0,0,4] [] [] t66230 = true := by
  decide +kernel
def t66229 : CertTree := (.conflictDup 0 2 5 7)
theorem t66229_ok : checkTreeNode 11 72 9 [2,8,5,1,0,3,7,0,0,4] [] [] t66229 = true := by
  decide +kernel
def t66228 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t66228_ok : checkTreeNode 11 72 9 [2,0,5,1,0,3,7,0,0,4] [8] [] t66228 = true := by
  decide +kernel
def t66227 : CertTree := (.branch false t105288 [(2,t105289),(4,t105290),(6,t105291)])
theorem t66227_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,0,8,6,4] [] [] t66227 = true := by
  dsimp only [t66227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105288_ok,t105289_ok,t105290_ok,t105291_ok]
  decide +kernel
def t66226 : CertTree := (.branch false t105284 [(2,t105285),(4,t105286),(7,t105287)])
theorem t66226_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,8,0,6,4] [] [] t66226 = true := by
  dsimp only [t66226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105284_ok,t105285_ok,t105286_ok,t105287_ok]
  decide +kernel
def t66225 : CertTree := (.advance 3 5 t105283)
theorem t66225_ok : checkTreeNode 11 72 9 [2,5,0,1,8,3,0,0,6,4] [] [] t66225 = true := by
  dsimp only [t66225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105283_ok]
  decide +kernel
def t66224 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t66224_ok : checkTreeNode 11 72 9 [2,5,8,1,0,3,0,0,6,4] [] [] t66224 = true := by
  decide +kernel
def t66223 : CertTree := (.dual 20 [(1,p 0x55528e622394834518828c2),(1,p 0x55520e61e31482c418820c2),(1,p 0x54f1ce61a29481c318818c2)] [])
theorem t66223_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,0,0,6,4] [8] [] t66223 = true := by
  decide +kernel
def t66222 : CertTree := (.branch false t105279 [(2,t105280),(4,t105281),(6,t105282)])
theorem t66222_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,0,6,8,4] [] [] t66222 = true := by
  dsimp only [t66222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105279_ok,t105280_ok,t105281_ok,t105282_ok]
  decide +kernel
def t66221 : CertTree := (.branch false t105275 [(2,t105276),(4,t105277),(8,t105278)])
theorem t66221_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,8,6,0,4] [] [] t66221 = true := by
  dsimp only [t66221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105275_ok,t105276_ok,t105277_ok,t105278_ok]
  decide +kernel
def t66220 : CertTree := (.advance 3 5 t105274)
theorem t66220_ok : checkTreeNode 11 72 9 [2,5,0,1,8,3,0,6,0,4] [] [] t66220 = true := by
  dsimp only [t66220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105274_ok]
  decide +kernel
def t66219 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66219_ok : checkTreeNode 11 72 9 [2,5,8,1,0,3,0,6,0,4] [] [] t66219 = true := by
  decide +kernel
def t66218 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t66218_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,0,6,0,4] [8] [] t66218 = true := by
  decide +kernel
def t66217 : CertTree := (.advance 5 7 t105273)
theorem t66217_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,6,0,8,4] [] [] t66217 = true := by
  dsimp only [t66217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105273_ok]
  decide +kernel
def t66216 : CertTree := (.advance 5 7 t105272)
theorem t66216_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,6,8,0,4] [] [] t66216 = true := by
  dsimp only [t66216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105272_ok]
  decide +kernel
def t66215 : CertTree := (.conflictDup 3 5 5 7)
theorem t66215_ok : checkTreeNode 11 72 9 [2,5,0,1,8,3,6,0,0,4] [] [] t66215 = true := by
  decide +kernel
def t66214 : CertTree := (.conflictDup 2 4 5 7)
theorem t66214_ok : checkTreeNode 11 72 9 [2,5,8,1,0,3,6,0,0,4] [] [] t66214 = true := by
  decide +kernel
def t66213 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t66213_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,6,0,0,4] [8] [] t66213 = true := by
  decide +kernel
def t35066 : CertTree := (.dual 9999 [(667,p 0x3c72905962082),(666,p 0x3c72905922082),(1334,p 0x1084)] [])
theorem t35066_ok : checkTreeNode 11 72 8 [2,0,0,1,0,3,7,6,5,4] [] [] t35066 = true := by
  decide +kernel
def t35065 : CertTree := (.conflictDup 3 6 7 9)
theorem t35065_ok : checkTreeNode 11 72 8 [2,0,0,1,7,3,0,6,5,4] [] [] t35065 = true := by
  decide +kernel
def t35064 : CertTree := (.advance 2 4 t66251)
theorem t35064_ok : checkTreeNode 11 72 8 [2,0,7,1,0,3,0,6,5,4] [] [] t35064 = true := by
  dsimp only [t35064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66251_ok]
  decide +kernel
def t35063 : CertTree := (.conflictDup 0 2 8 10)
theorem t35063_ok : checkTreeNode 11 72 8 [2,7,0,1,0,3,0,6,5,4] [] [] t35063 = true := by
  decide +kernel
def t35062 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35062_ok : checkTreeNode 11 72 8 [2,0,0,1,0,3,0,6,5,4] [7] [] t35062 = true := by
  decide +kernel
def t35061 : CertTree := (.branch false t66246 [(1,t66247),(4,t66248),(6,t66249),(7,t66250)])
theorem t35061_ok : checkTreeNode 11 72 8 [2,0,6,1,0,3,0,0,5,4] [] [] t35061 = true := by
  dsimp only [t35061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66246_ok,t66247_ok,t66248_ok,t66249_ok,t66250_ok]
  decide +kernel
def t35060 : CertTree := (.advance 0 2 t66245)
theorem t35060_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,0,7,5,4] [] [] t35060 = true := by
  dsimp only [t35060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66245_ok]
  decide +kernel
def t35059 : CertTree := (.advance 0 2 t66244)
theorem t35059_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,7,0,5,4] [] [] t35059 = true := by
  dsimp only [t35059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66244_ok]
  decide +kernel
def t35058 : CertTree := (.conflictDup 0 2 3 5)
theorem t35058_ok : checkTreeNode 11 72 8 [2,6,0,1,7,3,0,0,5,4] [] [] t35058 = true := by
  decide +kernel
def t35057 : CertTree := (.conflictDup 0 2 2 4)
theorem t35057_ok : checkTreeNode 11 72 8 [2,6,7,1,0,3,0,0,5,4] [] [] t35057 = true := by
  decide +kernel
def t35056 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t35056_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,0,0,5,4] [7] [] t35056 = true := by
  decide +kernel
def t35055 : CertTree := (.conflictDup 5 7 8 10)
theorem t35055_ok : checkTreeNode 11 72 8 [2,0,0,1,0,3,7,5,6,4] [] [] t35055 = true := by
  decide +kernel
def t35054 : CertTree := (.conflictDup 4 6 8 10)
theorem t35054_ok : checkTreeNode 11 72 8 [2,0,0,1,7,3,0,5,6,4] [] [] t35054 = true := by
  decide +kernel
def t35053 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t35053_ok : checkTreeNode 11 72 8 [2,0,7,1,0,3,0,5,6,4] [] [] t35053 = true := by
  decide +kernel
def t35052 : CertTree := (.branch false t66240 [(2,t66241),(4,t66242),(6,t66243)])
theorem t35052_ok : checkTreeNode 11 72 8 [2,7,0,1,0,3,0,5,6,4] [] [] t35052 = true := by
  dsimp only [t35052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66240_ok,t66241_ok,t66242_ok,t66243_ok]
  decide +kernel
def t35051 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35051_ok : checkTreeNode 11 72 8 [2,0,0,1,0,3,0,5,6,4] [7] [] t35051 = true := by
  decide +kernel
def t35050 : CertTree := (.advance 0 2 t66239)
theorem t35050_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,0,5,7,4] [] [] t35050 = true := by
  dsimp only [t35050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66239_ok]
  decide +kernel
def t35049 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35049_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,7,5,0,4] [] [] t35049 = true := by
  decide +kernel
def t35048 : CertTree := (.conflictDup 0 2 3 5)
theorem t35048_ok : checkTreeNode 11 72 8 [2,6,0,1,7,3,0,5,0,4] [] [] t35048 = true := by
  decide +kernel
def t35047 : CertTree := (.conflictDup 0 2 2 4)
theorem t35047_ok : checkTreeNode 11 72 8 [2,6,7,1,0,3,0,5,0,4] [] [] t35047 = true := by
  decide +kernel
def t35046 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35046_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,0,5,0,4] [7] [] t35046 = true := by
  decide +kernel
def t35045 : CertTree := (.dual 9999 [(667,p 0x3c72905962082),(666,p 0x3c72905922082),(1334,p 0x1084)] [])
theorem t35045_ok : checkTreeNode 11 72 8 [2,0,0,1,0,3,5,7,6,4] [] [] t35045 = true := by
  decide +kernel
def t35044 : CertTree := (.conflictDup 4 6 8 10)
theorem t35044_ok : checkTreeNode 11 72 8 [2,0,0,1,7,3,5,0,6,4] [] [] t35044 = true := by
  decide +kernel
def t35043 : CertTree := (.conflictDup 2 4 5 7)
theorem t35043_ok : checkTreeNode 11 72 8 [2,0,7,1,0,3,5,0,6,4] [] [] t35043 = true := by
  decide +kernel
def t35042 : CertTree := (.advance 5 7 t66238)
theorem t35042_ok : checkTreeNode 11 72 8 [2,7,0,1,0,3,5,0,6,4] [] [] t35042 = true := by
  dsimp only [t35042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66238_ok]
  decide +kernel
def t35041 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t35041_ok : checkTreeNode 11 72 8 [2,0,0,1,0,3,5,0,6,4] [7] [] t35041 = true := by
  decide +kernel
def t35040 : CertTree := (.branch false t66233 [(1,t66234),(4,t66235),(6,t66236),(7,t66237)])
theorem t35040_ok : checkTreeNode 11 72 8 [2,0,5,1,0,3,0,0,7,4] [] [] t35040 = true := by
  dsimp only [t35040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66233_ok,t66234_ok,t66235_ok,t66236_ok,t66237_ok]
  decide +kernel
def t35039 : CertTree := (.dual 10002 [(833,p 0xa94941524e61a314818a3122082),(834,p 0xa94941320e61a314818a3122082)] [])
theorem t35039_ok : checkTreeNode 11 72 8 [2,0,5,1,0,3,0,7,0,4] [] [] t35039 = true := by
  decide +kernel
def t35038 : CertTree := (.branch false t66228 [(1,t66229),(4,t66230),(7,t66231),(8,t66232)])
theorem t35038_ok : checkTreeNode 11 72 8 [2,0,5,1,0,3,7,0,0,4] [] [] t35038 = true := by
  dsimp only [t35038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66228_ok,t66229_ok,t66230_ok,t66231_ok,t66232_ok]
  decide +kernel
def t35037 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t35037_ok : checkTreeNode 11 72 8 [2,0,5,1,7,3,0,0,0,4] [] [] t35037 = true := by
  decide +kernel
def t35036 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t35036_ok : checkTreeNode 11 72 8 [2,7,5,1,0,3,0,0,0,4] [] [] t35036 = true := by
  decide +kernel
def t35035 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t35035_ok : checkTreeNode 11 72 8 [2,0,5,1,0,3,0,0,0,4] [7] [] t35035 = true := by
  decide +kernel
def t35034 : CertTree := (.branch false t66223 [(2,t66224),(4,t66225),(6,t66226),(7,t66227)])
theorem t35034_ok : checkTreeNode 11 72 8 [2,5,0,1,0,3,0,0,6,4] [] [] t35034 = true := by
  dsimp only [t35034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66223_ok,t66224_ok,t66225_ok,t66226_ok,t66227_ok]
  decide +kernel
def t35033 : CertTree := (.branch false t66218 [(2,t66219),(4,t66220),(6,t66221),(8,t66222)])
theorem t35033_ok : checkTreeNode 11 72 8 [2,5,0,1,0,3,0,6,0,4] [] [] t35033 = true := by
  dsimp only [t35033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66218_ok,t66219_ok,t66220_ok,t66221_ok,t66222_ok]
  decide +kernel
def t35032 : CertTree := (.branch false t66213 [(2,t66214),(4,t66215),(7,t66216),(8,t66217)])
theorem t35032_ok : checkTreeNode 11 72 8 [2,5,0,1,0,3,6,0,0,4] [] [] t35032 = true := by
  dsimp only [t35032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66213_ok,t66214_ok,t66215_ok,t66216_ok,t66217_ok]
  decide +kernel
def t15639 : CertTree := (.branch false t35062 [(1,t35063),(2,t35064),(4,t35065),(6,t35066)])
theorem t15639_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,0,6,5,4] [] [] t15639 = true := by
  dsimp only [t15639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35062_ok,t35063_ok,t35064_ok,t35065_ok,t35066_ok]
  decide +kernel
def t15638 : CertTree := (.conflictDup 5 7 8 10)
theorem t15638_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,6,0,5,4] [] [] t15638 = true := by
  decide +kernel
def t15637 : CertTree := (.conflictDup 4 6 8 10)
theorem t15637_ok : checkTreeNode 11 72 7 [2,0,0,1,6,3,0,0,5,4] [] [] t15637 = true := by
  decide +kernel
def t15636 : CertTree := (.advance 2 4 t35061)
theorem t15636_ok : checkTreeNode 11 72 7 [2,0,6,1,0,3,0,0,5,4] [] [] t15636 = true := by
  dsimp only [t15636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35061_ok]
  decide +kernel
def t15635 : CertTree := (.branch false t35056 [(2,t35057),(4,t35058),(6,t35059),(7,t35060)])
theorem t15635_ok : checkTreeNode 11 72 7 [2,6,0,1,0,3,0,0,5,4] [] [] t15635 = true := by
  dsimp only [t15635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35056_ok,t35057_ok,t35058_ok,t35059_ok,t35060_ok]
  decide +kernel
def t15634 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t15634_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,0,0,5,4] [6] [] t15634 = true := by
  decide +kernel
def t15633 : CertTree := (.branch false t35051 [(1,t35052),(2,t35053),(4,t35054),(6,t35055)])
theorem t15633_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,0,5,6,4] [] [] t15633 = true := by
  dsimp only [t15633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35051_ok,t35052_ok,t35053_ok,t35054_ok,t35055_ok]
  decide +kernel
def t15632 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905922082),(1,p 0x54a4a0524e3c62905922082),(1,p 0x54a4a0524e3c62904922082)] [])
theorem t15632_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,6,5,0,4] [] [] t15632 = true := by
  decide +kernel
def t15631 : CertTree := (.dual 10000 [(526,p 0xa94941528e612728939079a3082),(88,p 0xa94941528e610728839069a3082),(1053,p 0xa92940739c48a1082),(877,p 0x25290a1082)] [])
theorem t15631_ok : checkTreeNode 11 72 7 [2,0,0,1,6,3,0,5,0,4] [] [] t15631 = true := by
  decide +kernel
def t15630 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t15630_ok : checkTreeNode 11 72 7 [2,0,6,1,0,3,0,5,0,4] [] [] t15630 = true := by
  decide +kernel
def t15629 : CertTree := (.branch false t35046 [(2,t35047),(4,t35048),(6,t35049),(8,t35050)])
theorem t15629_ok : checkTreeNode 11 72 7 [2,6,0,1,0,3,0,5,0,4] [] [] t15629 = true := by
  dsimp only [t15629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35046_ok,t35047_ok,t35048_ok,t35049_ok,t35050_ok]
  decide +kernel
def t15628 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t15628_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,0,5,0,4] [6] [] t15628 = true := by
  decide +kernel
def t15627 : CertTree := (.branch false t35041 [(1,t35042),(2,t35043),(4,t35044),(7,t35045)])
theorem t15627_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,5,0,6,4] [] [] t15627 = true := by
  dsimp only [t15627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35041_ok,t35042_ok,t35043_ok,t35044_ok,t35045_ok]
  decide +kernel
def t15626 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905922082),(1,p 0x54a4a0524e3c62905922082),(1,p 0x54a4a0524e3c62904922082)] [])
theorem t15626_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,5,6,0,4] [] [] t15626 = true := by
  decide +kernel
def t15625 : CertTree := (.dual 9998 [(690,p 0xaaa520e25061082884106962882),(344,p 0x2aa9483884185962882),(690,p 0x1321080a1082),(345,p 0x94a41084)] [])
theorem t15625_ok : checkTreeNode 11 72 7 [2,0,0,1,6,3,5,0,0,4] [] [] t15625 = true := by
  decide +kernel
def t15624 : CertTree := (.dual 10002 [(1071,p 0xaaa520e25061e394818a3122082),(358,p 0x553210710830d18a4122082),(714,p 0x29290a1082)] [])
theorem t15624_ok : checkTreeNode 11 72 7 [2,0,6,1,0,3,5,0,0,4] [] [] t15624 = true := by
  decide +kernel
def t15623 : CertTree := (.conflictDup 0 2 5 7)
theorem t15623_ok : checkTreeNode 11 72 7 [2,6,0,1,0,3,5,0,0,4] [] [] t15623 = true := by
  decide +kernel
def t15622 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t15622_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,5,0,0,4] [6] [] t15622 = true := by
  decide +kernel
def t15621 : CertTree := (.branch false t35035 [(1,t35036),(4,t35037),(6,t35038),(7,t35039),(8,t35040)])
theorem t15621_ok : checkTreeNode 11 72 7 [2,0,5,1,0,3,0,0,0,4] [] [] t15621 = true := by
  dsimp only [t15621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35035_ok,t35036_ok,t35037_ok,t35038_ok,t35039_ok,t35040_ok]
  decide +kernel
def t15620 : CertTree := (.advance 0 2 t35034)
theorem t15620_ok : checkTreeNode 11 72 7 [2,5,0,1,0,3,0,0,6,4] [] [] t15620 = true := by
  dsimp only [t15620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35034_ok]
  decide +kernel
def t15619 : CertTree := (.advance 0 2 t35033)
theorem t15619_ok : checkTreeNode 11 72 7 [2,5,0,1,0,3,0,6,0,4] [] [] t15619 = true := by
  dsimp only [t15619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35033_ok]
  decide +kernel
def t15618 : CertTree := (.advance 0 2 t35032)
theorem t15618_ok : checkTreeNode 11 72 7 [2,5,0,1,0,3,6,0,0,4] [] [] t15618 = true := by
  dsimp only [t15618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35032_ok]
  decide +kernel
def t15617 : CertTree := (.conflictDup 0 2 3 5)
theorem t15617_ok : checkTreeNode 11 72 7 [2,5,0,1,6,3,0,0,0,4] [] [] t15617 = true := by
  decide +kernel
def t15616 : CertTree := (.conflictDup 0 2 2 4)
theorem t15616_ok : checkTreeNode 11 72 7 [2,5,6,1,0,3,0,0,0,4] [] [] t15616 = true := by
  decide +kernel
def t15615 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t15615_ok : checkTreeNode 11 72 7 [2,5,0,1,0,3,0,0,0,4] [6] [] t15615 = true := by
  decide +kernel
def t5347 : CertTree := (.branch false t15634 [(1,t15635),(2,t15636),(4,t15637),(6,t15638),(7,t15639)])
theorem t5347_ok : checkTreeNode 11 72 6 [2,0,0,1,0,3,0,0,5,4] [] [] t5347 = true := by
  dsimp only [t5347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15634_ok,t15635_ok,t15636_ok,t15637_ok,t15638_ok,t15639_ok]
  decide +kernel
def t5346 : CertTree := (.branch false t15628 [(1,t15629),(2,t15630),(4,t15631),(6,t15632),(8,t15633)])
theorem t5346_ok : checkTreeNode 11 72 6 [2,0,0,1,0,3,0,5,0,4] [] [] t5346 = true := by
  dsimp only [t5346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15628_ok,t15629_ok,t15630_ok,t15631_ok,t15632_ok,t15633_ok]
  decide +kernel
def t5345 : CertTree := (.branch false t15622 [(1,t15623),(2,t15624),(4,t15625),(7,t15626),(8,t15627)])
theorem t5345_ok : checkTreeNode 11 72 6 [2,0,0,1,0,3,5,0,0,4] [] [] t5345 = true := by
  dsimp only [t5345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15622_ok,t15623_ok,t15624_ok,t15625_ok,t15626_ok,t15627_ok]
  decide +kernel
def t5344 : CertTree := (.dual 16 [(1,p 0x1555528e614728839079a3082),(1,p 0x1544739c38a1082),(2,p 0x54842038a1082)] [])
theorem t5344_ok : checkTreeNode 11 72 6 [2,0,0,1,5,3,0,0,0,4] [] [] t5344 = true := by
  decide +kernel
def t5343 : CertTree := (.advance 2 4 t15621)
theorem t5343_ok : checkTreeNode 11 72 6 [2,0,5,1,0,3,0,0,0,4] [] [] t5343 = true := by
  dsimp only [t5343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15621_ok]
  decide +kernel
def t5342 : CertTree := (.branch false t15615 [(2,t15616),(4,t15617),(6,t15618),(7,t15619),(8,t15620)])
theorem t5342_ok : checkTreeNode 11 72 6 [2,5,0,1,0,3,0,0,0,4] [] [] t5342 = true := by
  dsimp only [t5342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15615_ok,t15616_ok,t15617_ok,t15618_ok,t15619_ok,t15620_ok]
  decide +kernel
def t5341 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc4472906962882),(2,p 0x2aaaa41cc3c62905922082),(2,p 0x2aa9e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t5341_ok : checkTreeNode 11 72 6 [2,0,0,1,0,3,0,0,0,4] [5] [] t5341 = true := by
  decide +kernel
def t1426 : CertTree := (.dual 30 [(1,p 0xaaaa9483954472906962882),(2,p 0xaaaa9483913c62905922082),(2,p 0x2aa94840f34529038e1882),(1,p 0xa94948d14a50a1082),(9,p 0x5294)] [])
theorem t1426_ok : checkTreeNode 11 72 5 [2,0,0,1,0,0,3,0,0,0] [4] [] t1426 = true := by
  decide +kernel
def t1425 : CertTree := (.branch false t5341 [(1,t5342),(2,t5343),(4,t5344),(6,t5345),(7,t5346),(8,t5347)])
theorem t1425_ok : checkTreeNode 11 72 5 [2,0,0,1,0,3,0,0,0,4] [] [] t1425 = true := by
  dsimp only [t1425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5341_ok,t5342_ok,t5343_ok,t5344_ok,t5345_ok,t5346_ok,t5347_ok]
  decide +kernel
end Pure11L72
