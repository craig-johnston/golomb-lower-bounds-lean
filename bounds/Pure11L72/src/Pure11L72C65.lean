import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225975 : CertTree := (.conflictDup 2 6 6 10)
theorem t225975_ok : checkTreeNode 11 72 16 [1,7,15,2,3,11,12,9,4,6] [] [] t225975 = true := by
  decide +kernel
def t225974 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225974_ok : checkTreeNode 11 72 16 [1,7,0,2,3,11,12,9,4,6] [15] [] t225974 = true := by
  decide +kernel
def t220579 : CertTree := (.conflictDup 0 3 6 9)
theorem t220579_ok : checkTreeNode 11 72 15 [1,8,14,2,3,13,12,7,4,6] [] [] t220579 = true := by
  decide +kernel
def t220578 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220578_ok : checkTreeNode 11 72 15 [1,8,0,2,3,13,12,7,4,6] [14] [] t220578 = true := by
  decide +kernel
def t220577 : CertTree := (.conflictDup 2 5 7 10)
theorem t220577_ok : checkTreeNode 11 72 15 [1,7,14,2,3,12,11,9,4,6] [] [] t220577 = true := by
  decide +kernel
def t220576 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220576_ok : checkTreeNode 11 72 15 [1,7,0,2,3,12,11,9,4,6] [14] [] t220576 = true := by
  decide +kernel
def t220575 : CertTree := (.branch false t225974 [(2,t225975)])
theorem t220575_ok : checkTreeNode 11 72 15 [1,7,0,2,3,11,12,9,4,6] [] [] t220575 = true := by
  dsimp only [t220575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225974_ok,t225975_ok]
  decide +kernel
def t208297 : CertTree := (.branch false t220578 [(2,t220579)])
theorem t208297_ok : checkTreeNode 11 72 14 [1,8,0,2,3,13,12,7,4,6] [] [] t208297 = true := by
  dsimp only [t208297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220578_ok,t220579_ok]
  decide +kernel
def t208296 : CertTree := (.conflictDup 1 4 6 9)
theorem t208296_ok : checkTreeNode 11 72 14 [1,8,13,2,3,0,12,7,4,6] [] [] t208296 = true := by
  decide +kernel
def t208295 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t208295_ok : checkTreeNode 11 72 14 [1,8,0,2,3,0,12,7,4,6] [13] [] t208295 = true := by
  decide +kernel
def t208294 : CertTree := (.branch false t220576 [(2,t220577)])
theorem t208294_ok : checkTreeNode 11 72 14 [1,7,0,2,3,12,11,9,4,6] [] [] t208294 = true := by
  dsimp only [t208294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220576_ok,t220577_ok]
  decide +kernel
def t208293 : CertTree := (.advance 4 6 t220575)
theorem t208293_ok : checkTreeNode 11 72 14 [1,7,0,2,3,11,12,9,4,6] [] [] t208293 = true := by
  dsimp only [t208293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220575_ok]
  decide +kernel
def t208292 : CertTree := (.conflictDup 3 6 6 8)
theorem t208292_ok : checkTreeNode 11 72 14 [1,8,0,2,3,13,12,6,4,7] [] [] t208292 = true := by
  decide +kernel
def t208291 : CertTree := (.conflictDup 0 3 6 9)
theorem t208291_ok : checkTreeNode 11 72 14 [1,8,13,2,3,0,12,6,4,7] [] [] t208291 = true := by
  decide +kernel
def t208290 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t208290_ok : checkTreeNode 11 72 14 [1,8,0,2,3,0,12,6,4,7] [13] [] t208290 = true := by
  decide +kernel
def t185125 : CertTree := (.branch false t208295 [(2,t208296),(5,t208297)])
theorem t185125_ok : checkTreeNode 11 72 13 [1,8,0,2,3,0,12,7,4,6] [] [] t185125 = true := by
  dsimp only [t185125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208295_ok,t208296_ok,t208297_ok]
  decide +kernel
def t185124 : CertTree := (.conflictDup 3 6 7 10)
theorem t185124_ok : checkTreeNode 11 72 13 [1,8,0,2,3,12,0,7,4,6] [] [] t185124 = true := by
  decide +kernel
def t185123 : CertTree := (.conflictDup 2 5 7 10)
theorem t185123_ok : checkTreeNode 11 72 13 [1,8,12,2,3,0,0,7,4,6] [] [] t185123 = true := by
  decide +kernel
def t185122 : CertTree := (.dual 10004 [(78,p 0x15549314498834618828c2),(310,p 0x154c731431882c418820c2),(620,p 0x154c631431882c418820c2),(310,p 0x1544631431882c418820c2),(232,p 0x1e68c628631020c6),(698,p 0x318c)] [])
theorem t185122_ok : checkTreeNode 11 72 13 [1,8,0,2,3,0,0,7,4,6] [12] [] t185122 = true := by
  decide +kernel
def t185121 : CertTree := (.conflictDup 4 6 7 9)
theorem t185121_ok : checkTreeNode 11 72 13 [1,8,0,2,3,12,7,11,4,6] [] [] t185121 = true := by
  decide +kernel
def t185120 : CertTree := (.conflictDup 0 3 7 10)
theorem t185120_ok : checkTreeNode 11 72 13 [1,8,12,2,3,0,7,11,4,6] [] [] t185120 = true := by
  decide +kernel
def t185119 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185119_ok : checkTreeNode 11 72 13 [1,8,0,2,3,0,7,11,4,6] [12] [] t185119 = true := by
  decide +kernel
def t185118 : CertTree := (.conflictDup 3 6 7 9)
theorem t185118_ok : checkTreeNode 11 72 13 [1,8,0,2,3,11,7,12,4,6] [] [] t185118 = true := by
  decide +kernel
def t185117 : CertTree := (.conflictDup 0 3 4 7)
theorem t185117_ok : checkTreeNode 11 72 13 [1,8,12,2,3,11,7,0,4,6] [] [] t185117 = true := by
  decide +kernel
def t185116 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185116_ok : checkTreeNode 11 72 13 [1,8,0,2,3,11,7,0,4,6] [12] [] t185116 = true := by
  decide +kernel
def t185115 : CertTree := (.advance 7 9 t208294)
theorem t185115_ok : checkTreeNode 11 72 13 [1,7,0,2,3,12,11,9,4,6] [] [] t185115 = true := by
  dsimp only [t185115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208294_ok]
  decide +kernel
def t185114 : CertTree := (.conflictDup 1 3 7 10)
theorem t185114_ok : checkTreeNode 11 72 13 [1,7,12,2,3,0,11,9,4,6] [] [] t185114 = true := by
  decide +kernel
def t185113 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185113_ok : checkTreeNode 11 72 13 [1,7,0,2,3,0,11,9,4,6] [12] [] t185113 = true := by
  decide +kernel
def t185112 : CertTree := (.advance 7 9 t208293)
theorem t185112_ok : checkTreeNode 11 72 13 [1,7,0,2,3,11,12,9,4,6] [] [] t185112 = true := by
  dsimp only [t185112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208293_ok]
  decide +kernel
def t185111 : CertTree := (.conflictDup 1 3 7 10)
theorem t185111_ok : checkTreeNode 11 72 13 [1,7,12,2,3,11,0,9,4,6] [] [] t185111 = true := by
  decide +kernel
def t185110 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t185110_ok : checkTreeNode 11 72 13 [1,7,0,2,3,11,0,9,4,6] [12] [] t185110 = true := by
  decide +kernel
def t185109 : CertTree := (.conflictDup 5 7 7 10)
theorem t185109_ok : checkTreeNode 11 72 13 [1,7,0,2,3,12,9,11,4,6] [] [] t185109 = true := by
  decide +kernel
def t185108 : CertTree := (.conflictDup 1 4 7 10)
theorem t185108_ok : checkTreeNode 11 72 13 [1,7,12,2,3,0,9,11,4,6] [] [] t185108 = true := by
  decide +kernel
def t185107 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185107_ok : checkTreeNode 11 72 13 [1,7,0,2,3,0,9,11,4,6] [12] [] t185107 = true := by
  decide +kernel
def t185106 : CertTree := (.conflictDup 3 6 7 9)
theorem t185106_ok : checkTreeNode 11 72 13 [1,7,0,2,3,11,9,12,4,6] [] [] t185106 = true := by
  decide +kernel
def t185105 : CertTree := (.conflictDup 0 3 5 7)
theorem t185105_ok : checkTreeNode 11 72 13 [1,7,12,2,3,11,9,0,4,6] [] [] t185105 = true := by
  decide +kernel
def t185104 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185104_ok : checkTreeNode 11 72 13 [1,7,0,2,3,11,9,0,4,6] [12] [] t185104 = true := by
  decide +kernel
def t185103 : CertTree := (.branch false t208290 [(2,t208291),(5,t208292)])
theorem t185103_ok : checkTreeNode 11 72 13 [1,8,0,2,3,0,12,6,4,7] [] [] t185103 = true := by
  dsimp only [t185103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208290_ok,t208291_ok,t208292_ok]
  decide +kernel
def t185102 : CertTree := (.conflictDup 3 6 7 10)
theorem t185102_ok : checkTreeNode 11 72 13 [1,8,0,2,3,12,0,6,4,7] [] [] t185102 = true := by
  decide +kernel
def t185101 : CertTree := (.conflictDup 2 5 7 10)
theorem t185101_ok : checkTreeNode 11 72 13 [1,8,12,2,3,0,0,6,4,7] [] [] t185101 = true := by
  decide +kernel
def t185100 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t185100_ok : checkTreeNode 11 72 13 [1,8,0,2,3,0,0,6,4,7] [12] [] t185100 = true := by
  decide +kernel
def t185099 : CertTree := (.conflictDup 3 6 7 10)
theorem t185099_ok : checkTreeNode 11 72 13 [1,8,0,2,3,12,10,4,7,6] [] [] t185099 = true := by
  decide +kernel
def t185098 : CertTree := (.conflictDup 2 5 7 10)
theorem t185098_ok : checkTreeNode 11 72 13 [1,8,12,2,3,0,10,4,7,6] [] [] t185098 = true := by
  decide +kernel
def t185097 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185097_ok : checkTreeNode 11 72 13 [1,8,0,2,3,0,10,4,7,6] [12] [] t185097 = true := by
  decide +kernel
def t153272 : CertTree := (.branch false t185122 [(2,t185123),(5,t185124),(6,t185125)])
theorem t153272_ok : checkTreeNode 11 72 12 [1,8,0,2,3,0,0,7,4,6] [] [] t153272 = true := by
  dsimp only [t153272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185122_ok,t185123_ok,t185124_ok,t185125_ok]
  decide +kernel
def t153271 : CertTree := (.branch false t185119 [(2,t185120),(5,t185121)])
theorem t153271_ok : checkTreeNode 11 72 12 [1,8,0,2,3,0,7,11,4,6] [] [] t153271 = true := by
  dsimp only [t153271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185119_ok,t185120_ok,t185121_ok]
  decide +kernel
def t153270 : CertTree := (.branch false t185116 [(2,t185117),(7,t185118)])
theorem t153270_ok : checkTreeNode 11 72 12 [1,8,0,2,3,11,7,0,4,6] [] [] t153270 = true := by
  dsimp only [t153270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185116_ok,t185117_ok,t185118_ok]
  decide +kernel
def t153269 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t153269_ok : checkTreeNode 11 72 12 [1,8,11,2,3,0,7,0,4,6] [] [] t153269 = true := by
  decide +kernel
def t153268 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t153268_ok : checkTreeNode 11 72 12 [1,8,0,2,3,0,7,0,4,6] [11] [] t153268 = true := by
  decide +kernel
def t153267 : CertTree := (.branch false t185113 [(2,t185114),(5,t185115)])
theorem t153267_ok : checkTreeNode 11 72 12 [1,7,0,2,3,0,11,9,4,6] [] [] t153267 = true := by
  dsimp only [t153267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185113_ok,t185114_ok,t185115_ok]
  decide +kernel
def t153266 : CertTree := (.branch false t185110 [(2,t185111),(6,t185112)])
theorem t153266_ok : checkTreeNode 11 72 12 [1,7,0,2,3,11,0,9,4,6] [] [] t153266 = true := by
  dsimp only [t153266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185110_ok,t185111_ok,t185112_ok]
  decide +kernel
def t153265 : CertTree := (.conflictDup 0 3 7 10)
theorem t153265_ok : checkTreeNode 11 72 12 [1,7,11,2,3,0,0,9,4,6] [] [] t153265 = true := by
  decide +kernel
def t153264 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t153264_ok : checkTreeNode 11 72 12 [1,7,0,2,3,0,0,9,4,6] [11] [] t153264 = true := by
  decide +kernel
def t153263 : CertTree := (.branch false t185107 [(2,t185108),(5,t185109)])
theorem t153263_ok : checkTreeNode 11 72 12 [1,7,0,2,3,0,9,11,4,6] [] [] t153263 = true := by
  dsimp only [t153263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185107_ok,t185108_ok,t185109_ok]
  decide +kernel
def t153262 : CertTree := (.branch false t185104 [(2,t185105),(7,t185106)])
theorem t153262_ok : checkTreeNode 11 72 12 [1,7,0,2,3,11,9,0,4,6] [] [] t153262 = true := by
  dsimp only [t153262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185104_ok,t185105_ok,t185106_ok]
  decide +kernel
def t153261 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t153261_ok : checkTreeNode 11 72 12 [1,7,11,2,3,0,9,0,4,6] [] [] t153261 = true := by
  decide +kernel
def t153260 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t153260_ok : checkTreeNode 11 72 12 [1,7,0,2,3,0,9,0,4,6] [11] [] t153260 = true := by
  decide +kernel
def t153259 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t153259_ok : checkTreeNode 11 72 12 [1,7,0,2,3,9,0,11,4,6] [] [] t153259 = true := by
  decide +kernel
def t153258 : CertTree := (.dual 10 [(1,p 0x2a4a0e34518828c2),(5,p 0x4210)] [])
theorem t153258_ok : checkTreeNode 11 72 12 [1,7,0,2,3,9,11,0,4,6] [] [] t153258 = true := by
  decide +kernel
def t153257 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t153257_ok : checkTreeNode 11 72 12 [1,7,11,2,3,9,0,0,4,6] [] [] t153257 = true := by
  decide +kernel
def t153256 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t153256_ok : checkTreeNode 11 72 12 [1,7,0,2,3,9,0,0,4,6] [11] [] t153256 = true := by
  decide +kernel
def t153255 : CertTree := (.branch false t185100 [(2,t185101),(5,t185102),(6,t185103)])
theorem t153255_ok : checkTreeNode 11 72 12 [1,8,0,2,3,0,0,6,4,7] [] [] t153255 = true := by
  dsimp only [t153255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185100_ok,t185101_ok,t185102_ok,t185103_ok]
  decide +kernel
def t153254 : CertTree := (.branch false t185097 [(2,t185098),(5,t185099)])
theorem t153254_ok : checkTreeNode 11 72 12 [1,8,0,2,3,0,10,4,7,6] [] [] t153254 = true := by
  dsimp only [t153254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185097_ok,t185098_ok,t185099_ok]
  decide +kernel
def t115399 : CertTree := (.advance 7 9 t153272)
theorem t115399_ok : checkTreeNode 11 72 11 [1,8,0,2,3,0,0,7,4,6] [] [] t115399 = true := by
  dsimp only [t115399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153272_ok]
  decide +kernel
def t115398 : CertTree := (.branch false t153268 [(2,t153269),(5,t153270),(7,t153271)])
theorem t115398_ok : checkTreeNode 11 72 11 [1,8,0,2,3,0,7,0,4,6] [] [] t115398 = true := by
  dsimp only [t115398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153268_ok,t153269_ok,t153270_ok,t153271_ok]
  decide +kernel
def t115397 : CertTree := (.branch false t153264 [(2,t153265),(5,t153266),(6,t153267)])
theorem t115397_ok : checkTreeNode 11 72 11 [1,7,0,2,3,0,0,9,4,6] [] [] t115397 = true := by
  dsimp only [t115397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153264_ok,t153265_ok,t153266_ok,t153267_ok]
  decide +kernel
def t115396 : CertTree := (.branch false t153260 [(2,t153261),(5,t153262),(7,t153263)])
theorem t115396_ok : checkTreeNode 11 72 11 [1,7,0,2,3,0,9,0,4,6] [] [] t115396 = true := by
  dsimp only [t115396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153260_ok,t153261_ok,t153262_ok,t153263_ok]
  decide +kernel
def t115395 : CertTree := (.branch false t153256 [(2,t153257),(6,t153258),(7,t153259)])
theorem t115395_ok : checkTreeNode 11 72 11 [1,7,0,2,3,9,0,0,4,6] [] [] t115395 = true := by
  dsimp only [t115395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153256_ok,t153257_ok,t153258_ok,t153259_ok]
  decide +kernel
def t115394 : CertTree := (.advance 8 10 t153255)
theorem t115394_ok : checkTreeNode 11 72 11 [1,8,0,2,3,0,0,6,4,7] [] [] t115394 = true := by
  dsimp only [t115394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153255_ok]
  decide +kernel
def t115393 : CertTree := (.advance 7 9 t153254)
theorem t115393_ok : checkTreeNode 11 72 11 [1,8,0,2,3,0,10,4,7,6] [] [] t115393 = true := by
  dsimp only [t115393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153254_ok]
  decide +kernel
def t115392 : CertTree := (.conflictDup 4 6 8 10)
theorem t115392_ok : checkTreeNode 11 72 11 [1,8,0,2,3,10,0,4,7,6] [] [] t115392 = true := by
  decide +kernel
def t115391 : CertTree := (.dual 4 [(1,p 0x89e318a),(1,p 0x1e318c)] [])
theorem t115391_ok : checkTreeNode 11 72 11 [1,8,10,2,3,0,0,4,7,6] [] [] t115391 = true := by
  decide +kernel
def t115390 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115390_ok : checkTreeNode 11 72 11 [1,8,0,2,3,0,0,4,7,6] [10] [] t115390 = true := by
  decide +kernel
def t76841 : CertTree := (.conflictDup 5 7 7 10)
theorem t76841_ok : checkTreeNode 11 72 10 [1,0,0,2,3,9,8,7,4,6] [] [] t76841 = true := by
  decide +kernel
def t76840 : CertTree := (.conflictDup 2 4 7 9)
theorem t76840_ok : checkTreeNode 11 72 10 [1,0,9,2,3,0,8,7,4,6] [] [] t76840 = true := by
  decide +kernel
def t76839 : CertTree := (.conflictDup 0 2 8 10)
theorem t76839_ok : checkTreeNode 11 72 10 [1,9,0,2,3,0,8,7,4,6] [] [] t76839 = true := by
  decide +kernel
def t76838 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t76838_ok : checkTreeNode 11 72 10 [1,0,0,2,3,0,8,7,4,6] [9] [] t76838 = true := by
  decide +kernel
def t76837 : CertTree := (.advance 8 10 t115399)
theorem t76837_ok : checkTreeNode 11 72 10 [1,8,0,2,3,0,0,7,4,6] [] [] t76837 = true := by
  dsimp only [t76837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115399_ok]
  decide +kernel
def t76836 : CertTree := (.conflictDup 4 6 7 9)
theorem t76836_ok : checkTreeNode 11 72 10 [1,0,0,2,3,9,7,8,4,6] [] [] t76836 = true := by
  decide +kernel
def t76835 : CertTree := (.dual 10003 [(455,p 0x4c9314398818c3162882),(681,p 0x1e398a1cc4162882),(228,p 0xf1cc50e1882)] [])
theorem t76835_ok : checkTreeNode 11 72 10 [1,0,9,2,3,0,7,8,4,6] [] [] t76835 = true := by
  decide +kernel
def t76834 : CertTree := (.conflictDup 0 2 8 10)
theorem t76834_ok : checkTreeNode 11 72 10 [1,9,0,2,3,0,7,8,4,6] [] [] t76834 = true := by
  decide +kernel
def t76833 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t76833_ok : checkTreeNode 11 72 10 [1,0,0,2,3,0,7,8,4,6] [9] [] t76833 = true := by
  decide +kernel
def t76832 : CertTree := (.advance 8 10 t115398)
theorem t76832_ok : checkTreeNode 11 72 10 [1,8,0,2,3,0,7,0,4,6] [] [] t76832 = true := by
  dsimp only [t76832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115398_ok]
  decide +kernel
def t76831 : CertTree := (.advance 8 10 t115397)
theorem t76831_ok : checkTreeNode 11 72 10 [1,7,0,2,3,0,0,9,4,6] [] [] t76831 = true := by
  dsimp only [t76831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115397_ok]
  decide +kernel
def t76830 : CertTree := (.advance 8 10 t115396)
theorem t76830_ok : checkTreeNode 11 72 10 [1,7,0,2,3,0,9,0,4,6] [] [] t76830 = true := by
  dsimp only [t76830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115396_ok]
  decide +kernel
def t76829 : CertTree := (.advance 8 10 t115395)
theorem t76829_ok : checkTreeNode 11 72 10 [1,7,0,2,3,9,0,0,4,6] [] [] t76829 = true := by
  dsimp only [t76829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115395_ok]
  decide +kernel
def t76828 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t76828_ok : checkTreeNode 11 72 10 [1,7,9,2,3,0,0,0,4,6] [] [] t76828 = true := by
  decide +kernel
def t76827 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t76827_ok : checkTreeNode 11 72 10 [1,7,0,2,3,0,0,0,4,6] [9] [] t76827 = true := by
  decide +kernel
def t76826 : CertTree := (.advance 7 9 t115394)
theorem t76826_ok : checkTreeNode 11 72 10 [1,8,0,2,3,0,0,6,4,7] [] [] t76826 = true := by
  dsimp only [t76826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115394_ok]
  decide +kernel
def t76825 : CertTree := (.branch false t115390 [(2,t115391),(5,t115392),(6,t115393)])
theorem t76825_ok : checkTreeNode 11 72 10 [1,8,0,2,3,0,0,4,7,6] [] [] t76825 = true := by
  dsimp only [t76825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115390_ok,t115391_ok,t115392_ok,t115393_ok]
  decide +kernel
def t43742 : CertTree := (.branch false t76838 [(1,t76839),(2,t76840),(5,t76841)])
theorem t43742_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,8,7,4,6] [] [] t43742 = true := by
  dsimp only [t43742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76838_ok,t76839_ok,t76840_ok,t76841_ok]
  decide +kernel
def t43741 : CertTree := (.conflictDup 4 6 7 9)
theorem t43741_ok : checkTreeNode 11 72 9 [1,0,0,2,3,8,0,7,4,6] [] [] t43741 = true := by
  decide +kernel
def t43740 : CertTree := (.conflictDup 2 4 8 10)
theorem t43740_ok : checkTreeNode 11 72 9 [1,0,8,2,3,0,0,7,4,6] [] [] t43740 = true := by
  decide +kernel
def t43739 : CertTree := (.advance 0 2 t76837)
theorem t43739_ok : checkTreeNode 11 72 9 [1,8,0,2,3,0,0,7,4,6] [] [] t43739 = true := by
  dsimp only [t43739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76837_ok]
  decide +kernel
def t43738 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t43738_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,0,7,4,6] [8] [] t43738 = true := by
  decide +kernel
def t43737 : CertTree := (.branch false t76833 [(1,t76834),(2,t76835),(5,t76836)])
theorem t43737_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,7,8,4,6] [] [] t43737 = true := by
  dsimp only [t43737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76833_ok,t76834_ok,t76835_ok,t76836_ok]
  decide +kernel
def t43736 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t43736_ok : checkTreeNode 11 72 9 [1,0,0,2,3,8,7,0,4,6] [] [] t43736 = true := by
  decide +kernel
def t43735 : CertTree := (.conflictDup 2 4 8 10)
theorem t43735_ok : checkTreeNode 11 72 9 [1,0,8,2,3,0,7,0,4,6] [] [] t43735 = true := by
  decide +kernel
def t43734 : CertTree := (.advance 0 2 t76832)
theorem t43734_ok : checkTreeNode 11 72 9 [1,8,0,2,3,0,7,0,4,6] [] [] t43734 = true := by
  dsimp only [t43734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76832_ok]
  decide +kernel
def t43733 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t43733_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,7,0,4,6] [8] [] t43733 = true := by
  decide +kernel
def t43732 : CertTree := (.branch false t76827 [(2,t76828),(5,t76829),(6,t76830),(7,t76831)])
theorem t43732_ok : checkTreeNode 11 72 9 [1,7,0,2,3,0,0,0,4,6] [] [] t43732 = true := by
  dsimp only [t43732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76827_ok,t76828_ok,t76829_ok,t76830_ok,t76831_ok]
  decide +kernel
def t43731 : CertTree := (.dual 9998 [(690,p 0x99062883106962882),(344,p 0x88e62873105962882),(863,p 0xa1082)] [])
theorem t43731_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,8,6,4,7] [] [] t43731 = true := by
  decide +kernel
def t43730 : CertTree := (.conflictDup 4 6 8 10)
theorem t43730_ok : checkTreeNode 11 72 9 [1,0,0,2,3,8,0,6,4,7] [] [] t43730 = true := by
  decide +kernel
def t43729 : CertTree := (.conflictDup 2 4 7 9)
theorem t43729_ok : checkTreeNode 11 72 9 [1,0,8,2,3,0,0,6,4,7] [] [] t43729 = true := by
  decide +kernel
def t43728 : CertTree := (.advance 0 2 t76826)
theorem t43728_ok : checkTreeNode 11 72 9 [1,8,0,2,3,0,0,6,4,7] [] [] t43728 = true := by
  dsimp only [t43728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76826_ok]
  decide +kernel
def t43727 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t43727_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,0,6,4,7] [8] [] t43727 = true := by
  decide +kernel
def t43726 : CertTree := (.dual 10000 [(217,p 0xa9262893106962882),(870,p 0x89062873105962882)] [])
theorem t43726_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,8,4,7,6] [] [] t43726 = true := by
  decide +kernel
def t43725 : CertTree := (.conflictDup 3 6 8 10)
theorem t43725_ok : checkTreeNode 11 72 9 [1,0,0,2,3,8,0,4,7,6] [] [] t43725 = true := by
  decide +kernel
def t43724 : CertTree := (.conflictDup 2 5 8 10)
theorem t43724_ok : checkTreeNode 11 72 9 [1,0,8,2,3,0,0,4,7,6] [] [] t43724 = true := by
  decide +kernel
def t43723 : CertTree := (.advance 0 2 t76825)
theorem t43723_ok : checkTreeNode 11 72 9 [1,8,0,2,3,0,0,4,7,6] [] [] t43723 = true := by
  dsimp only [t43723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76825_ok]
  decide +kernel
def t43722 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t43722_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,0,4,7,6] [8] [] t43722 = true := by
  decide +kernel
def t21327 : CertTree := (.branch false t43738 [(1,t43739),(2,t43740),(5,t43741),(6,t43742)])
theorem t21327_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,0,7,4,6] [] [] t21327 = true := by
  dsimp only [t21327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43738_ok,t43739_ok,t43740_ok,t43741_ok,t43742_ok]
  decide +kernel
def t21326 : CertTree := (.branch false t43733 [(1,t43734),(2,t43735),(5,t43736),(7,t43737)])
theorem t21326_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,7,0,4,6] [] [] t21326 = true := by
  dsimp only [t21326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43733_ok,t43734_ok,t43735_ok,t43736_ok,t43737_ok]
  decide +kernel
def t21325 : CertTree := (.conflictDup 4 6 8 10)
theorem t21325_ok : checkTreeNode 11 72 8 [1,0,0,2,3,7,0,0,4,6] [] [] t21325 = true := by
  decide +kernel
def t21324 : CertTree := (.dual 5000 [(156,p 0x555548314398818c3162882),(469,p 0x5553c7314398818c3162882)] [])
theorem t21324_ok : checkTreeNode 11 72 8 [1,0,7,2,3,0,0,0,4,6] [] [] t21324 = true := by
  decide +kernel
def t21323 : CertTree := (.advance 0 2 t43732)
theorem t21323_ok : checkTreeNode 11 72 8 [1,7,0,2,3,0,0,0,4,6] [] [] t21323 = true := by
  dsimp only [t21323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43732_ok]
  decide +kernel
def t21322 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t21322_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,0,0,4,6] [7] [] t21322 = true := by
  decide +kernel
def t21321 : CertTree := (.branch false t43727 [(1,t43728),(2,t43729),(5,t43730),(6,t43731)])
theorem t21321_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,0,6,4,7] [] [] t21321 = true := by
  dsimp only [t21321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43727_ok,t43728_ok,t43729_ok,t43730_ok,t43731_ok]
  decide +kernel
def t21320 : CertTree := (.dual 9998 [(690,p 0x15294914a40a51ca9062873106962882),(344,p 0x15294914a40a51c88e62873105962882),(863,p 0x294a0a1082)] [])
theorem t21320_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,7,6,4,0] [] [] t21320 = true := by
  decide +kernel
def t21319 : CertTree := (.conflictDup 4 6 7 9)
theorem t21319_ok : checkTreeNode 11 72 8 [1,0,0,2,3,7,0,6,4,0] [] [] t21319 = true := by
  decide +kernel
def t21318 : CertTree := (.dual 10000 [(385,p 0x15294914a4154c731439881cc3162882),(1153,p 0xa94a48a5209a2318a18c4122082),(385,p 0x294a1e318c),(4615,p 0x5294)] [])
theorem t21318_ok : checkTreeNode 11 72 8 [1,0,7,2,3,0,0,6,4,0] [] [] t21318 = true := by
  decide +kernel
def t21317 : CertTree := (.dual 10000 [(282,p 0x15294914a4154c8314418834618830c2),(565,p 0x15294914a4154c831441882c518828c2),(170,p 0x15294914a4133c631431882c518828c2),(6102,p 0x5294)] [])
theorem t21317_ok : checkTreeNode 11 72 8 [1,7,0,2,3,0,0,6,4,0] [] [] t21317 = true := by
  decide +kernel
def t21316 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873106962882),(2,p 0x2a529229482a88e62863105922082),(2,p 0x15294914a40f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t21316_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,0,6,4,0] [7] [] t21316 = true := by
  decide +kernel
def t21315 : CertTree := (.branch false t43722 [(1,t43723),(2,t43724),(5,t43725),(6,t43726)])
theorem t21315_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,0,4,7,6] [] [] t21315 = true := by
  dsimp only [t21315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43722_ok,t43723_ok,t43724_ok,t43725_ok,t43726_ok]
  decide +kernel
def t21314 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c89062883105962882),(556,p 0x1325280a1082)] [])
theorem t21314_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,7,4,0,6] [] [] t21314 = true := by
  decide +kernel
def t21313 : CertTree := (.dual 9998 [(833,p 0xa94941524e610728839069a3082),(834,p 0x52521ce70a1082)] [])
theorem t21313_ok : checkTreeNode 11 72 8 [1,0,0,2,3,7,0,4,0,6] [] [] t21313 = true := by
  decide +kernel
def t21312 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t21312_ok : checkTreeNode 11 72 8 [1,0,7,2,3,0,0,4,0,6] [] [] t21312 = true := by
  decide +kernel
def t21311 : CertTree := (.dual 50 [(1,p 0xa949415549314498834518828c2),(4,p 0xa949415448314398834518828c2),(16,p 0x4a52)] [])
theorem t21311_ok : checkTreeNode 11 72 8 [1,7,0,2,3,0,0,4,0,6] [] [] t21311 = true := by
  decide +kernel
def t21310 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t21310_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,0,4,0,6] [7] [] t21310 = true := by
  decide +kernel
def t7898 : CertTree := (.branch false t21322 [(1,t21323),(2,t21324),(5,t21325),(6,t21326),(7,t21327)])
theorem t7898_ok : checkTreeNode 11 72 7 [1,0,0,2,3,0,0,0,4,6] [] [] t7898 = true := by
  dsimp only [t7898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21322_ok,t21323_ok,t21324_ok,t21325_ok,t21326_ok,t21327_ok]
  decide +kernel
def t7897 : CertTree := (.branch false t21316 [(1,t21317),(2,t21318),(5,t21319),(6,t21320),(9,t21321)])
theorem t7897_ok : checkTreeNode 11 72 7 [1,0,0,2,3,0,0,6,4,0] [] [] t7897 = true := by
  dsimp only [t7897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21316_ok,t21317_ok,t21318_ok,t21319_ok,t21320_ok,t21321_ok]
  decide +kernel
def t7896 : CertTree := (.dual 9998 [(690,p 0x2a529254a41c99062883106962882),(344,p 0x2a529254a41c88e62873105962882),(690,p 0x529421080a1082),(173,p 0x294a0a1082)] [])
theorem t7896_ok : checkTreeNode 11 72 7 [1,0,0,2,3,0,6,0,4,0] [] [] t7896 = true := by
  decide +kernel
def t7895 : CertTree := (.dual 9996 [(789,p 0x2a529255524e612728839069a3082),(527,p 0x2a52924c739c38a1082),(526,p 0x1529490a1082)] [])
theorem t7895_ok : checkTreeNode 11 72 7 [1,0,0,2,3,6,0,0,4,0] [] [] t7895 = true := by
  decide +kernel
def t7894 : CertTree := (.dual 5000 [(156,p 0x2a5292555548314398818c3162882),(469,p 0x2a52925553c7314398818c3162882),(2344,p 0x5294)] [])
theorem t7894_ok : checkTreeNode 11 72 7 [1,0,6,2,3,0,0,0,4,0] [] [] t7894 = true := by
  decide +kernel
def t7893 : CertTree := (.dual 10000 [(725,p 0x2a52925554c8314418834518828c2),(145,p 0x2a5292555447314398834518828c2),(144,p 0x2a52925533c731439882c518828c2),(1015,p 0xa5284210),(5072,p 0x5294)] [])
theorem t7893_ok : checkTreeNode 11 72 7 [1,6,0,2,3,0,0,0,4,0] [] [] t7893 = true := by
  decide +kernel
def t7892 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873106962882),(2,p 0x54a524aaa88e62863105922082),(2,p 0x2a529254f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t7892_ok : checkTreeNode 11 72 7 [1,0,0,2,3,0,0,0,4,0] [6] [] t7892 = true := by
  decide +kernel
def t7891 : CertTree := (.branch false t21310 [(1,t21311),(2,t21312),(5,t21313),(6,t21314),(8,t21315)])
theorem t7891_ok : checkTreeNode 11 72 7 [1,0,0,2,3,0,0,4,0,6] [] [] t7891 = true := by
  dsimp only [t7891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21310_ok,t21311_ok,t21312_ok,t21313_ok,t21314_ok,t21315_ok]
  decide +kernel
def t7890 : CertTree := (.dual 20 [(1,p 0x2a529229482a99062883106962882),(1,p 0x2a529229482a89062873106962882),(2,p 0x294a0a1082)] [])
theorem t7890_ok : checkTreeNode 11 72 7 [1,0,0,2,3,0,0,4,6,0] [] [] t7890 = true := by
  decide +kernel
def t7889 : CertTree := (.dual 9998 [(816,p 0x2aa94940a49c99062883106962882),(102,p 0x2aa94940a49c88e62873105962882),(102,p 0x1554a4a068c62863105962882),(1837,p 0x5494a41084),(1429,p 0x2a4a52)] [])
theorem t7889_ok : checkTreeNode 11 72 7 [1,0,0,2,3,0,6,4,0,0] [] [] t7889 = true := by
  decide +kernel
def t7888 : CertTree := (.dual 9998 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x5494a438a1082)] [])
theorem t7888_ok : checkTreeNode 11 72 7 [1,0,0,2,3,6,0,4,0,0] [] [] t7888 = true := by
  decide +kernel
def t7887 : CertTree := (.dual 9998 [(816,p 0x2aa9494154c8314418818c3162882),(102,p 0x1554a4a0aa2398a1cc4162882),(102,p 0x1554a4a089a318a18c4162882),(1837,p 0x5494a41084),(1429,p 0x2a4a52)] [])
theorem t7887_ok : checkTreeNode 11 72 7 [1,0,6,2,3,0,0,4,0,0] [] [] t7887 = true := by
  decide +kernel
def t7886 : CertTree := (.dual 9998 [(816,p 0x2aa9494154c8314418834518828c2),(102,p 0x2aa94941544731439882c518828c2),(102,p 0x2aa94941134631431882c518828c2),(3266,p 0x2a4a52)] [])
theorem t7886_ok : checkTreeNode 11 72 7 [1,6,0,2,3,0,0,4,0,0] [] [] t7886 = true := by
  decide +kernel
def t7885 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873106962882),(2,p 0x55529282a88e62863105922082),(2,p 0x2aa94940f3c631438e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t7885_ok : checkTreeNode 11 72 7 [1,0,0,2,3,0,0,4,0,0] [6] [] t7885 = true := by
  decide +kernel
def t2266 : CertTree := (.branch false t7892 [(1,t7893),(2,t7894),(5,t7895),(6,t7896),(7,t7897),(9,t7898)])
theorem t2266_ok : checkTreeNode 11 72 6 [1,0,0,2,3,0,0,0,4,0] [] [] t2266 = true := by
  dsimp only [t2266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7892_ok,t7893_ok,t7894_ok,t7895_ok,t7896_ok,t7897_ok,t7898_ok]
  decide +kernel
def t2265 : CertTree := (.branch false t7885 [(1,t7886),(2,t7887),(5,t7888),(6,t7889),(8,t7890),(9,t7891)])
theorem t2265_ok : checkTreeNode 11 72 6 [1,0,0,2,3,0,0,4,0,0] [] [] t2265 = true := by
  dsimp only [t2265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7885_ok,t7886_ok,t7887_ok,t7888_ok,t7889_ok,t7890_ok,t7891_ok]
  decide +kernel
def t465 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc4472906962882),(2,p 0xaaaaaa41cc3c62905922082),(2,p 0xaaaa9e39cc34529038e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t465_ok : checkTreeNode 11 72 5 [1,0,0,2,0,3,0,0,0,0] [4] [] t465 = true := by
  decide +kernel
def t463 : CertTree := (.advance 3 5 t2266)
theorem t463_ok : checkTreeNode 11 72 5 [1,0,0,2,3,0,0,0,4,0] [] [] t463 = true := by
  dsimp only [t463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2266_ok]
  decide +kernel
def t462 : CertTree := (.advance 3 5 t2265)
theorem t462_ok : checkTreeNode 11 72 5 [1,0,0,2,3,0,0,4,0,0] [] [] t462 = true := by
  dsimp only [t462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2265_ok]
  decide +kernel
end Pure11L72
