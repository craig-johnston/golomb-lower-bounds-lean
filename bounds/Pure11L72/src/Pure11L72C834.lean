import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227618 : CertTree := (.conflictDup 2 4 7 9)
theorem t227618_ok : checkTreeNode 11 72 16 [3,1,13,8,10,2,7,15,6,5] [] [] t227618 = true := by
  decide +kernel
def t227617 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227617_ok : checkTreeNode 11 72 16 [3,1,13,8,10,2,7,0,6,5] [15] [] t227617 = true := by
  decide +kernel
def t224167 : CertTree := (.branch false t227617 [(7,t227618)])
theorem t224167_ok : checkTreeNode 11 72 15 [3,1,13,8,10,2,7,0,6,5] [] [] t224167 = true := by
  dsimp only [t224167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227617_ok,t227618_ok]
  decide +kernel
def t216081 : CertTree := (.conflictDup 3 6 7 10)
theorem t216081_ok : checkTreeNode 11 72 14 [3,1,0,13,8,2,7,12,6,5] [] [] t216081 = true := by
  decide +kernel
def t216080 : CertTree := (.conflictDup 0 3 4 7)
theorem t216080_ok : checkTreeNode 11 72 14 [3,1,13,0,8,2,7,12,6,5] [] [] t216080 = true := by
  decide +kernel
def t216079 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t216079_ok : checkTreeNode 11 72 14 [3,1,0,0,8,2,7,12,6,5] [13] [] t216079 = true := by
  decide +kernel
def t216078 : CertTree := (.conflictDup 3 5 6 8)
theorem t216078_ok : checkTreeNode 11 72 14 [3,1,0,12,8,2,7,13,6,5] [] [] t216078 = true := by
  decide +kernel
def t216077 : CertTree := (.conflictDup 0 3 4 7)
theorem t216077_ok : checkTreeNode 11 72 14 [3,1,13,12,8,2,7,0,6,5] [] [] t216077 = true := by
  decide +kernel
def t216076 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216076_ok : checkTreeNode 11 72 14 [3,1,0,12,8,2,7,0,6,5] [13] [] t216076 = true := by
  decide +kernel
def t216075 : CertTree := (.conflictDup 4 7 7 9)
theorem t216075_ok : checkTreeNode 11 72 14 [3,1,0,8,10,2,7,13,6,5] [] [] t216075 = true := by
  decide +kernel
def t216074 : CertTree := (.advance 1 3 t224167)
theorem t216074_ok : checkTreeNode 11 72 14 [3,1,13,8,10,2,7,0,6,5] [] [] t216074 = true := by
  dsimp only [t216074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224167_ok]
  decide +kernel
def t216073 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216073_ok : checkTreeNode 11 72 14 [3,1,0,8,10,2,7,0,6,5] [13] [] t216073 = true := by
  decide +kernel
def t216072 : CertTree := (.conflictDup 3 5 6 8)
theorem t216072_ok : checkTreeNode 11 72 14 [3,1,0,13,7,2,8,12,6,5] [] [] t216072 = true := by
  decide +kernel
def t216071 : CertTree := (.conflictDup 0 3 4 7)
theorem t216071_ok : checkTreeNode 11 72 14 [3,1,13,0,7,2,8,12,6,5] [] [] t216071 = true := by
  decide +kernel
def t216070 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t216070_ok : checkTreeNode 11 72 14 [3,1,0,0,7,2,8,12,6,5] [13] [] t216070 = true := by
  decide +kernel
def t216069 : CertTree := (.conflictDup 3 5 7 9)
theorem t216069_ok : checkTreeNode 11 72 14 [3,1,0,12,7,2,8,13,6,5] [] [] t216069 = true := by
  decide +kernel
def t216068 : CertTree := (.conflictDup 0 3 4 7)
theorem t216068_ok : checkTreeNode 11 72 14 [3,1,13,12,7,2,8,0,6,5] [] [] t216068 = true := by
  decide +kernel
def t216067 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216067_ok : checkTreeNode 11 72 14 [3,1,0,12,7,2,8,0,6,5] [13] [] t216067 = true := by
  decide +kernel
def t216066 : CertTree := (.conflictDup 4 7 7 9)
theorem t216066_ok : checkTreeNode 11 72 14 [3,1,0,8,7,2,10,13,6,5] [] [] t216066 = true := by
  decide +kernel
def t216065 : CertTree := (.conflictDup 0 3 3 6)
theorem t216065_ok : checkTreeNode 11 72 14 [3,1,13,8,7,2,10,0,6,5] [] [] t216065 = true := by
  decide +kernel
def t216064 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216064_ok : checkTreeNode 11 72 14 [3,1,0,8,7,2,10,0,6,5] [13] [] t216064 = true := by
  decide +kernel
def t199562 : CertTree := (.conflictDup 3 6 6 8)
theorem t199562_ok : checkTreeNode 11 72 13 [3,1,0,9,8,2,12,7,6,5] [] [] t199562 = true := by
  decide +kernel
def t199561 : CertTree := (.conflictDup 1 3 7 9)
theorem t199561_ok : checkTreeNode 11 72 13 [3,1,12,9,8,2,0,7,6,5] [] [] t199561 = true := by
  decide +kernel
def t199560 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199560_ok : checkTreeNode 11 72 13 [3,1,0,9,8,2,0,7,6,5] [12] [] t199560 = true := by
  decide +kernel
def t199559 : CertTree := (.branch false t216079 [(2,t216080),(3,t216081)])
theorem t199559_ok : checkTreeNode 11 72 13 [3,1,0,0,8,2,7,12,6,5] [] [] t199559 = true := by
  dsimp only [t199559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216079_ok,t216080_ok,t216081_ok]
  decide +kernel
def t199558 : CertTree := (.branch false t216076 [(2,t216077),(7,t216078)])
theorem t199558_ok : checkTreeNode 11 72 13 [3,1,0,12,8,2,7,0,6,5] [] [] t199558 = true := by
  dsimp only [t199558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216076_ok,t216077_ok,t216078_ok]
  decide +kernel
def t199557 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t199557_ok : checkTreeNode 11 72 13 [3,1,12,0,8,2,7,0,6,5] [] [] t199557 = true := by
  decide +kernel
def t199556 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t199556_ok : checkTreeNode 11 72 13 [3,1,0,0,8,2,7,0,6,5] [12] [] t199556 = true := by
  decide +kernel
def t199555 : CertTree := (.conflictDup 4 7 7 10)
theorem t199555_ok : checkTreeNode 11 72 13 [3,1,0,8,12,2,7,10,6,5] [] [] t199555 = true := by
  decide +kernel
def t199554 : CertTree := (.conflictDup 1 4 7 10)
theorem t199554_ok : checkTreeNode 11 72 13 [3,1,12,8,0,2,7,10,6,5] [] [] t199554 = true := by
  decide +kernel
def t199553 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199553_ok : checkTreeNode 11 72 13 [3,1,0,8,0,2,7,10,6,5] [12] [] t199553 = true := by
  decide +kernel
def t199552 : CertTree := (.branch false t216073 [(2,t216074),(7,t216075)])
theorem t199552_ok : checkTreeNode 11 72 13 [3,1,0,8,10,2,7,0,6,5] [] [] t199552 = true := by
  dsimp only [t199552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216073_ok,t216074_ok,t216075_ok]
  decide +kernel
def t199551 : CertTree := (.branch false t216070 [(2,t216071),(3,t216072)])
theorem t199551_ok : checkTreeNode 11 72 13 [3,1,0,0,7,2,8,12,6,5] [] [] t199551 = true := by
  dsimp only [t199551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216070_ok,t216071_ok,t216072_ok]
  decide +kernel
def t199550 : CertTree := (.branch false t216067 [(2,t216068),(7,t216069)])
theorem t199550_ok : checkTreeNode 11 72 13 [3,1,0,12,7,2,8,0,6,5] [] [] t199550 = true := by
  dsimp only [t199550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216067_ok,t216068_ok,t216069_ok]
  decide +kernel
def t199549 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t199549_ok : checkTreeNode 11 72 13 [3,1,12,0,7,2,8,0,6,5] [] [] t199549 = true := by
  decide +kernel
def t199548 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t199548_ok : checkTreeNode 11 72 13 [3,1,0,0,7,2,8,0,6,5] [12] [] t199548 = true := by
  decide +kernel
def t199547 : CertTree := (.conflictDup 4 7 7 10)
theorem t199547_ok : checkTreeNode 11 72 13 [3,1,0,8,7,2,12,10,6,5] [] [] t199547 = true := by
  decide +kernel
def t199546 : CertTree := (.conflictDup 1 4 7 10)
theorem t199546_ok : checkTreeNode 11 72 13 [3,1,12,8,7,2,0,10,6,5] [] [] t199546 = true := by
  decide +kernel
def t199545 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199545_ok : checkTreeNode 11 72 13 [3,1,0,8,7,2,0,10,6,5] [12] [] t199545 = true := by
  decide +kernel
def t199544 : CertTree := (.branch false t216064 [(2,t216065),(7,t216066)])
theorem t199544_ok : checkTreeNode 11 72 13 [3,1,0,8,7,2,10,0,6,5] [] [] t199544 = true := by
  dsimp only [t199544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216064_ok,t216065_ok,t216066_ok]
  decide +kernel
def t199543 : CertTree := (.conflictDup 3 5 5 8)
theorem t199543_ok : checkTreeNode 11 72 13 [3,1,0,7,12,2,8,9,6,5] [] [] t199543 = true := by
  decide +kernel
def t199542 : CertTree := (.conflictDup 1 4 7 10)
theorem t199542_ok : checkTreeNode 11 72 13 [3,1,12,7,0,2,8,9,6,5] [] [] t199542 = true := by
  decide +kernel
def t199541 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199541_ok : checkTreeNode 11 72 13 [3,1,0,7,0,2,8,9,6,5] [12] [] t199541 = true := by
  decide +kernel
def t172321 : CertTree := (.branch false t199560 [(2,t199561),(6,t199562)])
theorem t172321_ok : checkTreeNode 11 72 12 [3,1,0,9,8,2,0,7,6,5] [] [] t172321 = true := by
  dsimp only [t172321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199560_ok,t199561_ok,t199562_ok]
  decide +kernel
def t172320 : CertTree := (.branch false t199556 [(2,t199557),(3,t199558),(7,t199559)])
theorem t172320_ok : checkTreeNode 11 72 12 [3,1,0,0,8,2,7,0,6,5] [] [] t172320 = true := by
  dsimp only [t172320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199556_ok,t199557_ok,t199558_ok,t199559_ok]
  decide +kernel
def t172319 : CertTree := (.branch false t199553 [(2,t199554),(4,t199555)])
theorem t172319_ok : checkTreeNode 11 72 12 [3,1,0,8,0,2,7,10,6,5] [] [] t172319 = true := by
  dsimp only [t172319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199553_ok,t199554_ok,t199555_ok]
  decide +kernel
def t172318 : CertTree := (.advance 4 6 t199552)
theorem t172318_ok : checkTreeNode 11 72 12 [3,1,0,8,10,2,7,0,6,5] [] [] t172318 = true := by
  dsimp only [t172318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199552_ok]
  decide +kernel
def t172317 : CertTree := (.branch false t199548 [(2,t199549),(3,t199550),(7,t199551)])
theorem t172317_ok : checkTreeNode 11 72 12 [3,1,0,0,7,2,8,0,6,5] [] [] t172317 = true := by
  dsimp only [t172317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199548_ok,t199549_ok,t199550_ok,t199551_ok]
  decide +kernel
def t172316 : CertTree := (.branch false t199545 [(2,t199546),(6,t199547)])
theorem t172316_ok : checkTreeNode 11 72 12 [3,1,0,8,7,2,0,10,6,5] [] [] t172316 = true := by
  dsimp only [t172316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199545_ok,t199546_ok,t199547_ok]
  decide +kernel
def t172315 : CertTree := (.advance 5 7 t199544)
theorem t172315_ok : checkTreeNode 11 72 12 [3,1,0,8,7,2,10,0,6,5] [] [] t172315 = true := by
  dsimp only [t172315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199544_ok]
  decide +kernel
def t172314 : CertTree := (.branch false t199541 [(2,t199542),(4,t199543)])
theorem t172314_ok : checkTreeNode 11 72 12 [3,1,0,7,0,2,8,9,6,5] [] [] t172314 = true := by
  dsimp only [t172314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199541_ok,t199542_ok,t199543_ok]
  decide +kernel
def t172313 : CertTree := (.conflictDup 5 7 7 9)
theorem t172313_ok : checkTreeNode 11 72 12 [3,1,0,9,8,2,11,6,7,5] [] [] t172313 = true := by
  decide +kernel
def t172312 : CertTree := (.conflictDup 1 3 8 10)
theorem t172312_ok : checkTreeNode 11 72 12 [3,1,11,9,8,2,0,6,7,5] [] [] t172312 = true := by
  decide +kernel
def t172311 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t172311_ok : checkTreeNode 11 72 12 [3,1,0,9,8,2,0,6,7,5] [11] [] t172311 = true := by
  decide +kernel
def t137305 : CertTree := (.conflictDup 5 7 8 10)
theorem t137305_ok : checkTreeNode 11 72 11 [4,1,6,0,0,2,10,8,9,3] [] [] t137305 = true := by
  decide +kernel
def t137304 : CertTree := (.conflictDup 4 6 8 10)
theorem t137304_ok : checkTreeNode 11 72 11 [4,1,6,0,10,2,0,8,9,3] [] [] t137304 = true := by
  decide +kernel
def t137303 : CertTree := (.conflictDup 1 4 7 9)
theorem t137303_ok : checkTreeNode 11 72 11 [4,1,6,10,0,2,0,8,9,3] [] [] t137303 = true := by
  decide +kernel
def t137302 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t137302_ok : checkTreeNode 11 72 11 [4,1,6,0,0,2,0,8,9,3] [10] [] t137302 = true := by
  decide +kernel
def t137201 : CertTree := (.advance 8 10 t172321)
theorem t137201_ok : checkTreeNode 11 72 11 [3,1,0,9,8,2,0,7,6,5] [] [] t137201 = true := by
  dsimp only [t137201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172321_ok]
  decide +kernel
def t137200 : CertTree := (.advance 8 10 t172320)
theorem t137200_ok : checkTreeNode 11 72 11 [3,1,0,0,8,2,7,0,6,5] [] [] t137200 = true := by
  dsimp only [t137200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172320_ok]
  decide +kernel
def t137199 : CertTree := (.advance 8 10 t172319)
theorem t137199_ok : checkTreeNode 11 72 11 [3,1,0,8,0,2,7,10,6,5] [] [] t137199 = true := by
  dsimp only [t137199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172319_ok]
  decide +kernel
def t137198 : CertTree := (.advance 8 10 t172318)
theorem t137198_ok : checkTreeNode 11 72 11 [3,1,0,8,10,2,7,0,6,5] [] [] t137198 = true := by
  dsimp only [t137198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172318_ok]
  decide +kernel
def t137197 : CertTree := (.conflictDup 1 3 8 10)
theorem t137197_ok : checkTreeNode 11 72 11 [3,1,10,8,0,2,7,0,6,5] [] [] t137197 = true := by
  decide +kernel
def t137196 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137196_ok : checkTreeNode 11 72 11 [3,1,0,8,0,2,7,0,6,5] [10] [] t137196 = true := by
  decide +kernel
def t137195 : CertTree := (.conflictDup 4 7 7 10)
theorem t137195_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,10,8,6,5] [] [] t137195 = true := by
  decide +kernel
def t137194 : CertTree := (.conflictDup 3 6 7 10)
theorem t137194_ok : checkTreeNode 11 72 11 [3,1,0,10,7,2,0,8,6,5] [] [] t137194 = true := by
  decide +kernel
def t137193 : CertTree := (.conflictDup 1 3 8 10)
theorem t137193_ok : checkTreeNode 11 72 11 [3,1,10,0,7,2,0,8,6,5] [] [] t137193 = true := by
  decide +kernel
def t137192 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137192_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,0,8,6,5] [10] [] t137192 = true := by
  decide +kernel
def t137191 : CertTree := (.advance 8 10 t172317)
theorem t137191_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,8,0,6,5] [] [] t137191 = true := by
  dsimp only [t137191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172317_ok]
  decide +kernel
def t137190 : CertTree := (.advance 8 10 t172316)
theorem t137190_ok : checkTreeNode 11 72 11 [3,1,0,8,7,2,0,10,6,5] [] [] t137190 = true := by
  dsimp only [t137190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172316_ok]
  decide +kernel
def t137189 : CertTree := (.advance 8 10 t172315)
theorem t137189_ok : checkTreeNode 11 72 11 [3,1,0,8,7,2,10,0,6,5] [] [] t137189 = true := by
  dsimp only [t137189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172315_ok]
  decide +kernel
def t137188 : CertTree := (.conflictDup 1 3 8 10)
theorem t137188_ok : checkTreeNode 11 72 11 [3,1,10,8,7,2,0,0,6,5] [] [] t137188 = true := by
  decide +kernel
def t137187 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137187_ok : checkTreeNode 11 72 11 [3,1,0,8,7,2,0,0,6,5] [10] [] t137187 = true := by
  decide +kernel
def t137186 : CertTree := (.advance 8 10 t172314)
theorem t137186_ok : checkTreeNode 11 72 11 [3,1,0,7,0,2,8,9,6,5] [] [] t137186 = true := by
  dsimp only [t137186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172314_ok]
  decide +kernel
def t137185 : CertTree := (.branch false t172311 [(2,t172312),(6,t172313)])
theorem t137185_ok : checkTreeNode 11 72 11 [3,1,0,9,8,2,0,6,7,5] [] [] t137185 = true := by
  dsimp only [t137185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172311_ok,t172312_ok,t172313_ok]
  decide +kernel
def t137184 : CertTree := (.conflictDup 5 7 8 10)
theorem t137184_ok : checkTreeNode 11 72 11 [3,1,0,8,9,2,10,6,7,5] [] [] t137184 = true := by
  decide +kernel
def t137183 : CertTree := (.conflictDup 2 4 7 10)
theorem t137183_ok : checkTreeNode 11 72 11 [3,1,10,8,9,2,0,6,7,5] [] [] t137183 = true := by
  decide +kernel
def t137182 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137182_ok : checkTreeNode 11 72 11 [3,1,0,8,9,2,0,6,7,5] [10] [] t137182 = true := by
  decide +kernel
def t137181 : CertTree := (.conflictDup 5 8 8 10)
theorem t137181_ok : checkTreeNode 11 72 11 [3,1,0,8,0,2,7,6,10,5] [] [] t137181 = true := by
  decide +kernel
def t137180 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t137180_ok : checkTreeNode 11 72 11 [3,1,0,8,10,2,7,6,0,5] [] [] t137180 = true := by
  decide +kernel
def t137179 : CertTree := (.dual 8 [(1,p 0x1529281e3148),(1,p 0x1529281a2948)] [])
theorem t137179_ok : checkTreeNode 11 72 11 [3,1,10,8,0,2,7,6,0,5] [] [] t137179 = true := by
  decide +kernel
def t137178 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t137178_ok : checkTreeNode 11 72 11 [3,1,0,8,0,2,7,6,0,5] [10] [] t137178 = true := by
  decide +kernel
def t137177 : CertTree := (.conflictDup 4 7 7 10)
theorem t137177_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,10,6,8,5] [] [] t137177 = true := by
  decide +kernel
def t137176 : CertTree := (.conflictDup 3 6 7 10)
theorem t137176_ok : checkTreeNode 11 72 11 [3,1,0,10,7,2,0,6,8,5] [] [] t137176 = true := by
  decide +kernel
def t137175 : CertTree := (.conflictDup 0 3 7 9)
theorem t137175_ok : checkTreeNode 11 72 11 [3,1,10,0,7,2,0,6,8,5] [] [] t137175 = true := by
  decide +kernel
def t137174 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137174_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,0,6,8,5] [10] [] t137174 = true := by
  decide +kernel
def t137173 : CertTree := (.conflictDup 3 5 8 10)
theorem t137173_ok : checkTreeNode 11 72 11 [3,1,0,8,7,2,0,6,10,5] [] [] t137173 = true := by
  decide +kernel
def t137172 : CertTree := (.dual 12 [(1,p 0x15292814938a498524a34618830c2)] [])
theorem t137172_ok : checkTreeNode 11 72 11 [3,1,0,8,7,2,10,6,0,5] [] [] t137172 = true := by
  decide +kernel
def t137171 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t137171_ok : checkTreeNode 11 72 11 [3,1,10,8,7,2,0,6,0,5] [] [] t137171 = true := by
  decide +kernel
def t137170 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t137170_ok : checkTreeNode 11 72 11 [3,1,0,8,7,2,0,6,0,5] [10] [] t137170 = true := by
  decide +kernel
def t137169 : CertTree := (.conflictDup 3 6 7 10)
theorem t137169_ok : checkTreeNode 11 72 11 [3,1,0,7,10,2,9,6,8,5] [] [] t137169 = true := by
  decide +kernel
def t137168 : CertTree := (.conflictDup 0 3 7 9)
theorem t137168_ok : checkTreeNode 11 72 11 [3,1,10,7,0,2,9,6,8,5] [] [] t137168 = true := by
  decide +kernel
def t137167 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t137167_ok : checkTreeNode 11 72 11 [3,1,0,7,0,2,9,6,8,5] [10] [] t137167 = true := by
  decide +kernel
def t137166 : CertTree := (.conflictDup 3 5 6 8)
theorem t137166_ok : checkTreeNode 11 72 11 [3,1,0,7,9,2,10,6,8,5] [] [] t137166 = true := by
  decide +kernel
def t137165 : CertTree := (.conflictDup 0 3 7 9)
theorem t137165_ok : checkTreeNode 11 72 11 [3,1,10,7,9,2,0,6,8,5] [] [] t137165 = true := by
  decide +kernel
def t137164 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137164_ok : checkTreeNode 11 72 11 [3,1,0,7,9,2,0,6,8,5] [10] [] t137164 = true := by
  decide +kernel
def t137163 : CertTree := (.dual 10000 [(3333,p 0x6922106),(3334,p 0x162108)] [])
theorem t137163_ok : checkTreeNode 11 72 11 [3,1,7,0,0,2,10,6,9,5] [] [] t137163 = true := by
  decide +kernel
def t137162 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t137162_ok : checkTreeNode 11 72 11 [3,1,7,0,10,2,0,6,9,5] [] [] t137162 = true := by
  decide +kernel
def t137161 : CertTree := (.dual 3 [(1,p 0x111ce61a2948)] [])
theorem t137161_ok : checkTreeNode 11 72 11 [3,1,7,10,0,2,0,6,9,5] [] [] t137161 = true := by
  decide +kernel
def t137160 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t137160_ok : checkTreeNode 11 72 11 [3,1,7,0,0,2,0,6,9,5] [10] [] t137160 = true := by
  decide +kernel
def t98463 : CertTree := (.branch false t137302 [(3,t137303),(4,t137304),(6,t137305)])
theorem t98463_ok : checkTreeNode 11 72 10 [4,1,6,0,0,2,0,8,9,3] [] [] t98463 = true := by
  dsimp only [t98463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137302_ok,t137303_ok,t137304_ok,t137305_ok]
  decide +kernel
def t98462 : CertTree := (.conflictDup 0 3 5 7)
theorem t98462_ok : checkTreeNode 11 72 10 [4,1,6,0,0,2,9,8,0,3] [] [] t98462 = true := by
  decide +kernel
def t98461 : CertTree := (.conflictDup 0 3 4 6)
theorem t98461_ok : checkTreeNode 11 72 10 [4,1,6,0,9,2,0,8,0,3] [] [] t98461 = true := by
  decide +kernel
def t98460 : CertTree := (.dual 2 [(1,p 0x52523c7398314a)] [])
theorem t98460_ok : checkTreeNode 11 72 10 [4,1,6,9,0,2,0,8,0,3] [] [] t98460 = true := by
  decide +kernel
def t98459 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t98459_ok : checkTreeNode 11 72 10 [4,1,6,0,0,2,0,8,0,3] [9] [] t98459 = true := by
  decide +kernel
def t98312 : CertTree := (.conflictDup 5 7 8 10)
theorem t98312_ok : checkTreeNode 11 72 10 [3,1,0,0,8,2,9,7,6,5] [] [] t98312 = true := by
  decide +kernel
def t98311 : CertTree := (.advance 4 6 t137201)
theorem t98311_ok : checkTreeNode 11 72 10 [3,1,0,9,8,2,0,7,6,5] [] [] t98311 = true := by
  dsimp only [t98311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137201_ok]
  decide +kernel
def t98310 : CertTree := (.conflictDup 0 3 7 9)
theorem t98310_ok : checkTreeNode 11 72 10 [3,1,9,0,8,2,0,7,6,5] [] [] t98310 = true := by
  decide +kernel
def t98309 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t98309_ok : checkTreeNode 11 72 10 [3,1,0,0,8,2,0,7,6,5] [9] [] t98309 = true := by
  decide +kernel
def t98308 : CertTree := (.conflictDup 5 7 8 10)
theorem t98308_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,9,7,6,5] [] [] t98308 = true := by
  decide +kernel
def t98307 : CertTree := (.conflictDup 4 6 8 10)
theorem t98307_ok : checkTreeNode 11 72 10 [3,1,0,8,9,2,0,7,6,5] [] [] t98307 = true := by
  decide +kernel
def t98306 : CertTree := (.conflictDup 1 4 7 10)
theorem t98306_ok : checkTreeNode 11 72 10 [3,1,9,8,0,2,0,7,6,5] [] [] t98306 = true := by
  decide +kernel
def t98305 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98305_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,0,7,6,5] [9] [] t98305 = true := by
  decide +kernel
def t98304 : CertTree := (.advance 4 6 t137200)
theorem t98304_ok : checkTreeNode 11 72 10 [3,1,0,0,8,2,7,0,6,5] [] [] t98304 = true := by
  dsimp only [t98304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137200_ok]
  decide +kernel
def t98303 : CertTree := (.branch false t137196 [(2,t137197),(4,t137198),(7,t137199)])
theorem t98303_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,7,0,6,5] [] [] t98303 = true := by
  dsimp only [t98303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137196_ok,t137197_ok,t137198_ok,t137199_ok]
  decide +kernel
def t98302 : CertTree := (.branch false t137192 [(2,t137193),(3,t137194),(6,t137195)])
theorem t98302_ok : checkTreeNode 11 72 10 [3,1,0,0,7,2,0,8,6,5] [] [] t98302 = true := by
  dsimp only [t98302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137192_ok,t137193_ok,t137194_ok,t137195_ok]
  decide +kernel
def t98301 : CertTree := (.advance 5 7 t137191)
theorem t98301_ok : checkTreeNode 11 72 10 [3,1,0,0,7,2,8,0,6,5] [] [] t98301 = true := by
  dsimp only [t98301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137191_ok]
  decide +kernel
def t98300 : CertTree := (.branch false t137187 [(2,t137188),(6,t137189),(7,t137190)])
theorem t98300_ok : checkTreeNode 11 72 10 [3,1,0,8,7,2,0,0,6,5] [] [] t98300 = true := by
  dsimp only [t98300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137187_ok,t137188_ok,t137189_ok,t137190_ok]
  decide +kernel
def t98299 : CertTree := (.conflictDup 5 7 8 10)
theorem t98299_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,9,8,6,5] [] [] t98299 = true := by
  decide +kernel
def t98298 : CertTree := (.conflictDup 4 6 8 10)
theorem t98298_ok : checkTreeNode 11 72 10 [3,1,0,7,9,2,0,8,6,5] [] [] t98298 = true := by
  decide +kernel
def t98297 : CertTree := (.dual 4 [(2,p 0x3c7398314a)] [])
theorem t98297_ok : checkTreeNode 11 72 10 [3,1,9,7,0,2,0,8,6,5] [] [] t98297 = true := by
  decide +kernel
def t98296 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98296_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,0,8,6,5] [9] [] t98296 = true := by
  decide +kernel
def t98295 : CertTree := (.advance 5 7 t137186)
theorem t98295_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,8,9,6,5] [] [] t98295 = true := by
  dsimp only [t98295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137186_ok]
  decide +kernel
def t98294 : CertTree := (.conflictDup 4 6 8 10)
theorem t98294_ok : checkTreeNode 11 72 10 [3,1,0,7,9,2,8,0,6,5] [] [] t98294 = true := by
  decide +kernel
def t98293 : CertTree := (.conflictDup 1 3 5 7)
theorem t98293_ok : checkTreeNode 11 72 10 [3,1,9,7,0,2,8,0,6,5] [] [] t98293 = true := by
  decide +kernel
def t98292 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t98292_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,8,0,6,5] [9] [] t98292 = true := by
  decide +kernel
def t98291 : CertTree := (.conflictDup 3 5 7 9)
theorem t98291_ok : checkTreeNode 11 72 10 [3,1,0,7,8,2,0,9,6,5] [] [] t98291 = true := by
  decide +kernel
def t98290 : CertTree := (.conflictDup 5 7 8 10)
theorem t98290_ok : checkTreeNode 11 72 10 [3,1,0,7,8,2,9,0,6,5] [] [] t98290 = true := by
  decide +kernel
def t98289 : CertTree := (.conflictDup 1 3 4 6)
theorem t98289_ok : checkTreeNode 11 72 10 [3,1,9,7,8,2,0,0,6,5] [] [] t98289 = true := by
  decide +kernel
def t98288 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t98288_ok : checkTreeNode 11 72 10 [3,1,0,7,8,2,0,0,6,5] [9] [] t98288 = true := by
  decide +kernel
def t98287 : CertTree := (.dual 10002 [(952,p 0xf24418820c2),(477,p 0xd24418820c2),(476,p 0x91c318818c2)] [])
theorem t98287_ok : checkTreeNode 11 72 10 [3,1,0,0,8,2,9,6,7,5] [] [] t98287 = true := by
  decide +kernel
def t98286 : CertTree := (.advance 4 6 t137185)
theorem t98286_ok : checkTreeNode 11 72 10 [3,1,0,9,8,2,0,6,7,5] [] [] t98286 = true := by
  dsimp only [t98286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137185_ok]
  decide +kernel
def t98285 : CertTree := (.conflictDup 0 3 7 9)
theorem t98285_ok : checkTreeNode 11 72 10 [3,1,9,0,8,2,0,6,7,5] [] [] t98285 = true := by
  decide +kernel
def t98284 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t98284_ok : checkTreeNode 11 72 10 [3,1,0,0,8,2,0,6,7,5] [9] [] t98284 = true := by
  decide +kernel
def t98283 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t98283_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,9,6,7,5] [] [] t98283 = true := by
  decide +kernel
def t98282 : CertTree := (.branch false t137182 [(2,t137183),(6,t137184)])
theorem t98282_ok : checkTreeNode 11 72 10 [3,1,0,8,9,2,0,6,7,5] [] [] t98282 = true := by
  dsimp only [t98282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137182_ok,t137183_ok,t137184_ok]
  decide +kernel
def t98281 : CertTree := (.conflictDup 1 4 7 10)
theorem t98281_ok : checkTreeNode 11 72 10 [3,1,9,8,0,2,0,6,7,5] [] [] t98281 = true := by
  decide +kernel
def t98280 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98280_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,0,6,7,5] [9] [] t98280 = true := by
  decide +kernel
def t98279 : CertTree := (.branch false t137178 [(2,t137179),(4,t137180),(8,t137181)])
theorem t98279_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,7,6,0,5] [] [] t98279 = true := by
  dsimp only [t98279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137178_ok,t137179_ok,t137180_ok,t137181_ok]
  decide +kernel
def t98278 : CertTree := (.branch false t137174 [(2,t137175),(3,t137176),(6,t137177)])
theorem t98278_ok : checkTreeNode 11 72 10 [3,1,0,0,7,2,0,6,8,5] [] [] t98278 = true := by
  dsimp only [t98278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137174_ok,t137175_ok,t137176_ok,t137177_ok]
  decide +kernel
def t98277 : CertTree := (.branch false t137170 [(2,t137171),(6,t137172),(8,t137173)])
theorem t98277_ok : checkTreeNode 11 72 10 [3,1,0,8,7,2,0,6,0,5] [] [] t98277 = true := by
  dsimp only [t98277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137170_ok,t137171_ok,t137172_ok,t137173_ok]
  decide +kernel
def t98276 : CertTree := (.branch false t137167 [(2,t137168),(4,t137169)])
theorem t98276_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,9,6,8,5] [] [] t98276 = true := by
  dsimp only [t98276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137167_ok,t137168_ok,t137169_ok]
  decide +kernel
def t98275 : CertTree := (.branch false t137164 [(2,t137165),(6,t137166)])
theorem t98275_ok : checkTreeNode 11 72 10 [3,1,0,7,9,2,0,6,8,5] [] [] t98275 = true := by
  dsimp only [t98275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137164_ok,t137165_ok,t137166_ok]
  decide +kernel
def t98274 : CertTree := (.conflictDup 0 3 8 10)
theorem t98274_ok : checkTreeNode 11 72 10 [3,1,9,7,0,2,0,6,8,5] [] [] t98274 = true := by
  decide +kernel
def t98273 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98273_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,0,6,8,5] [9] [] t98273 = true := by
  decide +kernel
def t98272 : CertTree := (.conflictDup 6 8 8 10)
theorem t98272_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,8,6,9,5] [] [] t98272 = true := by
  decide +kernel
def t98271 : CertTree := (.conflictDup 3 5 5 8)
theorem t98271_ok : checkTreeNode 11 72 10 [3,1,0,7,9,2,8,6,0,5] [] [] t98271 = true := by
  decide +kernel
def t98270 : CertTree := (.conflictDup 2 4 5 8)
theorem t98270_ok : checkTreeNode 11 72 10 [3,1,9,7,0,2,8,6,0,5] [] [] t98270 = true := by
  decide +kernel
def t98269 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t98269_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,8,6,0,5] [9] [] t98269 = true := by
  decide +kernel
def t98268 : CertTree := (.conflictDup 3 5 7 9)
theorem t98268_ok : checkTreeNode 11 72 10 [3,1,0,7,8,2,0,6,9,5] [] [] t98268 = true := by
  decide +kernel
def t98267 : CertTree := (.conflictDup 3 5 6 8)
theorem t98267_ok : checkTreeNode 11 72 10 [3,1,0,7,8,2,9,6,0,5] [] [] t98267 = true := by
  decide +kernel
def t98266 : CertTree := (.conflictDup 1 3 4 6)
theorem t98266_ok : checkTreeNode 11 72 10 [3,1,9,7,8,2,0,6,0,5] [] [] t98266 = true := by
  decide +kernel
def t98265 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t98265_ok : checkTreeNode 11 72 10 [3,1,0,7,8,2,0,6,0,5] [9] [] t98265 = true := by
  decide +kernel
def t98264 : CertTree := (.branch false t137160 [(3,t137161),(4,t137162),(6,t137163)])
theorem t98264_ok : checkTreeNode 11 72 10 [3,1,7,0,0,2,0,6,9,5] [] [] t98264 = true := by
  dsimp only [t98264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137160_ok,t137161_ok,t137162_ok,t137163_ok]
  decide +kernel
def t98263 : CertTree := (.conflictDup 0 3 5 7)
theorem t98263_ok : checkTreeNode 11 72 10 [3,1,7,0,0,2,9,6,0,5] [] [] t98263 = true := by
  decide +kernel
def t98262 : CertTree := (.conflictDup 0 3 4 6)
theorem t98262_ok : checkTreeNode 11 72 10 [3,1,7,0,9,2,0,6,0,5] [] [] t98262 = true := by
  decide +kernel
def t98261 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t98261_ok : checkTreeNode 11 72 10 [3,1,7,9,0,2,0,6,0,5] [] [] t98261 = true := by
  decide +kernel
def t98260 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t98260_ok : checkTreeNode 11 72 10 [3,1,7,0,0,2,0,6,0,5] [9] [] t98260 = true := by
  decide +kernel
def t60513 : CertTree := (.conflictDup 0 3 8 10)
theorem t60513_ok : checkTreeNode 11 72 9 [4,1,6,0,0,2,0,0,8,3] [] [] t60513 = true := by
  decide +kernel
def t60512 : CertTree := (.branch false t98459 [(3,t98460),(4,t98461),(6,t98462),(8,t98463)])
theorem t60512_ok : checkTreeNode 11 72 9 [4,1,6,0,0,2,0,8,0,3] [] [] t60512 = true := by
  dsimp only [t60512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98459_ok,t98460_ok,t98461_ok,t98462_ok,t98463_ok]
  decide +kernel
def t60511 : CertTree := (.dual 2 [(1,p 0x1321081a2108),(1,p 0x4c84202108)] [])
theorem t60511_ok : checkTreeNode 11 72 9 [4,1,6,0,0,2,8,0,0,3] [] [] t60511 = true := by
  decide +kernel
def t60510 : CertTree := (.dual 10000 [(625,p 0xaaa890730739468c41862082102),(3437,p 0x5513c73982108),(313,p 0x5484202108)] [])
theorem t60510_ok : checkTreeNode 11 72 9 [4,1,6,0,8,2,0,0,0,3] [] [] t60510 = true := by
  decide +kernel
def t60509 : CertTree := (.dual 2 [(1,p 0x5513c7398314a)] [])
theorem t60509_ok : checkTreeNode 11 72 9 [4,1,6,8,0,2,0,0,0,3] [] [] t60509 = true := by
  decide +kernel
def t60508 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t60508_ok : checkTreeNode 11 72 9 [4,1,6,0,0,2,0,0,0,3] [8] [] t60508 = true := by
  decide +kernel
def t60356 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t60356_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,8,7,6,5] [] [] t60356 = true := by
  decide +kernel
def t60355 : CertTree := (.branch false t98309 [(2,t98310),(3,t98311),(6,t98312)])
theorem t60355_ok : checkTreeNode 11 72 9 [3,1,0,0,8,2,0,7,6,5] [] [] t60355 = true := by
  dsimp only [t60355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98309_ok,t98310_ok,t98311_ok,t98312_ok]
  decide +kernel
def t60354 : CertTree := (.branch false t98305 [(2,t98306),(4,t98307),(6,t98308)])
theorem t60354_ok : checkTreeNode 11 72 9 [3,1,0,8,0,2,0,7,6,5] [] [] t60354 = true := by
  dsimp only [t60354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98305_ok,t98306_ok,t98307_ok,t98308_ok]
  decide +kernel
def t60353 : CertTree := (.dual 10000 [(556,p 0x1120e61a58841842082102),(555,p 0xf1ce61a58841842082102),(556,p 0x78e730d24420c2104),(2777,p 0xf1ce61a2108)] [])
theorem t60353_ok : checkTreeNode 11 72 9 [3,1,8,0,0,2,0,7,6,5] [] [] t60353 = true := by
  decide +kernel
def t60352 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60352_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,0,7,6,5] [8] [] t60352 = true := by
  decide +kernel
def t60351 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t60351_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,7,8,6,5] [] [] t60351 = true := by
  decide +kernel
def t60350 : CertTree := (.advance 5 7 t98304)
theorem t60350_ok : checkTreeNode 11 72 9 [3,1,0,0,8,2,7,0,6,5] [] [] t60350 = true := by
  dsimp only [t60350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98304_ok]
  decide +kernel
def t60349 : CertTree := (.advance 5 7 t98303)
theorem t60349_ok : checkTreeNode 11 72 9 [3,1,0,8,0,2,7,0,6,5] [] [] t60349 = true := by
  dsimp only [t60349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98303_ok]
  decide +kernel
def t60348 : CertTree := (.conflictDup 1 3 5 7)
theorem t60348_ok : checkTreeNode 11 72 9 [3,1,8,0,0,2,7,0,6,5] [] [] t60348 = true := by
  decide +kernel
def t60347 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t60347_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,7,0,6,5] [8] [] t60347 = true := by
  decide +kernel
def t60346 : CertTree := (.advance 4 6 t98302)
theorem t60346_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,0,8,6,5] [] [] t60346 = true := by
  dsimp only [t60346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98302_ok]
  decide +kernel
def t60345 : CertTree := (.advance 4 6 t98301)
theorem t60345_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,8,0,6,5] [] [] t60345 = true := by
  dsimp only [t60345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98301_ok]
  decide +kernel
def t60344 : CertTree := (.advance 4 6 t98300)
theorem t60344_ok : checkTreeNode 11 72 9 [3,1,0,8,7,2,0,0,6,5] [] [] t60344 = true := by
  dsimp only [t60344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98300_ok]
  decide +kernel
def t60343 : CertTree := (.conflictDup 1 3 4 6)
theorem t60343_ok : checkTreeNode 11 72 9 [3,1,8,0,7,2,0,0,6,5] [] [] t60343 = true := by
  decide +kernel
def t60342 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t60342_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,0,0,6,5] [8] [] t60342 = true := by
  decide +kernel
def t60341 : CertTree := (.branch false t98296 [(2,t98297),(4,t98298),(6,t98299)])
theorem t60341_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,0,8,6,5] [] [] t60341 = true := by
  dsimp only [t60341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98296_ok,t98297_ok,t98298_ok,t98299_ok]
  decide +kernel
def t60340 : CertTree := (.branch false t98292 [(2,t98293),(4,t98294),(7,t98295)])
theorem t60340_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,8,0,6,5] [] [] t60340 = true := by
  dsimp only [t60340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98292_ok,t98293_ok,t98294_ok,t98295_ok]
  decide +kernel
def t60339 : CertTree := (.branch false t98288 [(2,t98289),(6,t98290),(7,t98291)])
theorem t60339_ok : checkTreeNode 11 72 9 [3,1,0,7,8,2,0,0,6,5] [] [] t60339 = true := by
  dsimp only [t60339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98288_ok,t98289_ok,t98290_ok,t98291_ok]
  decide +kernel
def t60338 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(1667,p 0x1e39cc)] [])
theorem t60338_ok : checkTreeNode 11 72 9 [3,1,8,7,0,2,0,0,6,5] [] [] t60338 = true := by
  decide +kernel
def t60337 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60337_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,0,0,6,5] [8] [] t60337 = true := by
  decide +kernel
def t60336 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t60336_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,8,6,7,5] [] [] t60336 = true := by
  decide +kernel
def t60335 : CertTree := (.branch false t98284 [(2,t98285),(3,t98286),(6,t98287)])
theorem t60335_ok : checkTreeNode 11 72 9 [3,1,0,0,8,2,0,6,7,5] [] [] t60335 = true := by
  dsimp only [t60335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98284_ok,t98285_ok,t98286_ok,t98287_ok]
  decide +kernel
def t60334 : CertTree := (.branch false t98280 [(2,t98281),(4,t98282),(6,t98283)])
theorem t60334_ok : checkTreeNode 11 72 9 [3,1,0,8,0,2,0,6,7,5] [] [] t60334 = true := by
  dsimp only [t60334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98280_ok,t98281_ok,t98282_ok,t98283_ok]
  decide +kernel
def t60333 : CertTree := (.conflictDup 0 3 8 10)
theorem t60333_ok : checkTreeNode 11 72 9 [3,1,8,0,0,2,0,6,7,5] [] [] t60333 = true := by
  decide +kernel
def t60332 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60332_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,0,6,7,5] [8] [] t60332 = true := by
  decide +kernel
def t60331 : CertTree := (.conflictDup 6 8 8 10)
theorem t60331_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,7,6,8,5] [] [] t60331 = true := by
  decide +kernel
def t60330 : CertTree := (.dual 9999 [(1333,p 0x2a5250292712930f24418820c2),(667,p 0x1294891c318818c2)] [])
theorem t60330_ok : checkTreeNode 11 72 9 [3,1,0,0,8,2,7,6,0,5] [] [] t60330 = true := by
  decide +kernel
def t60329 : CertTree := (.advance 5 7 t98279)
theorem t60329_ok : checkTreeNode 11 72 9 [3,1,0,8,0,2,7,6,0,5] [] [] t60329 = true := by
  dsimp only [t60329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98279_ok]
  decide +kernel
def t60328 : CertTree := (.conflictDup 1 3 5 7)
theorem t60328_ok : checkTreeNode 11 72 9 [3,1,8,0,0,2,7,6,0,5] [] [] t60328 = true := by
  decide +kernel
def t60327 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t60327_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,7,6,0,5] [8] [] t60327 = true := by
  decide +kernel
def t60326 : CertTree := (.advance 4 6 t98278)
theorem t60326_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,0,6,8,5] [] [] t60326 = true := by
  dsimp only [t60326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98278_ok]
  decide +kernel
def t60325 : CertTree := (.dual 10006 [(556,p 0x54a4a0524e292614929134618830c2),(1111,p 0xa94940b1c318818c2)] [])
theorem t60325_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,8,6,0,5] [] [] t60325 = true := by
  decide +kernel
def t60324 : CertTree := (.advance 4 6 t98277)
theorem t60324_ok : checkTreeNode 11 72 9 [3,1,0,8,7,2,0,6,0,5] [] [] t60324 = true := by
  dsimp only [t60324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98277_ok]
  decide +kernel
def t60323 : CertTree := (.conflictDup 1 3 4 6)
theorem t60323_ok : checkTreeNode 11 72 9 [3,1,8,0,7,2,0,6,0,5] [] [] t60323 = true := by
  decide +kernel
def t60322 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t60322_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,0,6,0,5] [8] [] t60322 = true := by
  decide +kernel
def t60321 : CertTree := (.branch false t98273 [(2,t98274),(4,t98275),(6,t98276)])
theorem t60321_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,0,6,8,5] [] [] t60321 = true := by
  dsimp only [t60321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98273_ok,t98274_ok,t98275_ok,t98276_ok]
  decide +kernel
def t60320 : CertTree := (.branch false t98269 [(2,t98270),(4,t98271),(8,t98272)])
theorem t60320_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,8,6,0,5] [] [] t60320 = true := by
  dsimp only [t60320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98269_ok,t98270_ok,t98271_ok,t98272_ok]
  decide +kernel
def t60319 : CertTree := (.branch false t98265 [(2,t98266),(6,t98267),(8,t98268)])
theorem t60319_ok : checkTreeNode 11 72 9 [3,1,0,7,8,2,0,6,0,5] [] [] t60319 = true := by
  dsimp only [t60319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98265_ok,t98266_ok,t98267_ok,t98268_ok]
  decide +kernel
def t60318 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t60318_ok : checkTreeNode 11 72 9 [3,1,8,7,0,2,0,6,0,5] [] [] t60318 = true := by
  decide +kernel
def t60317 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60317_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,0,6,0,5] [8] [] t60317 = true := by
  decide +kernel
def t60316 : CertTree := (.branch false t98260 [(3,t98261),(4,t98262),(6,t98263),(8,t98264)])
theorem t60316_ok : checkTreeNode 11 72 9 [3,1,7,0,0,2,0,6,0,5] [] [] t60316 = true := by
  dsimp only [t60316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98260_ok,t98261_ok,t98262_ok,t98263_ok,t98264_ok]
  decide +kernel
def t30855 : CertTree := (.branch false t60508 [(3,t60509),(4,t60510),(6,t60511),(7,t60512),(8,t60513)])
theorem t30855_ok : checkTreeNode 11 72 8 [4,1,6,0,0,2,0,0,0,3] [] [] t30855 = true := by
  dsimp only [t30855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60508_ok,t60509_ok,t60510_ok,t60511_ok,t60512_ok,t60513_ok]
  decide +kernel
def t30748 : CertTree := (.branch false t60352 [(2,t60353),(3,t60354),(4,t60355),(6,t60356)])
theorem t30748_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,0,7,6,5] [] [] t30748 = true := by
  dsimp only [t30748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60352_ok,t60353_ok,t60354_ok,t60355_ok,t60356_ok]
  decide +kernel
def t30747 : CertTree := (.branch false t60347 [(2,t60348),(3,t60349),(4,t60350),(7,t60351)])
theorem t30747_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,7,0,6,5] [] [] t30747 = true := by
  dsimp only [t30747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60347_ok,t60348_ok,t60349_ok,t60350_ok,t60351_ok]
  decide +kernel
def t30746 : CertTree := (.branch false t60342 [(2,t60343),(3,t60344),(6,t60345),(7,t60346)])
theorem t30746_ok : checkTreeNode 11 72 8 [3,1,0,0,7,2,0,0,6,5] [] [] t30746 = true := by
  dsimp only [t30746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60342_ok,t60343_ok,t60344_ok,t60345_ok,t60346_ok]
  decide +kernel
def t30745 : CertTree := (.branch false t60337 [(2,t60338),(4,t60339),(6,t60340),(7,t60341)])
theorem t30745_ok : checkTreeNode 11 72 8 [3,1,0,7,0,2,0,0,6,5] [] [] t30745 = true := by
  dsimp only [t30745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60337_ok,t60338_ok,t60339_ok,t60340_ok,t60341_ok]
  decide +kernel
def t30744 : CertTree := (.conflictDup 0 3 8 10)
theorem t30744_ok : checkTreeNode 11 72 8 [3,1,7,0,0,2,0,0,6,5] [] [] t30744 = true := by
  decide +kernel
def t30743 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t30743_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,0,0,6,5] [7] [] t30743 = true := by
  decide +kernel
def t30742 : CertTree := (.branch false t60332 [(2,t60333),(3,t60334),(4,t60335),(6,t60336)])
theorem t30742_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,0,6,7,5] [] [] t30742 = true := by
  dsimp only [t30742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60332_ok,t60333_ok,t60334_ok,t60335_ok,t60336_ok]
  decide +kernel
def t30741 : CertTree := (.branch false t60327 [(2,t60328),(3,t60329),(4,t60330),(8,t60331)])
theorem t30741_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,7,6,0,5] [] [] t30741 = true := by
  dsimp only [t30741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60327_ok,t60328_ok,t60329_ok,t60330_ok,t60331_ok]
  decide +kernel
def t30740 : CertTree := (.branch false t60322 [(2,t60323),(3,t60324),(6,t60325),(8,t60326)])
theorem t30740_ok : checkTreeNode 11 72 8 [3,1,0,0,7,2,0,6,0,5] [] [] t30740 = true := by
  dsimp only [t30740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60322_ok,t60323_ok,t60324_ok,t60325_ok,t60326_ok]
  decide +kernel
def t30739 : CertTree := (.branch false t60317 [(2,t60318),(4,t60319),(6,t60320),(8,t60321)])
theorem t30739_ok : checkTreeNode 11 72 8 [3,1,0,7,0,2,0,6,0,5] [] [] t30739 = true := by
  dsimp only [t30739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60317_ok,t60318_ok,t60319_ok,t60320_ok,t60321_ok]
  decide +kernel
def t30738 : CertTree := (.advance 1 3 t60316)
theorem t30738_ok : checkTreeNode 11 72 8 [3,1,7,0,0,2,0,6,0,5] [] [] t30738 = true := by
  dsimp only [t30738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60316_ok]
  decide +kernel
def t30737 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t30737_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,0,6,0,5] [7] [] t30737 = true := by
  decide +kernel
def t12846 : CertTree := (.advance 1 3 t30855)
theorem t12846_ok : checkTreeNode 11 72 7 [4,1,6,0,0,2,0,0,0,3] [] [] t12846 = true := by
  dsimp only [t12846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30855_ok]
  decide +kernel
def t12845 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f34518828c2),(2,p 0x2aaaa41cc3cd2c418820c2),(2,p 0x2aa9e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t12845_ok : checkTreeNode 11 72 7 [4,1,0,0,0,2,0,0,0,3] [6] [] t12845 = true := by
  decide +kernel
def t12763 : CertTree := (.branch false t30743 [(2,t30744),(3,t30745),(4,t30746),(6,t30747),(7,t30748)])
theorem t12763_ok : checkTreeNode 11 72 7 [3,1,0,0,0,2,0,0,6,5] [] [] t12763 = true := by
  dsimp only [t12763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30743_ok,t30744_ok,t30745_ok,t30746_ok,t30747_ok,t30748_ok]
  decide +kernel
def t12762 : CertTree := (.branch false t30737 [(2,t30738),(3,t30739),(4,t30740),(6,t30741),(8,t30742)])
theorem t12762_ok : checkTreeNode 11 72 7 [3,1,0,0,0,2,0,6,0,5] [] [] t12762 = true := by
  dsimp only [t12762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30737_ok,t30738_ok,t30739_ok,t30740_ok,t30741_ok,t30742_ok]
  decide +kernel
end Pure11L72
