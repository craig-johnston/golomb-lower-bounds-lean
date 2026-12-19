import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226195 : CertTree := (.conflictDup 2 4 7 10)
theorem t226195_ok : checkTreeNode 11 72 16 [1,6,10,15,3,2,9,13,8,4] [] [] t226195 = true := by
  decide +kernel
def t226194 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t226194_ok : checkTreeNode 11 72 16 [1,6,10,0,3,2,9,13,8,4] [15] [] t226194 = true := by
  decide +kernel
def t221173 : CertTree := (.branch false t226194 [(3,t226195)])
theorem t221173_ok : checkTreeNode 11 72 15 [1,6,10,0,3,2,9,13,8,4] [] [] t221173 = true := by
  dsimp only [t221173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226194_ok,t226195_ok]
  decide +kernel
def t209605 : CertTree := (.conflictDup 3 6 7 9)
theorem t209605_ok : checkTreeNode 11 72 14 [1,6,0,13,3,2,9,10,8,4] [] [] t209605 = true := by
  decide +kernel
def t209604 : CertTree := (.conflictDup 1 3 6 8)
theorem t209604_ok : checkTreeNode 11 72 14 [1,6,13,0,3,2,9,10,8,4] [] [] t209604 = true := by
  decide +kernel
def t209603 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t209603_ok : checkTreeNode 11 72 14 [1,6,0,0,3,2,9,10,8,4] [13] [] t209603 = true := by
  decide +kernel
def t209602 : CertTree := (.advance 4 7 t221173)
theorem t209602_ok : checkTreeNode 11 72 14 [1,6,10,0,3,2,9,13,8,4] [] [] t209602 = true := by
  dsimp only [t209602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221173_ok]
  decide +kernel
def t209601 : CertTree := (.conflictDup 1 3 3 5)
theorem t209601_ok : checkTreeNode 11 72 14 [1,6,10,13,3,2,9,0,8,4] [] [] t209601 = true := by
  decide +kernel
def t209600 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t209600_ok : checkTreeNode 11 72 14 [1,6,10,0,3,2,9,0,8,4] [13] [] t209600 = true := by
  decide +kernel
def t187263 : CertTree := (.conflictDup 4 7 7 10)
theorem t187263_ok : checkTreeNode 11 72 13 [1,8,10,0,3,2,12,6,7,4] [] [] t187263 = true := by
  decide +kernel
def t187262 : CertTree := (.conflictDup 3 6 7 10)
theorem t187262_ok : checkTreeNode 11 72 13 [1,8,10,12,3,2,0,6,7,4] [] [] t187262 = true := by
  decide +kernel
def t187261 : CertTree := (.dual 11 [(1,p 0xa94730839478c41852082902)] [])
theorem t187261_ok : checkTreeNode 11 72 13 [1,8,10,0,3,2,0,6,7,4] [12] [] t187261 = true := by
  decide +kernel
def t187260 : CertTree := (.conflictDup 1 5 6 10)
theorem t187260_ok : checkTreeNode 11 72 13 [1,7,10,11,3,2,12,6,9,4] [] [] t187260 = true := by
  decide +kernel
def t187259 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t187259_ok : checkTreeNode 11 72 13 [1,7,10,11,3,2,0,6,9,4] [12] [] t187259 = true := by
  decide +kernel
def t187258 : CertTree := (.conflictDup 4 7 7 9)
theorem t187258_ok : checkTreeNode 11 72 13 [1,8,6,0,3,2,12,10,7,4] [] [] t187258 = true := by
  decide +kernel
def t187257 : CertTree := (.conflictDup 2 5 7 10)
theorem t187257_ok : checkTreeNode 11 72 13 [1,8,6,12,3,2,0,10,7,4] [] [] t187257 = true := by
  decide +kernel
def t187256 : CertTree := (.dual 11 [(1,p 0xa94730839478c41852082902)] [])
theorem t187256_ok : checkTreeNode 11 72 13 [1,8,6,0,3,2,0,10,7,4] [12] [] t187256 = true := by
  decide +kernel
def t187255 : CertTree := (.branch false t209603 [(2,t209604),(3,t209605)])
theorem t187255_ok : checkTreeNode 11 72 13 [1,6,0,0,3,2,9,10,8,4] [] [] t187255 = true := by
  dsimp only [t187255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209603_ok,t209604_ok,t209605_ok]
  decide +kernel
def t187254 : CertTree := (.branch false t209600 [(3,t209601),(7,t209602)])
theorem t187254_ok : checkTreeNode 11 72 13 [1,6,10,0,3,2,9,0,8,4] [] [] t187254 = true := by
  dsimp only [t187254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209600_ok,t209601_ok,t209602_ok]
  decide +kernel
def t187253 : CertTree := (.conflictDup 5 7 8 10)
theorem t187253_ok : checkTreeNode 11 72 13 [1,6,0,8,3,2,12,9,10,4] [] [] t187253 = true := by
  decide +kernel
def t187252 : CertTree := (.conflictDup 2 5 7 10)
theorem t187252_ok : checkTreeNode 11 72 13 [1,6,12,8,3,2,0,9,10,4] [] [] t187252 = true := by
  decide +kernel
def t187251 : CertTree := (.dual 2 [(1,p 0xf1ce60e18c4)] [])
theorem t187251_ok : checkTreeNode 11 72 13 [1,6,0,8,3,2,0,9,10,4] [12] [] t187251 = true := by
  decide +kernel
def t156267 : CertTree := (.branch false t187261 [(3,t187262),(6,t187263)])
theorem t156267_ok : checkTreeNode 11 72 12 [1,8,10,0,3,2,0,6,7,4] [] [] t156267 = true := by
  dsimp only [t156267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187261_ok,t187262_ok,t187263_ok]
  decide +kernel
def t156266 : CertTree := (.conflictDup 0 3 6 8)
theorem t156266_ok : checkTreeNode 11 72 12 [1,9,7,0,3,2,11,6,8,4] [] [] t156266 = true := by
  decide +kernel
def t156265 : CertTree := (.conflictDup 2 4 7 10)
theorem t156265_ok : checkTreeNode 11 72 12 [1,9,7,11,3,2,0,6,8,4] [] [] t156265 = true := by
  decide +kernel
def t156264 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t156264_ok : checkTreeNode 11 72 12 [1,9,7,0,3,2,0,6,8,4] [11] [] t156264 = true := by
  decide +kernel
def t156263 : CertTree := (.conflictDup 5 7 8 10)
theorem t156263_ok : checkTreeNode 11 72 12 [1,7,10,0,3,2,11,6,9,4] [] [] t156263 = true := by
  decide +kernel
def t156262 : CertTree := (.branch false t187259 [(6,t187260)])
theorem t156262_ok : checkTreeNode 11 72 12 [1,7,10,11,3,2,0,6,9,4] [] [] t156262 = true := by
  dsimp only [t156262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187259_ok,t187260_ok]
  decide +kernel
def t156261 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t156261_ok : checkTreeNode 11 72 12 [1,7,10,0,3,2,0,6,9,4] [11] [] t156261 = true := by
  decide +kernel
def t156260 : CertTree := (.branch false t187256 [(3,t187257),(6,t187258)])
theorem t156260_ok : checkTreeNode 11 72 12 [1,8,6,0,3,2,0,10,7,4] [] [] t156260 = true := by
  dsimp only [t156260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187256_ok,t187257_ok,t187258_ok]
  decide +kernel
def t156259 : CertTree := (.conflictDup 4 7 8 10)
theorem t156259_ok : checkTreeNode 11 72 12 [1,7,6,0,3,2,10,9,11,4] [] [] t156259 = true := by
  decide +kernel
def t156258 : CertTree := (.conflictDup 1 4 4 8)
theorem t156258_ok : checkTreeNode 11 72 12 [1,7,6,11,3,2,10,9,0,4] [] [] t156258 = true := by
  decide +kernel
def t156257 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t156257_ok : checkTreeNode 11 72 12 [1,7,6,0,3,2,10,9,0,4] [11] [] t156257 = true := by
  decide +kernel
def t156256 : CertTree := (.conflictDup 3 5 5 7)
theorem t156256_ok : checkTreeNode 11 72 12 [1,6,0,10,3,2,11,9,8,4] [] [] t156256 = true := by
  decide +kernel
def t156255 : CertTree := (.conflictDup 2 4 7 10)
theorem t156255_ok : checkTreeNode 11 72 12 [1,6,11,10,3,2,0,9,8,4] [] [] t156255 = true := by
  decide +kernel
def t156254 : CertTree := (.dual 10000 [(3333,p 0x1e39cc1c318818c2),(3334,p 0x39ce)] [])
theorem t156254_ok : checkTreeNode 11 72 12 [1,6,0,10,3,2,0,9,8,4] [11] [] t156254 = true := by
  decide +kernel
def t156253 : CertTree := (.advance 8 10 t187255)
theorem t156253_ok : checkTreeNode 11 72 12 [1,6,0,0,3,2,9,10,8,4] [] [] t156253 = true := by
  dsimp only [t156253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187255_ok]
  decide +kernel
def t156252 : CertTree := (.advance 8 10 t187254)
theorem t156252_ok : checkTreeNode 11 72 12 [1,6,10,0,3,2,9,0,8,4] [] [] t156252 = true := by
  dsimp only [t156252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187254_ok]
  decide +kernel
def t156251 : CertTree := (.conflictDup 0 3 4 7)
theorem t156251_ok : checkTreeNode 11 72 12 [1,6,9,0,3,2,11,10,8,4] [] [] t156251 = true := by
  decide +kernel
def t156250 : CertTree := (.conflictDup 0 3 3 6)
theorem t156250_ok : checkTreeNode 11 72 12 [1,6,9,11,3,2,0,10,8,4] [] [] t156250 = true := by
  decide +kernel
def t156249 : CertTree := (.dual 9 [(1,p 0x1e39cc1ce51a2906),(2,p 0x3c73982908)] [])
theorem t156249_ok : checkTreeNode 11 72 12 [1,6,9,0,3,2,0,10,8,4] [11] [] t156249 = true := by
  decide +kernel
def t156248 : CertTree := (.conflictDup 0 3 4 7)
theorem t156248_ok : checkTreeNode 11 72 12 [1,6,9,0,3,2,11,8,10,4] [] [] t156248 = true := by
  decide +kernel
def t156247 : CertTree := (.conflictDup 3 5 8 10)
theorem t156247_ok : checkTreeNode 11 72 12 [1,6,9,11,3,2,0,8,10,4] [] [] t156247 = true := by
  decide +kernel
def t156246 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t156246_ok : checkTreeNode 11 72 12 [1,6,9,0,3,2,0,8,10,4] [11] [] t156246 = true := by
  decide +kernel
def t156245 : CertTree := (.branch false t187251 [(2,t187252),(6,t187253)])
theorem t156245_ok : checkTreeNode 11 72 12 [1,6,0,8,3,2,0,9,10,4] [] [] t156245 = true := by
  dsimp only [t156245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187251_ok,t187252_ok,t187253_ok]
  decide +kernel
def t156244 : CertTree := (.conflictDup 5 7 8 10)
theorem t156244_ok : checkTreeNode 11 72 12 [1,6,8,0,3,2,11,10,9,4] [] [] t156244 = true := by
  decide +kernel
def t156243 : CertTree := (.conflictDup 2 4 7 9)
theorem t156243_ok : checkTreeNode 11 72 12 [1,6,8,11,3,2,0,10,9,4] [] [] t156243 = true := by
  decide +kernel
def t156242 : CertTree := (.dual 9 [(1,p 0x1e39cc1ce51a2906),(2,p 0x3c73982908)] [])
theorem t156242_ok : checkTreeNode 11 72 12 [1,6,8,0,3,2,0,10,9,4] [11] [] t156242 = true := by
  decide +kernel
def t119081 : CertTree := (.dual 10001 [(1429,p 0xd1c318818c2),(1428,p 0xb1c318818c2),(1429,p 0x1618c6)] [])
theorem t119081_ok : checkTreeNode 11 72 11 [1,8,0,0,3,2,10,6,7,4] [] [] t119081 = true := by
  decide +kernel
def t119080 : CertTree := (.conflictDup 3 5 7 9)
theorem t119080_ok : checkTreeNode 11 72 11 [1,8,0,10,3,2,0,6,7,4] [] [] t119080 = true := by
  decide +kernel
def t119079 : CertTree := (.advance 8 10 t156267)
theorem t119079_ok : checkTreeNode 11 72 11 [1,8,10,0,3,2,0,6,7,4] [] [] t119079 = true := by
  dsimp only [t119079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156267_ok]
  decide +kernel
def t119078 : CertTree := (.dual 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] [])
theorem t119078_ok : checkTreeNode 11 72 11 [1,8,0,0,3,2,0,6,7,4] [10] [] t119078 = true := by
  decide +kernel
def t119077 : CertTree := (.branch false t156264 [(3,t156265),(6,t156266)])
theorem t119077_ok : checkTreeNode 11 72 11 [1,9,7,0,3,2,0,6,8,4] [] [] t119077 = true := by
  dsimp only [t119077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156264_ok,t156265_ok,t156266_ok]
  decide +kernel
def t119076 : CertTree := (.conflictDup 0 3 7 9)
theorem t119076_ok : checkTreeNode 11 72 11 [1,8,7,0,3,2,0,6,10,4] [] [] t119076 = true := by
  decide +kernel
def t119075 : CertTree := (.conflictDup 0 3 6 8)
theorem t119075_ok : checkTreeNode 11 72 11 [1,8,7,0,3,2,10,6,0,4] [] [] t119075 = true := by
  decide +kernel
def t119074 : CertTree := (.conflictDup 1 3 3 6)
theorem t119074_ok : checkTreeNode 11 72 11 [1,8,7,10,3,2,0,6,0,4] [] [] t119074 = true := by
  decide +kernel
def t119073 : CertTree := (.dual 10000 [(714,p 0x54a4a0a90730839468c41852082902),(1429,p 0x2a52504473982908)] [])
theorem t119073_ok : checkTreeNode 11 72 11 [1,8,7,0,3,2,0,6,0,4] [10] [] t119073 = true := by
  decide +kernel
def t119072 : CertTree := (.conflictDup 4 7 7 9)
theorem t119072_ok : checkTreeNode 11 72 11 [1,7,0,0,3,2,10,6,9,4] [] [] t119072 = true := by
  decide +kernel
def t119071 : CertTree := (.conflictDup 3 5 8 10)
theorem t119071_ok : checkTreeNode 11 72 11 [1,7,0,10,3,2,0,6,9,4] [] [] t119071 = true := by
  decide +kernel
def t119070 : CertTree := (.branch false t156261 [(3,t156262),(6,t156263)])
theorem t119070_ok : checkTreeNode 11 72 11 [1,7,10,0,3,2,0,6,9,4] [] [] t119070 = true := by
  dsimp only [t119070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156261_ok,t156262_ok,t156263_ok]
  decide +kernel
def t119069 : CertTree := (.dual 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] [])
theorem t119069_ok : checkTreeNode 11 72 11 [1,7,0,0,3,2,0,6,9,4] [10] [] t119069 = true := by
  decide +kernel
def t119068 : CertTree := (.conflictDup 3 6 8 10)
theorem t119068_ok : checkTreeNode 11 72 11 [1,7,0,9,3,2,0,6,10,4] [] [] t119068 = true := by
  decide +kernel
def t119067 : CertTree := (.conflictDup 3 5 5 7)
theorem t119067_ok : checkTreeNode 11 72 11 [1,7,0,9,3,2,10,6,0,4] [] [] t119067 = true := by
  decide +kernel
def t119066 : CertTree := (.dual 8 [(1,p 0x54a4a0990730839439c8),(3,p 0x4a52)] [])
theorem t119066_ok : checkTreeNode 11 72 11 [1,7,10,9,3,2,0,6,0,4] [] [] t119066 = true := by
  decide +kernel
def t119065 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t119065_ok : checkTreeNode 11 72 11 [1,7,0,9,3,2,0,6,0,4] [10] [] t119065 = true := by
  decide +kernel
def t119064 : CertTree := (.conflictDup 1 3 7 9)
theorem t119064_ok : checkTreeNode 11 72 11 [1,7,9,0,3,2,0,6,10,4] [] [] t119064 = true := by
  decide +kernel
def t119063 : CertTree := (.conflictDup 1 3 6 8)
theorem t119063_ok : checkTreeNode 11 72 11 [1,7,9,0,3,2,10,6,0,4] [] [] t119063 = true := by
  decide +kernel
def t119062 : CertTree := (.dual 8 [(1,p 0x54a4a0990730839439c8),(3,p 0x4a52)] [])
theorem t119062_ok : checkTreeNode 11 72 11 [1,7,9,10,3,2,0,6,0,4] [] [] t119062 = true := by
  decide +kernel
def t119061 : CertTree := (.dual 10000 [(714,p 0x54a4a0a90730839468c41852082902),(1429,p 0x2a52504473982908)] [])
theorem t119061_ok : checkTreeNode 11 72 11 [1,7,9,0,3,2,0,6,0,4] [10] [] t119061 = true := by
  decide +kernel
def t119060 : CertTree := (.advance 8 10 t156260)
theorem t119060_ok : checkTreeNode 11 72 11 [1,8,6,0,3,2,0,10,7,4] [] [] t119060 = true := by
  dsimp only [t119060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156260_ok]
  decide +kernel
def t119059 : CertTree := (.conflictDup 0 3 4 7)
theorem t119059_ok : checkTreeNode 11 72 11 [1,8,6,0,3,2,10,0,7,4] [] [] t119059 = true := by
  decide +kernel
def t119058 : CertTree := (.conflictDup 0 3 3 6)
theorem t119058_ok : checkTreeNode 11 72 11 [1,8,6,10,3,2,0,0,7,4] [] [] t119058 = true := by
  decide +kernel
def t119057 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t119057_ok : checkTreeNode 11 72 11 [1,8,6,0,3,2,0,0,7,4] [10] [] t119057 = true := by
  decide +kernel
def t119056 : CertTree := (.conflictDup 1 3 8 10)
theorem t119056_ok : checkTreeNode 11 72 11 [1,8,6,0,3,2,0,7,10,4] [] [] t119056 = true := by
  decide +kernel
def t119055 : CertTree := (.conflictDup 0 3 4 7)
theorem t119055_ok : checkTreeNode 11 72 11 [1,8,6,0,3,2,10,7,0,4] [] [] t119055 = true := by
  decide +kernel
def t119054 : CertTree := (.conflictDup 0 3 3 6)
theorem t119054_ok : checkTreeNode 11 72 11 [1,8,6,10,3,2,0,7,0,4] [] [] t119054 = true := by
  decide +kernel
def t119053 : CertTree := (.dual 10000 [(714,p 0x54a4a0a90730839468c41852082902),(1429,p 0x2a52504473982908)] [])
theorem t119053_ok : checkTreeNode 11 72 11 [1,8,6,0,3,2,0,7,0,4] [10] [] t119053 = true := by
  decide +kernel
def t119052 : CertTree := (.conflictDup 0 3 8 10)
theorem t119052_ok : checkTreeNode 11 72 11 [1,7,6,0,3,2,0,9,10,4] [] [] t119052 = true := by
  decide +kernel
def t119051 : CertTree := (.branch false t156257 [(3,t156258),(8,t156259)])
theorem t119051_ok : checkTreeNode 11 72 11 [1,7,6,0,3,2,10,9,0,4] [] [] t119051 = true := by
  dsimp only [t119051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156257_ok,t156258_ok,t156259_ok]
  decide +kernel
def t119050 : CertTree := (.conflictDup 1 3 3 5)
theorem t119050_ok : checkTreeNode 11 72 11 [1,7,6,10,3,2,0,9,0,4] [] [] t119050 = true := by
  decide +kernel
def t119049 : CertTree := (.dual 10000 [(714,p 0x54a4a0a90730839468c41852082902),(1429,p 0x2a52504473982908)] [])
theorem t119049_ok : checkTreeNode 11 72 11 [1,7,6,0,3,2,0,9,0,4] [10] [] t119049 = true := by
  decide +kernel
def t119048 : CertTree := (.conflictDup 5 7 8 10)
theorem t119048_ok : checkTreeNode 11 72 11 [1,6,0,0,3,2,10,9,8,4] [] [] t119048 = true := by
  decide +kernel
def t119047 : CertTree := (.branch false t156254 [(2,t156255),(6,t156256)])
theorem t119047_ok : checkTreeNode 11 72 11 [1,6,0,10,3,2,0,9,8,4] [] [] t119047 = true := by
  dsimp only [t119047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156254_ok,t156255_ok,t156256_ok]
  decide +kernel
def t119046 : CertTree := (.conflictDup 0 3 7 9)
theorem t119046_ok : checkTreeNode 11 72 11 [1,6,10,0,3,2,0,9,8,4] [] [] t119046 = true := by
  decide +kernel
def t119045 : CertTree := (.dual 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] [])
theorem t119045_ok : checkTreeNode 11 72 11 [1,6,0,0,3,2,0,9,8,4] [10] [] t119045 = true := by
  decide +kernel
def t119044 : CertTree := (.advance 5 7 t156253)
theorem t119044_ok : checkTreeNode 11 72 11 [1,6,0,0,3,2,9,10,8,4] [] [] t119044 = true := by
  dsimp only [t119044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156253_ok]
  decide +kernel
def t119043 : CertTree := (.dual 16 [(1,p 0x15290714830a41442083c618830c2),(3,p 0x842018c6)] [])
theorem t119043_ok : checkTreeNode 11 72 11 [1,6,0,10,3,2,9,0,8,4] [] [] t119043 = true := by
  decide +kernel
def t119042 : CertTree := (.advance 5 7 t156252)
theorem t119042_ok : checkTreeNode 11 72 11 [1,6,10,0,3,2,9,0,8,4] [] [] t119042 = true := by
  dsimp only [t119042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156252_ok]
  decide +kernel
def t119041 : CertTree := (.dual 4 [(1,p 0x14840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t119041_ok : checkTreeNode 11 72 11 [1,6,0,0,3,2,9,0,8,4] [10] [] t119041 = true := by
  decide +kernel
def t119040 : CertTree := (.branch false t156249 [(3,t156250),(6,t156251)])
theorem t119040_ok : checkTreeNode 11 72 11 [1,6,9,0,3,2,0,10,8,4] [] [] t119040 = true := by
  dsimp only [t119040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156249_ok,t156250_ok,t156251_ok]
  decide +kernel
def t119039 : CertTree := (.conflictDup 5 7 8 10)
theorem t119039_ok : checkTreeNode 11 72 11 [1,6,9,0,3,2,10,0,8,4] [] [] t119039 = true := by
  decide +kernel
def t119038 : CertTree := (.conflictDup 1 3 3 6)
theorem t119038_ok : checkTreeNode 11 72 11 [1,6,9,10,3,2,0,0,8,4] [] [] t119038 = true := by
  decide +kernel
def t119037 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t119037_ok : checkTreeNode 11 72 11 [1,6,9,0,3,2,0,0,8,4] [10] [] t119037 = true := by
  decide +kernel
def t119036 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t119036_ok : checkTreeNode 11 72 11 [1,6,0,0,3,2,10,8,9,4] [] [] t119036 = true := by
  decide +kernel
def t119035 : CertTree := (.conflictDup 3 5 8 10)
theorem t119035_ok : checkTreeNode 11 72 11 [1,6,0,10,3,2,0,8,9,4] [] [] t119035 = true := by
  decide +kernel
def t119034 : CertTree := (.conflictDup 0 3 7 9)
theorem t119034_ok : checkTreeNode 11 72 11 [1,6,10,0,3,2,0,8,9,4] [] [] t119034 = true := by
  decide +kernel
def t119033 : CertTree := (.dual 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] [])
theorem t119033_ok : checkTreeNode 11 72 11 [1,6,0,0,3,2,0,8,9,4] [10] [] t119033 = true := by
  decide +kernel
def t119032 : CertTree := (.conflictDup 3 6 8 10)
theorem t119032_ok : checkTreeNode 11 72 11 [1,6,0,9,3,2,0,8,10,4] [] [] t119032 = true := by
  decide +kernel
def t119031 : CertTree := (.conflictDup 3 5 5 7)
theorem t119031_ok : checkTreeNode 11 72 11 [1,6,0,9,3,2,10,8,0,4] [] [] t119031 = true := by
  decide +kernel
def t119030 : CertTree := (.dual 8 [(1,p 0x54a4a0990730839439c8),(3,p 0x4a52)] [])
theorem t119030_ok : checkTreeNode 11 72 11 [1,6,10,9,3,2,0,8,0,4] [] [] t119030 = true := by
  decide +kernel
def t119029 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t119029_ok : checkTreeNode 11 72 11 [1,6,0,9,3,2,0,8,0,4] [10] [] t119029 = true := by
  decide +kernel
def t119028 : CertTree := (.branch false t156246 [(3,t156247),(6,t156248)])
theorem t119028_ok : checkTreeNode 11 72 11 [1,6,9,0,3,2,0,8,10,4] [] [] t119028 = true := by
  dsimp only [t119028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156246_ok,t156247_ok,t156248_ok]
  decide +kernel
def t119027 : CertTree := (.conflictDup 1 3 4 7)
theorem t119027_ok : checkTreeNode 11 72 11 [1,6,9,0,3,2,10,8,0,4] [] [] t119027 = true := by
  decide +kernel
def t119026 : CertTree := (.conflictDup 1 3 3 6)
theorem t119026_ok : checkTreeNode 11 72 11 [1,6,9,10,3,2,0,8,0,4] [] [] t119026 = true := by
  decide +kernel
def t119025 : CertTree := (.dual 9996 [(714,p 0x54a4a0a94730a39478e41862083102),(715,p 0x2a4a50)] [])
theorem t119025_ok : checkTreeNode 11 72 11 [1,6,9,0,3,2,0,8,0,4] [10] [] t119025 = true := by
  decide +kernel
def t119024 : CertTree := (.advance 3 5 t156245)
theorem t119024_ok : checkTreeNode 11 72 11 [1,6,0,8,3,2,0,9,10,4] [] [] t119024 = true := by
  dsimp only [t119024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156245_ok]
  decide +kernel
def t119023 : CertTree := (.dual 9998 [(769,p 0x15292814938a4984a4a3c618830c2),(3077,p 0x4a52)] [])
theorem t119023_ok : checkTreeNode 11 72 11 [1,6,0,8,3,2,10,9,0,4] [] [] t119023 = true := by
  decide +kernel
def t119022 : CertTree := (.dual 10001 [(2000,p 0x2a525044839839ca),(667,p 0x2a4a50)] [])
theorem t119022_ok : checkTreeNode 11 72 11 [1,6,10,8,3,2,0,9,0,4] [] [] t119022 = true := by
  decide +kernel
def t119021 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t119021_ok : checkTreeNode 11 72 11 [1,6,0,8,3,2,0,9,0,4] [10] [] t119021 = true := by
  decide +kernel
def t119020 : CertTree := (.branch false t156242 [(3,t156243),(6,t156244)])
theorem t119020_ok : checkTreeNode 11 72 11 [1,6,8,0,3,2,0,10,9,4] [] [] t119020 = true := by
  dsimp only [t119020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156242_ok,t156243_ok,t156244_ok]
  decide +kernel
def t119019 : CertTree := (.conflictDup 0 3 4 7)
theorem t119019_ok : checkTreeNode 11 72 11 [1,6,8,0,3,2,10,0,9,4] [] [] t119019 = true := by
  decide +kernel
def t119018 : CertTree := (.conflictDup 3 5 8 10)
theorem t119018_ok : checkTreeNode 11 72 11 [1,6,8,10,3,2,0,0,9,4] [] [] t119018 = true := by
  decide +kernel
def t119017 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t119017_ok : checkTreeNode 11 72 11 [1,6,8,0,3,2,0,0,9,4] [10] [] t119017 = true := by
  decide +kernel
def t119016 : CertTree := (.conflictDup 1 3 8 10)
theorem t119016_ok : checkTreeNode 11 72 11 [1,6,8,0,3,2,0,9,10,4] [] [] t119016 = true := by
  decide +kernel
def t119015 : CertTree := (.conflictDup 0 3 4 7)
theorem t119015_ok : checkTreeNode 11 72 11 [1,6,8,0,3,2,10,9,0,4] [] [] t119015 = true := by
  decide +kernel
def t119014 : CertTree := (.conflictDup 0 3 3 6)
theorem t119014_ok : checkTreeNode 11 72 11 [1,6,8,10,3,2,0,9,0,4] [] [] t119014 = true := by
  decide +kernel
def t119013 : CertTree := (.dual 9996 [(714,p 0x54a4a0a94730a39478e41862083102),(715,p 0x2a4a50)] [])
theorem t119013_ok : checkTreeNode 11 72 11 [1,6,8,0,3,2,0,9,0,4] [10] [] t119013 = true := by
  decide +kernel
def t80607 : CertTree := (.conflictDup 5 7 8 10)
theorem t80607_ok : checkTreeNode 11 72 10 [1,0,8,0,3,2,9,6,7,4] [] [] t80607 = true := by
  decide +kernel
def t80606 : CertTree := (.conflictDup 2 4 7 10)
theorem t80606_ok : checkTreeNode 11 72 10 [1,0,8,9,3,2,0,6,7,4] [] [] t80606 = true := by
  decide +kernel
def t80605 : CertTree := (.conflictDup 1 3 7 10)
theorem t80605_ok : checkTreeNode 11 72 10 [1,9,8,0,3,2,0,6,7,4] [] [] t80605 = true := by
  decide +kernel
def t80604 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80604_ok : checkTreeNode 11 72 10 [1,0,8,0,3,2,0,6,7,4] [9] [] t80604 = true := by
  decide +kernel
def t80603 : CertTree := (.branch false t119078 [(2,t119079),(3,t119080),(6,t119081)])
theorem t80603_ok : checkTreeNode 11 72 10 [1,8,0,0,3,2,0,6,7,4] [] [] t80603 = true := by
  dsimp only [t80603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119078_ok,t119079_ok,t119080_ok,t119081_ok]
  decide +kernel
def t80602 : CertTree := (.conflictDup 4 7 7 9)
theorem t80602_ok : checkTreeNode 11 72 10 [1,0,7,0,3,2,9,6,8,4] [] [] t80602 = true := by
  decide +kernel
def t80601 : CertTree := (.conflictDup 3 5 8 10)
theorem t80601_ok : checkTreeNode 11 72 10 [1,0,7,9,3,2,0,6,8,4] [] [] t80601 = true := by
  decide +kernel
def t80600 : CertTree := (.advance 0 2 t119077)
theorem t80600_ok : checkTreeNode 11 72 10 [1,9,7,0,3,2,0,6,8,4] [] [] t80600 = true := by
  dsimp only [t80600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119077_ok]
  decide +kernel
def t80599 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80599_ok : checkTreeNode 11 72 10 [1,0,7,0,3,2,0,6,8,4] [9] [] t80599 = true := by
  decide +kernel
def t80598 : CertTree := (.branch false t119073 [(3,t119074),(6,t119075),(8,t119076)])
theorem t80598_ok : checkTreeNode 11 72 10 [1,8,7,0,3,2,0,6,0,4] [] [] t80598 = true := by
  dsimp only [t80598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119073_ok,t119074_ok,t119075_ok,t119076_ok]
  decide +kernel
def t80597 : CertTree := (.branch false t119069 [(2,t119070),(3,t119071),(6,t119072)])
theorem t80597_ok : checkTreeNode 11 72 10 [1,7,0,0,3,2,0,6,9,4] [] [] t80597 = true := by
  dsimp only [t80597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119069_ok,t119070_ok,t119071_ok,t119072_ok]
  decide +kernel
def t80596 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t80596_ok : checkTreeNode 11 72 10 [1,7,0,0,3,2,9,6,0,4] [] [] t80596 = true := by
  decide +kernel
def t80595 : CertTree := (.branch false t119065 [(2,t119066),(6,t119067),(8,t119068)])
theorem t80595_ok : checkTreeNode 11 72 10 [1,7,0,9,3,2,0,6,0,4] [] [] t80595 = true := by
  dsimp only [t80595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119065_ok,t119066_ok,t119067_ok,t119068_ok]
  decide +kernel
def t80594 : CertTree := (.branch false t119061 [(3,t119062),(6,t119063),(8,t119064)])
theorem t80594_ok : checkTreeNode 11 72 10 [1,7,9,0,3,2,0,6,0,4] [] [] t80594 = true := by
  dsimp only [t80594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119061_ok,t119062_ok,t119063_ok,t119064_ok]
  decide +kernel
def t80593 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t80593_ok : checkTreeNode 11 72 10 [1,7,0,0,3,2,0,6,0,4] [9] [] t80593 = true := by
  decide +kernel
def t80592 : CertTree := (.conflictDup 5 7 8 10)
theorem t80592_ok : checkTreeNode 11 72 10 [1,0,6,0,3,2,9,8,7,4] [] [] t80592 = true := by
  decide +kernel
def t80591 : CertTree := (.conflictDup 2 4 7 9)
theorem t80591_ok : checkTreeNode 11 72 10 [1,0,6,9,3,2,0,8,7,4] [] [] t80591 = true := by
  decide +kernel
def t80590 : CertTree := (.conflictDup 1 3 7 9)
theorem t80590_ok : checkTreeNode 11 72 10 [1,9,6,0,3,2,0,8,7,4] [] [] t80590 = true := by
  decide +kernel
def t80589 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t80589_ok : checkTreeNode 11 72 10 [1,0,6,0,3,2,0,8,7,4] [9] [] t80589 = true := by
  decide +kernel
def t80588 : CertTree := (.dual 9998 [(833,p 0xd1883122082),(834,p 0xb10830e1882),(416,p 0x14840e1882)] [])
theorem t80588_ok : checkTreeNode 11 72 10 [1,0,6,0,3,2,8,9,7,4] [] [] t80588 = true := by
  decide +kernel
def t80587 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t80587_ok : checkTreeNode 11 72 10 [1,0,6,9,3,2,8,0,7,4] [] [] t80587 = true := by
  decide +kernel
def t80586 : CertTree := (.conflictDup 0 2 5 7)
theorem t80586_ok : checkTreeNode 11 72 10 [1,9,6,0,3,2,8,0,7,4] [] [] t80586 = true := by
  decide +kernel
def t80585 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t80585_ok : checkTreeNode 11 72 10 [1,0,6,0,3,2,8,0,7,4] [9] [] t80585 = true := by
  decide +kernel
def t80584 : CertTree := (.branch false t119057 [(3,t119058),(6,t119059),(7,t119060)])
theorem t80584_ok : checkTreeNode 11 72 10 [1,8,6,0,3,2,0,0,7,4] [] [] t80584 = true := by
  dsimp only [t80584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119057_ok,t119058_ok,t119059_ok,t119060_ok]
  decide +kernel
def t80583 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t80583_ok : checkTreeNode 11 72 10 [1,0,6,0,3,2,9,7,8,4] [] [] t80583 = true := by
  decide +kernel
def t80582 : CertTree := (.conflictDup 3 5 8 10)
theorem t80582_ok : checkTreeNode 11 72 10 [1,0,6,9,3,2,0,7,8,4] [] [] t80582 = true := by
  decide +kernel
def t80581 : CertTree := (.conflictDup 1 3 7 9)
theorem t80581_ok : checkTreeNode 11 72 10 [1,9,6,0,3,2,0,7,8,4] [] [] t80581 = true := by
  decide +kernel
def t80580 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80580_ok : checkTreeNode 11 72 10 [1,0,6,0,3,2,0,7,8,4] [9] [] t80580 = true := by
  decide +kernel
def t80579 : CertTree := (.branch false t119053 [(3,t119054),(6,t119055),(8,t119056)])
theorem t80579_ok : checkTreeNode 11 72 10 [1,8,6,0,3,2,0,7,0,4] [] [] t80579 = true := by
  dsimp only [t80579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119053_ok,t119054_ok,t119055_ok,t119056_ok]
  decide +kernel
def t80578 : CertTree := (.conflictDup 1 3 8 10)
theorem t80578_ok : checkTreeNode 11 72 10 [1,7,6,0,3,2,0,0,9,4] [] [] t80578 = true := by
  decide +kernel
def t80577 : CertTree := (.branch false t119049 [(3,t119050),(6,t119051),(8,t119052)])
theorem t80577_ok : checkTreeNode 11 72 10 [1,7,6,0,3,2,0,9,0,4] [] [] t80577 = true := by
  dsimp only [t80577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119049_ok,t119050_ok,t119051_ok,t119052_ok]
  decide +kernel
def t80576 : CertTree := (.conflictDup 0 3 4 7)
theorem t80576_ok : checkTreeNode 11 72 10 [1,7,6,0,3,2,9,0,0,4] [] [] t80576 = true := by
  decide +kernel
def t80575 : CertTree := (.conflictDup 0 3 3 6)
theorem t80575_ok : checkTreeNode 11 72 10 [1,7,6,9,3,2,0,0,0,4] [] [] t80575 = true := by
  decide +kernel
def t80574 : CertTree := (.dual 9998 [(714,p 0xaaaa94730a39478e41862083102),(715,p 0x2a4a10)] [])
theorem t80574_ok : checkTreeNode 11 72 10 [1,7,6,0,3,2,0,0,0,4] [9] [] t80574 = true := by
  decide +kernel
def t80573 : CertTree := (.branch false t119045 [(2,t119046),(3,t119047),(6,t119048)])
theorem t80573_ok : checkTreeNode 11 72 10 [1,6,0,0,3,2,0,9,8,4] [] [] t80573 = true := by
  dsimp only [t80573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119045_ok,t119046_ok,t119047_ok,t119048_ok]
  decide +kernel
def t80572 : CertTree := (.branch false t119041 [(2,t119042),(3,t119043),(7,t119044)])
theorem t80572_ok : checkTreeNode 11 72 10 [1,6,0,0,3,2,9,0,8,4] [] [] t80572 = true := by
  dsimp only [t80572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119041_ok,t119042_ok,t119043_ok,t119044_ok]
  decide +kernel
def t80571 : CertTree := (.conflictDup 3 5 8 10)
theorem t80571_ok : checkTreeNode 11 72 10 [1,6,0,9,3,2,0,0,8,4] [] [] t80571 = true := by
  decide +kernel
def t80570 : CertTree := (.branch false t119037 [(3,t119038),(6,t119039),(7,t119040)])
theorem t80570_ok : checkTreeNode 11 72 10 [1,6,9,0,3,2,0,0,8,4] [] [] t80570 = true := by
  dsimp only [t80570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119037_ok,t119038_ok,t119039_ok,t119040_ok]
  decide +kernel
def t80569 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t80569_ok : checkTreeNode 11 72 10 [1,6,0,0,3,2,0,0,8,4] [9] [] t80569 = true := by
  decide +kernel
def t80568 : CertTree := (.branch false t119033 [(2,t119034),(3,t119035),(6,t119036)])
theorem t80568_ok : checkTreeNode 11 72 10 [1,6,0,0,3,2,0,8,9,4] [] [] t80568 = true := by
  dsimp only [t80568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119033_ok,t119034_ok,t119035_ok,t119036_ok]
  decide +kernel
def t80567 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t80567_ok : checkTreeNode 11 72 10 [1,6,0,0,3,2,9,8,0,4] [] [] t80567 = true := by
  decide +kernel
def t80566 : CertTree := (.branch false t119029 [(2,t119030),(6,t119031),(8,t119032)])
theorem t80566_ok : checkTreeNode 11 72 10 [1,6,0,9,3,2,0,8,0,4] [] [] t80566 = true := by
  dsimp only [t80566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119029_ok,t119030_ok,t119031_ok,t119032_ok]
  decide +kernel
def t80565 : CertTree := (.branch false t119025 [(3,t119026),(6,t119027),(8,t119028)])
theorem t80565_ok : checkTreeNode 11 72 10 [1,6,9,0,3,2,0,8,0,4] [] [] t80565 = true := by
  dsimp only [t80565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119025_ok,t119026_ok,t119027_ok,t119028_ok]
  decide +kernel
def t80564 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t80564_ok : checkTreeNode 11 72 10 [1,6,0,0,3,2,0,8,0,4] [9] [] t80564 = true := by
  decide +kernel
def t80563 : CertTree := (.conflictDup 4 7 8 10)
theorem t80563_ok : checkTreeNode 11 72 10 [1,6,0,0,3,2,8,0,9,4] [] [] t80563 = true := by
  decide +kernel
def t80562 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t80562_ok : checkTreeNode 11 72 10 [1,6,0,0,3,2,8,9,0,4] [] [] t80562 = true := by
  decide +kernel
def t80561 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210)] [])
theorem t80561_ok : checkTreeNode 11 72 10 [1,6,0,9,3,2,8,0,0,4] [] [] t80561 = true := by
  decide +kernel
def t80560 : CertTree := (.dual 10006 [(556,p 0x555290714830a41488e41862083102),(1666,p 0x5484202108),(1111,p 0x264210)] [])
theorem t80560_ok : checkTreeNode 11 72 10 [1,6,9,0,3,2,8,0,0,4] [] [] t80560 = true := by
  decide +kernel
def t80559 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t80559_ok : checkTreeNode 11 72 10 [1,6,0,0,3,2,8,0,0,4] [9] [] t80559 = true := by
  decide +kernel
def t80558 : CertTree := (.conflictDup 3 6 8 10)
theorem t80558_ok : checkTreeNode 11 72 10 [1,6,0,8,3,2,0,0,9,4] [] [] t80558 = true := by
  decide +kernel
def t80557 : CertTree := (.branch false t119021 [(2,t119022),(6,t119023),(8,t119024)])
theorem t80557_ok : checkTreeNode 11 72 10 [1,6,0,8,3,2,0,9,0,4] [] [] t80557 = true := by
  dsimp only [t80557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119021_ok,t119022_ok,t119023_ok,t119024_ok]
  decide +kernel
def t80556 : CertTree := (.conflictDup 3 5 5 7)
theorem t80556_ok : checkTreeNode 11 72 10 [1,6,0,8,3,2,9,0,0,4] [] [] t80556 = true := by
  decide +kernel
def t80555 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t80555_ok : checkTreeNode 11 72 10 [1,6,9,8,3,2,0,0,0,4] [] [] t80555 = true := by
  decide +kernel
def t80554 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t80554_ok : checkTreeNode 11 72 10 [1,6,0,8,3,2,0,0,0,4] [9] [] t80554 = true := by
  decide +kernel
def t80553 : CertTree := (.branch false t119017 [(3,t119018),(6,t119019),(7,t119020)])
theorem t80553_ok : checkTreeNode 11 72 10 [1,6,8,0,3,2,0,0,9,4] [] [] t80553 = true := by
  dsimp only [t80553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119017_ok,t119018_ok,t119019_ok,t119020_ok]
  decide +kernel
def t80552 : CertTree := (.branch false t119013 [(3,t119014),(6,t119015),(8,t119016)])
theorem t80552_ok : checkTreeNode 11 72 10 [1,6,8,0,3,2,0,9,0,4] [] [] t80552 = true := by
  dsimp only [t80552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119013_ok,t119014_ok,t119015_ok,t119016_ok]
  decide +kernel
def t80551 : CertTree := (.conflictDup 1 3 4 7)
theorem t80551_ok : checkTreeNode 11 72 10 [1,6,8,0,3,2,9,0,0,4] [] [] t80551 = true := by
  decide +kernel
def t80550 : CertTree := (.conflictDup 1 3 3 6)
theorem t80550_ok : checkTreeNode 11 72 10 [1,6,8,9,3,2,0,0,0,4] [] [] t80550 = true := by
  decide +kernel
def t80549 : CertTree := (.dual 9998 [(714,p 0xaaaa94730a39478e41862083102),(715,p 0x2a4a10)] [])
theorem t80549_ok : checkTreeNode 11 72 10 [1,6,8,0,3,2,0,0,0,4] [9] [] t80549 = true := by
  decide +kernel
def t46919 : CertTree := (.conflictDup 4 7 7 9)
theorem t46919_ok : checkTreeNode 11 72 9 [1,0,0,0,3,2,8,6,7,4] [] [] t46919 = true := by
  decide +kernel
def t46918 : CertTree := (.conflictDup 3 5 8 10)
theorem t46918_ok : checkTreeNode 11 72 9 [1,0,0,8,3,2,0,6,7,4] [] [] t46918 = true := by
  decide +kernel
def t46917 : CertTree := (.branch false t80604 [(1,t80605),(3,t80606),(6,t80607)])
theorem t46917_ok : checkTreeNode 11 72 9 [1,0,8,0,3,2,0,6,7,4] [] [] t46917 = true := by
  dsimp only [t46917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80604_ok,t80605_ok,t80606_ok,t80607_ok]
  decide +kernel
def t46916 : CertTree := (.advance 0 2 t80603)
theorem t46916_ok : checkTreeNode 11 72 9 [1,8,0,0,3,2,0,6,7,4] [] [] t46916 = true := by
  dsimp only [t46916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80603_ok]
  decide +kernel
def t46915 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t46915_ok : checkTreeNode 11 72 9 [1,0,0,0,3,2,0,6,7,4] [8] [] t46915 = true := by
  decide +kernel
def t46914 : CertTree := (.branch false t80599 [(1,t80600),(3,t80601),(6,t80602)])
theorem t46914_ok : checkTreeNode 11 72 9 [1,0,7,0,3,2,0,6,8,4] [] [] t46914 = true := by
  dsimp only [t46914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80599_ok,t80600_ok,t80601_ok,t80602_ok]
  decide +kernel
def t46913 : CertTree := (.dual 40 [(2,p 0x54a4a0524e29261492911c831a3082),(5,p 0x2a525014840e1882)] [])
theorem t46913_ok : checkTreeNode 11 72 9 [1,0,7,0,3,2,8,6,0,4] [] [] t46913 = true := by
  decide +kernel
def t46912 : CertTree := (.dual 4 [(1,p 0x1529282239cc1ce50e1882)] [])
theorem t46912_ok : checkTreeNode 11 72 9 [1,0,7,8,3,2,0,6,0,4] [] [] t46912 = true := by
  decide +kernel
def t46911 : CertTree := (.advance 0 2 t80598)
theorem t46911_ok : checkTreeNode 11 72 9 [1,8,7,0,3,2,0,6,0,4] [] [] t46911 = true := by
  dsimp only [t46911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80598_ok]
  decide +kernel
def t46910 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t46910_ok : checkTreeNode 11 72 9 [1,0,7,0,3,2,0,6,0,4] [8] [] t46910 = true := by
  decide +kernel
def t46909 : CertTree := (.branch false t80593 [(2,t80594),(3,t80595),(6,t80596),(8,t80597)])
theorem t46909_ok : checkTreeNode 11 72 9 [1,7,0,0,3,2,0,6,0,4] [] [] t46909 = true := by
  dsimp only [t46909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80593_ok,t80594_ok,t80595_ok,t80596_ok,t80597_ok]
  decide +kernel
def t46908 : CertTree := (.branch false t80589 [(1,t80590),(3,t80591),(6,t80592)])
theorem t46908_ok : checkTreeNode 11 72 9 [1,0,6,0,3,2,0,8,7,4] [] [] t46908 = true := by
  dsimp only [t46908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80589_ok,t80590_ok,t80591_ok,t80592_ok]
  decide +kernel
def t46907 : CertTree := (.branch false t80585 [(1,t80586),(3,t80587),(7,t80588)])
theorem t46907_ok : checkTreeNode 11 72 9 [1,0,6,0,3,2,8,0,7,4] [] [] t46907 = true := by
  dsimp only [t46907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80585_ok,t80586_ok,t80587_ok,t80588_ok]
  decide +kernel
def t46906 : CertTree := (.conflictDup 3 5 8 10)
theorem t46906_ok : checkTreeNode 11 72 9 [1,0,6,8,3,2,0,0,7,4] [] [] t46906 = true := by
  decide +kernel
def t46905 : CertTree := (.advance 0 2 t80584)
theorem t46905_ok : checkTreeNode 11 72 9 [1,8,6,0,3,2,0,0,7,4] [] [] t46905 = true := by
  dsimp only [t46905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80584_ok]
  decide +kernel
def t46904 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t46904_ok : checkTreeNode 11 72 9 [1,0,6,0,3,2,0,0,7,4] [8] [] t46904 = true := by
  decide +kernel
def t46903 : CertTree := (.branch false t80580 [(1,t80581),(3,t80582),(6,t80583)])
theorem t46903_ok : checkTreeNode 11 72 9 [1,0,6,0,3,2,0,7,8,4] [] [] t46903 = true := by
  dsimp only [t46903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80580_ok,t80581_ok,t80582_ok,t80583_ok]
  decide +kernel
def t46902 : CertTree := (.dual 40 [(2,p 0x54a4a0524e29261492911c831a3082),(5,p 0x2a525014840e1882)] [])
theorem t46902_ok : checkTreeNode 11 72 9 [1,0,6,0,3,2,8,7,0,4] [] [] t46902 = true := by
  decide +kernel
def t46901 : CertTree := (.dual 4 [(1,p 0x1529282239cc1ce50e1882)] [])
theorem t46901_ok : checkTreeNode 11 72 9 [1,0,6,8,3,2,0,7,0,4] [] [] t46901 = true := by
  decide +kernel
def t46900 : CertTree := (.advance 0 2 t80579)
theorem t46900_ok : checkTreeNode 11 72 9 [1,8,6,0,3,2,0,7,0,4] [] [] t46900 = true := by
  dsimp only [t46900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80579_ok]
  decide +kernel
def t46899 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t46899_ok : checkTreeNode 11 72 9 [1,0,6,0,3,2,0,7,0,4] [8] [] t46899 = true := by
  decide +kernel
def t46898 : CertTree := (.branch false t80574 [(3,t80575),(6,t80576),(7,t80577),(8,t80578)])
theorem t46898_ok : checkTreeNode 11 72 9 [1,7,6,0,3,2,0,0,0,4] [] [] t46898 = true := by
  dsimp only [t46898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80574_ok,t80575_ok,t80576_ok,t80577_ok,t80578_ok]
  decide +kernel
def t46897 : CertTree := (.branch false t80569 [(2,t80570),(3,t80571),(6,t80572),(7,t80573)])
theorem t46897_ok : checkTreeNode 11 72 9 [1,6,0,0,3,2,0,0,8,4] [] [] t46897 = true := by
  dsimp only [t46897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80569_ok,t80570_ok,t80571_ok,t80572_ok,t80573_ok]
  decide +kernel
def t46896 : CertTree := (.branch false t80564 [(2,t80565),(3,t80566),(6,t80567),(8,t80568)])
theorem t46896_ok : checkTreeNode 11 72 9 [1,6,0,0,3,2,0,8,0,4] [] [] t46896 = true := by
  dsimp only [t46896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80564_ok,t80565_ok,t80566_ok,t80567_ok,t80568_ok]
  decide +kernel
def t46895 : CertTree := (.branch false t80559 [(2,t80560),(3,t80561),(7,t80562),(8,t80563)])
theorem t46895_ok : checkTreeNode 11 72 9 [1,6,0,0,3,2,8,0,0,4] [] [] t46895 = true := by
  dsimp only [t46895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80559_ok,t80560_ok,t80561_ok,t80562_ok,t80563_ok]
  decide +kernel
def t46894 : CertTree := (.branch false t80554 [(2,t80555),(6,t80556),(7,t80557),(8,t80558)])
theorem t46894_ok : checkTreeNode 11 72 9 [1,6,0,8,3,2,0,0,0,4] [] [] t46894 = true := by
  dsimp only [t46894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80554_ok,t80555_ok,t80556_ok,t80557_ok,t80558_ok]
  decide +kernel
def t46893 : CertTree := (.branch false t80549 [(3,t80550),(6,t80551),(7,t80552),(8,t80553)])
theorem t46893_ok : checkTreeNode 11 72 9 [1,6,8,0,3,2,0,0,0,4] [] [] t46893 = true := by
  dsimp only [t46893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80549_ok,t80550_ok,t80551_ok,t80552_ok,t80553_ok]
  decide +kernel
def t46892 : CertTree := (.dual 9998 [(571,p 0x1555528e614728f34618830c2),(858,p 0x1554f1ce60e728d1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t46892_ok : checkTreeNode 11 72 9 [1,6,0,0,3,2,0,0,0,4] [8] [] t46892 = true := by
  decide +kernel
def t23442 : CertTree := (.branch false t46915 [(1,t46916),(2,t46917),(3,t46918),(6,t46919)])
theorem t23442_ok : checkTreeNode 11 72 8 [1,0,0,0,3,2,0,6,7,4] [] [] t23442 = true := by
  dsimp only [t23442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46915_ok,t46916_ok,t46917_ok,t46918_ok,t46919_ok]
  decide +kernel
def t23441 : CertTree := (.dual 10005 [(556,p 0xa94940a49c524c29251e69a3082),(555,p 0x1529281a38e1882),(556,p 0x1529281638e1882)] [])
theorem t23441_ok : checkTreeNode 11 72 8 [1,0,0,0,3,2,7,6,0,4] [] [] t23441 = true := by
  decide +kernel
def t23440 : CertTree := (.dual 10003 [(755,p 0xa94941528e612728839069a3082),(188,p 0xa92940739c38a1082),(755,p 0x5494a038a1082),(189,p 0x29290a1082)] [])
theorem t23440_ok : checkTreeNode 11 72 8 [1,0,0,7,3,2,0,6,0,4] [] [] t23440 = true := by
  decide +kernel
def t23439 : CertTree := (.branch false t46910 [(1,t46911),(3,t46912),(6,t46913),(8,t46914)])
theorem t23439_ok : checkTreeNode 11 72 8 [1,0,7,0,3,2,0,6,0,4] [] [] t23439 = true := by
  dsimp only [t23439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46910_ok,t46911_ok,t46912_ok,t46913_ok,t46914_ok]
  decide +kernel
def t23438 : CertTree := (.advance 0 2 t46909)
theorem t23438_ok : checkTreeNode 11 72 8 [1,7,0,0,3,2,0,6,0,4] [] [] t23438 = true := by
  dsimp only [t23438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46909_ok]
  decide +kernel
def t23437 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t23437_ok : checkTreeNode 11 72 8 [1,0,0,0,3,2,0,6,0,4] [7] [] t23437 = true := by
  decide +kernel
def t23436 : CertTree := (.branch false t46904 [(1,t46905),(3,t46906),(6,t46907),(7,t46908)])
theorem t23436_ok : checkTreeNode 11 72 8 [1,0,6,0,3,2,0,0,7,4] [] [] t23436 = true := by
  dsimp only [t23436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46904_ok,t46905_ok,t46906_ok,t46907_ok,t46908_ok]
  decide +kernel
def t23435 : CertTree := (.branch false t46899 [(1,t46900),(3,t46901),(6,t46902),(8,t46903)])
theorem t23435_ok : checkTreeNode 11 72 8 [1,0,6,0,3,2,0,7,0,4] [] [] t23435 = true := by
  dsimp only [t23435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46899_ok,t46900_ok,t46901_ok,t46902_ok,t46903_ok]
  decide +kernel
def t23434 : CertTree := (.dual 9998 [(714,p 0xaaa520e290614828f1c831a3082),(1429,p 0x1521080a1082)] [])
theorem t23434_ok : checkTreeNode 11 72 8 [1,0,6,0,3,2,7,0,0,4] [] [] t23434 = true := by
  decide +kernel
def t23433 : CertTree := (.dual 10000 [(714,p 0xaaaa94730a39439c81ce31a3082),(715,p 0x1525080e1882)] [])
theorem t23433_ok : checkTreeNode 11 72 8 [1,0,6,7,3,2,0,0,0,4] [] [] t23433 = true := by
  decide +kernel
def t23432 : CertTree := (.advance 0 2 t46898)
theorem t23432_ok : checkTreeNode 11 72 8 [1,7,6,0,3,2,0,0,0,4] [] [] t23432 = true := by
  dsimp only [t23432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46898_ok]
  decide +kernel
def t23431 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t23431_ok : checkTreeNode 11 72 8 [1,0,6,0,3,2,0,0,0,4] [7] [] t23431 = true := by
  decide +kernel
def t23430 : CertTree := (.branch false t46892 [(2,t46893),(3,t46894),(6,t46895),(7,t46896),(8,t46897)])
theorem t23430_ok : checkTreeNode 11 72 8 [1,6,0,0,3,2,0,0,0,4] [] [] t23430 = true := by
  dsimp only [t23430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46892_ok,t46893_ok,t46894_ok,t46895_ok,t46896_ok,t46897_ok]
  decide +kernel
def t9134 : CertTree := (.branch false t23437 [(1,t23438),(2,t23439),(3,t23440),(6,t23441),(8,t23442)])
theorem t9134_ok : checkTreeNode 11 72 7 [1,0,0,0,3,2,0,6,0,4] [] [] t9134 = true := by
  dsimp only [t9134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23437_ok,t23438_ok,t23439_ok,t23440_ok,t23441_ok,t23442_ok]
  decide +kernel
def t9133 : CertTree := (.dual 9996 [(581,p 0x1554a41c520c29052279a3082),(407,p 0x1554841c420c21051a38e1882),(59,p 0x29291238a1082),(1162,p 0xa4a438a1082),(58,p 0x29290a1082)] [])
theorem t9133_ok : checkTreeNode 11 72 7 [1,0,0,0,3,2,6,0,0,4] [] [] t9133 = true := by
  decide +kernel
def t9132 : CertTree := (.dual 9998 [(652,p 0x1555528e614728839079a3082),(218,p 0x1544739c38a1082),(1304,p 0x54842038a1082),(217,p 0x29290a1082)] [])
theorem t9132_ok : checkTreeNode 11 72 7 [1,0,0,6,3,2,0,0,0,4] [] [] t9132 = true := by
  decide +kernel
def t9131 : CertTree := (.branch false t23431 [(1,t23432),(3,t23433),(6,t23434),(7,t23435),(8,t23436)])
theorem t9131_ok : checkTreeNode 11 72 7 [1,0,6,0,3,2,0,0,0,4] [] [] t9131 = true := by
  dsimp only [t9131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23431_ok,t23432_ok,t23433_ok,t23434_ok,t23435_ok,t23436_ok]
  decide +kernel
def t9130 : CertTree := (.advance 0 2 t23430)
theorem t9130_ok : checkTreeNode 11 72 7 [1,6,0,0,3,2,0,0,0,4] [] [] t9130 = true := by
  dsimp only [t9130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23430_ok]
  decide +kernel
end Pure11L72
