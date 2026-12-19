import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229962 : CertTree := (.conflictDup 2 6 6 10)
theorem t229962_ok : checkTreeNode 11 72 18 [1,9,11,3,12,4,17,6,2,5] [] [] t229962 = true := by
  decide +kernel
def t229961 : CertTree := (.dual 5 [(1,p 0x2641cc)] [])
theorem t229961_ok : checkTreeNode 11 72 18 [1,9,11,3,12,4,0,6,2,5] [17] [] t229961 = true := by
  decide +kernel
def t229960 : CertTree := (.conflictDup 2 6 6 10)
theorem t229960_ok : checkTreeNode 11 72 18 [1,9,11,3,12,4,17,5,2,6] [] [] t229960 = true := by
  decide +kernel
def t229959 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t229959_ok : checkTreeNode 11 72 18 [1,9,11,3,12,4,0,5,2,6] [17] [] t229959 = true := by
  decide +kernel
def t228885 : CertTree := (.branch false t229961 [(6,t229962)])
theorem t228885_ok : checkTreeNode 11 72 17 [1,9,11,3,12,4,0,6,2,5] [] [] t228885 = true := by
  dsimp only [t228885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229961_ok,t229962_ok]
  decide +kernel
def t228884 : CertTree := (.branch false t229959 [(6,t229960)])
theorem t228884_ok : checkTreeNode 11 72 17 [1,9,11,3,12,4,0,5,2,6] [] [] t228884 = true := by
  dsimp only [t228884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229959_ok,t229960_ok]
  decide +kernel
def t226557 : CertTree := (.conflictDup 0 4 6 9)
theorem t226557_ok : checkTreeNode 11 72 16 [1,10,9,3,14,4,15,6,2,5] [] [] t226557 = true := by
  decide +kernel
def t226556 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226556_ok : checkTreeNode 11 72 16 [1,10,9,3,14,4,0,6,2,5] [15] [] t226556 = true := by
  decide +kernel
def t226555 : CertTree := (.advance 4 6 t228885)
theorem t226555_ok : checkTreeNode 11 72 16 [1,9,11,3,12,4,0,6,2,5] [] [] t226555 = true := by
  dsimp only [t226555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228885_ok]
  decide +kernel
def t226554 : CertTree := (.conflictDup 1 4 6 9)
theorem t226554_ok : checkTreeNode 11 72 16 [1,10,9,3,14,4,15,5,2,6] [] [] t226554 = true := by
  decide +kernel
def t226553 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226553_ok : checkTreeNode 11 72 16 [1,10,9,3,14,4,0,5,2,6] [15] [] t226553 = true := by
  decide +kernel
def t226552 : CertTree := (.advance 4 6 t228884)
theorem t226552_ok : checkTreeNode 11 72 16 [1,9,11,3,12,4,0,5,2,6] [] [] t226552 = true := by
  dsimp only [t226552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228884_ok]
  decide +kernel
def t221967 : CertTree := (.conflictDup 1 4 6 9)
theorem t221967_ok : checkTreeNode 11 72 15 [1,10,9,3,0,4,14,6,2,5] [] [] t221967 = true := by
  decide +kernel
def t221966 : CertTree := (.branch false t226556 [(6,t226557)])
theorem t221966_ok : checkTreeNode 11 72 15 [1,10,9,3,14,4,0,6,2,5] [] [] t221966 = true := by
  dsimp only [t221966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226556_ok,t226557_ok]
  decide +kernel
def t221965 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t221965_ok : checkTreeNode 11 72 15 [1,10,9,3,0,4,0,6,2,5] [14] [] t221965 = true := by
  decide +kernel
def t221964 : CertTree := (.advance 3 5 t226555)
theorem t221964_ok : checkTreeNode 11 72 15 [1,9,11,3,12,4,0,6,2,5] [] [] t221964 = true := by
  dsimp only [t221964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226555_ok]
  decide +kernel
def t221963 : CertTree := (.conflictDup 1 3 6 8)
theorem t221963_ok : checkTreeNode 11 72 15 [1,10,9,3,0,4,14,5,2,6] [] [] t221963 = true := by
  decide +kernel
def t221962 : CertTree := (.branch false t226553 [(6,t226554)])
theorem t221962_ok : checkTreeNode 11 72 15 [1,10,9,3,14,4,0,5,2,6] [] [] t221962 = true := by
  dsimp only [t221962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226553_ok,t226554_ok]
  decide +kernel
def t221961 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t221961_ok : checkTreeNode 11 72 15 [1,10,9,3,0,4,0,5,2,6] [14] [] t221961 = true := by
  decide +kernel
def t221960 : CertTree := (.advance 3 5 t226552)
theorem t221960_ok : checkTreeNode 11 72 15 [1,9,11,3,12,4,0,5,2,6] [] [] t221960 = true := by
  dsimp only [t221960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226552_ok]
  decide +kernel
def t221959 : CertTree := (.conflictDup 3 6 7 9)
theorem t221959_ok : checkTreeNode 11 72 15 [1,5,0,3,9,4,7,14,2,8] [] [] t221959 = true := by
  decide +kernel
def t221958 : CertTree := (.conflictDup 0 3 4 7)
theorem t221958_ok : checkTreeNode 11 72 15 [1,5,14,3,9,4,7,0,2,8] [] [] t221958 = true := by
  decide +kernel
def t221957 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t221957_ok : checkTreeNode 11 72 15 [1,5,0,3,9,4,7,0,2,8] [14] [] t221957 = true := by
  decide +kernel
def t211241 : CertTree := (.branch false t221965 [(4,t221966),(6,t221967)])
theorem t211241_ok : checkTreeNode 11 72 14 [1,10,9,3,0,4,0,6,2,5] [] [] t211241 = true := by
  dsimp only [t211241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221965_ok,t221966_ok,t221967_ok]
  decide +kernel
def t211240 : CertTree := (.advance 2 4 t221964)
theorem t211240_ok : checkTreeNode 11 72 14 [1,9,11,3,12,4,0,6,2,5] [] [] t211240 = true := by
  dsimp only [t211240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221964_ok]
  decide +kernel
def t211239 : CertTree := (.conflictDup 0 4 6 8)
theorem t211239_ok : checkTreeNode 11 72 14 [1,11,6,3,0,4,13,8,2,5] [] [] t211239 = true := by
  decide +kernel
def t211238 : CertTree := (.conflictDup 1 3 4 6)
theorem t211238_ok : checkTreeNode 11 72 14 [1,11,6,3,13,4,0,8,2,5] [] [] t211238 = true := by
  decide +kernel
def t211237 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t211237_ok : checkTreeNode 11 72 14 [1,11,6,3,0,4,0,8,2,5] [13] [] t211237 = true := by
  decide +kernel
def t211236 : CertTree := (.conflictDup 0 4 7 10)
theorem t211236_ok : checkTreeNode 11 72 14 [1,10,6,3,0,4,8,13,2,5] [] [] t211236 = true := by
  decide +kernel
def t211235 : CertTree := (.conflictDup 0 3 4 6)
theorem t211235_ok : checkTreeNode 11 72 14 [1,10,6,3,13,4,8,0,2,5] [] [] t211235 = true := by
  decide +kernel
def t211234 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t211234_ok : checkTreeNode 11 72 14 [1,10,6,3,0,4,8,0,2,5] [13] [] t211234 = true := by
  decide +kernel
def t211233 : CertTree := (.branch false t221961 [(4,t221962),(6,t221963)])
theorem t211233_ok : checkTreeNode 11 72 14 [1,10,9,3,0,4,0,5,2,6] [] [] t211233 = true := by
  dsimp only [t211233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221961_ok,t221962_ok,t221963_ok]
  decide +kernel
def t211232 : CertTree := (.advance 2 4 t221960)
theorem t211232_ok : checkTreeNode 11 72 14 [1,9,11,3,12,4,0,5,2,6] [] [] t211232 = true := by
  dsimp only [t211232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221960_ok]
  decide +kernel
def t211231 : CertTree := (.conflictDup 1 4 7 10)
theorem t211231_ok : checkTreeNode 11 72 14 [1,11,7,3,0,4,5,13,2,6] [] [] t211231 = true := by
  decide +kernel
def t211230 : CertTree := (.conflictDup 0 4 4 7)
theorem t211230_ok : checkTreeNode 11 72 14 [1,11,7,3,13,4,5,0,2,6] [] [] t211230 = true := by
  decide +kernel
def t211229 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t211229_ok : checkTreeNode 11 72 14 [1,11,7,3,0,4,5,0,2,6] [13] [] t211229 = true := by
  decide +kernel
def t211228 : CertTree := (.conflictDup 0 4 6 9)
theorem t211228_ok : checkTreeNode 11 72 14 [1,5,13,3,11,4,12,8,2,7] [] [] t211228 = true := by
  decide +kernel
def t211227 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211227_ok : checkTreeNode 11 72 14 [1,5,0,3,11,4,12,8,2,7] [13] [] t211227 = true := by
  decide +kernel
def t211226 : CertTree := (.conflictDup 4 7 7 10)
theorem t211226_ok : checkTreeNode 11 72 14 [1,5,0,3,8,4,10,13,2,7] [] [] t211226 = true := by
  decide +kernel
def t211225 : CertTree := (.conflictDup 0 4 4 7)
theorem t211225_ok : checkTreeNode 11 72 14 [1,5,13,3,8,4,10,0,2,7] [] [] t211225 = true := by
  decide +kernel
def t211224 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211224_ok : checkTreeNode 11 72 14 [1,5,0,3,8,4,10,0,2,7] [13] [] t211224 = true := by
  decide +kernel
def t211223 : CertTree := (.conflictDup 1 4 6 9)
theorem t211223_ok : checkTreeNode 11 72 14 [1,5,13,3,11,4,12,7,2,8] [] [] t211223 = true := by
  decide +kernel
def t211222 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211222_ok : checkTreeNode 11 72 14 [1,5,0,3,11,4,12,7,2,8] [13] [] t211222 = true := by
  decide +kernel
def t211221 : CertTree := (.branch false t221957 [(2,t221958),(7,t221959)])
theorem t211221_ok : checkTreeNode 11 72 14 [1,5,0,3,9,4,7,0,2,8] [] [] t211221 = true := by
  dsimp only [t211221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221957_ok,t221958_ok,t221959_ok]
  decide +kernel
def t211220 : CertTree := (.conflictDup 0 3 7 9)
theorem t211220_ok : checkTreeNode 11 72 14 [1,5,9,3,0,4,7,13,2,8] [] [] t211220 = true := by
  decide +kernel
def t211219 : CertTree := (.conflictDup 1 4 4 6)
theorem t211219_ok : checkTreeNode 11 72 14 [1,5,9,3,13,4,7,0,2,8] [] [] t211219 = true := by
  decide +kernel
def t211218 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t211218_ok : checkTreeNode 11 72 14 [1,5,9,3,0,4,7,0,2,8] [13] [] t211218 = true := by
  decide +kernel
def t190295 : CertTree := (.advance 7 10 t211241)
theorem t190295_ok : checkTreeNode 11 72 13 [1,10,9,3,0,4,0,6,2,5] [] [] t190295 = true := by
  dsimp only [t190295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211241_ok]
  decide +kernel
def t190294 : CertTree := (.conflictDup 3 6 6 9)
theorem t190294_ok : checkTreeNode 11 72 13 [1,9,0,3,12,4,11,6,2,5] [] [] t190294 = true := by
  decide +kernel
def t190293 : CertTree := (.conflictDup 1 4 6 10)
theorem t190293_ok : checkTreeNode 11 72 13 [1,9,12,3,0,4,11,6,2,5] [] [] t190293 = true := by
  decide +kernel
def t190292 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190292_ok : checkTreeNode 11 72 13 [1,9,0,3,0,4,11,6,2,5] [12] [] t190292 = true := by
  decide +kernel
def t190291 : CertTree := (.conflictDup 3 6 6 8)
theorem t190291_ok : checkTreeNode 11 72 13 [1,9,0,3,11,4,12,6,2,5] [] [] t190291 = true := by
  decide +kernel
def t190290 : CertTree := (.conflictDup 2 4 4 6)
theorem t190290_ok : checkTreeNode 11 72 13 [1,9,12,3,11,4,0,6,2,5] [] [] t190290 = true := by
  decide +kernel
def t190289 : CertTree := (.dual 10004 [(78,p 0xa94730939449c834618828c2),(310,p 0x54939839ca2c418820c2),(620,p 0x2a49cc2c418820c2),(310,p 0x2a41cc2c418820c2),(232,p 0x739c20c6)] [])
theorem t190289_ok : checkTreeNode 11 72 13 [1,9,0,3,11,4,0,6,2,5] [12] [] t190289 = true := by
  decide +kernel
def t190288 : CertTree := (.conflictDup 1 3 6 9)
theorem t190288_ok : checkTreeNode 11 72 13 [1,9,11,3,0,4,12,6,2,5] [] [] t190288 = true := by
  decide +kernel
def t190287 : CertTree := (.advance 7 10 t211240)
theorem t190287_ok : checkTreeNode 11 72 13 [1,9,11,3,12,4,0,6,2,5] [] [] t190287 = true := by
  dsimp only [t190287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211240_ok]
  decide +kernel
def t190286 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t190286_ok : checkTreeNode 11 72 13 [1,9,11,3,0,4,0,6,2,5] [12] [] t190286 = true := by
  decide +kernel
def t190285 : CertTree := (.conflictDup 3 5 7 9)
theorem t190285_ok : checkTreeNode 11 72 13 [1,8,0,3,11,4,6,12,2,5] [] [] t190285 = true := by
  decide +kernel
def t190284 : CertTree := (.conflictDup 0 3 4 7)
theorem t190284_ok : checkTreeNode 11 72 13 [1,8,12,3,11,4,6,0,2,5] [] [] t190284 = true := by
  decide +kernel
def t190283 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2)] [])
theorem t190283_ok : checkTreeNode 11 72 13 [1,8,0,3,11,4,6,0,2,5] [12] [] t190283 = true := by
  decide +kernel
def t190282 : CertTree := (.conflictDup 1 3 7 10)
theorem t190282_ok : checkTreeNode 11 72 13 [1,8,11,3,0,4,6,12,2,5] [] [] t190282 = true := by
  decide +kernel
def t190281 : CertTree := (.conflictDup 1 4 4 7)
theorem t190281_ok : checkTreeNode 11 72 13 [1,8,11,3,12,4,6,0,2,5] [] [] t190281 = true := by
  decide +kernel
def t190280 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t190280_ok : checkTreeNode 11 72 13 [1,8,11,3,0,4,6,0,2,5] [12] [] t190280 = true := by
  decide +kernel
def t190279 : CertTree := (.branch false t211237 [(4,t211238),(6,t211239)])
theorem t190279_ok : checkTreeNode 11 72 13 [1,11,6,3,0,4,0,8,2,5] [] [] t190279 = true := by
  dsimp only [t190279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211237_ok,t211238_ok,t211239_ok]
  decide +kernel
def t190278 : CertTree := (.branch false t211234 [(4,t211235),(7,t211236)])
theorem t190278_ok : checkTreeNode 11 72 13 [1,10,6,3,0,4,8,0,2,5] [] [] t190278 = true := by
  dsimp only [t190278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211234_ok,t211235_ok,t211236_ok]
  decide +kernel
def t190277 : CertTree := (.advance 7 10 t211233)
theorem t190277_ok : checkTreeNode 11 72 13 [1,10,9,3,0,4,0,5,2,6] [] [] t190277 = true := by
  dsimp only [t190277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211233_ok]
  decide +kernel
def t190276 : CertTree := (.dual 10001 [(667,p 0x2c418820c2),(2666,p 0x20c6)] [])
theorem t190276_ok : checkTreeNode 11 72 13 [1,9,0,3,11,4,12,5,2,6] [] [] t190276 = true := by
  decide +kernel
def t190275 : CertTree := (.conflictDup 2 4 4 6)
theorem t190275_ok : checkTreeNode 11 72 13 [1,9,12,3,11,4,0,5,2,6] [] [] t190275 = true := by
  decide +kernel
def t190274 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t190274_ok : checkTreeNode 11 72 13 [1,9,0,3,11,4,0,5,2,6] [12] [] t190274 = true := by
  decide +kernel
def t190273 : CertTree := (.conflictDup 1 4 5 9)
theorem t190273_ok : checkTreeNode 11 72 13 [1,9,11,3,0,4,12,5,2,6] [] [] t190273 = true := by
  decide +kernel
def t190272 : CertTree := (.advance 7 10 t211232)
theorem t190272_ok : checkTreeNode 11 72 13 [1,9,11,3,12,4,0,5,2,6] [] [] t190272 = true := by
  dsimp only [t190272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211232_ok]
  decide +kernel
def t190271 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t190271_ok : checkTreeNode 11 72 13 [1,9,11,3,0,4,0,5,2,6] [12] [] t190271 = true := by
  decide +kernel
def t190270 : CertTree := (.branch false t211229 [(4,t211230),(7,t211231)])
theorem t190270_ok : checkTreeNode 11 72 13 [1,11,7,3,0,4,5,0,2,6] [] [] t190270 = true := by
  dsimp only [t190270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211229_ok,t211230_ok,t211231_ok]
  decide +kernel
def t190269 : CertTree := (.conflictDup 3 5 7 9)
theorem t190269_ok : checkTreeNode 11 72 13 [1,6,0,3,11,4,5,12,2,8] [] [] t190269 = true := by
  decide +kernel
def t190268 : CertTree := (.conflictDup 2 4 4 6)
theorem t190268_ok : checkTreeNode 11 72 13 [1,6,12,3,11,4,5,0,2,8] [] [] t190268 = true := by
  decide +kernel
def t190267 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190267_ok : checkTreeNode 11 72 13 [1,6,0,3,11,4,5,0,2,8] [12] [] t190267 = true := by
  decide +kernel
def t190266 : CertTree := (.conflictDup 2 4 7 9)
theorem t190266_ok : checkTreeNode 11 72 13 [1,6,11,3,0,4,5,12,2,8] [] [] t190266 = true := by
  decide +kernel
def t190265 : CertTree := (.conflictDup 0 4 4 7)
theorem t190265_ok : checkTreeNode 11 72 13 [1,6,11,3,12,4,5,0,2,8] [] [] t190265 = true := by
  decide +kernel
def t190264 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t190264_ok : checkTreeNode 11 72 13 [1,6,11,3,0,4,5,0,2,8] [12] [] t190264 = true := by
  decide +kernel
def t190263 : CertTree := (.conflictDup 3 6 6 8)
theorem t190263_ok : checkTreeNode 11 72 13 [1,5,0,3,12,4,11,8,2,7] [] [] t190263 = true := by
  decide +kernel
def t190262 : CertTree := (.conflictDup 1 3 7 10)
theorem t190262_ok : checkTreeNode 11 72 13 [1,5,12,3,0,4,11,8,2,7] [] [] t190262 = true := by
  decide +kernel
def t190261 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190261_ok : checkTreeNode 11 72 13 [1,5,0,3,0,4,11,8,2,7] [12] [] t190261 = true := by
  decide +kernel
def t190260 : CertTree := (.branch false t211227 [(2,t211228)])
theorem t190260_ok : checkTreeNode 11 72 13 [1,5,0,3,11,4,12,8,2,7] [] [] t190260 = true := by
  dsimp only [t190260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211227_ok,t211228_ok]
  decide +kernel
def t190259 : CertTree := (.conflictDup 1 3 7 10)
theorem t190259_ok : checkTreeNode 11 72 13 [1,5,12,3,11,4,0,8,2,7] [] [] t190259 = true := by
  decide +kernel
def t190258 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t190258_ok : checkTreeNode 11 72 13 [1,5,0,3,11,4,0,8,2,7] [12] [] t190258 = true := by
  decide +kernel
def t190257 : CertTree := (.branch false t211224 [(2,t211225),(7,t211226)])
theorem t190257_ok : checkTreeNode 11 72 13 [1,5,0,3,8,4,10,0,2,7] [] [] t190257 = true := by
  dsimp only [t190257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211224_ok,t211225_ok,t211226_ok]
  decide +kernel
def t190256 : CertTree := (.conflictDup 3 5 5 7)
theorem t190256_ok : checkTreeNode 11 72 13 [1,5,0,3,12,4,11,7,2,8] [] [] t190256 = true := by
  decide +kernel
def t190255 : CertTree := (.conflictDup 1 3 7 10)
theorem t190255_ok : checkTreeNode 11 72 13 [1,5,12,3,0,4,11,7,2,8] [] [] t190255 = true := by
  decide +kernel
def t190254 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190254_ok : checkTreeNode 11 72 13 [1,5,0,3,0,4,11,7,2,8] [12] [] t190254 = true := by
  decide +kernel
def t190253 : CertTree := (.branch false t211222 [(2,t211223)])
theorem t190253_ok : checkTreeNode 11 72 13 [1,5,0,3,11,4,12,7,2,8] [] [] t190253 = true := by
  dsimp only [t190253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211222_ok,t211223_ok]
  decide +kernel
def t190252 : CertTree := (.conflictDup 1 3 7 10)
theorem t190252_ok : checkTreeNode 11 72 13 [1,5,12,3,11,4,0,7,2,8] [] [] t190252 = true := by
  decide +kernel
def t190251 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t190251_ok : checkTreeNode 11 72 13 [1,5,0,3,11,4,0,7,2,8] [12] [] t190251 = true := by
  decide +kernel
def t190250 : CertTree := (.advance 4 6 t211221)
theorem t190250_ok : checkTreeNode 11 72 13 [1,5,0,3,9,4,7,0,2,8] [] [] t190250 = true := by
  dsimp only [t190250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211221_ok]
  decide +kernel
def t190249 : CertTree := (.branch false t211218 [(4,t211219),(7,t211220)])
theorem t190249_ok : checkTreeNode 11 72 13 [1,5,9,3,0,4,7,0,2,8] [] [] t190249 = true := by
  dsimp only [t190249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211218_ok,t211219_ok,t211220_ok]
  decide +kernel
def t160518 : CertTree := (.advance 2 4 t190295)
theorem t160518_ok : checkTreeNode 11 72 12 [1,10,9,3,0,4,0,6,2,5] [] [] t160518 = true := by
  dsimp only [t160518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190295_ok]
  decide +kernel
def t160517 : CertTree := (.branch false t190292 [(2,t190293),(4,t190294)])
theorem t160517_ok : checkTreeNode 11 72 12 [1,9,0,3,0,4,11,6,2,5] [] [] t160517 = true := by
  dsimp only [t160517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190292_ok,t190293_ok,t190294_ok]
  decide +kernel
def t160516 : CertTree := (.branch false t190289 [(2,t190290),(6,t190291)])
theorem t160516_ok : checkTreeNode 11 72 12 [1,9,0,3,11,4,0,6,2,5] [] [] t160516 = true := by
  dsimp only [t160516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190289_ok,t190290_ok,t190291_ok]
  decide +kernel
def t160515 : CertTree := (.branch false t190286 [(4,t190287),(6,t190288)])
theorem t160515_ok : checkTreeNode 11 72 12 [1,9,11,3,0,4,0,6,2,5] [] [] t160515 = true := by
  dsimp only [t160515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190286_ok,t190287_ok,t190288_ok]
  decide +kernel
def t160514 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t160514_ok : checkTreeNode 11 72 12 [1,9,0,3,0,4,0,6,2,5] [11] [] t160514 = true := by
  decide +kernel
def t160513 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t160513_ok : checkTreeNode 11 72 12 [1,8,0,3,0,4,6,11,2,5] [] [] t160513 = true := by
  decide +kernel
def t160512 : CertTree := (.branch false t190283 [(2,t190284),(7,t190285)])
theorem t160512_ok : checkTreeNode 11 72 12 [1,8,0,3,11,4,6,0,2,5] [] [] t160512 = true := by
  dsimp only [t160512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190283_ok,t190284_ok,t190285_ok]
  decide +kernel
def t160511 : CertTree := (.branch false t190280 [(4,t190281),(7,t190282)])
theorem t160511_ok : checkTreeNode 11 72 12 [1,8,11,3,0,4,6,0,2,5] [] [] t160511 = true := by
  dsimp only [t160511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190280_ok,t190281_ok,t190282_ok]
  decide +kernel
def t160510 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t160510_ok : checkTreeNode 11 72 12 [1,8,0,3,0,4,6,0,2,5] [11] [] t160510 = true := by
  decide +kernel
def t160509 : CertTree := (.conflictDup 5 7 7 10)
theorem t160509_ok : checkTreeNode 11 72 12 [1,0,6,3,0,4,11,8,2,5] [] [] t160509 = true := by
  decide +kernel
def t160508 : CertTree := (.conflictDup 4 6 7 10)
theorem t160508_ok : checkTreeNode 11 72 12 [1,0,6,3,11,4,0,8,2,5] [] [] t160508 = true := by
  decide +kernel
def t160507 : CertTree := (.advance 0 2 t190279)
theorem t160507_ok : checkTreeNode 11 72 12 [1,11,6,3,0,4,0,8,2,5] [] [] t160507 = true := by
  dsimp only [t160507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190279_ok]
  decide +kernel
def t160506 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t160506_ok : checkTreeNode 11 72 12 [1,0,6,3,0,4,0,8,2,5] [11] [] t160506 = true := by
  decide +kernel
def t160505 : CertTree := (.advance 5 7 t190278)
theorem t160505_ok : checkTreeNode 11 72 12 [1,10,6,3,0,4,8,0,2,5] [] [] t160505 = true := by
  dsimp only [t160505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190278_ok]
  decide +kernel
def t160504 : CertTree := (.advance 2 4 t190277)
theorem t160504_ok : checkTreeNode 11 72 12 [1,10,9,3,0,4,0,5,2,6] [] [] t160504 = true := by
  dsimp only [t160504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190277_ok]
  decide +kernel
def t160503 : CertTree := (.dual 8 [(2,p 0x1a314824318818c2)] [])
theorem t160503_ok : checkTreeNode 11 72 12 [1,9,0,3,0,4,11,5,2,6] [] [] t160503 = true := by
  decide +kernel
def t160502 : CertTree := (.branch false t190274 [(2,t190275),(6,t190276)])
theorem t160502_ok : checkTreeNode 11 72 12 [1,9,0,3,11,4,0,5,2,6] [] [] t160502 = true := by
  dsimp only [t160502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190274_ok,t190275_ok,t190276_ok]
  decide +kernel
def t160501 : CertTree := (.branch false t190271 [(4,t190272),(6,t190273)])
theorem t160501_ok : checkTreeNode 11 72 12 [1,9,11,3,0,4,0,5,2,6] [] [] t160501 = true := by
  dsimp only [t160501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190271_ok,t190272_ok,t190273_ok]
  decide +kernel
def t160500 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t160500_ok : checkTreeNode 11 72 12 [1,9,0,3,0,4,0,5,2,6] [11] [] t160500 = true := by
  decide +kernel
def t160499 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t160499_ok : checkTreeNode 11 72 12 [1,0,7,3,0,4,5,11,2,6] [] [] t160499 = true := by
  decide +kernel
def t160498 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t160498_ok : checkTreeNode 11 72 12 [1,0,7,3,11,4,5,0,2,6] [] [] t160498 = true := by
  decide +kernel
def t160497 : CertTree := (.advance 0 2 t190270)
theorem t160497_ok : checkTreeNode 11 72 12 [1,11,7,3,0,4,5,0,2,6] [] [] t160497 = true := by
  dsimp only [t160497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190270_ok]
  decide +kernel
def t160496 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t160496_ok : checkTreeNode 11 72 12 [1,0,7,3,0,4,5,0,2,6] [11] [] t160496 = true := by
  decide +kernel
def t160495 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t160495_ok : checkTreeNode 11 72 12 [1,6,0,3,0,4,5,11,2,8] [] [] t160495 = true := by
  decide +kernel
def t160494 : CertTree := (.branch false t190267 [(2,t190268),(7,t190269)])
theorem t160494_ok : checkTreeNode 11 72 12 [1,6,0,3,11,4,5,0,2,8] [] [] t160494 = true := by
  dsimp only [t160494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190267_ok,t190268_ok,t190269_ok]
  decide +kernel
def t160493 : CertTree := (.branch false t190264 [(4,t190265),(7,t190266)])
theorem t160493_ok : checkTreeNode 11 72 12 [1,6,11,3,0,4,5,0,2,8] [] [] t160493 = true := by
  dsimp only [t160493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190264_ok,t190265_ok,t190266_ok]
  decide +kernel
def t160492 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t160492_ok : checkTreeNode 11 72 12 [1,6,0,3,0,4,5,0,2,8] [11] [] t160492 = true := by
  decide +kernel
def t160491 : CertTree := (.branch false t190261 [(2,t190262),(4,t190263)])
theorem t160491_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,11,8,2,7] [] [] t160491 = true := by
  dsimp only [t160491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190261_ok,t190262_ok,t190263_ok]
  decide +kernel
def t160490 : CertTree := (.branch false t190258 [(2,t190259),(6,t190260)])
theorem t160490_ok : checkTreeNode 11 72 12 [1,5,0,3,11,4,0,8,2,7] [] [] t160490 = true := by
  dsimp only [t160490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190258_ok,t190259_ok,t190260_ok]
  decide +kernel
def t160489 : CertTree := (.conflictDup 0 3 7 10)
theorem t160489_ok : checkTreeNode 11 72 12 [1,5,11,3,0,4,0,8,2,7] [] [] t160489 = true := by
  decide +kernel
def t160488 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t160488_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,0,8,2,7] [11] [] t160488 = true := by
  decide +kernel
def t160487 : CertTree := (.conflictDup 3 5 7 9)
theorem t160487_ok : checkTreeNode 11 72 12 [1,5,0,3,10,4,8,11,2,7] [] [] t160487 = true := by
  decide +kernel
def t160486 : CertTree := (.conflictDup 2 4 4 6)
theorem t160486_ok : checkTreeNode 11 72 12 [1,5,11,3,10,4,8,0,2,7] [] [] t160486 = true := by
  decide +kernel
def t160485 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t160485_ok : checkTreeNode 11 72 12 [1,5,0,3,10,4,8,0,2,7] [11] [] t160485 = true := by
  decide +kernel
def t160484 : CertTree := (.conflictDup 2 4 7 9)
theorem t160484_ok : checkTreeNode 11 72 12 [1,5,10,3,0,4,8,11,2,7] [] [] t160484 = true := by
  decide +kernel
def t160483 : CertTree := (.conflictDup 1 3 4 6)
theorem t160483_ok : checkTreeNode 11 72 12 [1,5,10,3,11,4,8,0,2,7] [] [] t160483 = true := by
  decide +kernel
def t160482 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t160482_ok : checkTreeNode 11 72 12 [1,5,10,3,0,4,8,0,2,7] [11] [] t160482 = true := by
  decide +kernel
def t160481 : CertTree := (.advance 4 6 t190257)
theorem t160481_ok : checkTreeNode 11 72 12 [1,5,0,3,8,4,10,0,2,7] [] [] t160481 = true := by
  dsimp only [t160481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190257_ok]
  decide +kernel
def t160480 : CertTree := (.branch false t190254 [(2,t190255),(4,t190256)])
theorem t160480_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,11,7,2,8] [] [] t160480 = true := by
  dsimp only [t160480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190254_ok,t190255_ok,t190256_ok]
  decide +kernel
def t160479 : CertTree := (.branch false t190251 [(2,t190252),(6,t190253)])
theorem t160479_ok : checkTreeNode 11 72 12 [1,5,0,3,11,4,0,7,2,8] [] [] t160479 = true := by
  dsimp only [t160479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190251_ok,t190252_ok,t190253_ok]
  decide +kernel
def t160478 : CertTree := (.conflictDup 0 3 7 10)
theorem t160478_ok : checkTreeNode 11 72 12 [1,5,11,3,0,4,0,7,2,8] [] [] t160478 = true := by
  decide +kernel
def t160477 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t160477_ok : checkTreeNode 11 72 12 [1,5,0,3,0,4,0,7,2,8] [11] [] t160477 = true := by
  decide +kernel
def t160476 : CertTree := (.advance 3 5 t190250)
theorem t160476_ok : checkTreeNode 11 72 12 [1,5,0,3,9,4,7,0,2,8] [] [] t160476 = true := by
  dsimp only [t160476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190250_ok]
  decide +kernel
def t160475 : CertTree := (.advance 2 4 t190249)
theorem t160475_ok : checkTreeNode 11 72 12 [1,5,9,3,0,4,7,0,2,8] [] [] t160475 = true := by
  dsimp only [t160475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190249_ok]
  decide +kernel
def t124206 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t124206_ok : checkTreeNode 11 72 11 [1,0,9,3,0,4,10,6,2,5] [] [] t124206 = true := by
  decide +kernel
def t124205 : CertTree := (.conflictDup 3 5 7 10)
theorem t124205_ok : checkTreeNode 11 72 11 [1,0,9,3,10,4,0,6,2,5] [] [] t124205 = true := by
  decide +kernel
def t124204 : CertTree := (.advance 0 2 t160518)
theorem t124204_ok : checkTreeNode 11 72 11 [1,10,9,3,0,4,0,6,2,5] [] [] t124204 = true := by
  dsimp only [t124204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160518_ok]
  decide +kernel
def t124203 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t124203_ok : checkTreeNode 11 72 11 [1,0,9,3,0,4,0,6,2,5] [10] [] t124203 = true := by
  decide +kernel
def t124202 : CertTree := (.branch false t160514 [(2,t160515),(4,t160516),(6,t160517)])
theorem t124202_ok : checkTreeNode 11 72 11 [1,9,0,3,0,4,0,6,2,5] [] [] t124202 = true := by
  dsimp only [t124202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160514_ok,t160515_ok,t160516_ok,t160517_ok]
  decide +kernel
def t124201 : CertTree := (.branch false t160510 [(2,t160511),(4,t160512),(7,t160513)])
theorem t124201_ok : checkTreeNode 11 72 11 [1,8,0,3,0,4,6,0,2,5] [] [] t124201 = true := by
  dsimp only [t124201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160510_ok,t160511_ok,t160512_ok,t160513_ok]
  decide +kernel
def t124200 : CertTree := (.branch false t160506 [(1,t160507),(4,t160508),(6,t160509)])
theorem t124200_ok : checkTreeNode 11 72 11 [1,0,6,3,0,4,0,8,2,5] [] [] t124200 = true := by
  dsimp only [t124200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160506_ok,t160507_ok,t160508_ok,t160509_ok]
  decide +kernel
def t124199 : CertTree := (.conflictDup 5 7 7 9)
theorem t124199_ok : checkTreeNode 11 72 11 [1,0,6,3,0,4,8,10,2,5] [] [] t124199 = true := by
  decide +kernel
def t124198 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t124198_ok : checkTreeNode 11 72 11 [1,0,6,3,10,4,8,0,2,5] [] [] t124198 = true := by
  decide +kernel
def t124197 : CertTree := (.advance 0 2 t160505)
theorem t124197_ok : checkTreeNode 11 72 11 [1,10,6,3,0,4,8,0,2,5] [] [] t124197 = true := by
  dsimp only [t124197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160505_ok]
  decide +kernel
def t124196 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124196_ok : checkTreeNode 11 72 11 [1,0,6,3,0,4,8,0,2,5] [10] [] t124196 = true := by
  decide +kernel
def t124195 : CertTree := (.conflictDup 2 5 7 10)
theorem t124195_ok : checkTreeNode 11 72 11 [1,0,6,3,8,4,0,10,2,5] [] [] t124195 = true := by
  decide +kernel
def t124194 : CertTree := (.dual 10000 [(833,p 0x54a41c4a0c2105162882),(417,p 0x152907162882)] [])
theorem t124194_ok : checkTreeNode 11 72 11 [1,0,6,3,8,4,10,0,2,5] [] [] t124194 = true := by
  decide +kernel
def t124193 : CertTree := (.conflictDup 0 2 3 5)
theorem t124193_ok : checkTreeNode 11 72 11 [1,10,6,3,8,4,0,0,2,5] [] [] t124193 = true := by
  decide +kernel
def t124192 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t124192_ok : checkTreeNode 11 72 11 [1,0,6,3,8,4,0,0,2,5] [10] [] t124192 = true := by
  decide +kernel
def t124191 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124191_ok : checkTreeNode 11 72 11 [1,0,9,3,0,4,10,5,2,6] [] [] t124191 = true := by
  decide +kernel
def t124190 : CertTree := (.conflictDup 3 5 7 10)
theorem t124190_ok : checkTreeNode 11 72 11 [1,0,9,3,10,4,0,5,2,6] [] [] t124190 = true := by
  decide +kernel
def t124189 : CertTree := (.advance 0 2 t160504)
theorem t124189_ok : checkTreeNode 11 72 11 [1,10,9,3,0,4,0,5,2,6] [] [] t124189 = true := by
  dsimp only [t124189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160504_ok]
  decide +kernel
def t124188 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t124188_ok : checkTreeNode 11 72 11 [1,0,9,3,0,4,0,5,2,6] [10] [] t124188 = true := by
  decide +kernel
def t124187 : CertTree := (.branch false t160500 [(2,t160501),(4,t160502),(6,t160503)])
theorem t124187_ok : checkTreeNode 11 72 11 [1,9,0,3,0,4,0,5,2,6] [] [] t124187 = true := by
  dsimp only [t124187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160500_ok,t160501_ok,t160502_ok,t160503_ok]
  decide +kernel
def t124186 : CertTree := (.branch false t160496 [(1,t160497),(4,t160498),(7,t160499)])
theorem t124186_ok : checkTreeNode 11 72 11 [1,0,7,3,0,4,5,0,2,6] [] [] t124186 = true := by
  dsimp only [t124186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160496_ok,t160497_ok,t160498_ok,t160499_ok]
  decide +kernel
def t124185 : CertTree := (.branch false t160492 [(2,t160493),(4,t160494),(7,t160495)])
theorem t124185_ok : checkTreeNode 11 72 11 [1,6,0,3,0,4,5,0,2,8] [] [] t124185 = true := by
  dsimp only [t124185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160492_ok,t160493_ok,t160494_ok,t160495_ok]
  decide +kernel
def t124184 : CertTree := (.branch false t160488 [(2,t160489),(4,t160490),(6,t160491)])
theorem t124184_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,0,8,2,7] [] [] t124184 = true := by
  dsimp only [t124184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160488_ok,t160489_ok,t160490_ok,t160491_ok]
  decide +kernel
def t124183 : CertTree := (.conflictDup 5 7 7 9)
theorem t124183_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,8,10,2,7] [] [] t124183 = true := by
  decide +kernel
def t124182 : CertTree := (.branch false t160485 [(2,t160486),(7,t160487)])
theorem t124182_ok : checkTreeNode 11 72 11 [1,5,0,3,10,4,8,0,2,7] [] [] t124182 = true := by
  dsimp only [t124182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160485_ok,t160486_ok,t160487_ok]
  decide +kernel
def t124181 : CertTree := (.branch false t160482 [(4,t160483),(7,t160484)])
theorem t124181_ok : checkTreeNode 11 72 11 [1,5,10,3,0,4,8,0,2,7] [] [] t124181 = true := by
  dsimp only [t124181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160482_ok,t160483_ok,t160484_ok]
  decide +kernel
def t124180 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t124180_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,8,0,2,7] [10] [] t124180 = true := by
  decide +kernel
def t124179 : CertTree := (.conflictDup 4 6 7 9)
theorem t124179_ok : checkTreeNode 11 72 11 [1,5,0,3,8,4,0,10,2,7] [] [] t124179 = true := by
  decide +kernel
def t124178 : CertTree := (.advance 3 5 t160481)
theorem t124178_ok : checkTreeNode 11 72 11 [1,5,0,3,8,4,10,0,2,7] [] [] t124178 = true := by
  dsimp only [t124178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160481_ok]
  decide +kernel
def t124177 : CertTree := (.conflictDup 1 3 3 6)
theorem t124177_ok : checkTreeNode 11 72 11 [1,5,10,3,8,4,0,0,2,7] [] [] t124177 = true := by
  decide +kernel
def t124176 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t124176_ok : checkTreeNode 11 72 11 [1,5,0,3,8,4,0,0,2,7] [10] [] t124176 = true := by
  decide +kernel
def t124175 : CertTree := (.branch false t160477 [(2,t160478),(4,t160479),(6,t160480)])
theorem t124175_ok : checkTreeNode 11 72 11 [1,5,0,3,0,4,0,7,2,8] [] [] t124175 = true := by
  dsimp only [t124175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160477_ok,t160478_ok,t160479_ok,t160480_ok]
  decide +kernel
def t124174 : CertTree := (.advance 5 7 t160476)
theorem t124174_ok : checkTreeNode 11 72 11 [1,5,0,3,9,4,7,0,2,8] [] [] t124174 = true := by
  dsimp only [t124174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160476_ok]
  decide +kernel
def t124173 : CertTree := (.advance 5 7 t160475)
theorem t124173_ok : checkTreeNode 11 72 11 [1,5,9,3,0,4,7,0,2,8] [] [] t124173 = true := by
  dsimp only [t124173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160475_ok]
  decide +kernel
def t85364 : CertTree := (.conflictDup 5 7 7 10)
theorem t85364_ok : checkTreeNode 11 72 10 [1,0,0,3,0,4,9,6,2,5] [] [] t85364 = true := by
  decide +kernel
def t85363 : CertTree := (.conflictDup 4 6 7 10)
theorem t85363_ok : checkTreeNode 11 72 10 [1,0,0,3,9,4,0,6,2,5] [] [] t85363 = true := by
  decide +kernel
def t85362 : CertTree := (.branch false t124203 [(1,t124204),(4,t124205),(6,t124206)])
theorem t85362_ok : checkTreeNode 11 72 10 [1,0,9,3,0,4,0,6,2,5] [] [] t85362 = true := by
  dsimp only [t85362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124203_ok,t124204_ok,t124205_ok,t124206_ok]
  decide +kernel
def t85361 : CertTree := (.advance 0 2 t124202)
theorem t85361_ok : checkTreeNode 11 72 10 [1,9,0,3,0,4,0,6,2,5] [] [] t85361 = true := by
  dsimp only [t85361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124202_ok]
  decide +kernel
def t85360 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t85360_ok : checkTreeNode 11 72 10 [1,0,0,3,0,4,0,6,2,5] [9] [] t85360 = true := by
  decide +kernel
def t85359 : CertTree := (.conflictDup 3 5 7 9)
theorem t85359_ok : checkTreeNode 11 72 10 [1,0,0,3,8,4,6,9,2,5] [] [] t85359 = true := by
  decide +kernel
def t85358 : CertTree := (.conflictDup 2 4 4 6)
theorem t85358_ok : checkTreeNode 11 72 10 [1,0,9,3,8,4,6,0,2,5] [] [] t85358 = true := by
  decide +kernel
def t85357 : CertTree := (.conflictDup 0 2 5 7)
theorem t85357_ok : checkTreeNode 11 72 10 [1,9,0,3,8,4,6,0,2,5] [] [] t85357 = true := by
  decide +kernel
def t85356 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t85356_ok : checkTreeNode 11 72 10 [1,0,0,3,8,4,6,0,2,5] [9] [] t85356 = true := by
  decide +kernel
def t85355 : CertTree := (.conflictDup 2 4 7 9)
theorem t85355_ok : checkTreeNode 11 72 10 [1,0,8,3,0,4,6,9,2,5] [] [] t85355 = true := by
  decide +kernel
def t85354 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t85354_ok : checkTreeNode 11 72 10 [1,0,8,3,9,4,6,0,2,5] [] [] t85354 = true := by
  decide +kernel
def t85353 : CertTree := (.conflictDup 0 2 5 7)
theorem t85353_ok : checkTreeNode 11 72 10 [1,9,8,3,0,4,6,0,2,5] [] [] t85353 = true := by
  decide +kernel
def t85352 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85352_ok : checkTreeNode 11 72 10 [1,0,8,3,0,4,6,0,2,5] [9] [] t85352 = true := by
  decide +kernel
def t85351 : CertTree := (.advance 5 7 t124201)
theorem t85351_ok : checkTreeNode 11 72 10 [1,8,0,3,0,4,6,0,2,5] [] [] t85351 = true := by
  dsimp only [t85351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124201_ok]
  decide +kernel
def t85350 : CertTree := (.advance 7 9 t124200)
theorem t85350_ok : checkTreeNode 11 72 10 [1,0,6,3,0,4,0,8,2,5] [] [] t85350 = true := by
  dsimp only [t85350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124200_ok]
  decide +kernel
def t85349 : CertTree := (.branch false t124196 [(1,t124197),(4,t124198),(7,t124199)])
theorem t85349_ok : checkTreeNode 11 72 10 [1,0,6,3,0,4,8,0,2,5] [] [] t85349 = true := by
  dsimp only [t85349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124196_ok,t124197_ok,t124198_ok,t124199_ok]
  decide +kernel
def t85348 : CertTree := (.branch false t124192 [(1,t124193),(6,t124194),(7,t124195)])
theorem t85348_ok : checkTreeNode 11 72 10 [1,0,6,3,8,4,0,0,2,5] [] [] t85348 = true := by
  dsimp only [t85348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124192_ok,t124193_ok,t124194_ok,t124195_ok]
  decide +kernel
def t85347 : CertTree := (.conflictDup 5 7 7 10)
theorem t85347_ok : checkTreeNode 11 72 10 [1,0,0,3,0,4,9,5,2,6] [] [] t85347 = true := by
  decide +kernel
def t85346 : CertTree := (.conflictDup 4 6 7 10)
theorem t85346_ok : checkTreeNode 11 72 10 [1,0,0,3,9,4,0,5,2,6] [] [] t85346 = true := by
  decide +kernel
def t85345 : CertTree := (.branch false t124188 [(1,t124189),(4,t124190),(6,t124191)])
theorem t85345_ok : checkTreeNode 11 72 10 [1,0,9,3,0,4,0,5,2,6] [] [] t85345 = true := by
  dsimp only [t85345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124188_ok,t124189_ok,t124190_ok,t124191_ok]
  decide +kernel
def t85344 : CertTree := (.advance 0 2 t124187)
theorem t85344_ok : checkTreeNode 11 72 10 [1,9,0,3,0,4,0,5,2,6] [] [] t85344 = true := by
  dsimp only [t85344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124187_ok]
  decide +kernel
def t85343 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t85343_ok : checkTreeNode 11 72 10 [1,0,0,3,0,4,0,5,2,6] [9] [] t85343 = true := by
  decide +kernel
def t85342 : CertTree := (.advance 2 4 t124186)
theorem t85342_ok : checkTreeNode 11 72 10 [1,0,7,3,0,4,5,0,2,6] [] [] t85342 = true := by
  dsimp only [t85342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124186_ok]
  decide +kernel
def t85341 : CertTree := (.advance 8 10 t124185)
theorem t85341_ok : checkTreeNode 11 72 10 [1,6,0,3,0,4,5,0,2,8] [] [] t85341 = true := by
  dsimp only [t85341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124185_ok]
  decide +kernel
def t85340 : CertTree := (.advance 7 9 t124184)
theorem t85340_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,0,8,2,7] [] [] t85340 = true := by
  dsimp only [t85340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124184_ok]
  decide +kernel
def t85339 : CertTree := (.branch false t124180 [(2,t124181),(4,t124182),(7,t124183)])
theorem t85339_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,8,0,2,7] [] [] t85339 = true := by
  dsimp only [t85339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124180_ok,t124181_ok,t124182_ok,t124183_ok]
  decide +kernel
def t85338 : CertTree := (.branch false t124176 [(2,t124177),(6,t124178),(7,t124179)])
theorem t85338_ok : checkTreeNode 11 72 10 [1,5,0,3,8,4,0,0,2,7] [] [] t85338 = true := by
  dsimp only [t85338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124176_ok,t124177_ok,t124178_ok,t124179_ok]
  decide +kernel
def t85337 : CertTree := (.advance 8 10 t124175)
theorem t85337_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,0,7,2,8] [] [] t85337 = true := by
  dsimp only [t85337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124175_ok]
  decide +kernel
def t85336 : CertTree := (.conflictDup 5 7 7 9)
theorem t85336_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,7,9,2,8] [] [] t85336 = true := by
  decide +kernel
def t85335 : CertTree := (.advance 8 10 t124174)
theorem t85335_ok : checkTreeNode 11 72 10 [1,5,0,3,9,4,7,0,2,8] [] [] t85335 = true := by
  dsimp only [t85335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124174_ok]
  decide +kernel
def t85334 : CertTree := (.advance 8 10 t124173)
theorem t85334_ok : checkTreeNode 11 72 10 [1,5,9,3,0,4,7,0,2,8] [] [] t85334 = true := by
  dsimp only [t85334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124173_ok]
  decide +kernel
def t85333 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t85333_ok : checkTreeNode 11 72 10 [1,5,0,3,0,4,7,0,2,8] [9] [] t85333 = true := by
  decide +kernel
def t51075 : CertTree := (.branch false t85360 [(1,t85361),(2,t85362),(4,t85363),(6,t85364)])
theorem t51075_ok : checkTreeNode 11 72 9 [1,0,0,3,0,4,0,6,2,5] [] [] t51075 = true := by
  dsimp only [t51075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85360_ok,t85361_ok,t85362_ok,t85363_ok,t85364_ok]
  decide +kernel
def t51074 : CertTree := (.conflictDup 5 7 7 9)
theorem t51074_ok : checkTreeNode 11 72 9 [1,0,0,3,0,4,6,8,2,5] [] [] t51074 = true := by
  decide +kernel
def t51073 : CertTree := (.branch false t85356 [(1,t85357),(2,t85358),(7,t85359)])
theorem t51073_ok : checkTreeNode 11 72 9 [1,0,0,3,8,4,6,0,2,5] [] [] t51073 = true := by
  dsimp only [t51073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85356_ok,t85357_ok,t85358_ok,t85359_ok]
  decide +kernel
def t51072 : CertTree := (.branch false t85352 [(1,t85353),(4,t85354),(7,t85355)])
theorem t51072_ok : checkTreeNode 11 72 9 [1,0,8,3,0,4,6,0,2,5] [] [] t51072 = true := by
  dsimp only [t51072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85352_ok,t85353_ok,t85354_ok,t85355_ok]
  decide +kernel
def t51071 : CertTree := (.advance 0 2 t85351)
theorem t51071_ok : checkTreeNode 11 72 9 [1,8,0,3,0,4,6,0,2,5] [] [] t51071 = true := by
  dsimp only [t51071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85351_ok]
  decide +kernel
def t51070 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t51070_ok : checkTreeNode 11 72 9 [1,0,0,3,0,4,6,0,2,5] [8] [] t51070 = true := by
  decide +kernel
def t51069 : CertTree := (.advance 2 4 t85350)
theorem t51069_ok : checkTreeNode 11 72 9 [1,0,6,3,0,4,0,8,2,5] [] [] t51069 = true := by
  dsimp only [t51069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85350_ok]
  decide +kernel
def t51068 : CertTree := (.advance 2 4 t85349)
theorem t51068_ok : checkTreeNode 11 72 9 [1,0,6,3,0,4,8,0,2,5] [] [] t51068 = true := by
  dsimp only [t51068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85349_ok]
  decide +kernel
def t51067 : CertTree := (.advance 2 4 t85348)
theorem t51067_ok : checkTreeNode 11 72 9 [1,0,6,3,8,4,0,0,2,5] [] [] t51067 = true := by
  dsimp only [t51067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85348_ok]
  decide +kernel
def t51066 : CertTree := (.conflictDup 0 2 2 4)
theorem t51066_ok : checkTreeNode 11 72 9 [1,8,6,3,0,4,0,0,2,5] [] [] t51066 = true := by
  decide +kernel
def t51065 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51065_ok : checkTreeNode 11 72 9 [1,0,6,3,0,4,0,0,2,5] [8] [] t51065 = true := by
  decide +kernel
def t51064 : CertTree := (.branch false t85343 [(1,t85344),(2,t85345),(4,t85346),(6,t85347)])
theorem t51064_ok : checkTreeNode 11 72 9 [1,0,0,3,0,4,0,5,2,6] [] [] t51064 = true := by
  dsimp only [t51064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85343_ok,t85344_ok,t85345_ok,t85346_ok,t85347_ok]
  decide +kernel
def t51063 : CertTree := (.advance 5 7 t85342)
theorem t51063_ok : checkTreeNode 11 72 9 [1,0,7,3,0,4,5,0,2,6] [] [] t51063 = true := by
  dsimp only [t51063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85342_ok]
  decide +kernel
def t51062 : CertTree := (.advance 5 7 t85341)
theorem t51062_ok : checkTreeNode 11 72 9 [1,6,0,3,0,4,5,0,2,8] [] [] t51062 = true := by
  dsimp only [t51062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85341_ok]
  decide +kernel
def t51061 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51061_ok : checkTreeNode 11 72 9 [1,6,0,3,0,4,5,8,2,0] [] [] t51061 = true := by
  decide +kernel
def t51060 : CertTree := (.dual 13 [(1,p 0xa94a4952907128309414420834618830c2),(1,p 0xa94a48942018c6)] [])
theorem t51060_ok : checkTreeNode 11 72 9 [1,6,0,3,8,4,5,0,2,0] [] [] t51060 = true := by
  decide +kernel
def t51059 : CertTree := (.dual 10003 [(417,p 0xa94a49529071483111ca40e51862883142),(833,p 0x1529492a4a0e25061e3148),(5417,p 0x5294)] [])
theorem t51059_ok : checkTreeNode 11 72 9 [1,6,8,3,0,4,5,0,2,0] [] [] t51059 = true := by
  decide +kernel
def t51058 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51058_ok : checkTreeNode 11 72 9 [1,6,0,3,0,4,5,0,2,0] [8] [] t51058 = true := by
  decide +kernel
def t51057 : CertTree := (.advance 8 10 t85340)
theorem t51057_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,0,8,2,7] [] [] t51057 = true := by
  dsimp only [t51057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85340_ok]
  decide +kernel
def t51056 : CertTree := (.advance 8 10 t85339)
theorem t51056_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,8,0,2,7] [] [] t51056 = true := by
  dsimp only [t51056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85339_ok]
  decide +kernel
def t51055 : CertTree := (.advance 8 10 t85338)
theorem t51055_ok : checkTreeNode 11 72 9 [1,5,0,3,8,4,0,0,2,7] [] [] t51055 = true := by
  dsimp only [t51055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85338_ok]
  decide +kernel
def t51054 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t51054_ok : checkTreeNode 11 72 9 [1,5,8,3,0,4,0,0,2,7] [] [] t51054 = true := by
  decide +kernel
def t51053 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t51053_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,0,0,2,7] [8] [] t51053 = true := by
  decide +kernel
def t51052 : CertTree := (.advance 7 9 t85337)
theorem t51052_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,0,7,2,8] [] [] t51052 = true := by
  dsimp only [t51052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85337_ok]
  decide +kernel
def t51051 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t51051_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,8,7,2,0] [] [] t51051 = true := by
  decide +kernel
def t51050 : CertTree := (.dual 10001 [(556,p 0xa94a48a520a94730939449c834618830c2),(277,p 0xa94a48a520992730739439c834618830c2),(3195,p 0x2a5292)] [])
theorem t51050_ok : checkTreeNode 11 72 9 [1,5,0,3,8,4,0,7,2,0] [] [] t51050 = true := by
  decide +kernel
def t51049 : CertTree := (.dual 11 [(1,p 0x2a529229482649cc3462902946),(2,p 0xa94a48739c314a),(2,p 0xa94a48739c294a)] [])
theorem t51049_ok : checkTreeNode 11 72 9 [1,5,8,3,0,4,0,7,2,0] [] [] t51049 = true := by
  decide +kernel
def t51048 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t51048_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,0,7,2,0] [8] [] t51048 = true := by
  decide +kernel
def t51047 : CertTree := (.branch false t85333 [(2,t85334),(4,t85335),(7,t85336)])
theorem t51047_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,7,0,2,8] [] [] t51047 = true := by
  dsimp only [t51047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85333_ok,t85334_ok,t85335_ok,t85336_ok]
  decide +kernel
def t51046 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t51046_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,7,8,2,0] [] [] t51046 = true := by
  decide +kernel
def t51045 : CertTree := (.conflictDup 3 5 5 7)
theorem t51045_ok : checkTreeNode 11 72 9 [1,5,0,3,8,4,7,0,2,0] [] [] t51045 = true := by
  decide +kernel
def t51044 : CertTree := (.conflictDup 2 4 5 7)
theorem t51044_ok : checkTreeNode 11 72 9 [1,5,8,3,0,4,7,0,2,0] [] [] t51044 = true := by
  decide +kernel
def t51043 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51043_ok : checkTreeNode 11 72 9 [1,5,0,3,0,4,7,0,2,0] [8] [] t51043 = true := by
  decide +kernel
def t51042 : CertTree := (.conflictDup 3 5 8 10)
theorem t51042_ok : checkTreeNode 11 72 9 [1,5,0,3,7,4,0,0,2,8] [] [] t51042 = true := by
  decide +kernel
def t51041 : CertTree := (.conflictDup 3 5 7 9)
theorem t51041_ok : checkTreeNode 11 72 9 [1,5,0,3,7,4,0,8,2,0] [] [] t51041 = true := by
  decide +kernel
def t51040 : CertTree := (.dual 13 [(1,p 0xa94a4952907128309414420834618830c2),(1,p 0xa94a48942018c6)] [])
theorem t51040_ok : checkTreeNode 11 72 9 [1,5,0,3,7,4,8,0,2,0] [] [] t51040 = true := by
  decide +kernel
def t51039 : CertTree := (.conflictDup 2 4 4 6)
theorem t51039_ok : checkTreeNode 11 72 9 [1,5,8,3,7,4,0,0,2,0] [] [] t51039 = true := by
  decide +kernel
def t51038 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t51038_ok : checkTreeNode 11 72 9 [1,5,0,3,7,4,0,0,2,0] [8] [] t51038 = true := by
  decide +kernel
def t26178 : CertTree := (.advance 7 9 t51075)
theorem t26178_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,0,6,2,5] [] [] t26178 = true := by
  dsimp only [t26178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51075_ok]
  decide +kernel
def t26177 : CertTree := (.branch false t51070 [(1,t51071),(2,t51072),(4,t51073),(7,t51074)])
theorem t26177_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,6,0,2,5] [] [] t26177 = true := by
  dsimp only [t26177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51070_ok,t51071_ok,t51072_ok,t51073_ok,t51074_ok]
  decide +kernel
def t26176 : CertTree := (.branch false t51065 [(1,t51066),(4,t51067),(6,t51068),(7,t51069)])
theorem t26176_ok : checkTreeNode 11 72 8 [1,0,6,3,0,4,0,0,2,5] [] [] t26176 = true := by
  dsimp only [t26176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51065_ok,t51066_ok,t51067_ok,t51068_ok,t51069_ok]
  decide +kernel
def t26175 : CertTree := (.advance 8 10 t51064)
theorem t26175_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,0,5,2,6] [] [] t26175 = true := by
  dsimp only [t26175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51064_ok]
  decide +kernel
def t26174 : CertTree := (.conflictDup 5 7 7 9)
theorem t26174_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,5,7,2,6] [] [] t26174 = true := by
  decide +kernel
def t26173 : CertTree := (.dual 9998 [(714,p 0x15290714830a4147922082),(1429,p 0x842038a1082),(1428,p 0x38a1082),(715,p 0x18c6)] [])
theorem t26173_ok : checkTreeNode 11 72 8 [1,0,0,3,7,4,5,0,2,6] [] [] t26173 = true := by
  decide +kernel
def t26172 : CertTree := (.advance 8 10 t51063)
theorem t26172_ok : checkTreeNode 11 72 8 [1,0,7,3,0,4,5,0,2,6] [] [] t26172 = true := by
  dsimp only [t26172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51063_ok]
  decide +kernel
def t26171 : CertTree := (.conflictDup 0 2 8 10)
theorem t26171_ok : checkTreeNode 11 72 8 [1,7,0,3,0,4,5,0,2,6] [] [] t26171 = true := by
  decide +kernel
def t26170 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t26170_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,5,0,2,6] [7] [] t26170 = true := by
  decide +kernel
def t26169 : CertTree := (.branch false t51058 [(2,t51059),(4,t51060),(7,t51061),(9,t51062)])
theorem t26169_ok : checkTreeNode 11 72 8 [1,6,0,3,0,4,5,0,2,0] [] [] t26169 = true := by
  dsimp only [t26169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51058_ok,t51059_ok,t51060_ok,t51061_ok,t51062_ok]
  decide +kernel
def t26168 : CertTree := (.branch false t51053 [(2,t51054),(4,t51055),(6,t51056),(7,t51057)])
theorem t26168_ok : checkTreeNode 11 72 8 [1,5,0,3,0,4,0,0,2,7] [] [] t26168 = true := by
  dsimp only [t26168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51053_ok,t51054_ok,t51055_ok,t51056_ok,t51057_ok]
  decide +kernel
def t26167 : CertTree := (.branch false t51048 [(2,t51049),(4,t51050),(6,t51051),(9,t51052)])
theorem t26167_ok : checkTreeNode 11 72 8 [1,5,0,3,0,4,0,7,2,0] [] [] t26167 = true := by
  dsimp only [t26167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51048_ok,t51049_ok,t51050_ok,t51051_ok,t51052_ok]
  decide +kernel
def t26166 : CertTree := (.branch false t51043 [(2,t51044),(4,t51045),(7,t51046),(9,t51047)])
theorem t26166_ok : checkTreeNode 11 72 8 [1,5,0,3,0,4,7,0,2,0] [] [] t26166 = true := by
  dsimp only [t26166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51043_ok,t51044_ok,t51045_ok,t51046_ok,t51047_ok]
  decide +kernel
def t26165 : CertTree := (.branch false t51038 [(2,t51039),(6,t51040),(7,t51041),(9,t51042)])
theorem t26165_ok : checkTreeNode 11 72 8 [1,5,0,3,7,4,0,0,2,0] [] [] t26165 = true := by
  dsimp only [t26165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51038_ok,t51039_ok,t51040_ok,t51041_ok,t51042_ok]
  decide +kernel
def t26164 : CertTree := (.dual 2 [(1,p 0xa94a4933c7398314a)] [])
theorem t26164_ok : checkTreeNode 11 72 8 [1,5,7,3,0,4,0,0,2,0] [] [] t26164 = true := by
  decide +kernel
def t26163 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t26163_ok : checkTreeNode 11 72 8 [1,5,0,3,0,4,0,0,2,0] [7] [] t26163 = true := by
  decide +kernel
def t10695 : CertTree := (.advance 8 10 t26178)
theorem t10695_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,0,6,2,5] [] [] t10695 = true := by
  dsimp only [t10695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26178_ok]
  decide +kernel
def t10694 : CertTree := (.advance 8 10 t26177)
theorem t10694_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,6,0,2,5] [] [] t10694 = true := by
  dsimp only [t10694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26177_ok]
  decide +kernel
def t10693 : CertTree := (.dual 2 [(1,p 0x133c739848a1082)] [])
theorem t10693_ok : checkTreeNode 11 72 7 [1,0,0,3,6,4,0,0,2,5] [] [] t10693 = true := by
  decide +kernel
def t10692 : CertTree := (.advance 8 10 t26176)
theorem t10692_ok : checkTreeNode 11 72 7 [1,0,6,3,0,4,0,0,2,5] [] [] t10692 = true := by
  dsimp only [t10692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26176_ok]
  decide +kernel
def t10691 : CertTree := (.conflictDup 0 2 8 10)
theorem t10691_ok : checkTreeNode 11 72 7 [1,6,0,3,0,4,0,0,2,5] [] [] t10691 = true := by
  decide +kernel
def t10690 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t10690_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,0,0,2,5] [6] [] t10690 = true := by
  decide +kernel
def t10689 : CertTree := (.advance 7 9 t26175)
theorem t10689_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,0,5,2,6] [] [] t10689 = true := by
  dsimp only [t10689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26175_ok]
  decide +kernel
def t10688 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t10688_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,6,5,2,0] [] [] t10688 = true := by
  decide +kernel
def t10687 : CertTree := (.dual 9996 [(789,p 0x15294914a41524e612728839069a3082),(527,p 0xa94a48739c38a1082),(526,p 0x1529490a1082)] [])
theorem t10687_ok : checkTreeNode 11 72 7 [1,0,0,3,6,4,0,5,2,0] [] [] t10687 = true := by
  decide +kernel
def t10686 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t10686_ok : checkTreeNode 11 72 7 [1,0,6,3,0,4,0,5,2,0] [] [] t10686 = true := by
  decide +kernel
def t10685 : CertTree := (.conflictDup 0 2 7 9)
theorem t10685_ok : checkTreeNode 11 72 7 [1,6,0,3,0,4,0,5,2,0] [] [] t10685 = true := by
  decide +kernel
def t10684 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t10684_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,0,5,2,0] [6] [] t10684 = true := by
  decide +kernel
def t10683 : CertTree := (.branch false t26170 [(1,t26171),(2,t26172),(4,t26173),(7,t26174)])
theorem t10683_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,5,0,2,6] [] [] t10683 = true := by
  dsimp only [t10683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26170_ok,t26171_ok,t26172_ok,t26173_ok,t26174_ok]
  decide +kernel
def t10682 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t10682_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,5,6,2,0] [] [] t10682 = true := by
  decide +kernel
def t10681 : CertTree := (.conflictDup 3 5 5 7)
theorem t10681_ok : checkTreeNode 11 72 7 [1,0,0,3,6,4,5,0,2,0] [] [] t10681 = true := by
  decide +kernel
def t10680 : CertTree := (.conflictDup 2 4 5 7)
theorem t10680_ok : checkTreeNode 11 72 7 [1,0,6,3,0,4,5,0,2,0] [] [] t10680 = true := by
  decide +kernel
def t10679 : CertTree := (.advance 0 2 t26169)
theorem t10679_ok : checkTreeNode 11 72 7 [1,6,0,3,0,4,5,0,2,0] [] [] t10679 = true := by
  dsimp only [t10679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26169_ok]
  decide +kernel
def t10678 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t10678_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,5,0,2,0] [6] [] t10678 = true := by
  decide +kernel
def t10677 : CertTree := (.conflictDup 2 4 8 10)
theorem t10677_ok : checkTreeNode 11 72 7 [1,0,5,3,0,4,0,0,2,6] [] [] t10677 = true := by
  decide +kernel
def t10676 : CertTree := (.conflictDup 2 4 7 9)
theorem t10676_ok : checkTreeNode 11 72 7 [1,0,5,3,0,4,0,6,2,0] [] [] t10676 = true := by
  decide +kernel
def t10675 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(1,p 0x1529490a1082)] [])
theorem t10675_ok : checkTreeNode 11 72 7 [1,0,5,3,0,4,6,0,2,0] [] [] t10675 = true := by
  decide +kernel
def t10674 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t10674_ok : checkTreeNode 11 72 7 [1,0,5,3,6,4,0,0,2,0] [] [] t10674 = true := by
  decide +kernel
def t10673 : CertTree := (.dual 4 [(1,p 0x2a52924cf1ce61a2948),(1,p 0xa94a4933c7398294a)] [])
theorem t10673_ok : checkTreeNode 11 72 7 [1,6,5,3,0,4,0,0,2,0] [] [] t10673 = true := by
  decide +kernel
def t10672 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a3162882),(2,p 0x2a529255520e61e314814a3122082),(2,p 0x1529492a78e730d14a40e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t10672_ok : checkTreeNode 11 72 7 [1,0,5,3,0,4,0,0,2,0] [6] [] t10672 = true := by
  decide +kernel
def t10671 : CertTree := (.branch false t26163 [(2,t26164),(4,t26165),(6,t26166),(7,t26167),(9,t26168)])
theorem t10671_ok : checkTreeNode 11 72 7 [1,5,0,3,0,4,0,0,2,0] [] [] t10671 = true := by
  dsimp only [t10671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26163_ok,t26164_ok,t26165_ok,t26166_ok,t26167_ok,t26168_ok]
  decide +kernel
def t3375 : CertTree := (.branch false t10690 [(1,t10691),(2,t10692),(4,t10693),(6,t10694),(7,t10695)])
theorem t3375_ok : checkTreeNode 11 72 6 [1,0,0,3,0,4,0,0,2,5] [] [] t3375 = true := by
  dsimp only [t3375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10690_ok,t10691_ok,t10692_ok,t10693_ok,t10694_ok,t10695_ok]
  decide +kernel
def t3374 : CertTree := (.branch false t10684 [(1,t10685),(2,t10686),(4,t10687),(6,t10688),(9,t10689)])
theorem t3374_ok : checkTreeNode 11 72 6 [1,0,0,3,0,4,0,5,2,0] [] [] t3374 = true := by
  dsimp only [t3374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10684_ok,t10685_ok,t10686_ok,t10687_ok,t10688_ok,t10689_ok]
  decide +kernel
def t3373 : CertTree := (.branch false t10678 [(1,t10679),(2,t10680),(4,t10681),(7,t10682),(9,t10683)])
theorem t3373_ok : checkTreeNode 11 72 6 [1,0,0,3,0,4,5,0,2,0] [] [] t3373 = true := by
  dsimp only [t3373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10678_ok,t10679_ok,t10680_ok,t10681_ok,t10682_ok,t10683_ok]
  decide +kernel
def t3372 : CertTree := (.dual 16 [(1,p 0x2a529255528e612728839079a3082),(1,p 0x2a52924c739c48a1082),(1,p 0x2a52924c739c38a1082),(1,p 0x1529490a1082)] [])
theorem t3372_ok : checkTreeNode 11 72 6 [1,0,0,3,5,4,0,0,2,0] [] [] t3372 = true := by
  decide +kernel
def t3371 : CertTree := (.branch false t10672 [(1,t10673),(4,t10674),(6,t10675),(7,t10676),(9,t10677)])
theorem t3371_ok : checkTreeNode 11 72 6 [1,0,5,3,0,4,0,0,2,0] [] [] t3371 = true := by
  dsimp only [t3371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10672_ok,t10673_ok,t10674_ok,t10675_ok,t10676_ok,t10677_ok]
  decide +kernel
def t3370 : CertTree := (.advance 0 2 t10671)
theorem t3370_ok : checkTreeNode 11 72 6 [1,5,0,3,0,4,0,0,2,0] [] [] t3370 = true := by
  dsimp only [t3370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10671_ok]
  decide +kernel
def t3369 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc4472906962882),(2,p 0x54a524aaa41cc3c62905922082),(2,p 0x54a524a9e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t3369_ok : checkTreeNode 11 72 6 [1,0,0,3,0,4,0,0,2,0] [5] [] t3369 = true := by
  decide +kernel
def t746 : CertTree := (.branch false t3369 [(1,t3370),(2,t3371),(4,t3372),(6,t3373),(7,t3374),(9,t3375)])
theorem t746_ok : checkTreeNode 11 72 5 [1,0,0,3,0,4,0,0,2,0] [] [] t746 = true := by
  dsimp only [t746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3369_ok,t3370_ok,t3371_ok,t3372_ok,t3373_ok,t3374_ok,t3375_ok]
  decide +kernel
end Pure11L72
