import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t136911 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t136911_ok : checkTreeNode 12 85 12 [1,0,3,5,0,10,9,7,11,4,2] [] [] t136911 = true := by
  decide +kernel
def t136910 : CertTree := (.conflictDup 3 5 6 8)
theorem t136910_ok : checkTreeNode 12 85 12 [1,0,3,5,11,10,9,7,0,4,2] [] [] t136910 = true := by
  decide +kernel
def t136909 : CertTree := (.conflictDup 1 4 5 7)
theorem t136909_ok : checkTreeNode 12 85 12 [1,11,3,5,0,10,9,7,0,4,2] [] [] t136909 = true := by
  decide +kernel
def t136908 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136908_ok : checkTreeNode 12 85 12 [1,0,3,5,0,10,9,7,0,4,2] [11] [] t136908 = true := by
  decide +kernel
def t136907 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t136907_ok : checkTreeNode 12 85 12 [1,0,3,5,0,10,7,11,9,4,2] [] [] t136907 = true := by
  decide +kernel
def t136906 : CertTree := (.dual 16 [(2,p 0x2e4a0e2106122082),(1,p 0x1121070e1882)] [])
theorem t136906_ok : checkTreeNode 12 85 12 [1,0,3,5,11,10,7,0,9,4,2] [] [] t136906 = true := by
  decide +kernel
def t136905 : CertTree := (.conflictDup 0 3 8 11)
theorem t136905_ok : checkTreeNode 12 85 12 [1,11,3,5,0,10,7,0,9,4,2] [] [] t136905 = true := by
  decide +kernel
def t136904 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t136904_ok : checkTreeNode 12 85 12 [1,0,3,5,0,10,7,0,9,4,2] [11] [] t136904 = true := by
  decide +kernel
def t136903 : CertTree := (.conflictDup 5 7 8 11)
theorem t136903_ok : checkTreeNode 12 85 12 [1,0,3,5,0,10,7,9,11,4,2] [] [] t136903 = true := by
  decide +kernel
def t136902 : CertTree := (.conflictDup 3 5 6 8)
theorem t136902_ok : checkTreeNode 12 85 12 [1,0,3,5,11,10,7,9,0,4,2] [] [] t136902 = true := by
  decide +kernel
def t136901 : CertTree := (.dual 4 [(1,p 0x2e4a503452902946)] [])
theorem t136901_ok : checkTreeNode 12 85 12 [1,11,3,5,0,10,7,9,0,4,2] [] [] t136901 = true := by
  decide +kernel
def t136900 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136900_ok : checkTreeNode 12 85 12 [1,0,3,5,0,10,7,9,0,4,2] [11] [] t136900 = true := by
  decide +kernel
def t136899 : CertTree := (.conflictDup 6 8 8 11)
theorem t136899_ok : checkTreeNode 12 85 12 [1,0,3,5,0,9,7,10,11,4,2] [] [] t136899 = true := by
  decide +kernel
def t136898 : CertTree := (.conflictDup 3 5 5 7)
theorem t136898_ok : checkTreeNode 12 85 12 [1,0,3,5,11,9,7,10,0,4,2] [] [] t136898 = true := by
  decide +kernel
def t136897 : CertTree := (.dual 3 [(1,p 0x2d291a2948)] [])
theorem t136897_ok : checkTreeNode 12 85 12 [1,11,3,5,0,9,7,10,0,4,2] [] [] t136897 = true := by
  decide +kernel
def t136896 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136896_ok : checkTreeNode 12 85 12 [1,0,3,5,0,9,7,10,0,4,2] [11] [] t136896 = true := by
  decide +kernel
def t136895 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t136895_ok : checkTreeNode 12 85 12 [1,0,3,5,0,7,9,10,11,4,2] [] [] t136895 = true := by
  decide +kernel
def t136894 : CertTree := (.conflictDup 2 5 6 8)
theorem t136894_ok : checkTreeNode 12 85 12 [1,0,3,5,11,7,9,10,0,4,2] [] [] t136894 = true := by
  decide +kernel
def t136893 : CertTree := (.conflictDup 1 4 6 8)
theorem t136893_ok : checkTreeNode 12 85 12 [1,11,3,5,0,7,9,10,0,4,2] [] [] t136893 = true := by
  decide +kernel
def t136892 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136892_ok : checkTreeNode 12 85 12 [1,0,3,5,0,7,9,10,0,4,2] [11] [] t136892 = true := by
  decide +kernel
def t98298 : CertTree := (.conflictDup 6 8 8 11)
theorem t98298_ok : checkTreeNode 12 85 11 [1,0,3,5,0,0,9,7,10,4,2] [] [] t98298 = true := by
  decide +kernel
def t98297 : CertTree := (.branch false t136908 [(1,t136909),(4,t136910),(8,t136911)])
theorem t98297_ok : checkTreeNode 12 85 11 [1,0,3,5,0,10,9,7,0,4,2] [] [] t98297 = true := by
  dsimp only [t98297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136908_ok,t136909_ok,t136910_ok,t136911_ok]
  decide +kernel
def t98296 : CertTree := (.dual 10002 [(818,p 0x5cb4a05a4e44831439881cc3162882),(91,p 0x172d281693911cc5162882),(455,p 0xb92940f18c5122082)] [])
theorem t98296_ok : checkTreeNode 12 85 11 [1,0,3,5,10,0,9,7,0,4,2] [] [] t98296 = true := by
  decide +kernel
def t98295 : CertTree := (.dual 5 [(1,p 0x5c94a079a2948),(1,p 0x94a46962948)] [])
theorem t98295_ok : checkTreeNode 12 85 11 [1,10,3,5,0,0,9,7,0,4,2] [] [] t98295 = true := by
  decide +kernel
def t98294 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t98294_ok : checkTreeNode 12 85 11 [1,0,3,5,0,0,9,7,0,4,2] [10] [] t98294 = true := by
  decide +kernel
def t98293 : CertTree := (.dual 10001 [(60,p 0x89e39481ca3162882),(181,p 0x89e39481ca3122082),(1205,p 0x89e314814a3122082),(120,p 0x3cd14a4122082),(121,p 0xf14a50e1882)] [])
theorem t98293_ok : checkTreeNode 12 85 11 [1,0,3,5,0,0,7,10,9,4,2] [] [] t98293 = true := by
  decide +kernel
def t98292 : CertTree := (.branch false t136904 [(1,t136905),(4,t136906),(7,t136907)])
theorem t98292_ok : checkTreeNode 12 85 11 [1,0,3,5,0,10,7,0,9,4,2] [] [] t98292 = true := by
  dsimp only [t98292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136904_ok,t136905_ok,t136906_ok,t136907_ok]
  decide +kernel
def t98291 : CertTree := (.conflictDup 3 5 8 11)
theorem t98291_ok : checkTreeNode 12 85 11 [1,0,3,5,10,0,7,0,9,4,2] [] [] t98291 = true := by
  decide +kernel
def t98290 : CertTree := (.conflictDup 1 3 8 10)
theorem t98290_ok : checkTreeNode 12 85 11 [1,10,3,5,0,0,7,0,9,4,2] [] [] t98290 = true := by
  decide +kernel
def t98289 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t98289_ok : checkTreeNode 12 85 11 [1,0,3,5,0,0,7,0,9,4,2] [10] [] t98289 = true := by
  decide +kernel
def t98288 : CertTree := (.conflictDup 6 8 8 11)
theorem t98288_ok : checkTreeNode 12 85 11 [1,0,3,5,0,0,7,9,10,4,2] [] [] t98288 = true := by
  decide +kernel
def t98287 : CertTree := (.branch false t136900 [(1,t136901),(4,t136902),(8,t136903)])
theorem t98287_ok : checkTreeNode 12 85 11 [1,0,3,5,0,10,7,9,0,4,2] [] [] t98287 = true := by
  dsimp only [t98287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136900_ok,t136901_ok,t136902_ok,t136903_ok]
  decide +kernel
def t98286 : CertTree := (.dual 10002 [(818,p 0x5cb4a05a4e44831439881cc3162882),(91,p 0x172d281693911cc5162882),(455,p 0xb92940f18c5122082)] [])
theorem t98286_ok : checkTreeNode 12 85 11 [1,0,3,5,10,0,7,9,0,4,2] [] [] t98286 = true := by
  decide +kernel
def t98285 : CertTree := (.dual 5 [(1,p 0x5c94a079a2948),(1,p 0x94a46962948)] [])
theorem t98285_ok : checkTreeNode 12 85 11 [1,10,3,5,0,0,7,9,0,4,2] [] [] t98285 = true := by
  decide +kernel
def t98284 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t98284_ok : checkTreeNode 12 85 11 [1,0,3,5,0,0,7,9,0,4,2] [10] [] t98284 = true := by
  decide +kernel
def t98283 : CertTree := (.conflictDup 5 7 8 11)
theorem t98283_ok : checkTreeNode 12 85 11 [1,0,3,5,0,9,7,0,10,4,2] [] [] t98283 = true := by
  decide +kernel
def t98282 : CertTree := (.branch false t136896 [(1,t136897),(4,t136898),(8,t136899)])
theorem t98282_ok : checkTreeNode 12 85 11 [1,0,3,5,0,9,7,10,0,4,2] [] [] t98282 = true := by
  dsimp only [t98282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136896_ok,t136897_ok,t136898_ok,t136899_ok]
  decide +kernel
def t98281 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t98281_ok : checkTreeNode 12 85 11 [1,0,3,5,10,9,7,0,0,4,2] [] [] t98281 = true := by
  decide +kernel
def t98280 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t98280_ok : checkTreeNode 12 85 11 [1,10,3,5,0,9,7,0,0,4,2] [] [] t98280 = true := by
  decide +kernel
def t98279 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t98279_ok : checkTreeNode 12 85 11 [1,0,3,5,0,9,7,0,0,4,2] [10] [] t98279 = true := by
  decide +kernel
def t98278 : CertTree := (.conflictDup 5 7 8 11)
theorem t98278_ok : checkTreeNode 12 85 11 [1,0,3,5,0,7,9,0,10,4,2] [] [] t98278 = true := by
  decide +kernel
def t98277 : CertTree := (.branch false t136892 [(1,t136893),(4,t136894),(8,t136895)])
theorem t98277_ok : checkTreeNode 12 85 11 [1,0,3,5,0,7,9,10,0,4,2] [] [] t98277 = true := by
  dsimp only [t98277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136892_ok,t136893_ok,t136894_ok,t136895_ok]
  decide +kernel
def t98276 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t98276_ok : checkTreeNode 12 85 11 [1,0,3,5,10,7,9,0,0,4,2] [] [] t98276 = true := by
  decide +kernel
def t98275 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t98275_ok : checkTreeNode 12 85 11 [1,10,3,5,0,7,9,0,0,4,2] [] [] t98275 = true := by
  decide +kernel
def t98274 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t98274_ok : checkTreeNode 12 85 11 [1,0,3,5,0,7,9,0,0,4,2] [10] [] t98274 = true := by
  decide +kernel
def t60449 : CertTree := (.dual 10001 [(60,p 0x2689e39481ca3162882),(181,p 0x2689e39481ca3122082),(1024,p 0x2689e314814a3122082),(181,p 0x2289e314814a3122082),(120,p 0x113cd14a4122082),(121,p 0x44f14a50e1882)] [])
theorem t60449_ok : checkTreeNode 12 85 10 [1,0,3,5,0,0,0,7,9,4,2] [] [] t60449 = true := by
  decide +kernel
def t60448 : CertTree := (.branch false t98294 [(1,t98295),(4,t98296),(5,t98297),(8,t98298)])
theorem t60448_ok : checkTreeNode 12 85 10 [1,0,3,5,0,0,9,7,0,4,2] [] [] t60448 = true := by
  dsimp only [t60448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98294_ok,t98295_ok,t98296_ok,t98297_ok,t98298_ok]
  decide +kernel
def t60447 : CertTree := (.dual 10002 [(833,p 0xb96941120e61e314818a3122082),(834,p 0xb96941120e61a314814a3122082)] [])
theorem t60447_ok : checkTreeNode 12 85 10 [1,0,3,5,0,9,0,7,0,4,2] [] [] t60447 = true := by
  decide +kernel
def t60446 : CertTree := (.dual 10001 [(278,p 0xb9694174c8314398818c3162882),(555,p 0xb969413447314318818c3162882),(556,p 0x5cb4a08a2398a18c4122082)] [])
theorem t60446_ok : checkTreeNode 12 85 10 [1,0,3,5,9,0,0,7,0,4,2] [] [] t60446 = true := by
  decide +kernel
def t60445 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x79a294a)] [])
theorem t60445_ok : checkTreeNode 12 85 10 [1,9,3,5,0,0,0,7,0,4,2] [] [] t60445 = true := by
  decide +kernel
def t60444 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t60444_ok : checkTreeNode 12 85 10 [1,0,3,5,0,0,0,7,0,4,2] [9] [] t60444 = true := by
  decide +kernel
def t60443 : CertTree := (.branch false t98289 [(1,t98290),(4,t98291),(5,t98292),(7,t98293)])
theorem t60443_ok : checkTreeNode 12 85 10 [1,0,3,5,0,0,7,0,9,4,2] [] [] t60443 = true := by
  dsimp only [t60443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98289_ok,t98290_ok,t98291_ok,t98292_ok,t98293_ok]
  decide +kernel
def t60442 : CertTree := (.branch false t98284 [(1,t98285),(4,t98286),(5,t98287),(8,t98288)])
theorem t60442_ok : checkTreeNode 12 85 10 [1,0,3,5,0,0,7,9,0,4,2] [] [] t60442 = true := by
  dsimp only [t60442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98284_ok,t98285_ok,t98286_ok,t98287_ok,t98288_ok]
  decide +kernel
def t60441 : CertTree := (.branch false t98279 [(1,t98280),(4,t98281),(7,t98282),(8,t98283)])
theorem t60441_ok : checkTreeNode 12 85 10 [1,0,3,5,0,9,7,0,0,4,2] [] [] t60441 = true := by
  dsimp only [t60441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98279_ok,t98280_ok,t98281_ok,t98282_ok,t98283_ok]
  decide +kernel
def t60440 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t60440_ok : checkTreeNode 12 85 10 [1,0,3,5,9,0,7,0,0,4,2] [] [] t60440 = true := by
  decide +kernel
def t60439 : CertTree := (.dual 10000 [(3333,p 0x1744841c7962948),(3334,p 0x21081a294a)] [])
theorem t60439_ok : checkTreeNode 12 85 10 [1,9,3,5,0,0,7,0,0,4,2] [] [] t60439 = true := by
  decide +kernel
def t60438 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t60438_ok : checkTreeNode 12 85 10 [1,0,3,5,0,0,7,0,0,4,2] [9] [] t60438 = true := by
  decide +kernel
def t60437 : CertTree := (.dual 10002 [(556,p 0x5d320e61e314818a3122082),(277,p 0x5d320e61e314814a3122082),(556,p 0x5d120e61e314814a3122082),(278,p 0x4d11ce61a294814a3122082)] [])
theorem t60437_ok : checkTreeNode 12 85 10 [1,0,3,5,0,7,0,0,9,4,2] [] [] t60437 = true := by
  decide +kernel
def t60436 : CertTree := (.dual 10002 [(833,p 0xb96941120e61e314818a3122082),(834,p 0xb96941120e61a314814a3122082)] [])
theorem t60436_ok : checkTreeNode 12 85 10 [1,0,3,5,0,7,0,9,0,4,2] [] [] t60436 = true := by
  decide +kernel
def t60435 : CertTree := (.branch false t98274 [(1,t98275),(4,t98276),(7,t98277),(8,t98278)])
theorem t60435_ok : checkTreeNode 12 85 10 [1,0,3,5,0,7,9,0,0,4,2] [] [] t60435 = true := by
  dsimp only [t60435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98274_ok,t98275_ok,t98276_ok,t98277_ok,t98278_ok]
  decide +kernel
def t60434 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t60434_ok : checkTreeNode 12 85 10 [1,0,3,5,9,7,0,0,0,4,2] [] [] t60434 = true := by
  decide +kernel
def t60433 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t60433_ok : checkTreeNode 12 85 10 [1,9,3,5,0,7,0,0,0,4,2] [] [] t60433 = true := by
  decide +kernel
def t60432 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t60432_ok : checkTreeNode 12 85 10 [1,0,3,5,0,7,0,0,0,4,2] [9] [] t60432 = true := by
  decide +kernel
def t32085 : CertTree := (.branch false t60444 [(1,t60445),(4,t60446),(5,t60447),(6,t60448),(8,t60449)])
theorem t32085_ok : checkTreeNode 12 85 9 [1,0,3,5,0,0,0,7,0,4,2] [] [] t32085 = true := by
  dsimp only [t32085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60444_ok,t60445_ok,t60446_ok,t60447_ok,t60448_ok,t60449_ok]
  decide +kernel
def t32084 : CertTree := (.branch false t60438 [(1,t60439),(4,t60440),(5,t60441),(7,t60442),(8,t60443)])
theorem t32084_ok : checkTreeNode 12 85 9 [1,0,3,5,0,0,7,0,0,4,2] [] [] t32084 = true := by
  dsimp only [t32084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60438_ok,t60439_ok,t60440_ok,t60441_ok,t60442_ok,t60443_ok]
  decide +kernel
def t32083 : CertTree := (.branch false t60432 [(1,t60433),(4,t60434),(6,t60435),(7,t60436),(8,t60437)])
theorem t32083_ok : checkTreeNode 12 85 9 [1,0,3,5,0,7,0,0,0,4,2] [] [] t32083 = true := by
  dsimp only [t32083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60432_ok,t60433_ok,t60434_ok,t60435_ok,t60436_ok,t60437_ok]
  decide +kernel
def t16109 : CertTree := (.dual 200 [(4,p 0xbae89e39481ca3162882),(2,p 0xba689e314818a3122082),(17,p 0xba689e314814a3122082),(2,p 0xba279e314814a3122082),(7,p 0x9a279a294814a3122082),(17,p 0x1e318c)] [])
theorem t16109_ok : checkTreeNode 12 85 8 [1,0,3,5,0,0,0,0,7,4,2] [] [] t16109 = true := by
  decide +kernel
def t16108 : CertTree := (.advance 2 4 t32085)
theorem t16108_ok : checkTreeNode 12 85 8 [1,0,3,5,0,0,0,7,0,4,2] [] [] t16108 = true := by
  dsimp only [t16108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32085_ok]
  decide +kernel
def t16107 : CertTree := (.advance 2 4 t32084)
theorem t16107_ok : checkTreeNode 12 85 8 [1,0,3,5,0,0,7,0,0,4,2] [] [] t16107 = true := by
  dsimp only [t16107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32084_ok]
  decide +kernel
def t16106 : CertTree := (.advance 2 4 t32083)
theorem t16106_ok : checkTreeNode 12 85 8 [1,0,3,5,0,7,0,0,0,4,2] [] [] t16106 = true := by
  dsimp only [t16106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32083_ok]
  decide +kernel
def t16105 : CertTree := (.dual 10001 [(156,p 0x175d744831439881cc3162882),(313,p 0x175d744731439881cc3162882),(312,p 0x175d5447314398818c3162882),(157,p 0x175d5447314318818c3162882),(156,p 0x175d3447314318818c3162882),(156,p 0x175d13c7314318818c3162882)] [])
theorem t16105_ok : checkTreeNode 12 85 8 [1,0,3,5,7,0,0,0,0,4,2] [] [] t16105 = true := by
  decide +kernel
def t16104 : CertTree := (.conflictDup 0 2 2 4)
theorem t16104_ok : checkTreeNode 12 85 8 [1,7,3,5,0,0,0,0,0,4,2] [] [] t16104 = true := by
  decide +kernel
def t16103 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394818a3162882),(1,p 0x2eba689e314814a3122082),(2,p 0x175d144f18a4122082),(3,p 0x174513cd14a40e1882),(1,p 0x113cd14a50a1082)] [])
theorem t16103_ok : checkTreeNode 12 85 8 [1,0,3,5,0,0,0,0,0,4,2] [7] [] t16103 = true := by
  decide +kernel
def t7433 : CertTree := (.branch false t16103 [(1,t16104),(4,t16105),(5,t16106),(6,t16107),(7,t16108),(8,t16109)])
theorem t7433_ok : checkTreeNode 12 85 7 [1,0,3,5,0,0,0,0,0,4,2] [] [] t7433 = true := by
  dsimp only [t7433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16103_ok,t16104_ok,t16105_ok,t16106_ok,t16107_ok,t16108_ok,t16109_ok]
  decide +kernel
def t2890 : CertTree := (.advance 9 11 t7433)
theorem t2890_ok : checkTreeNode 12 85 6 [1,0,3,5,0,0,0,0,0,4,2] [] [] t2890 = true := by
  dsimp only [t2890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7433_ok]
  decide +kernel
end Pure12L85
