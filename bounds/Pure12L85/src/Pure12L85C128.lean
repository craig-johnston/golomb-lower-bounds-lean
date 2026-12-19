import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208035 : CertTree := (.conflictDup 5 7 8 11)
theorem t208035_ok : checkTreeNode 12 85 15 [5,3,10,0,1,11,9,7,14,4,2] [] [] t208035 = true := by
  decide +kernel
def t208034 : CertTree := (.conflictDup 1 4 5 8)
theorem t208034_ok : checkTreeNode 12 85 15 [5,3,10,14,1,11,9,7,0,4,2] [] [] t208034 = true := by
  decide +kernel
def t208033 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208033_ok : checkTreeNode 12 85 15 [5,3,10,0,1,11,9,7,0,4,2] [14] [] t208033 = true := by
  decide +kernel
def t208032 : CertTree := (.conflictDup 4 7 7 10)
theorem t208032_ok : checkTreeNode 12 85 15 [5,3,0,11,1,9,14,7,13,4,2] [] [] t208032 = true := by
  decide +kernel
def t208031 : CertTree := (.conflictDup 1 3 8 10)
theorem t208031_ok : checkTreeNode 12 85 15 [5,3,14,11,1,9,0,7,13,4,2] [] [] t208031 = true := by
  decide +kernel
def t208030 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t208030_ok : checkTreeNode 12 85 15 [5,3,0,11,1,9,0,7,13,4,2] [14] [] t208030 = true := by
  decide +kernel
def t208029 : CertTree := (.conflictDup 6 8 8 11)
theorem t208029_ok : checkTreeNode 12 85 15 [5,3,9,0,1,10,13,7,14,4,2] [] [] t208029 = true := by
  decide +kernel
def t208028 : CertTree := (.conflictDup 2 4 5 7)
theorem t208028_ok : checkTreeNode 12 85 15 [5,3,9,14,1,10,13,7,0,4,2] [] [] t208028 = true := by
  decide +kernel
def t208027 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208027_ok : checkTreeNode 12 85 15 [5,3,9,0,1,10,13,7,0,4,2] [14] [] t208027 = true := by
  decide +kernel
def t208026 : CertTree := (.conflictDup 6 8 8 11)
theorem t208026_ok : checkTreeNode 12 85 15 [5,3,7,0,1,12,9,11,14,4,2] [] [] t208026 = true := by
  decide +kernel
def t208025 : CertTree := (.conflictDup 2 4 5 7)
theorem t208025_ok : checkTreeNode 12 85 15 [5,3,7,14,1,12,9,11,0,4,2] [] [] t208025 = true := by
  decide +kernel
def t208024 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208024_ok : checkTreeNode 12 85 15 [5,3,7,0,1,12,9,11,0,4,2] [14] [] t208024 = true := by
  decide +kernel
def t201403 : CertTree := (.branch false t208033 [(3,t208034),(8,t208035)])
theorem t201403_ok : checkTreeNode 12 85 14 [5,3,10,0,1,11,9,7,0,4,2] [] [] t201403 = true := by
  dsimp only [t201403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208033_ok,t208034_ok,t208035_ok]
  decide +kernel
def t201402 : CertTree := (.branch false t208030 [(2,t208031),(6,t208032)])
theorem t201402_ok : checkTreeNode 12 85 14 [5,3,0,11,1,9,0,7,13,4,2] [] [] t201402 = true := by
  dsimp only [t201402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208030_ok,t208031_ok,t208032_ok]
  decide +kernel
def t201401 : CertTree := (.dual 10 [(1,p 0x5cb4a0524e34518828c2)] [])
theorem t201401_ok : checkTreeNode 12 85 14 [5,3,0,11,1,9,13,7,0,4,2] [] [] t201401 = true := by
  decide +kernel
def t201400 : CertTree := (.conflictDup 0 3 3 6)
theorem t201400_ok : checkTreeNode 12 85 14 [5,3,13,11,1,9,0,7,0,4,2] [] [] t201400 = true := by
  decide +kernel
def t201399 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201399_ok : checkTreeNode 12 85 14 [5,3,0,11,1,9,0,7,0,4,2] [13] [] t201399 = true := by
  decide +kernel
def t201398 : CertTree := (.conflictDup 0 3 8 10)
theorem t201398_ok : checkTreeNode 12 85 14 [5,3,9,0,1,10,0,7,13,4,2] [] [] t201398 = true := by
  decide +kernel
def t201397 : CertTree := (.branch false t208027 [(3,t208028),(8,t208029)])
theorem t201397_ok : checkTreeNode 12 85 14 [5,3,9,0,1,10,13,7,0,4,2] [] [] t201397 = true := by
  dsimp only [t201397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208027_ok,t208028_ok,t208029_ok]
  decide +kernel
def t201396 : CertTree := (.dual 8 [(1,p 0x2e5a504c939841ca)] [])
theorem t201396_ok : checkTreeNode 12 85 14 [5,3,9,13,1,10,0,7,0,4,2] [] [] t201396 = true := by
  decide +kernel
def t201395 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t201395_ok : checkTreeNode 12 85 14 [5,3,9,0,1,10,0,7,0,4,2] [13] [] t201395 = true := by
  decide +kernel
def t201394 : CertTree := (.conflictDup 5 7 8 10)
theorem t201394_ok : checkTreeNode 12 85 14 [5,3,12,0,1,10,7,9,13,4,2] [] [] t201394 = true := by
  decide +kernel
def t201393 : CertTree := (.conflictDup 2 5 5 8)
theorem t201393_ok : checkTreeNode 12 85 14 [5,3,12,13,1,10,7,9,0,4,2] [] [] t201393 = true := by
  decide +kernel
def t201392 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201392_ok : checkTreeNode 12 85 14 [5,3,12,0,1,10,7,9,0,4,2] [13] [] t201392 = true := by
  decide +kernel
def t201391 : CertTree := (.branch false t208024 [(3,t208025),(8,t208026)])
theorem t201391_ok : checkTreeNode 12 85 14 [5,3,7,0,1,12,9,11,0,4,2] [] [] t201391 = true := by
  dsimp only [t201391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208024_ok,t208025_ok,t208026_ok]
  decide +kernel
def t186078 : CertTree := (.conflictDup 6 8 8 10)
theorem t186078_ok : checkTreeNode 12 85 13 [5,3,0,0,1,10,9,7,12,4,2] [] [] t186078 = true := by
  decide +kernel
def t186077 : CertTree := (.dual 11 [(1,p 0x172d281693894984a4a34618828c2)] [])
theorem t186077_ok : checkTreeNode 12 85 13 [5,3,0,12,1,10,9,7,0,4,2] [] [] t186077 = true := by
  decide +kernel
def t186076 : CertTree := (.conflictDup 0 3 4 7)
theorem t186076_ok : checkTreeNode 12 85 13 [5,3,12,0,1,10,9,7,0,4,2] [] [] t186076 = true := by
  decide +kernel
def t186075 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t186075_ok : checkTreeNode 12 85 13 [5,3,0,0,1,10,9,7,0,4,2] [12] [] t186075 = true := by
  decide +kernel
def t186074 : CertTree := (.advance 1 3 t201403)
theorem t186074_ok : checkTreeNode 12 85 13 [5,3,10,0,1,11,9,7,0,4,2] [] [] t186074 = true := by
  dsimp only [t186074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201403_ok]
  decide +kernel
def t186073 : CertTree := (.conflictDup 6 8 8 11)
theorem t186073_ok : checkTreeNode 12 85 13 [5,3,0,0,1,9,11,7,12,4,2] [] [] t186073 = true := by
  decide +kernel
def t186072 : CertTree := (.dual 11 [(1,p 0x172d281693894984a4a34618828c2)] [])
theorem t186072_ok : checkTreeNode 12 85 13 [5,3,0,12,1,9,11,7,0,4,2] [] [] t186072 = true := by
  decide +kernel
def t186071 : CertTree := (.conflictDup 0 3 5 7)
theorem t186071_ok : checkTreeNode 12 85 13 [5,3,12,0,1,9,11,7,0,4,2] [] [] t186071 = true := by
  decide +kernel
def t186070 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t186070_ok : checkTreeNode 12 85 13 [5,3,0,0,1,9,11,7,0,4,2] [12] [] t186070 = true := by
  decide +kernel
def t186069 : CertTree := (.branch false t201399 [(2,t201400),(6,t201401),(8,t201402)])
theorem t186069_ok : checkTreeNode 12 85 13 [5,3,0,11,1,9,0,7,0,4,2] [] [] t186069 = true := by
  dsimp only [t186069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201399_ok,t201400_ok,t201401_ok,t201402_ok]
  decide +kernel
def t186068 : CertTree := (.conflictDup 0 3 7 9)
theorem t186068_ok : checkTreeNode 12 85 13 [5,3,11,0,1,9,0,7,12,4,2] [] [] t186068 = true := by
  decide +kernel
def t186067 : CertTree := (.conflictDup 0 3 6 8)
theorem t186067_ok : checkTreeNode 12 85 13 [5,3,11,0,1,9,12,7,0,4,2] [] [] t186067 = true := by
  decide +kernel
def t186066 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t186066_ok : checkTreeNode 12 85 13 [5,3,11,12,1,9,0,7,0,4,2] [] [] t186066 = true := by
  decide +kernel
def t186065 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186065_ok : checkTreeNode 12 85 13 [5,3,11,0,1,9,0,7,0,4,2] [12] [] t186065 = true := by
  decide +kernel
def t186064 : CertTree := (.branch false t201395 [(3,t201396),(6,t201397),(8,t201398)])
theorem t186064_ok : checkTreeNode 12 85 13 [5,3,9,0,1,10,0,7,0,4,2] [] [] t186064 = true := by
  dsimp only [t186064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201395_ok,t201396_ok,t201397_ok,t201398_ok]
  decide +kernel
def t186063 : CertTree := (.conflictDup 4 7 8 11)
theorem t186063_ok : checkTreeNode 12 85 13 [5,3,0,0,1,10,7,9,12,4,2] [] [] t186063 = true := by
  decide +kernel
def t186062 : CertTree := (.dual 11 [(1,p 0x172d281693894984a4a34618828c2)] [])
theorem t186062_ok : checkTreeNode 12 85 13 [5,3,0,12,1,10,7,9,0,4,2] [] [] t186062 = true := by
  decide +kernel
def t186061 : CertTree := (.branch false t201392 [(3,t201393),(8,t201394)])
theorem t186061_ok : checkTreeNode 12 85 13 [5,3,12,0,1,10,7,9,0,4,2] [] [] t186061 = true := by
  dsimp only [t186061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201392_ok,t201393_ok,t201394_ok]
  decide +kernel
def t186060 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t186060_ok : checkTreeNode 12 85 13 [5,3,0,0,1,10,7,9,0,4,2] [12] [] t186060 = true := by
  decide +kernel
def t186059 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t186059_ok : checkTreeNode 12 85 13 [5,3,7,0,1,0,9,11,12,4,2] [] [] t186059 = true := by
  decide +kernel
def t186058 : CertTree := (.advance 4 6 t201391)
theorem t186058_ok : checkTreeNode 12 85 13 [5,3,7,0,1,12,9,11,0,4,2] [] [] t186058 = true := by
  dsimp only [t186058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201391_ok]
  decide +kernel
def t186057 : CertTree := (.conflictDup 2 5 6 8)
theorem t186057_ok : checkTreeNode 12 85 13 [5,3,7,12,1,0,9,11,0,4,2] [] [] t186057 = true := by
  decide +kernel
def t186056 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t186056_ok : checkTreeNode 12 85 13 [5,3,7,0,1,0,9,11,0,4,2] [12] [] t186056 = true := by
  decide +kernel
def t157232 : CertTree := (.branch false t186075 [(2,t186076),(3,t186077),(8,t186078)])
theorem t157232_ok : checkTreeNode 12 85 12 [5,3,0,0,1,10,9,7,0,4,2] [] [] t157232 = true := by
  dsimp only [t157232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186075_ok,t186076_ok,t186077_ok,t186078_ok]
  decide +kernel
def t157231 : CertTree := (.conflictDup 0 3 7 9)
theorem t157231_ok : checkTreeNode 12 85 12 [5,3,10,0,1,0,9,7,11,4,2] [] [] t157231 = true := by
  decide +kernel
def t157230 : CertTree := (.advance 4 6 t186074)
theorem t157230_ok : checkTreeNode 12 85 12 [5,3,10,0,1,11,9,7,0,4,2] [] [] t157230 = true := by
  dsimp only [t157230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186074_ok]
  decide +kernel
def t157229 : CertTree := (.dual 20 [(1,p 0xb96940a49c89062873103186),(1,p 0x5cb4a04a4e4473143188),(1,p 0x2e52503c73143188)] [])
theorem t157229_ok : checkTreeNode 12 85 12 [5,3,10,11,1,0,9,7,0,4,2] [] [] t157229 = true := by
  decide +kernel
def t157228 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157228_ok : checkTreeNode 12 85 12 [5,3,10,0,1,0,9,7,0,4,2] [11] [] t157228 = true := by
  decide +kernel
def t157227 : CertTree := (.dual 5 [(1,p 0x111ce60e728d1c318818c2),(1,p 0x739c58e18c4)] [])
theorem t157227_ok : checkTreeNode 12 85 12 [5,3,0,0,1,9,0,7,11,4,2] [] [] t157227 = true := by
  decide +kernel
def t157226 : CertTree := (.branch false t186070 [(2,t186071),(3,t186072),(8,t186073)])
theorem t157226_ok : checkTreeNode 12 85 12 [5,3,0,0,1,9,11,7,0,4,2] [] [] t157226 = true := by
  dsimp only [t157226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186070_ok,t186071_ok,t186072_ok,t186073_ok]
  decide +kernel
def t157225 : CertTree := (.advance 3 5 t186069)
theorem t157225_ok : checkTreeNode 12 85 12 [5,3,0,11,1,9,0,7,0,4,2] [] [] t157225 = true := by
  dsimp only [t157225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186069_ok]
  decide +kernel
def t157224 : CertTree := (.branch false t186065 [(3,t186066),(6,t186067),(8,t186068)])
theorem t157224_ok : checkTreeNode 12 85 12 [5,3,11,0,1,9,0,7,0,4,2] [] [] t157224 = true := by
  dsimp only [t157224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186065_ok,t186066_ok,t186067_ok,t186068_ok]
  decide +kernel
def t157223 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157223_ok : checkTreeNode 12 85 12 [5,3,0,0,1,9,0,7,0,4,2] [11] [] t157223 = true := by
  decide +kernel
def t157222 : CertTree := (.advance 1 3 t186064)
theorem t157222_ok : checkTreeNode 12 85 12 [5,3,9,0,1,10,0,7,0,4,2] [] [] t157222 = true := by
  dsimp only [t157222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186064_ok]
  decide +kernel
def t157221 : CertTree := (.branch false t186060 [(2,t186061),(3,t186062),(8,t186063)])
theorem t157221_ok : checkTreeNode 12 85 12 [5,3,0,0,1,10,7,9,0,4,2] [] [] t157221 = true := by
  dsimp only [t157221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186060_ok,t186061_ok,t186062_ok,t186063_ok]
  decide +kernel
def t157220 : CertTree := (.dual 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] [])
theorem t157220_ok : checkTreeNode 12 85 12 [5,3,10,0,1,0,7,9,11,4,2] [] [] t157220 = true := by
  decide +kernel
def t157219 : CertTree := (.conflictDup 0 3 5 7)
theorem t157219_ok : checkTreeNode 12 85 12 [5,3,10,0,1,11,7,9,0,4,2] [] [] t157219 = true := by
  decide +kernel
def t157218 : CertTree := (.dual 20 [(1,p 0xb96940a49c89062873103186),(1,p 0x5cb4a04a4e4473143188),(1,p 0x2e52503c73143188)] [])
theorem t157218_ok : checkTreeNode 12 85 12 [5,3,10,11,1,0,7,9,0,4,2] [] [] t157218 = true := by
  decide +kernel
def t157217 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157217_ok : checkTreeNode 12 85 12 [5,3,10,0,1,0,7,9,0,4,2] [11] [] t157217 = true := by
  decide +kernel
def t157216 : CertTree := (.conflictDup 0 3 8 10)
theorem t157216_ok : checkTreeNode 12 85 12 [5,3,7,0,1,0,9,0,11,4,2] [] [] t157216 = true := by
  decide +kernel
def t157215 : CertTree := (.branch false t186056 [(3,t186057),(5,t186058),(8,t186059)])
theorem t157215_ok : checkTreeNode 12 85 12 [5,3,7,0,1,0,9,11,0,4,2] [] [] t157215 = true := by
  dsimp only [t157215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186056_ok,t186057_ok,t186058_ok,t186059_ok]
  decide +kernel
def t157214 : CertTree := (.dual 4 [(1,p 0x1744841c2908),(1,p 0x4c84202908)] [])
theorem t157214_ok : checkTreeNode 12 85 12 [5,3,7,0,1,11,9,0,0,4,2] [] [] t157214 = true := by
  decide +kernel
def t157213 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t157213_ok : checkTreeNode 12 85 12 [5,3,7,11,1,0,9,0,0,4,2] [] [] t157213 = true := by
  decide +kernel
def t157212 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t157212_ok : checkTreeNode 12 85 12 [5,3,7,0,1,0,9,0,0,4,2] [11] [] t157212 = true := by
  decide +kernel
def t117301 : CertTree := (.conflictDup 6 8 8 11)
theorem t117301_ok : checkTreeNode 12 85 11 [5,3,0,0,1,0,9,7,10,4,2] [] [] t117301 = true := by
  decide +kernel
def t117300 : CertTree := (.advance 4 6 t157232)
theorem t117300_ok : checkTreeNode 12 85 11 [5,3,0,0,1,10,9,7,0,4,2] [] [] t117300 = true := by
  dsimp only [t117300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157232_ok]
  decide +kernel
def t117299 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2),(1,p 0x318c)] [])
theorem t117299_ok : checkTreeNode 12 85 11 [5,3,0,10,1,0,9,7,0,4,2] [] [] t117299 = true := by
  decide +kernel
def t117298 : CertTree := (.branch false t157228 [(3,t157229),(5,t157230),(8,t157231)])
theorem t117298_ok : checkTreeNode 12 85 11 [5,3,10,0,1,0,9,7,0,4,2] [] [] t117298 = true := by
  dsimp only [t117298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157228_ok,t157229_ok,t157230_ok,t157231_ok]
  decide +kernel
def t117297 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117297_ok : checkTreeNode 12 85 11 [5,3,0,0,1,0,9,7,0,4,2] [10] [] t117297 = true := by
  decide +kernel
def t117296 : CertTree := (.branch false t157223 [(2,t157224),(3,t157225),(6,t157226),(8,t157227)])
theorem t117296_ok : checkTreeNode 12 85 11 [5,3,0,0,1,9,0,7,0,4,2] [] [] t117296 = true := by
  dsimp only [t117296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157223_ok,t157224_ok,t157225_ok,t157226_ok,t157227_ok]
  decide +kernel
def t117295 : CertTree := (.conflictDup 0 3 7 9)
theorem t117295_ok : checkTreeNode 12 85 11 [5,3,9,0,1,0,0,7,10,4,2] [] [] t117295 = true := by
  decide +kernel
def t117294 : CertTree := (.conflictDup 0 3 6 8)
theorem t117294_ok : checkTreeNode 12 85 11 [5,3,9,0,1,0,10,7,0,4,2] [] [] t117294 = true := by
  decide +kernel
def t117293 : CertTree := (.advance 4 6 t157222)
theorem t117293_ok : checkTreeNode 12 85 11 [5,3,9,0,1,10,0,7,0,4,2] [] [] t117293 = true := by
  dsimp only [t117293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157222_ok]
  decide +kernel
def t117292 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t117292_ok : checkTreeNode 12 85 11 [5,3,9,10,1,0,0,7,0,4,2] [] [] t117292 = true := by
  decide +kernel
def t117291 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t117291_ok : checkTreeNode 12 85 11 [5,3,9,0,1,0,0,7,0,4,2] [10] [] t117291 = true := by
  decide +kernel
def t117290 : CertTree := (.dual 11 [(1,p 0x890628f2c518820c2),(1,p 0x78c628b1c318818c2)] [])
theorem t117290_ok : checkTreeNode 12 85 11 [5,3,0,0,1,0,7,10,9,4,2] [] [] t117290 = true := by
  decide +kernel
def t117289 : CertTree := (.dual 4 [(1,p 0x890838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t117289_ok : checkTreeNode 12 85 11 [5,3,0,0,1,10,7,0,9,4,2] [] [] t117289 = true := by
  decide +kernel
def t117288 : CertTree := (.dual 10 [(1,p 0x2e520e44831439882c518828c2),(1,p 0x421034631418c6)] [])
theorem t117288_ok : checkTreeNode 12 85 11 [5,3,0,10,1,0,7,0,9,4,2] [] [] t117288 = true := by
  decide +kernel
def t117287 : CertTree := (.conflictDup 1 3 8 10)
theorem t117287_ok : checkTreeNode 12 85 11 [5,3,10,0,1,0,7,0,9,4,2] [] [] t117287 = true := by
  decide +kernel
def t117286 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t117286_ok : checkTreeNode 12 85 11 [5,3,0,0,1,0,7,0,9,4,2] [10] [] t117286 = true := by
  decide +kernel
def t117285 : CertTree := (.conflictDup 6 8 8 11)
theorem t117285_ok : checkTreeNode 12 85 11 [5,3,0,0,1,0,7,9,10,4,2] [] [] t117285 = true := by
  decide +kernel
def t117284 : CertTree := (.advance 4 6 t157221)
theorem t117284_ok : checkTreeNode 12 85 11 [5,3,0,0,1,10,7,9,0,4,2] [] [] t117284 = true := by
  dsimp only [t117284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157221_ok]
  decide +kernel
def t117283 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2),(1,p 0x318c)] [])
theorem t117283_ok : checkTreeNode 12 85 11 [5,3,0,10,1,0,7,9,0,4,2] [] [] t117283 = true := by
  decide +kernel
def t117282 : CertTree := (.branch false t157217 [(3,t157218),(5,t157219),(8,t157220)])
theorem t117282_ok : checkTreeNode 12 85 11 [5,3,10,0,1,0,7,9,0,4,2] [] [] t117282 = true := by
  dsimp only [t117282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157217_ok,t157218_ok,t157219_ok,t157220_ok]
  decide +kernel
def t117281 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117281_ok : checkTreeNode 12 85 11 [5,3,0,0,1,0,7,9,0,4,2] [10] [] t117281 = true := by
  decide +kernel
def t117280 : CertTree := (.dual 2 [(1,p 0x22420e3463142908)] [])
theorem t117280_ok : checkTreeNode 12 85 11 [5,3,9,0,1,0,7,0,10,4,2] [] [] t117280 = true := by
  decide +kernel
def t117279 : CertTree := (.conflictDup 0 3 6 8)
theorem t117279_ok : checkTreeNode 12 85 11 [5,3,9,0,1,0,7,10,0,4,2] [] [] t117279 = true := by
  decide +kernel
def t117278 : CertTree := (.conflictDup 0 3 5 7)
theorem t117278_ok : checkTreeNode 12 85 11 [5,3,9,0,1,10,7,0,0,4,2] [] [] t117278 = true := by
  decide +kernel
def t117277 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t117277_ok : checkTreeNode 12 85 11 [5,3,9,10,1,0,7,0,0,4,2] [] [] t117277 = true := by
  decide +kernel
def t117276 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t117276_ok : checkTreeNode 12 85 11 [5,3,9,0,1,0,7,0,0,4,2] [10] [] t117276 = true := by
  decide +kernel
def t117275 : CertTree := (.branch false t157212 [(3,t157213),(5,t157214),(7,t157215),(8,t157216)])
theorem t117275_ok : checkTreeNode 12 85 11 [5,3,7,0,1,0,9,0,0,4,2] [] [] t117275 = true := by
  dsimp only [t117275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157212_ok,t157213_ok,t157214_ok,t157215_ok,t157216_ok]
  decide +kernel
def t78343 : CertTree := (.dual 10000 [(625,p 0x2a890628f2c518828c2),(1250,p 0x2278c628b1c318818c2),(208,p 0x1e68c628b1c318818c2),(417,p 0xf3463142908)] [])
theorem t78343_ok : checkTreeNode 12 85 10 [5,3,0,0,1,0,0,7,9,4,2] [] [] t78343 = true := by
  decide +kernel
def t78342 : CertTree := (.branch false t117297 [(2,t117298),(3,t117299),(5,t117300),(8,t117301)])
theorem t78342_ok : checkTreeNode 12 85 10 [5,3,0,0,1,0,9,7,0,4,2] [] [] t78342 = true := by
  dsimp only [t78342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117297_ok,t117298_ok,t117299_ok,t117300_ok,t117301_ok]
  decide +kernel
def t78341 : CertTree := (.advance 4 6 t117296)
theorem t78341_ok : checkTreeNode 12 85 10 [5,3,0,0,1,9,0,7,0,4,2] [] [] t78341 = true := by
  dsimp only [t78341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117296_ok]
  decide +kernel
def t78340 : CertTree := (.dual 10002 [(968,p 0xb969417448314398834518828c2),(322,p 0xa92940f34631418c6),(323,p 0x25291a318a)] [])
theorem t78340_ok : checkTreeNode 12 85 10 [5,3,0,9,1,0,0,7,0,4,2] [] [] t78340 = true := by
  decide +kernel
def t78339 : CertTree := (.branch false t117291 [(3,t117292),(5,t117293),(6,t117294),(8,t117295)])
theorem t78339_ok : checkTreeNode 12 85 10 [5,3,9,0,1,0,0,7,0,4,2] [] [] t78339 = true := by
  dsimp only [t78339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117291_ok,t117292_ok,t117293_ok,t117294_ok,t117295_ok]
  decide +kernel
def t78338 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t78338_ok : checkTreeNode 12 85 10 [5,3,0,0,1,0,0,7,0,4,2] [9] [] t78338 = true := by
  decide +kernel
def t78337 : CertTree := (.branch false t117286 [(2,t117287),(3,t117288),(5,t117289),(7,t117290)])
theorem t78337_ok : checkTreeNode 12 85 10 [5,3,0,0,1,0,7,0,9,4,2] [] [] t78337 = true := by
  dsimp only [t78337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117286_ok,t117287_ok,t117288_ok,t117289_ok,t117290_ok]
  decide +kernel
def t78336 : CertTree := (.branch false t117281 [(2,t117282),(3,t117283),(5,t117284),(8,t117285)])
theorem t78336_ok : checkTreeNode 12 85 10 [5,3,0,0,1,0,7,9,0,4,2] [] [] t78336 = true := by
  dsimp only [t78336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117281_ok,t117282_ok,t117283_ok,t117284_ok,t117285_ok]
  decide +kernel
def t78335 : CertTree := (.dual 9994 [(169,p 0xbae5a0e2d061682913c718830c2),(170,p 0xbae5a0e29061482913c718830c2),(169,p 0xbae5a0e29061482913c618830c2),(1017,p 0x2e890838b1c318818c2)] [])
theorem t78335_ok : checkTreeNode 12 85 10 [5,3,0,0,1,9,7,0,0,4,2] [] [] t78335 = true := by
  decide +kernel
def t78334 : CertTree := (.dual 10000 [(556,p 0xbae5a0e44831439882c518828c2),(555,p 0xbae4a0e44831439882c518828c2),(556,p 0x25291a318a),(555,p 0x4a52)] [])
theorem t78334_ok : checkTreeNode 12 85 10 [5,3,0,9,1,0,7,0,0,4,2] [] [] t78334 = true := by
  decide +kernel
def t78333 : CertTree := (.branch false t117276 [(3,t117277),(5,t117278),(7,t117279),(8,t117280)])
theorem t78333_ok : checkTreeNode 12 85 10 [5,3,9,0,1,0,7,0,0,4,2] [] [] t78333 = true := by
  dsimp only [t78333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117276_ok,t117277_ok,t117278_ok,t117279_ok,t117280_ok]
  decide +kernel
def t78332 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t78332_ok : checkTreeNode 12 85 10 [5,3,0,0,1,0,7,0,0,4,2] [9] [] t78332 = true := by
  decide +kernel
def t78331 : CertTree := (.conflictDup 0 3 8 11)
theorem t78331_ok : checkTreeNode 12 85 10 [5,3,7,0,1,0,0,0,9,4,2] [] [] t78331 = true := by
  decide +kernel
def t78330 : CertTree := (.dual 11 [(1,p 0xb96941344831468a41852082902),(1,p 0x16948f3463142908),(1,p 0x94a479a318a),(2,p 0x39ce)] [])
theorem t78330_ok : checkTreeNode 12 85 10 [5,3,7,0,1,0,0,9,0,4,2] [] [] t78330 = true := by
  decide +kernel
def t78329 : CertTree := (.advance 1 3 t117275)
theorem t78329_ok : checkTreeNode 12 85 10 [5,3,7,0,1,0,9,0,0,4,2] [] [] t78329 = true := by
  dsimp only [t78329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117275_ok]
  decide +kernel
def t78328 : CertTree := (.conflictDup 1 3 4 6)
theorem t78328_ok : checkTreeNode 12 85 10 [5,3,7,0,1,9,0,0,0,4,2] [] [] t78328 = true := by
  decide +kernel
def t78327 : CertTree := (.conflictDup 1 3 3 5)
theorem t78327_ok : checkTreeNode 12 85 10 [5,3,7,9,1,0,0,0,0,4,2] [] [] t78327 = true := by
  decide +kernel
def t78326 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t78326_ok : checkTreeNode 12 85 10 [5,3,7,0,1,0,0,0,0,4,2] [9] [] t78326 = true := by
  decide +kernel
def t42646 : CertTree := (.conflictDup 1 3 8 10)
theorem t42646_ok : checkTreeNode 12 85 9 [6,4,7,0,1,0,0,0,8,3,2] [] [] t42646 = true := by
  decide +kernel
def t42645 : CertTree := (.dual 7 [(1,p 0x5cb4a09a2418a34520c2904)] [])
theorem t42645_ok : checkTreeNode 12 85 9 [6,4,7,0,1,0,0,8,0,3,2] [] [] t42645 = true := by
  decide +kernel
def t42644 : CertTree := (.dual 10001 [(417,p 0xbae5a0e44831478c41852082902),(416,p 0xbae5a0e44831468a41852082902),(834,p 0xba2420e3c73142908)] [])
theorem t42644_ok : checkTreeNode 12 85 9 [6,4,7,0,1,0,8,0,0,3,2] [] [] t42644 = true := by
  decide +kernel
def t42643 : CertTree := (.dual 9999 [(833,p 0xbae890730839468c41852082902),(417,p 0x2e89e39cc1ce5162906),(3750,p 0x9a239ce)] [])
theorem t42643_ok : checkTreeNode 12 85 9 [6,4,7,0,1,8,0,0,0,3,2] [] [] t42643 = true := by
  decide +kernel
def t42642 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t42642_ok : checkTreeNode 12 85 9 [6,4,7,8,1,0,0,0,0,3,2] [] [] t42642 = true := by
  decide +kernel
def t42641 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t42641_ok : checkTreeNode 12 85 9 [6,4,7,0,1,0,0,0,0,3,2] [8] [] t42641 = true := by
  decide +kernel
def t42559 : CertTree := (.branch false t78338 [(2,t78339),(3,t78340),(5,t78341),(6,t78342),(8,t78343)])
theorem t42559_ok : checkTreeNode 12 85 9 [5,3,0,0,1,0,0,7,0,4,2] [] [] t42559 = true := by
  dsimp only [t42559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78338_ok,t78339_ok,t78340_ok,t78341_ok,t78342_ok,t78343_ok]
  decide +kernel
def t42558 : CertTree := (.branch false t78332 [(2,t78333),(3,t78334),(5,t78335),(7,t78336),(8,t78337)])
theorem t42558_ok : checkTreeNode 12 85 9 [5,3,0,0,1,0,7,0,0,4,2] [] [] t42558 = true := by
  dsimp only [t42558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78332_ok,t78333_ok,t78334_ok,t78335_ok,t78336_ok,t78337_ok]
  decide +kernel
def t42557 : CertTree := (.branch false t78326 [(3,t78327),(5,t78328),(6,t78329),(7,t78330),(8,t78331)])
theorem t42557_ok : checkTreeNode 12 85 9 [5,3,7,0,1,0,0,0,0,4,2] [] [] t42557 = true := by
  dsimp only [t42557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78326_ok,t78327_ok,t78328_ok,t78329_ok,t78330_ok,t78331_ok]
  decide +kernel
def t21374 : CertTree := (.conflictDup 0 2 8 10)
theorem t21374_ok : checkTreeNode 12 85 8 [6,4,0,0,1,0,0,0,7,3,2] [] [] t21374 = true := by
  decide +kernel
def t21373 : CertTree := (.dual 10003 [(476,p 0x172d282e890628d2c518818c2),(953,p 0x172d2822890628d2c518818c2)] [])
theorem t21373_ok : checkTreeNode 12 85 8 [6,4,0,0,1,0,0,7,0,3,2] [] [] t21373 = true := by
  decide +kernel
def t21372 : CertTree := (.dual 13 [(1,p 0x175cb41c890628f34518828c2),(1,p 0x174c841c78e628b1c318818c2)] [])
theorem t21372_ok : checkTreeNode 12 85 8 [6,4,0,0,1,0,7,0,0,3,2] [] [] t21372 = true := by
  decide +kernel
def t21371 : CertTree := (.dual 10 [(1,p 0x175d120e610728d2c518818c2),(1,p 0x174d11ce60e728d1c318818c2)] [])
theorem t21371_ok : checkTreeNode 12 85 8 [6,4,0,0,1,7,0,0,0,3,2] [] [] t21371 = true := by
  decide +kernel
def t21370 : CertTree := (.dual 20 [(2,p 0x175d5448314398834518828c2),(1,p 0xaa279a318a),(1,p 0x9a239ce)] [])
theorem t21370_ok : checkTreeNode 12 85 8 [6,4,0,7,1,0,0,0,0,3,2] [] [] t21370 = true := by
  decide +kernel
def t21369 : CertTree := (.branch false t42641 [(3,t42642),(5,t42643),(6,t42644),(7,t42645),(8,t42646)])
theorem t21369_ok : checkTreeNode 12 85 8 [6,4,7,0,1,0,0,0,0,3,2] [] [] t21369 = true := by
  dsimp only [t21369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42641_ok,t42642_ok,t42643_ok,t42644_ok,t42645_ok,t42646_ok]
  decide +kernel
def t21368 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t21368_ok : checkTreeNode 12 85 8 [6,4,0,0,1,0,0,0,0,3,2] [7] [] t21368 = true := by
  decide +kernel
def t21331 : CertTree := (.dual 4 [(1,p 0x4d134631458e18c4),(1,p 0x44f34631458e18c4),(1,p 0x39ce)] [])
theorem t21331_ok : checkTreeNode 12 85 8 [5,3,0,0,1,0,0,0,7,4,2] [] [] t21331 = true := by
  decide +kernel
def t21330 : CertTree := (.advance 0 2 t42559)
theorem t21330_ok : checkTreeNode 12 85 8 [5,3,0,0,1,0,0,7,0,4,2] [] [] t21330 = true := by
  dsimp only [t21330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42559_ok]
  decide +kernel
def t21329 : CertTree := (.advance 0 2 t42558)
theorem t21329_ok : checkTreeNode 12 85 8 [5,3,0,0,1,0,7,0,0,4,2] [] [] t21329 = true := by
  dsimp only [t21329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42558_ok]
  decide +kernel
def t21328 : CertTree := (.conflictDup 0 2 4 6)
theorem t21328_ok : checkTreeNode 12 85 8 [5,3,0,0,1,7,0,0,0,4,2] [] [] t21328 = true := by
  decide +kernel
def t21327 : CertTree := (.conflictDup 0 2 3 5)
theorem t21327_ok : checkTreeNode 12 85 8 [5,3,0,7,1,0,0,0,0,4,2] [] [] t21327 = true := by
  decide +kernel
def t21326 : CertTree := (.advance 0 2 t42557)
theorem t21326_ok : checkTreeNode 12 85 8 [5,3,7,0,1,0,0,0,0,4,2] [] [] t21326 = true := by
  dsimp only [t21326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42557_ok]
  decide +kernel
def t21325 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t21325_ok : checkTreeNode 12 85 8 [5,3,0,0,1,0,0,0,0,4,2] [7] [] t21325 = true := by
  decide +kernel
def t10236 : CertTree := (.dual 10003 [(93,p 0x175d324c51e68a310b),(561,p 0x175d320c51e68a310b),(94,p 0x175d320c51e58a310b),(327,p 0x133cf1cc5163863107),(514,p 0x133cd18c5163863107),(93,p 0xf3463145863185),(94,p 0xe7385),(3271,p 0x3)] [])
theorem t10236_ok : checkTreeNode 12 85 7 [0,4,0,0,1,0,0,0,6,3,2] [] [] t10236 = true := by
  decide +kernel
def t10235 : CertTree := (.dual 10000 [(345,p 0x2e5a505d120c51a68a310b),(345,p 0x2e5a5055120c51a58a310b),(689,p 0x2e5a5045120c51a5863107),(4138,p 0x3)] [])
theorem t10235_ok : checkTreeNode 12 85 7 [0,4,0,0,1,0,0,6,0,3,2] [] [] t10235 = true := by
  decide +kernel
def t10234 : CertTree := (.dual 10000 [(833,p 0x2eb96839120c51e58a310b),(834,p 0x2e890838f1cc5163863107)] [])
theorem t10234_ok : checkTreeNode 12 85 7 [0,4,0,0,1,0,6,0,0,3,2] [] [] t10234 = true := by
  decide +kernel
def t10233 : CertTree := (.dual 9997 [(161,p 0x2ebae59cc28e52278e310d),(645,p 0x2eba241cc20e51a58a3107),(323,p 0x2eba241cc1ce51a4883107),(323,p 0x174511ce6163863107),(322,p 0x1744f1ce6163863105)] [])
theorem t10233_ok : checkTreeNode 12 85 7 [0,4,0,0,1,6,0,0,0,3,2] [] [] t10233 = true := by
  decide +kernel
def t10232 : CertTree := (.dual 9999 [(568,p 0x2ebae990628731068a310b),(227,p 0x2eba688e628731058a3109),(114,p 0x2eba278e628731058a3109),(227,p 0x2eba278e62863105883109),(228,p 0x2e89e68c6285),(227,p 0x2278c6305),(227,p 0x78c6305)] [])
theorem t10232_ok : checkTreeNode 12 85 7 [0,4,0,6,1,0,0,0,0,3,2] [] [] t10232 = true := by
  decide +kernel
def t10231 : CertTree := (.dual 10000 [(588,p 0x2ebae990628f18830a410b),(294,p 0x2ebaa890628d18830a410b),(147,p 0x174513c731458a4187),(368,p 0x2e89e68c6287),(221,p 0x2689e68c6287),(3382,p 0x3)] [])
theorem t10231_ok : checkTreeNode 12 85 7 [0,4,6,0,1,0,0,0,0,3,2] [] [] t10231 = true := by
  decide +kernel
def t10230 : CertTree := (.branch false t21368 [(2,t21369),(3,t21370),(5,t21371),(6,t21372),(7,t21373),(8,t21374)])
theorem t10230_ok : checkTreeNode 12 85 7 [6,4,0,0,1,0,0,0,0,3,2] [] [] t10230 = true := by
  dsimp only [t10230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21368_ok,t21369_ok,t21370_ok,t21371_ok,t21372_ok,t21373_ok,t21374_ok]
  decide +kernel
def t10229 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e68a310b),(1,p 0x5d74d11cc51a5883109),(2,p 0x5d74511cc51a4883109),(3,p 0x5d144f18c5163863107),(1,p 0x44f18c6084205),(15,p 0x3)] [])
theorem t10229_ok : checkTreeNode 12 85 7 [0,4,0,0,1,0,0,0,0,3,2] [6] [] t10229 = true := by
  decide +kernel
def t10206 : CertTree := (.branch false t21325 [(2,t21326),(3,t21327),(5,t21328),(6,t21329),(7,t21330),(8,t21331)])
theorem t10206_ok : checkTreeNode 12 85 7 [5,3,0,0,1,0,0,0,0,4,2] [] [] t10206 = true := by
  dsimp only [t10206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21325_ok,t21326_ok,t21327_ok,t21328_ok,t21329_ok,t21330_ok,t21331_ok]
  decide +kernel
def t4136 : CertTree := (.branch false t10229 [(0,t10230),(2,t10231),(3,t10232),(5,t10233),(6,t10234),(7,t10235),(8,t10236)])
theorem t4136_ok : checkTreeNode 12 85 6 [0,4,0,0,1,0,0,0,0,3,2] [] [] t4136 = true := by
  dsimp only [t4136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10229_ok,t10230_ok,t10231_ok,t10232_ok,t10233_ok,t10234_ok,t10235_ok,t10236_ok]
  decide +kernel
def t4118 : CertTree := (.dual 10002 [(488,p 0x175d320c51e68a310b),(488,p 0x1344f18c5163863107),(731,p 0x133cd18c5163863107),(488,p 0x113cd18c5163863107),(1220,p 0x44f18c6084205)] [])
theorem t4118_ok : checkTreeNode 12 85 6 [0,3,0,0,1,0,0,0,5,4,2] [] [] t4118 = true := by
  decide +kernel
def t4117 : CertTree := (.dual 7 [(1,p 0x2e5a504d120c51a58a3107)] [])
theorem t4117_ok : checkTreeNode 12 85 6 [0,3,0,0,1,0,0,5,0,4,2] [] [] t4117 = true := by
  decide +kernel
def t4116 : CertTree := (.dual 10000 [(286,p 0x2eb96839320c51e58a310b),(285,p 0x2eb94839120c51e58a310b),(286,p 0x2eb94839120c51e58a3109),(286,p 0x2e890838f1cc5163863107),(571,p 0x2e890838f18c5163863107),(1715,p 0x5)] [])
theorem t4116_ok : checkTreeNode 12 85 6 [0,3,0,0,1,0,5,0,0,4,2] [] [] t4116 = true := by
  decide +kernel
def t4115 : CertTree := (.conflictDup 4 6 9 11)
theorem t4115_ok : checkTreeNode 12 85 6 [0,3,0,0,1,5,0,0,0,4,2] [] [] t4115 = true := by
  decide +kernel
def t4114 : CertTree := (.conflictDup 3 5 9 11)
theorem t4114_ok : checkTreeNode 12 85 6 [0,3,0,5,1,0,0,0,0,4,2] [] [] t4114 = true := by
  decide +kernel
def t4113 : CertTree := (.dual 10000 [(588,p 0x2ebae990628f18830a410b),(294,p 0x2ebaa890628d18830a410b),(147,p 0x174513c731458a4187),(368,p 0x2e89e68c6287),(221,p 0x2689e68c6287),(3382,p 0x3)] [])
theorem t4113_ok : checkTreeNode 12 85 6 [0,3,5,0,1,0,0,0,0,4,2] [] [] t4113 = true := by
  decide +kernel
def t4112 : CertTree := (.advance 9 11 t10206)
theorem t4112_ok : checkTreeNode 12 85 6 [5,3,0,0,1,0,0,0,0,4,2] [] [] t4112 = true := by
  dsimp only [t4112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10206_ok]
  decide +kernel
def t4111 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e68a310b),(1,p 0x5d74d11cc51a5883109),(2,p 0x5d74511cc51a4883109),(3,p 0x5d144f18c5163863107),(1,p 0x44f18c6084205),(15,p 0x3)] [])
theorem t4111_ok : checkTreeNode 12 85 6 [0,3,0,0,1,0,0,0,0,4,2] [5] [] t4111 = true := by
  decide +kernel
def t1466 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75c939889e6962882),(1,p 0x2e5ad45d74c839879a5922082),(2,p 0x2e5ad45d744839879a4922082),(3,p 0x2e5ad45d144739869638e1882),(1,p 0x5cb5a888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t1466_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,0,0,0,3,0] [4] [] t1466 = true := by
  decide +kernel
def t1428 : CertTree := (.dual 5 [(1,p 0x172d6a2eaa241cc3cd24418818c2),(2,p 0x5ad6)] [])
theorem t1428_ok : checkTreeNode 12 85 5 [2,3,0,0,0,1,0,0,0,4,0] [] [] t1428 = true := by
  decide +kernel
def t1427 : CertTree := (.dual 5 [(1,p 0x175cb524aa241cc3cd24418818c2),(2,p 0x5ad6)] [])
theorem t1427_ok : checkTreeNode 12 85 5 [2,3,0,0,0,1,0,0,4,0,0] [] [] t1427 = true := by
  decide +kernel
def t1426 : CertTree := (.dual 8 [(1,p 0x175d72d282649cc44d34418820c2),(2,p 0x2e5294),(2,p 0x5ad6)] [])
theorem t1426_ok : checkTreeNode 12 85 5 [2,3,0,0,0,1,0,4,0,0,0] [] [] t1426 = true := by
  decide +kernel
def t1425 : CertTree := (.conflictDup 0 2 5 7)
theorem t1425_ok : checkTreeNode 12 85 5 [2,3,0,0,0,1,4,0,0,0,0] [] [] t1425 = true := by
  decide +kernel
def t1424 : CertTree := (.conflictDup 0 2 4 6)
theorem t1424_ok : checkTreeNode 12 85 5 [2,3,0,0,4,1,0,0,0,0,0] [] [] t1424 = true := by
  decide +kernel
def t1423 : CertTree := (.dual 10003 [(233,p 0x175d75d72ce62641483c618830c2),(465,p 0x175d75d120e61e394824418820c2),(232,p 0x175d75d120e61e314824418820c2),(465,p 0x175d755120e61e314824418820c2),(465,p 0xbaa4a52),(3954,p 0x5ad6)] [])
theorem t1423_ok : checkTreeNode 12 85 5 [2,3,0,4,0,1,0,0,0,0,0] [] [] t1423 = true := by
  decide +kernel
def t1422 : CertTree := (.dual 10000 [(81,p 0x175d75d528e62268c41842082102),(204,p 0x175d75d324e62268c41842082102),(81,p 0x175d75d324e62268a41842082102),(569,p 0x175d75d320e61e68a41842082102),(81,p 0x5d75d74c83987922106),(244,p 0x5d75533c73986922106),(1260,p 0x5d74d13c73986922106),(244,p 0x5d74c8420314a),(2439,p 0x5ad6)] [])
theorem t1422_ok : checkTreeNode 12 85 5 [2,3,4,0,0,1,0,0,0,0,0] [] [] t1422 = true := by
  decide +kernel
def t1421 : CertTree := (.dual 48 [(2,p 0x2ebaebae49cc44f34518828c2),(1,p 0x2ebaeba641cc3cd2c418820c2),(2,p 0x2ebaeba241cc3cd24418820c2),(3,p 0x2ebae8a239cc34b1c318818c2),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t1421_ok : checkTreeNode 12 85 5 [2,3,0,0,0,1,0,0,0,0,0] [4] [] t1421 = true := by
  decide +kernel
def t1420 : CertTree := (.dual 10003 [(93,p 0x2eba6498a3cd2cb),(561,p 0x2eba6418a3cd2cb),(94,p 0x2eba6418a3cb2cb),(327,p 0x2679e398a2c71c7),(514,p 0x2679a318a2c71c7),(93,p 0x79a318a2c7145),(94,p 0x39ce145),(280,p 0x143),(2991,p 0x3)] [])
theorem t1420_ok : checkTreeNode 12 85 5 [0,0,0,0,1,0,0,0,4,3,2] [] [] t1420 = true := by
  decide +kernel
def t1419 : CertTree := (.dual 10003 [(1429,p 0x5cb4a09a2418a34b2c7),(1428,p 0x143)] [])
theorem t1419_ok : checkTreeNode 12 85 5 [0,0,0,0,1,0,0,4,0,3,2] [] [] t1419 = true := by
  decide +kernel
def t1418 : CertTree := (.dual 10000 [(833,p 0x5d72d0722418a3cb2cb),(834,p 0x5d121071e398a2c71c7)] [])
theorem t1418_ok : checkTreeNode 12 85 5 [0,0,0,0,1,0,4,0,0,3,2] [] [] t1418 = true := by
  decide +kernel
def t1417 : CertTree := (.conflictDup 4 6 9 11)
theorem t1417_ok : checkTreeNode 12 85 5 [0,0,0,0,1,4,0,0,0,3,2] [] [] t1417 = true := by
  decide +kernel
def t1416 : CertTree := (.conflictDup 3 5 9 11)
theorem t1416_ok : checkTreeNode 12 85 5 [0,0,0,4,1,0,0,0,0,3,2] [] [] t1416 = true := by
  decide +kernel
def t1415 : CertTree := (.dual 10001 [(417,p 0x5d75d120c51a31062c7),(416,p 0x5d74d120c51a31062c7),(834,p 0x5d344f1cc51629061c7),(1666,p 0x143),(3334,p 0x3)] [])
theorem t1415_ok : checkTreeNode 12 85 5 [0,0,4,0,1,0,0,0,0,3,2] [] [] t1415 = true := by
  decide +kernel
def t1414 : CertTree := (.advance 9 11 t4136)
theorem t1414_ok : checkTreeNode 12 85 5 [0,4,0,0,1,0,0,0,0,3,2] [] [] t1414 = true := by
  dsimp only [t1414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4136_ok]
  decide +kernel
def t1412 : CertTree := (.dual 48 [(2,p 0xbaeba6418a3cd2cb),(1,p 0xbae9a2398a34b249),(2,p 0xbae8a2398a349249),(3,p 0xba289e318a2c71c7),(1,p 0x113c63182108145),(15,p 0x3)] [])
theorem t1412_ok : checkTreeNode 12 85 5 [0,0,0,0,1,0,0,0,0,3,2] [4] [] t1412 = true := by
  decide +kernel
def t1393 : CertTree := (.branch false t4111 [(0,t4112),(2,t4113),(3,t4114),(5,t4115),(6,t4116),(7,t4117),(8,t4118)])
theorem t1393_ok : checkTreeNode 12 85 5 [0,3,0,0,1,0,0,0,0,4,2] [] [] t1393 = true := by
  dsimp only [t1393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4111_ok,t4112_ok,t4113_ok,t4114_ok,t4115_ok,t4116_ok,t4117_ok,t4118_ok]
  decide +kernel
end Pure12L85
