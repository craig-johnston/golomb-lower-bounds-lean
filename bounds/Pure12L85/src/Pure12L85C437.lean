import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t118012 : CertTree := (.conflictDup 4 7 8 11)
theorem t118012_ok : checkTreeNode 12 85 12 [1,2,0,0,9,8,6,4,11,7,5] [] [] t118012 = true := by
  decide +kernel
def t118011 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t118011_ok : checkTreeNode 12 85 12 [1,2,0,11,9,8,6,4,0,7,5] [] [] t118011 = true := by
  decide +kernel
def t118010 : CertTree := (.conflictDup 0 3 5 7)
theorem t118010_ok : checkTreeNode 12 85 12 [1,2,11,0,9,8,6,4,0,7,5] [] [] t118010 = true := by
  decide +kernel
def t118009 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118009_ok : checkTreeNode 12 85 12 [1,2,0,0,9,8,6,4,0,7,5] [11] [] t118009 = true := by
  decide +kernel
def t118008 : CertTree := (.conflictDup 5 8 8 10)
theorem t118008_ok : checkTreeNode 12 85 12 [1,2,0,9,0,8,6,4,11,7,5] [] [] t118008 = true := by
  decide +kernel
def t118007 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t118007_ok : checkTreeNode 12 85 12 [1,2,0,9,11,8,6,4,0,7,5] [] [] t118007 = true := by
  decide +kernel
def t118006 : CertTree := (.conflictDup 0 3 5 7)
theorem t118006_ok : checkTreeNode 12 85 12 [1,2,11,9,0,8,6,4,0,7,5] [] [] t118006 = true := by
  decide +kernel
def t118005 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118005_ok : checkTreeNode 12 85 12 [1,2,0,9,0,8,6,4,0,7,5] [11] [] t118005 = true := by
  decide +kernel
def t118004 : CertTree := (.conflictDup 4 7 8 11)
theorem t118004_ok : checkTreeNode 12 85 12 [1,2,0,0,8,9,6,4,11,7,5] [] [] t118004 = true := by
  decide +kernel
def t118003 : CertTree := (.conflictDup 3 5 5 8)
theorem t118003_ok : checkTreeNode 12 85 12 [1,2,0,11,8,9,6,4,0,7,5] [] [] t118003 = true := by
  decide +kernel
def t118002 : CertTree := (.dual 2 [(1,p 0x4c94a02108),(1,p 0x2108)] [])
theorem t118002_ok : checkTreeNode 12 85 12 [1,2,11,0,8,9,6,4,0,7,5] [] [] t118002 = true := by
  decide +kernel
def t118001 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118001_ok : checkTreeNode 12 85 12 [1,2,0,0,8,9,6,4,0,7,5] [11] [] t118001 = true := by
  decide +kernel
def t118000 : CertTree := (.conflictDup 5 7 7 9)
theorem t118000_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,6,4,11,7,5] [] [] t118000 = true := by
  decide +kernel
def t117999 : CertTree := (.conflictDup 3 5 5 8)
theorem t117999_ok : checkTreeNode 12 85 12 [1,2,0,8,11,9,6,4,0,7,5] [] [] t117999 = true := by
  decide +kernel
def t117998 : CertTree := (.conflictDup 2 4 5 8)
theorem t117998_ok : checkTreeNode 12 85 12 [1,2,11,8,0,9,6,4,0,7,5] [] [] t117998 = true := by
  decide +kernel
def t117997 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t117997_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,6,4,0,7,5] [11] [] t117997 = true := by
  decide +kernel
def t117996 : CertTree := (.conflictDup 5 8 8 11)
theorem t117996_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,11,4,9,7,5] [] [] t117996 = true := by
  decide +kernel
def t117995 : CertTree := (.conflictDup 2 4 8 11)
theorem t117995_ok : checkTreeNode 12 85 12 [1,2,11,10,8,6,0,4,9,7,5] [] [] t117995 = true := by
  decide +kernel
def t117994 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t117994_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,0,4,9,7,5] [11] [] t117994 = true := by
  decide +kernel
def t117993 : CertTree := (.conflictDup 5 8 8 11)
theorem t117993_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,11,4,8,9,5] [] [] t117993 = true := by
  decide +kernel
def t117992 : CertTree := (.conflictDup 0 3 9 11)
theorem t117992_ok : checkTreeNode 12 85 12 [1,2,11,10,6,7,0,4,8,9,5] [] [] t117992 = true := by
  decide +kernel
def t117991 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t117991_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,0,4,8,9,5] [11] [] t117991 = true := by
  decide +kernel
def t80274 : CertTree := (.branch false t118009 [(2,t118010),(3,t118011),(8,t118012)])
theorem t80274_ok : checkTreeNode 12 85 11 [1,2,0,0,9,8,6,4,0,7,5] [] [] t80274 = true := by
  dsimp only [t80274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118009_ok,t118010_ok,t118011_ok,t118012_ok]
  decide +kernel
def t80273 : CertTree := (.branch false t118005 [(2,t118006),(4,t118007),(8,t118008)])
theorem t80273_ok : checkTreeNode 12 85 11 [1,2,0,9,0,8,6,4,0,7,5] [] [] t80273 = true := by
  dsimp only [t80273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118005_ok,t118006_ok,t118007_ok,t118008_ok]
  decide +kernel
def t80272 : CertTree := (.branch false t118001 [(2,t118002),(3,t118003),(8,t118004)])
theorem t80272_ok : checkTreeNode 12 85 11 [1,2,0,0,8,9,6,4,0,7,5] [] [] t80272 = true := by
  dsimp only [t80272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118001_ok,t118002_ok,t118003_ok,t118004_ok]
  decide +kernel
def t80271 : CertTree := (.branch false t117997 [(2,t117998),(4,t117999),(8,t118000)])
theorem t80271_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,6,4,0,7,5] [] [] t80271 = true := by
  dsimp only [t80271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117997_ok,t117998_ok,t117999_ok,t118000_ok]
  decide +kernel
def t80270 : CertTree := (.conflictDup 5 7 8 10)
theorem t80270_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,10,4,9,7,5] [] [] t80270 = true := by
  decide +kernel
def t80269 : CertTree := (.branch false t117994 [(2,t117995),(6,t117996)])
theorem t80269_ok : checkTreeNode 12 85 11 [1,2,0,10,8,6,0,4,9,7,5] [] [] t80269 = true := by
  dsimp only [t80269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117994_ok,t117995_ok,t117996_ok]
  decide +kernel
def t80268 : CertTree := (.conflictDup 1 3 9 11)
theorem t80268_ok : checkTreeNode 12 85 11 [1,2,10,0,8,6,0,4,9,7,5] [] [] t80268 = true := by
  decide +kernel
def t80267 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t80267_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,0,4,9,7,5] [10] [] t80267 = true := by
  decide +kernel
def t80266 : CertTree := (.conflictDup 4 6 7 9)
theorem t80266_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,9,4,10,7,5] [] [] t80266 = true := by
  decide +kernel
def t80265 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80265_ok : checkTreeNode 12 85 11 [1,2,0,10,8,6,9,4,0,7,5] [] [] t80265 = true := by
  decide +kernel
def t80264 : CertTree := (.conflictDup 1 3 9 11)
theorem t80264_ok : checkTreeNode 12 85 11 [1,2,10,0,8,6,9,4,0,7,5] [] [] t80264 = true := by
  decide +kernel
def t80263 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t80263_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,9,4,0,7,5] [10] [] t80263 = true := by
  decide +kernel
def t80262 : CertTree := (.conflictDup 3 5 8 10)
theorem t80262_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,0,4,10,7,5] [] [] t80262 = true := by
  decide +kernel
def t80261 : CertTree := (.conflictDup 4 6 6 8)
theorem t80261_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,10,4,0,7,5] [] [] t80261 = true := by
  decide +kernel
def t80260 : CertTree := (.conflictDup 1 3 9 11)
theorem t80260_ok : checkTreeNode 12 85 11 [1,2,10,9,8,6,0,4,0,7,5] [] [] t80260 = true := by
  decide +kernel
def t80259 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80259_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,0,4,0,7,5] [10] [] t80259 = true := by
  decide +kernel
def t80258 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t80258_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,9,4,10,7,5] [] [] t80258 = true := by
  decide +kernel
def t80257 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80257_ok : checkTreeNode 12 85 11 [1,2,0,8,10,6,9,4,0,7,5] [] [] t80257 = true := by
  decide +kernel
def t80256 : CertTree := (.conflictDup 1 3 9 11)
theorem t80256_ok : checkTreeNode 12 85 11 [1,2,10,8,0,6,9,4,0,7,5] [] [] t80256 = true := by
  decide +kernel
def t80255 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t80255_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,9,4,0,7,5] [10] [] t80255 = true := by
  decide +kernel
def t80254 : CertTree := (.conflictDup 3 5 8 10)
theorem t80254_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,0,4,10,7,5] [] [] t80254 = true := by
  decide +kernel
def t80253 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80253_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,10,4,0,7,5] [] [] t80253 = true := by
  decide +kernel
def t80252 : CertTree := (.conflictDup 1 3 9 11)
theorem t80252_ok : checkTreeNode 12 85 11 [1,2,10,8,9,6,0,4,0,7,5] [] [] t80252 = true := by
  decide +kernel
def t80251 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80251_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,0,4,0,7,5] [10] [] t80251 = true := by
  decide +kernel
def t80250 : CertTree := (.conflictDup 6 8 9 11)
theorem t80250_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,10,4,8,9,5] [] [] t80250 = true := by
  decide +kernel
def t80249 : CertTree := (.conflictDup 3 5 8 10)
theorem t80249_ok : checkTreeNode 12 85 11 [1,2,0,10,7,6,0,4,8,9,5] [] [] t80249 = true := by
  decide +kernel
def t80248 : CertTree := (.conflictDup 1 3 7 9)
theorem t80248_ok : checkTreeNode 12 85 11 [1,2,10,0,7,6,0,4,8,9,5] [] [] t80248 = true := by
  decide +kernel
def t80247 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t80247_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,0,4,8,9,5] [10] [] t80247 = true := by
  decide +kernel
def t80246 : CertTree := (.conflictDup 3 6 7 10)
theorem t80246_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,0,4,10,8,5] [] [] t80246 = true := by
  decide +kernel
def t80245 : CertTree := (.conflictDup 3 5 5 7)
theorem t80245_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,10,4,0,8,5] [] [] t80245 = true := by
  decide +kernel
def t80244 : CertTree := (.conflictDup 0 3 9 11)
theorem t80244_ok : checkTreeNode 12 85 11 [1,2,10,7,9,6,0,4,0,8,5] [] [] t80244 = true := by
  decide +kernel
def t80243 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80243_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,0,4,0,8,5] [10] [] t80243 = true := by
  decide +kernel
def t80242 : CertTree := (.conflictDup 4 6 6 8)
theorem t80242_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,10,4,9,7,5] [] [] t80242 = true := by
  decide +kernel
def t80241 : CertTree := (.conflictDup 3 5 8 10)
theorem t80241_ok : checkTreeNode 12 85 11 [1,2,0,10,6,8,0,4,9,7,5] [] [] t80241 = true := by
  decide +kernel
def t80240 : CertTree := (.conflictDup 1 3 9 11)
theorem t80240_ok : checkTreeNode 12 85 11 [1,2,10,0,6,8,0,4,9,7,5] [] [] t80240 = true := by
  decide +kernel
def t80239 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t80239_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,0,4,9,7,5] [10] [] t80239 = true := by
  decide +kernel
def t80238 : CertTree := (.conflictDup 5 7 8 10)
theorem t80238_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,9,4,10,7,5] [] [] t80238 = true := by
  decide +kernel
def t80237 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80237_ok : checkTreeNode 12 85 11 [1,2,0,10,6,8,9,4,0,7,5] [] [] t80237 = true := by
  decide +kernel
def t80236 : CertTree := (.conflictDup 1 3 9 11)
theorem t80236_ok : checkTreeNode 12 85 11 [1,2,10,0,6,8,9,4,0,7,5] [] [] t80236 = true := by
  decide +kernel
def t80235 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t80235_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,9,4,0,7,5] [10] [] t80235 = true := by
  decide +kernel
def t80234 : CertTree := (.conflictDup 4 6 7 9)
theorem t80234_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,0,4,10,7,5] [] [] t80234 = true := by
  decide +kernel
def t80233 : CertTree := (.conflictDup 4 6 6 8)
theorem t80233_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,10,4,0,7,5] [] [] t80233 = true := by
  decide +kernel
def t80232 : CertTree := (.conflictDup 1 3 9 11)
theorem t80232_ok : checkTreeNode 12 85 11 [1,2,10,9,6,8,0,4,0,7,5] [] [] t80232 = true := by
  decide +kernel
def t80231 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80231_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,0,4,0,7,5] [10] [] t80231 = true := by
  decide +kernel
def t80230 : CertTree := (.conflictDup 3 5 6 8)
theorem t80230_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,10,4,9,7,5] [] [] t80230 = true := by
  decide +kernel
def t80229 : CertTree := (.conflictDup 4 6 8 10)
theorem t80229_ok : checkTreeNode 12 85 11 [1,2,0,8,6,10,0,4,9,7,5] [] [] t80229 = true := by
  decide +kernel
def t80228 : CertTree := (.conflictDup 1 3 9 11)
theorem t80228_ok : checkTreeNode 12 85 11 [1,2,10,8,6,0,0,4,9,7,5] [] [] t80228 = true := by
  decide +kernel
def t80227 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t80227_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,0,4,9,7,5] [10] [] t80227 = true := by
  decide +kernel
def t80226 : CertTree := (.conflictDup 3 5 7 9)
theorem t80226_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,0,4,10,7,5] [] [] t80226 = true := by
  decide +kernel
def t80225 : CertTree := (.conflictDup 3 5 6 8)
theorem t80225_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,10,4,0,7,5] [] [] t80225 = true := by
  decide +kernel
def t80224 : CertTree := (.conflictDup 1 3 9 11)
theorem t80224_ok : checkTreeNode 12 85 11 [1,2,10,8,6,9,0,4,0,7,5] [] [] t80224 = true := by
  decide +kernel
def t80223 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80223_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,0,4,0,7,5] [10] [] t80223 = true := by
  decide +kernel
def t80222 : CertTree := (.conflictDup 4 7 7 10)
theorem t80222_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,7,4,10,8,5] [] [] t80222 = true := by
  decide +kernel
def t80221 : CertTree := (.conflictDup 3 5 5 7)
theorem t80221_ok : checkTreeNode 12 85 11 [1,2,0,10,6,9,7,4,0,8,5] [] [] t80221 = true := by
  decide +kernel
def t80220 : CertTree := (.conflictDup 0 3 9 11)
theorem t80220_ok : checkTreeNode 12 85 11 [1,2,10,0,6,9,7,4,0,8,5] [] [] t80220 = true := by
  decide +kernel
def t80219 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t80219_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,7,4,0,8,5] [10] [] t80219 = true := by
  decide +kernel
def t80218 : CertTree := (.conflictDup 6 8 9 11)
theorem t80218_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,10,4,8,9,5] [] [] t80218 = true := by
  decide +kernel
def t80217 : CertTree := (.branch false t117991 [(2,t117992),(6,t117993)])
theorem t80217_ok : checkTreeNode 12 85 11 [1,2,0,10,6,7,0,4,8,9,5] [] [] t80217 = true := by
  dsimp only [t80217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117991_ok,t117992_ok,t117993_ok]
  decide +kernel
def t80216 : CertTree := (.conflictDup 1 3 7 9)
theorem t80216_ok : checkTreeNode 12 85 11 [1,2,10,0,6,7,0,4,8,9,5] [] [] t80216 = true := by
  decide +kernel
def t80215 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t80215_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,0,4,8,9,5] [10] [] t80215 = true := by
  decide +kernel
def t44436 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t44436_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,6,4,9,7,5] [] [] t44436 = true := by
  decide +kernel
def t44435 : CertTree := (.advance 6 8 t80274)
theorem t44435_ok : checkTreeNode 12 85 10 [1,2,0,0,9,8,6,4,0,7,5] [] [] t44435 = true := by
  dsimp only [t44435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80274_ok]
  decide +kernel
def t44434 : CertTree := (.advance 6 8 t80273)
theorem t44434_ok : checkTreeNode 12 85 10 [1,2,0,9,0,8,6,4,0,7,5] [] [] t44434 = true := by
  dsimp only [t44434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80273_ok]
  decide +kernel
def t44433 : CertTree := (.conflictDup 0 3 9 11)
theorem t44433_ok : checkTreeNode 12 85 10 [1,2,9,0,0,8,6,4,0,7,5] [] [] t44433 = true := by
  decide +kernel
def t44432 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t44432_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,6,4,0,7,5] [9] [] t44432 = true := by
  decide +kernel
def t44431 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44431_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,6,4,9,7,5] [] [] t44431 = true := by
  decide +kernel
def t44430 : CertTree := (.advance 6 8 t80272)
theorem t44430_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,6,4,0,7,5] [] [] t44430 = true := by
  dsimp only [t44430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80272_ok]
  decide +kernel
def t44429 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44429_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,6,4,0,7,5] [] [] t44429 = true := by
  decide +kernel
def t44428 : CertTree := (.conflictDup 0 3 9 11)
theorem t44428_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,6,4,0,7,5] [] [] t44428 = true := by
  decide +kernel
def t44427 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44427_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,6,4,0,7,5] [9] [] t44427 = true := by
  decide +kernel
def t44426 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44426_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,6,4,9,7,5] [] [] t44426 = true := by
  decide +kernel
def t44425 : CertTree := (.advance 6 8 t80271)
theorem t44425_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,6,4,0,7,5] [] [] t44425 = true := by
  dsimp only [t44425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80271_ok]
  decide +kernel
def t44424 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44424_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,6,4,0,7,5] [] [] t44424 = true := by
  decide +kernel
def t44423 : CertTree := (.conflictDup 0 3 9 11)
theorem t44423_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,6,4,0,7,5] [] [] t44423 = true := by
  decide +kernel
def t44422 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44422_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,6,4,0,7,5] [9] [] t44422 = true := by
  decide +kernel
def t44421 : CertTree := (.branch false t80267 [(2,t80268),(3,t80269),(6,t80270)])
theorem t44421_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,4,9,7,5] [] [] t44421 = true := by
  dsimp only [t44421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80267_ok,t80268_ok,t80269_ok,t80270_ok]
  decide +kernel
def t44420 : CertTree := (.branch false t80263 [(2,t80264),(3,t80265),(8,t80266)])
theorem t44420_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,9,4,0,7,5] [] [] t44420 = true := by
  dsimp only [t44420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80263_ok,t80264_ok,t80265_ok,t80266_ok]
  decide +kernel
def t44419 : CertTree := (.branch false t80259 [(2,t80260),(6,t80261),(8,t80262)])
theorem t44419_ok : checkTreeNode 12 85 10 [1,2,0,9,8,6,0,4,0,7,5] [] [] t44419 = true := by
  dsimp only [t44419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80259_ok,t80260_ok,t80261_ok,t80262_ok]
  decide +kernel
def t44418 : CertTree := (.conflictDup 0 3 9 11)
theorem t44418_ok : checkTreeNode 12 85 10 [1,2,9,0,8,6,0,4,0,7,5] [] [] t44418 = true := by
  decide +kernel
def t44417 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t44417_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,4,0,7,5] [9] [] t44417 = true := by
  decide +kernel
def t44416 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t44416_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,4,9,7,5] [] [] t44416 = true := by
  decide +kernel
def t44415 : CertTree := (.branch false t80255 [(2,t80256),(4,t80257),(8,t80258)])
theorem t44415_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,9,4,0,7,5] [] [] t44415 = true := by
  dsimp only [t44415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80255_ok,t80256_ok,t80257_ok,t80258_ok]
  decide +kernel
def t44414 : CertTree := (.branch false t80251 [(2,t80252),(6,t80253),(8,t80254)])
theorem t44414_ok : checkTreeNode 12 85 10 [1,2,0,8,9,6,0,4,0,7,5] [] [] t44414 = true := by
  dsimp only [t44414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80251_ok,t80252_ok,t80253_ok,t80254_ok]
  decide +kernel
def t44413 : CertTree := (.conflictDup 0 3 9 11)
theorem t44413_ok : checkTreeNode 12 85 10 [1,2,9,8,0,6,0,4,0,7,5] [] [] t44413 = true := by
  decide +kernel
def t44412 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t44412_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,4,0,7,5] [9] [] t44412 = true := by
  decide +kernel
def t44411 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t44411_ok : checkTreeNode 12 85 10 [1,2,8,0,0,6,0,4,9,7,5] [] [] t44411 = true := by
  decide +kernel
def t44410 : CertTree := (.dual 10 [(1,p 0x2e5a5025271e48841842082102),(1,p 0x1525281a2108),(5,p 0x162108)] [])
theorem t44410_ok : checkTreeNode 12 85 10 [1,2,8,0,0,6,9,4,0,7,5] [] [] t44410 = true := by
  decide +kernel
def t44409 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t44409_ok : checkTreeNode 12 85 10 [1,2,8,0,9,6,0,4,0,7,5] [] [] t44409 = true := by
  decide +kernel
def t44408 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t44408_ok : checkTreeNode 12 85 10 [1,2,8,9,0,6,0,4,0,7,5] [] [] t44408 = true := by
  decide +kernel
def t44407 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t44407_ok : checkTreeNode 12 85 10 [1,2,8,0,0,6,0,4,0,7,5] [9] [] t44407 = true := by
  decide +kernel
def t44406 : CertTree := (.branch false t80247 [(2,t80248),(3,t80249),(6,t80250)])
theorem t44406_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,0,4,8,9,5] [] [] t44406 = true := by
  dsimp only [t44406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80247_ok,t80248_ok,t80249_ok,t80250_ok]
  decide +kernel
def t44405 : CertTree := (.conflictDup 4 6 6 8)
theorem t44405_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,9,4,8,0,5] [] [] t44405 = true := by
  decide +kernel
def t44404 : CertTree := (.dual 9998 [(417,p 0xb96a48b520b94730939441c834618830c2),(416,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t44404_ok : checkTreeNode 12 85 10 [1,2,0,9,7,6,0,4,8,0,5] [] [] t44404 = true := by
  decide +kernel
def t44403 : CertTree := (.conflictDup 0 3 7 9)
theorem t44403_ok : checkTreeNode 12 85 10 [1,2,9,0,7,6,0,4,8,0,5] [] [] t44403 = true := by
  decide +kernel
def t44402 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t44402_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,0,4,8,0,5] [9] [] t44402 = true := by
  decide +kernel
def t44401 : CertTree := (.conflictDup 7 9 9 11)
theorem t44401_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,0,4,9,8,5] [] [] t44401 = true := by
  decide +kernel
def t44400 : CertTree := (.conflictDup 6 8 9 11)
theorem t44400_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,9,4,0,8,5] [] [] t44400 = true := by
  decide +kernel
def t44399 : CertTree := (.branch false t80243 [(2,t80244),(6,t80245),(8,t80246)])
theorem t44399_ok : checkTreeNode 12 85 10 [1,2,0,7,9,6,0,4,0,8,5] [] [] t44399 = true := by
  dsimp only [t44399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80243_ok,t80244_ok,t80245_ok,t80246_ok]
  decide +kernel
def t44398 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e3148),(714,p 0x992941120e61a3148)] [])
theorem t44398_ok : checkTreeNode 12 85 10 [1,2,9,7,0,6,0,4,0,8,5] [] [] t44398 = true := by
  decide +kernel
def t44397 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t44397_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,0,4,0,8,5] [9] [] t44397 = true := by
  decide +kernel
def t44396 : CertTree := (.branch false t80239 [(2,t80240),(3,t80241),(6,t80242)])
theorem t44396_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,4,9,7,5] [] [] t44396 = true := by
  dsimp only [t44396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80239_ok,t80240_ok,t80241_ok,t80242_ok]
  decide +kernel
def t44395 : CertTree := (.branch false t80235 [(2,t80236),(3,t80237),(8,t80238)])
theorem t44395_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,9,4,0,7,5] [] [] t44395 = true := by
  dsimp only [t44395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80235_ok,t80236_ok,t80237_ok,t80238_ok]
  decide +kernel
def t44394 : CertTree := (.branch false t80231 [(2,t80232),(6,t80233),(8,t80234)])
theorem t44394_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,0,4,0,7,5] [] [] t44394 = true := by
  dsimp only [t44394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80231_ok,t80232_ok,t80233_ok,t80234_ok]
  decide +kernel
def t44393 : CertTree := (.conflictDup 0 3 9 11)
theorem t44393_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,0,4,0,7,5] [] [] t44393 = true := by
  decide +kernel
def t44392 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t44392_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,4,0,7,5] [9] [] t44392 = true := by
  decide +kernel
def t44391 : CertTree := (.branch false t80227 [(2,t80228),(5,t80229),(6,t80230)])
theorem t44391_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,4,9,7,5] [] [] t44391 = true := by
  dsimp only [t44391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80227_ok,t80228_ok,t80229_ok,t80230_ok]
  decide +kernel
def t44390 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44390_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,9,4,0,7,5] [] [] t44390 = true := by
  decide +kernel
def t44389 : CertTree := (.branch false t80223 [(2,t80224),(6,t80225),(8,t80226)])
theorem t44389_ok : checkTreeNode 12 85 10 [1,2,0,8,6,9,0,4,0,7,5] [] [] t44389 = true := by
  dsimp only [t44389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80223_ok,t80224_ok,t80225_ok,t80226_ok]
  decide +kernel
def t44388 : CertTree := (.conflictDup 0 3 9 11)
theorem t44388_ok : checkTreeNode 12 85 10 [1,2,9,8,6,0,0,4,0,7,5] [] [] t44388 = true := by
  decide +kernel
def t44387 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t44387_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,4,0,7,5] [9] [] t44387 = true := by
  decide +kernel
def t44386 : CertTree := (.conflictDup 6 8 9 11)
theorem t44386_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,9,4,7,8,5] [] [] t44386 = true := by
  decide +kernel
def t44385 : CertTree := (.conflictDup 4 6 8 10)
theorem t44385_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,0,4,7,8,5] [] [] t44385 = true := by
  decide +kernel
def t44384 : CertTree := (.conflictDup 3 5 8 10)
theorem t44384_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,0,4,7,8,5] [] [] t44384 = true := by
  decide +kernel
def t44383 : CertTree := (.conflictDup 1 3 7 9)
theorem t44383_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,0,4,7,8,5] [] [] t44383 = true := by
  decide +kernel
def t44382 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t44382_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,0,4,7,8,5] [9] [] t44382 = true := by
  decide +kernel
def t44381 : CertTree := (.conflictDup 4 6 9 11)
theorem t44381_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,4,7,9,5] [] [] t44381 = true := by
  decide +kernel
def t44380 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t44380_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,9,4,7,0,5] [] [] t44380 = true := by
  decide +kernel
def t44379 : CertTree := (.dual 9998 [(417,p 0xb96a48b520b94730939441c834618830c2),(416,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t44379_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,0,4,7,0,5] [] [] t44379 = true := by
  decide +kernel
def t44378 : CertTree := (.conflictDup 1 3 7 9)
theorem t44378_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,0,4,7,0,5] [] [] t44378 = true := by
  decide +kernel
def t44377 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t44377_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,4,7,0,5] [9] [] t44377 = true := by
  decide +kernel
def t44376 : CertTree := (.conflictDup 7 9 9 11)
theorem t44376_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,7,4,9,8,5] [] [] t44376 = true := by
  decide +kernel
def t44375 : CertTree := (.branch false t80219 [(2,t80220),(3,t80221),(8,t80222)])
theorem t44375_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,7,4,0,8,5] [] [] t44375 = true := by
  dsimp only [t44375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80219_ok,t80220_ok,t80221_ok,t80222_ok]
  decide +kernel
def t44374 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44374_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,7,4,0,8,5] [] [] t44374 = true := by
  decide +kernel
def t44373 : CertTree := (.conflictDup 1 3 6 8)
theorem t44373_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,7,4,0,8,5] [] [] t44373 = true := by
  decide +kernel
def t44372 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44372_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,7,4,0,8,5] [9] [] t44372 = true := by
  decide +kernel
def t44371 : CertTree := (.branch false t80215 [(2,t80216),(3,t80217),(6,t80218)])
theorem t44371_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,0,4,8,9,5] [] [] t44371 = true := by
  dsimp only [t44371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80215_ok,t80216_ok,t80217_ok,t80218_ok]
  decide +kernel
def t44370 : CertTree := (.conflictDup 4 6 6 8)
theorem t44370_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,9,4,8,0,5] [] [] t44370 = true := by
  decide +kernel
def t44369 : CertTree := (.dual 9998 [(417,p 0xb96a48b520b94730939441c834618830c2),(416,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t44369_ok : checkTreeNode 12 85 10 [1,2,0,9,6,7,0,4,8,0,5] [] [] t44369 = true := by
  decide +kernel
def t44368 : CertTree := (.conflictDup 0 3 7 9)
theorem t44368_ok : checkTreeNode 12 85 10 [1,2,9,0,6,7,0,4,8,0,5] [] [] t44368 = true := by
  decide +kernel
def t44367 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t44367_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,0,4,8,0,5] [9] [] t44367 = true := by
  decide +kernel
def t22490 : CertTree := (.conflictDup 7 9 9 11)
theorem t22490_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,4,8,7,5] [] [] t22490 = true := by
  decide +kernel
def t22489 : CertTree := (.branch false t44432 [(2,t44433),(3,t44434),(4,t44435),(8,t44436)])
theorem t22489_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,6,4,0,7,5] [] [] t22489 = true := by
  dsimp only [t22489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44432_ok,t44433_ok,t44434_ok,t44435_ok,t44436_ok]
  decide +kernel
def t22488 : CertTree := (.branch false t44427 [(2,t44428),(3,t44429),(5,t44430),(8,t44431)])
theorem t22488_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,6,4,0,7,5] [] [] t22488 = true := by
  dsimp only [t22488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44427_ok,t44428_ok,t44429_ok,t44430_ok,t44431_ok]
  decide +kernel
def t22487 : CertTree := (.branch false t44422 [(2,t44423),(4,t44424),(5,t44425),(8,t44426)])
theorem t22487_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,6,4,0,7,5] [] [] t22487 = true := by
  dsimp only [t22487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44422_ok,t44423_ok,t44424_ok,t44425_ok,t44426_ok]
  decide +kernel
def t22486 : CertTree := (.conflictDup 1 3 6 8)
theorem t22486_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,6,4,0,7,5] [] [] t22486 = true := by
  decide +kernel
def t22485 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t22485_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,4,0,7,5] [8] [] t22485 = true := by
  decide +kernel
def t22484 : CertTree := (.conflictDup 7 9 9 11)
theorem t22484_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,4,8,7,5] [] [] t22484 = true := by
  decide +kernel
def t22483 : CertTree := (.conflictDup 6 8 9 11)
theorem t22483_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,8,4,0,7,5] [] [] t22483 = true := by
  decide +kernel
def t22482 : CertTree := (.branch false t44417 [(2,t44418),(3,t44419),(6,t44420),(8,t44421)])
theorem t22482_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,0,4,0,7,5] [] [] t22482 = true := by
  dsimp only [t22482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44417_ok,t44418_ok,t44419_ok,t44420_ok,t44421_ok]
  decide +kernel
def t22481 : CertTree := (.branch false t44412 [(2,t44413),(4,t44414),(6,t44415),(8,t44416)])
theorem t22481_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,0,4,0,7,5] [] [] t22481 = true := by
  dsimp only [t22481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44412_ok,t44413_ok,t44414_ok,t44415_ok,t44416_ok]
  decide +kernel
def t22480 : CertTree := (.branch false t44407 [(3,t44408),(4,t44409),(6,t44410),(8,t44411)])
theorem t22480_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,0,4,0,7,5] [] [] t22480 = true := by
  dsimp only [t22480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44407_ok,t44408_ok,t44409_ok,t44410_ok,t44411_ok]
  decide +kernel
def t22479 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t22479_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,4,0,7,5] [8] [] t22479 = true := by
  decide +kernel
def t22478 : CertTree := (.conflictDup 5 7 9 11)
theorem t22478_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,4,0,8,5] [] [] t22478 = true := by
  decide +kernel
def t22477 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t22477_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,4,8,0,5] [] [] t22477 = true := by
  decide +kernel
def t22476 : CertTree := (.dual 10004 [(667,p 0x175cb4a05a4e2d2614929134618830c2),(666,p 0xb9294891c318818c2)] [])
theorem t22476_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,7,4,0,0,5] [] [] t22476 = true := by
  decide +kernel
def t22475 : CertTree := (.dual 10000 [(290,p 0x175cb4a05a4e292622414834618830c2),(145,p 0x175cb4a05a4e29262241482c518828c2),(869,p 0xbae525025271e314824418820c2)] [])
theorem t22475_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,7,4,0,0,5] [] [] t22475 = true := by
  decide +kernel
def t22474 : CertTree := (.conflictDup 0 3 6 8)
theorem t22474_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,7,4,0,0,5] [] [] t22474 = true := by
  decide +kernel
def t22473 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t22473_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,4,0,0,5] [8] [] t22473 = true := by
  decide +kernel
def t22472 : CertTree := (.conflictDup 4 6 9 11)
theorem t22472_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,4,0,8,5] [] [] t22472 = true := by
  decide +kernel
def t22471 : CertTree := (.branch false t44402 [(2,t44403),(3,t44404),(6,t44405),(9,t44406)])
theorem t22471_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,4,8,0,5] [] [] t22471 = true := by
  dsimp only [t22471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44402_ok,t44403_ok,t44404_ok,t44405_ok,t44406_ok]
  decide +kernel
def t22470 : CertTree := (.dual 10004 [(667,p 0x175cb4a05a4e2d2614929134618830c2),(666,p 0xb9294891c318818c2)] [])
theorem t22470_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,8,4,0,0,5] [] [] t22470 = true := by
  decide +kernel
def t22469 : CertTree := (.dual 10 [(1,p 0x175cb4a0a92730839439c834518828c2),(1,p 0x2a4a52)] [])
theorem t22469_ok : checkTreeNode 12 85 9 [1,2,0,8,7,6,0,4,0,0,5] [] [] t22469 = true := by
  decide +kernel
def t22468 : CertTree := (.dual 11 [(1,p 0x175cb4a0990730839468a41852082902),(2,p 0x2e992940839c2108)] [])
theorem t22468_ok : checkTreeNode 12 85 9 [1,2,8,0,7,6,0,4,0,0,5] [] [] t22468 = true := by
  decide +kernel
def t22467 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t22467_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,4,0,0,5] [8] [] t22467 = true := by
  decide +kernel
def t22466 : CertTree := (.branch false t44397 [(2,t44398),(4,t44399),(6,t44400),(8,t44401)])
theorem t22466_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,4,0,8,5] [] [] t22466 = true := by
  dsimp only [t22466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44397_ok,t44398_ok,t44399_ok,t44400_ok,t44401_ok]
  decide +kernel
def t22465 : CertTree := (.dual 4999 [(52,p 0x172d4916a41728e626414834618830c2),(52,p 0x172d4916a41524e622394834618830c2),(625,p 0x172d4916a41320e61e314824418820c2),(417,p 0xa528294a)] [])
theorem t22465_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,4,8,0,5] [] [] t22465 = true := by
  decide +kernel
def t22464 : CertTree := (.dual 10000 [(290,p 0x175cb4a05a4e292622414834618830c2),(145,p 0x175cb4a05a4e29262241482c518828c2),(869,p 0xbae525025271e314824418820c2)] [])
theorem t22464_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,8,4,0,0,5] [] [] t22464 = true := by
  decide +kernel
def t22463 : CertTree := (.dual 10 [(1,p 0x175cb4a0a92730839439c834518828c2),(1,p 0x2a4a52)] [])
theorem t22463_ok : checkTreeNode 12 85 9 [1,2,0,7,8,6,0,4,0,0,5] [] [] t22463 = true := by
  decide +kernel
def t22462 : CertTree := (.dual 10001 [(909,p 0x5d72d282641cc3c62902946),(455,p 0x2eb92941120e61a3148),(454,p 0xb9694911ce61a2948),(455,p 0xb9294911ce61a2948)] [])
theorem t22462_ok : checkTreeNode 12 85 9 [1,2,8,7,0,6,0,4,0,0,5] [] [] t22462 = true := by
  decide +kernel
def t22461 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t22461_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,4,0,0,5] [8] [] t22461 = true := by
  decide +kernel
def t22460 : CertTree := (.conflictDup 7 9 9 11)
theorem t22460_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,4,8,7,5] [] [] t22460 = true := by
  decide +kernel
def t22459 : CertTree := (.conflictDup 6 8 9 11)
theorem t22459_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,8,4,0,7,5] [] [] t22459 = true := by
  decide +kernel
def t22458 : CertTree := (.branch false t44392 [(2,t44393),(3,t44394),(6,t44395),(8,t44396)])
theorem t22458_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,0,4,0,7,5] [] [] t22458 = true := by
  dsimp only [t22458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44392_ok,t44393_ok,t44394_ok,t44395_ok,t44396_ok]
  decide +kernel
def t22457 : CertTree := (.branch false t44387 [(2,t44388),(5,t44389),(6,t44390),(8,t44391)])
theorem t22457_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,0,4,0,7,5] [] [] t22457 = true := by
  dsimp only [t22457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44387_ok,t44388_ok,t44389_ok,t44390_ok,t44391_ok]
  decide +kernel
def t22456 : CertTree := (.dual 9 [(1,p 0xb96941344831468a41852082902),(2,p 0x25291e318c)] [])
theorem t22456_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,0,4,0,7,5] [] [] t22456 = true := by
  decide +kernel
def t22455 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t22455_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,4,0,7,5] [8] [] t22455 = true := by
  decide +kernel
def t22454 : CertTree := (.branch false t44382 [(2,t44383),(3,t44384),(5,t44385),(6,t44386)])
theorem t22454_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,4,7,8,5] [] [] t22454 = true := by
  dsimp only [t22454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44382_ok,t44383_ok,t44384_ok,t44385_ok,t44386_ok]
  decide +kernel
def t22453 : CertTree := (.dual 33 [(2,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0x172d4916a40b51c890628d2c518828c2),(2,p 0x5cb52478c628b1c318818c2)] [])
theorem t22453_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,8,4,7,0,5] [] [] t22453 = true := by
  decide +kernel
def t22452 : CertTree := (.branch false t44377 [(2,t44378),(3,t44379),(6,t44380),(9,t44381)])
theorem t22452_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,0,4,7,0,5] [] [] t22452 = true := by
  dsimp only [t22452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44377_ok,t44378_ok,t44379_ok,t44380_ok,t44381_ok]
  decide +kernel
def t22451 : CertTree := (.dual 9999 [(833,p 0x172d4916a4154c831439882c518828c2),(278,p 0x172d4916a41344731431882c518828c2),(833,p 0xa528318c)] [])
theorem t22451_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,0,4,7,0,5] [] [] t22451 = true := by
  decide +kernel
def t22450 : CertTree := (.conflictDup 0 3 7 9)
theorem t22450_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,0,4,7,0,5] [] [] t22450 = true := by
  decide +kernel
def t22449 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t22449_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,4,7,0,5] [8] [] t22449 = true := by
  decide +kernel
def t22448 : CertTree := (.branch false t44372 [(2,t44373),(3,t44374),(5,t44375),(8,t44376)])
theorem t22448_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,4,0,8,5] [] [] t22448 = true := by
  dsimp only [t22448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44372_ok,t44373_ok,t44374_ok,t44375_ok,t44376_ok]
  decide +kernel
def t22447 : CertTree := (.dual 33 [(2,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0x172d4916a40b51c890628d2c518828c2),(2,p 0x5cb52478c628b1c318818c2)] [])
theorem t22447_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,4,8,0,5] [] [] t22447 = true := by
  decide +kernel
def t22446 : CertTree := (.dual 10004 [(667,p 0x175cb4a05a4e2d2614929134618830c2),(666,p 0xb9294891c318818c2)] [])
theorem t22446_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,7,4,0,0,5] [] [] t22446 = true := by
  decide +kernel
def t22445 : CertTree := (.dual 42 [(3,p 0x175cb4a05a4e4c9314398834518828c2),(1,p 0x175cb4a0524e44831431882c518828c2),(1,p 0x1725291a318a1c318818c2)] [])
theorem t22445_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,7,4,0,0,5] [] [] t22445 = true := by
  decide +kernel
def t22444 : CertTree := (.conflictDup 0 3 6 8)
theorem t22444_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,7,4,0,0,5] [] [] t22444 = true := by
  decide +kernel
def t22443 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t22443_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,4,0,0,5] [8] [] t22443 = true := by
  decide +kernel
def t22442 : CertTree := (.conflictDup 4 6 9 11)
theorem t22442_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,4,0,8,5] [] [] t22442 = true := by
  decide +kernel
def t22441 : CertTree := (.branch false t44367 [(2,t44368),(3,t44369),(6,t44370),(9,t44371)])
theorem t22441_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,4,8,0,5] [] [] t22441 = true := by
  dsimp only [t22441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44367_ok,t44368_ok,t44369_ok,t44370_ok,t44371_ok]
  decide +kernel
def t22440 : CertTree := (.dual 10004 [(667,p 0x175cb4a05a4e2d2614929134618830c2),(666,p 0xb9294891c318818c2)] [])
theorem t22440_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,8,4,0,0,5] [] [] t22440 = true := by
  decide +kernel
def t22439 : CertTree := (.dual 10 [(1,p 0x175cb4a0a92730839439c834518828c2),(1,p 0x2a4a52)] [])
theorem t22439_ok : checkTreeNode 12 85 9 [1,2,0,8,6,7,0,4,0,0,5] [] [] t22439 = true := by
  decide +kernel
def t22438 : CertTree := (.dual 11 [(1,p 0x175cb4a0990730839468a41852082902),(2,p 0x2e992940839c2108)] [])
theorem t22438_ok : checkTreeNode 12 85 9 [1,2,8,0,6,7,0,4,0,0,5] [] [] t22438 = true := by
  decide +kernel
def t22437 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t22437_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,4,0,0,5] [8] [] t22437 = true := by
  decide +kernel
def t10874 : CertTree := (.branch false t22485 [(2,t22486),(3,t22487),(4,t22488),(5,t22489),(8,t22490)])
theorem t10874_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,4,0,7,5] [] [] t10874 = true := by
  dsimp only [t10874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22485_ok,t22486_ok,t22487_ok,t22488_ok,t22489_ok,t22490_ok]
  decide +kernel
def t10873 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t10873_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,4,7,0,5] [] [] t10873 = true := by
  decide +kernel
def t10872 : CertTree := (.dual 10002 [(444,p 0x2eb96940b49c524c4512c518828c2),(445,p 0x2eb96940b49c4a4c44f2c518828c2),(667,p 0x2e4a522c91c318818c2)] [])
theorem t10872_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,6,4,0,0,5] [] [] t10872 = true := by
  decide +kernel
def t10871 : CertTree := (.dual 9999 [(952,p 0x2eb96940b49c990628f2c518828c2),(477,p 0x5c94a478c62891c318818c2)] [])
theorem t10871_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,6,4,0,0,5] [] [] t10871 = true := by
  decide +kernel
def t10870 : CertTree := (.dual 10000 [(667,p 0x2eb96940a49c9a239482c518828c2),(666,p 0x2eb94940949c89e314824418820c2)] [])
theorem t10870_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,6,4,0,0,5] [] [] t10870 = true := by
  decide +kernel
def t10869 : CertTree := (.conflictDup 0 3 6 8)
theorem t10869_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,6,4,0,0,5] [] [] t10869 = true := by
  decide +kernel
def t10868 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f34518828c2),(1,p 0x5d72d281293913cd2c418820c2),(2,p 0x2eb9694113cd24418820c2),(3,p 0xb96948f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t10868_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,4,0,0,5] [7] [] t10868 = true := by
  decide +kernel
def t10867 : CertTree := (.branch false t22479 [(2,t22480),(3,t22481),(4,t22482),(6,t22483),(8,t22484)])
theorem t10867_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,4,0,7,5] [] [] t10867 = true := by
  dsimp only [t10867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22479_ok,t22480_ok,t22481_ok,t22482_ok,t22483_ok,t22484_ok]
  decide +kernel
def t10866 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3cd24418820c2)] [])
theorem t10866_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,4,7,0,5] [] [] t10866 = true := by
  decide +kernel
def t10865 : CertTree := (.branch false t22473 [(2,t22474),(3,t22475),(4,t22476),(8,t22477),(9,t22478)])
theorem t10865_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,7,4,0,0,5] [] [] t10865 = true := by
  dsimp only [t10865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22473_ok,t22474_ok,t22475_ok,t22476_ok,t22477_ok,t22478_ok]
  decide +kernel
def t10864 : CertTree := (.branch false t22467 [(2,t22468),(3,t22469),(6,t22470),(8,t22471),(9,t22472)])
theorem t10864_ok : checkTreeNode 12 85 8 [1,2,0,0,7,6,0,4,0,0,5] [] [] t10864 = true := by
  dsimp only [t10864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22467_ok,t22468_ok,t22469_ok,t22470_ok,t22471_ok,t22472_ok]
  decide +kernel
def t10863 : CertTree := (.branch false t22461 [(2,t22462),(4,t22463),(6,t22464),(8,t22465),(9,t22466)])
theorem t10863_ok : checkTreeNode 12 85 8 [1,2,0,7,0,6,0,4,0,0,5] [] [] t10863 = true := by
  dsimp only [t10863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22461_ok,t22462_ok,t22463_ok,t22464_ok,t22465_ok,t22466_ok]
  decide +kernel
def t10862 : CertTree := (.dual 9999 [(588,p 0x2eb96941320e62268a41852082902),(588,p 0x2eb94941120e61a58841842082102),(589,p 0x2e99294111ce61a2108),(588,p 0xba64a5020e71a2108),(588,p 0x2e4a521ce7162108)] [])
theorem t10862_ok : checkTreeNode 12 85 8 [1,2,7,0,0,6,0,4,0,0,5] [] [] t10862 = true := by
  decide +kernel
def t10861 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t10861_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,4,0,0,5] [7] [] t10861 = true := by
  decide +kernel
def t10860 : CertTree := (.branch false t22455 [(2,t22456),(3,t22457),(5,t22458),(6,t22459),(8,t22460)])
theorem t10860_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,4,0,7,5] [] [] t10860 = true := by
  dsimp only [t10860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22455_ok,t22456_ok,t22457_ok,t22458_ok,t22459_ok,t22460_ok]
  decide +kernel
def t10859 : CertTree := (.branch false t22449 [(2,t22450),(3,t22451),(5,t22452),(6,t22453),(9,t22454)])
theorem t10859_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,4,7,0,5] [] [] t10859 = true := by
  dsimp only [t10859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22449_ok,t22450_ok,t22451_ok,t22452_ok,t22453_ok,t22454_ok]
  decide +kernel
def t10858 : CertTree := (.branch false t22443 [(2,t22444),(3,t22445),(5,t22446),(8,t22447),(9,t22448)])
theorem t10858_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,7,4,0,0,5] [] [] t10858 = true := by
  dsimp only [t10858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22443_ok,t22444_ok,t22445_ok,t22446_ok,t22447_ok,t22448_ok]
  decide +kernel
def t10857 : CertTree := (.branch false t22437 [(2,t22438),(3,t22439),(6,t22440),(8,t22441),(9,t22442)])
theorem t10857_ok : checkTreeNode 12 85 8 [1,2,0,0,6,7,0,4,0,0,5] [] [] t10857 = true := by
  dsimp only [t10857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22437_ok,t22438_ok,t22439_ok,t22440_ok,t22441_ok,t22442_ok]
  decide +kernel
def t10856 : CertTree := (.dual 10000 [(741,p 0x2eb9694154c831439882c518828c2),(370,p 0x2eb96941344831431882c518828c2),(741,p 0x5494a4318c)] [])
theorem t10856_ok : checkTreeNode 12 85 8 [1,2,0,7,6,0,0,4,0,0,5] [] [] t10856 = true := by
  decide +kernel
def t10855 : CertTree := (.dual 9 [(1,p 0x2eb96941544831468a41852082902),(1,p 0x5c94a479a318a)] [])
theorem t10855_ok : checkTreeNode 12 85 8 [1,2,7,0,6,0,0,4,0,0,5] [] [] t10855 = true := by
  decide +kernel
def t10854 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t10854_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,4,0,0,5] [7] [] t10854 = true := by
  decide +kernel
def t4442 : CertTree := (.dual 6 [(1,p 0x5cb5245a904d13cd24418820c2)] [])
theorem t4442_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,4,6,0,5] [] [] t4442 = true := by
  decide +kernel
def t4441 : CertTree := (.branch false t10868 [(2,t10869),(3,t10870),(4,t10871),(5,t10872),(8,t10873),(9,t10874)])
theorem t4441_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,6,4,0,0,5] [] [] t4441 = true := by
  dsimp only [t4441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10868_ok,t10869_ok,t10870_ok,t10871_ok,t10872_ok,t10873_ok,t10874_ok]
  decide +kernel
def t4440 : CertTree := (.branch false t10861 [(2,t10862),(3,t10863),(4,t10864),(6,t10865),(8,t10866),(9,t10867)])
theorem t4440_ok : checkTreeNode 12 85 7 [1,2,0,0,0,6,0,4,0,0,5] [] [] t4440 = true := by
  dsimp only [t4440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10861_ok,t10862_ok,t10863_ok,t10864_ok,t10865_ok,t10866_ok,t10867_ok]
  decide +kernel
def t4439 : CertTree := (.branch false t10854 [(2,t10855),(3,t10856),(5,t10857),(6,t10858),(8,t10859),(9,t10860)])
theorem t4439_ok : checkTreeNode 12 85 7 [1,2,0,0,6,0,0,4,0,0,5] [] [] t4439 = true := by
  dsimp only [t4439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10854_ok,t10855_ok,t10856_ok,t10857_ok,t10858_ok,t10859_ok,t10860_ok]
  decide +kernel
end Pure12L85
