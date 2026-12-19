import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208064 : CertTree := (.conflictDup 4 7 7 10)
theorem t208064_ok : checkTreeNode 12 85 15 [2,6,0,5,14,1,10,13,9,3,4] [] [] t208064 = true := by
  decide +kernel
def t208063 : CertTree := (.conflictDup 1 4 7 10)
theorem t208063_ok : checkTreeNode 12 85 15 [2,6,14,5,0,1,10,13,9,3,4] [] [] t208063 = true := by
  decide +kernel
def t208062 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t208062_ok : checkTreeNode 12 85 15 [2,6,0,5,0,1,10,13,9,3,4] [14] [] t208062 = true := by
  decide +kernel
def t208061 : CertTree := (.conflictDup 0 4 7 10)
theorem t208061_ok : checkTreeNode 12 85 15 [2,6,13,5,0,1,10,14,9,3,4] [] [] t208061 = true := by
  decide +kernel
def t208060 : CertTree := (.conflictDup 1 3 3 5)
theorem t208060_ok : checkTreeNode 12 85 15 [2,6,13,5,14,1,10,0,9,3,4] [] [] t208060 = true := by
  decide +kernel
def t208059 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t208059_ok : checkTreeNode 12 85 15 [2,6,13,5,0,1,10,0,9,3,4] [14] [] t208059 = true := by
  decide +kernel
def t201482 : CertTree := (.conflictDup 3 5 7 10)
theorem t201482_ok : checkTreeNode 12 85 14 [2,6,11,12,9,1,0,5,13,3,4] [] [] t201482 = true := by
  decide +kernel
def t201481 : CertTree := (.conflictDup 0 3 5 8)
theorem t201481_ok : checkTreeNode 12 85 14 [2,6,11,12,9,1,13,5,0,3,4] [] [] t201481 = true := by
  decide +kernel
def t201480 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201480_ok : checkTreeNode 12 85 14 [2,6,11,12,9,1,0,5,0,3,4] [13] [] t201480 = true := by
  decide +kernel
def t201479 : CertTree := (.conflictDup 0 3 8 11)
theorem t201479_ok : checkTreeNode 12 85 14 [2,6,12,9,0,1,10,5,13,3,4] [] [] t201479 = true := by
  decide +kernel
def t201478 : CertTree := (.conflictDup 0 4 4 8)
theorem t201478_ok : checkTreeNode 12 85 14 [2,6,12,9,13,1,10,5,0,3,4] [] [] t201478 = true := by
  decide +kernel
def t201477 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t201477_ok : checkTreeNode 12 85 14 [2,6,12,9,0,1,10,5,0,3,4] [13] [] t201477 = true := by
  decide +kernel
def t201476 : CertTree := (.conflictDup 2 4 7 10)
theorem t201476_ok : checkTreeNode 12 85 14 [2,6,9,12,10,1,0,5,13,3,4] [] [] t201476 = true := by
  decide +kernel
def t201475 : CertTree := (.conflictDup 0 4 4 8)
theorem t201475_ok : checkTreeNode 12 85 14 [2,6,9,12,10,1,13,5,0,3,4] [] [] t201475 = true := by
  decide +kernel
def t201474 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201474_ok : checkTreeNode 12 85 14 [2,6,9,12,10,1,0,5,0,3,4] [13] [] t201474 = true := by
  decide +kernel
def t201473 : CertTree := (.branch false t208062 [(2,t208063),(4,t208064)])
theorem t201473_ok : checkTreeNode 12 85 14 [2,6,0,5,0,1,10,13,9,3,4] [] [] t201473 = true := by
  dsimp only [t201473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208062_ok,t208063_ok,t208064_ok]
  decide +kernel
def t201472 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t201472_ok : checkTreeNode 12 85 14 [2,6,0,5,13,1,10,0,9,3,4] [] [] t201472 = true := by
  decide +kernel
def t201471 : CertTree := (.branch false t208059 [(4,t208060),(7,t208061)])
theorem t201471_ok : checkTreeNode 12 85 14 [2,6,13,5,0,1,10,0,9,3,4] [] [] t201471 = true := by
  dsimp only [t201471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208059_ok,t208060_ok,t208061_ok]
  decide +kernel
def t201470 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t201470_ok : checkTreeNode 12 85 14 [2,6,0,5,0,1,10,0,9,3,4] [13] [] t201470 = true := by
  decide +kernel
def t201469 : CertTree := (.conflictDup 3 5 8 11)
theorem t201469_ok : checkTreeNode 12 85 14 [2,6,0,5,13,1,9,12,11,3,4] [] [] t201469 = true := by
  decide +kernel
def t201468 : CertTree := (.conflictDup 2 4 8 11)
theorem t201468_ok : checkTreeNode 12 85 14 [2,6,13,5,0,1,9,12,11,3,4] [] [] t201468 = true := by
  decide +kernel
def t201467 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201467_ok : checkTreeNode 12 85 14 [2,6,0,5,0,1,9,12,11,3,4] [13] [] t201467 = true := by
  decide +kernel
def t201466 : CertTree := (.conflictDup 3 6 8 11)
theorem t201466_ok : checkTreeNode 12 85 14 [2,6,0,5,13,1,9,11,12,3,4] [] [] t201466 = true := by
  decide +kernel
def t201465 : CertTree := (.conflictDup 1 3 8 11)
theorem t201465_ok : checkTreeNode 12 85 14 [2,6,13,5,0,1,9,11,12,3,4] [] [] t201465 = true := by
  decide +kernel
def t201464 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201464_ok : checkTreeNode 12 85 14 [2,6,0,5,0,1,9,11,12,3,4] [13] [] t201464 = true := by
  decide +kernel
def t186282 : CertTree := (.conflictDup 3 5 7 10)
theorem t186282_ok : checkTreeNode 12 85 13 [2,6,0,11,9,1,0,5,12,3,4] [] [] t186282 = true := by
  decide +kernel
def t186281 : CertTree := (.dual 10005 [(667,p 0x172d2816938b4985a4a3c618830c2),(1333,p 0x18c6)] [])
theorem t186281_ok : checkTreeNode 12 85 13 [2,6,0,11,9,1,12,5,0,3,4] [] [] t186281 = true := by
  decide +kernel
def t186280 : CertTree := (.conflictDup 0 3 3 5)
theorem t186280_ok : checkTreeNode 12 85 13 [2,6,12,11,9,1,0,5,0,3,4] [] [] t186280 = true := by
  decide +kernel
def t186279 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186279_ok : checkTreeNode 12 85 13 [2,6,0,11,9,1,0,5,0,3,4] [12] [] t186279 = true := by
  decide +kernel
def t186278 : CertTree := (.conflictDup 0 3 8 11)
theorem t186278_ok : checkTreeNode 12 85 13 [2,6,11,0,9,1,0,5,12,3,4] [] [] t186278 = true := by
  decide +kernel
def t186277 : CertTree := (.conflictDup 1 3 6 8)
theorem t186277_ok : checkTreeNode 12 85 13 [2,6,11,0,9,1,12,5,0,3,4] [] [] t186277 = true := by
  decide +kernel
def t186276 : CertTree := (.branch false t201480 [(6,t201481),(8,t201482)])
theorem t186276_ok : checkTreeNode 12 85 13 [2,6,11,12,9,1,0,5,0,3,4] [] [] t186276 = true := by
  dsimp only [t186276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201480_ok,t201481_ok,t201482_ok]
  decide +kernel
def t186275 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186275_ok : checkTreeNode 12 85 13 [2,6,11,0,9,1,0,5,0,3,4] [12] [] t186275 = true := by
  decide +kernel
def t186274 : CertTree := (.conflictDup 6 8 8 10)
theorem t186274_ok : checkTreeNode 12 85 13 [2,6,0,9,0,1,10,5,12,3,4] [] [] t186274 = true := by
  decide +kernel
def t186273 : CertTree := (.dual 10005 [(667,p 0x172d2816938b4985a4a3c618830c2),(1333,p 0x18c6)] [])
theorem t186273_ok : checkTreeNode 12 85 13 [2,6,0,9,12,1,10,5,0,3,4] [] [] t186273 = true := by
  decide +kernel
def t186272 : CertTree := (.branch false t201477 [(4,t201478),(8,t201479)])
theorem t186272_ok : checkTreeNode 12 85 13 [2,6,12,9,0,1,10,5,0,3,4] [] [] t186272 = true := by
  dsimp only [t186272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201477_ok,t201478_ok,t201479_ok]
  decide +kernel
def t186271 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186271_ok : checkTreeNode 12 85 13 [2,6,0,9,0,1,10,5,0,3,4] [12] [] t186271 = true := by
  decide +kernel
def t186270 : CertTree := (.conflictDup 3 5 8 11)
theorem t186270_ok : checkTreeNode 12 85 13 [2,6,0,9,10,1,0,5,12,3,4] [] [] t186270 = true := by
  decide +kernel
def t186269 : CertTree := (.dual 10005 [(667,p 0x172d2816938b4985a4a3c618830c2),(1333,p 0x18c6)] [])
theorem t186269_ok : checkTreeNode 12 85 13 [2,6,0,9,10,1,12,5,0,3,4] [] [] t186269 = true := by
  decide +kernel
def t186268 : CertTree := (.conflictDup 0 3 3 6)
theorem t186268_ok : checkTreeNode 12 85 13 [2,6,12,9,10,1,0,5,0,3,4] [] [] t186268 = true := by
  decide +kernel
def t186267 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186267_ok : checkTreeNode 12 85 13 [2,6,0,9,10,1,0,5,0,3,4] [12] [] t186267 = true := by
  decide +kernel
def t186266 : CertTree := (.conflictDup 1 3 8 10)
theorem t186266_ok : checkTreeNode 12 85 13 [2,6,9,0,10,1,0,5,12,3,4] [] [] t186266 = true := by
  decide +kernel
def t186265 : CertTree := (.conflictDup 0 3 6 8)
theorem t186265_ok : checkTreeNode 12 85 13 [2,6,9,0,10,1,12,5,0,3,4] [] [] t186265 = true := by
  decide +kernel
def t186264 : CertTree := (.branch false t201474 [(6,t201475),(8,t201476)])
theorem t186264_ok : checkTreeNode 12 85 13 [2,6,9,12,10,1,0,5,0,3,4] [] [] t186264 = true := by
  dsimp only [t186264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201474_ok,t201475_ok,t201476_ok]
  decide +kernel
def t186263 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186263_ok : checkTreeNode 12 85 13 [2,6,9,0,10,1,0,5,0,3,4] [12] [] t186263 = true := by
  decide +kernel
def t186262 : CertTree := (.branch false t201470 [(2,t201471),(4,t201472),(7,t201473)])
theorem t186262_ok : checkTreeNode 12 85 13 [2,6,0,5,0,1,10,0,9,3,4] [] [] t186262 = true := by
  dsimp only [t186262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201470_ok,t201471_ok,t201472_ok,t201473_ok]
  decide +kernel
def t186261 : CertTree := (.conflictDup 6 8 8 11)
theorem t186261_ok : checkTreeNode 12 85 13 [2,6,0,5,0,1,10,9,12,3,4] [] [] t186261 = true := by
  decide +kernel
def t186260 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t186260_ok : checkTreeNode 12 85 13 [2,6,0,5,12,1,10,9,0,3,4] [] [] t186260 = true := by
  decide +kernel
def t186259 : CertTree := (.conflictDup 0 3 5 8)
theorem t186259_ok : checkTreeNode 12 85 13 [2,6,12,5,0,1,10,9,0,3,4] [] [] t186259 = true := by
  decide +kernel
def t186258 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186258_ok : checkTreeNode 12 85 13 [2,6,0,5,0,1,10,9,0,3,4] [12] [] t186258 = true := by
  decide +kernel
def t186257 : CertTree := (.conflictDup 3 5 8 10)
theorem t186257_ok : checkTreeNode 12 85 13 [2,6,0,5,10,1,0,9,12,3,4] [] [] t186257 = true := by
  decide +kernel
def t186256 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t186256_ok : checkTreeNode 12 85 13 [2,6,0,5,10,1,12,9,0,3,4] [] [] t186256 = true := by
  decide +kernel
def t186255 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t186255_ok : checkTreeNode 12 85 13 [2,6,12,5,10,1,0,9,0,3,4] [] [] t186255 = true := by
  decide +kernel
def t186254 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186254_ok : checkTreeNode 12 85 13 [2,6,0,5,10,1,0,9,0,3,4] [12] [] t186254 = true := by
  decide +kernel
def t186253 : CertTree := (.branch false t201467 [(2,t201468),(4,t201469)])
theorem t186253_ok : checkTreeNode 12 85 13 [2,6,0,5,0,1,9,12,11,3,4] [] [] t186253 = true := by
  dsimp only [t186253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201467_ok,t201468_ok,t201469_ok]
  decide +kernel
def t186252 : CertTree := (.conflictDup 3 6 8 11)
theorem t186252_ok : checkTreeNode 12 85 13 [2,6,0,5,12,1,9,0,11,3,4] [] [] t186252 = true := by
  decide +kernel
def t186251 : CertTree := (.conflictDup 1 3 8 11)
theorem t186251_ok : checkTreeNode 12 85 13 [2,6,12,5,0,1,9,0,11,3,4] [] [] t186251 = true := by
  decide +kernel
def t186250 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186250_ok : checkTreeNode 12 85 13 [2,6,0,5,0,1,9,0,11,3,4] [12] [] t186250 = true := by
  decide +kernel
def t186249 : CertTree := (.branch false t201464 [(2,t201465),(4,t201466)])
theorem t186249_ok : checkTreeNode 12 85 13 [2,6,0,5,0,1,9,11,12,3,4] [] [] t186249 = true := by
  dsimp only [t186249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201464_ok,t201465_ok,t201466_ok]
  decide +kernel
def t186248 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t186248_ok : checkTreeNode 12 85 13 [2,6,0,5,12,1,9,11,0,3,4] [] [] t186248 = true := by
  decide +kernel
def t186247 : CertTree := (.conflictDup 0 3 6 8)
theorem t186247_ok : checkTreeNode 12 85 13 [2,6,12,5,0,1,9,11,0,3,4] [] [] t186247 = true := by
  decide +kernel
def t186246 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186246_ok : checkTreeNode 12 85 13 [2,6,0,5,0,1,9,11,0,3,4] [12] [] t186246 = true := by
  decide +kernel
def t157412 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t157412_ok : checkTreeNode 12 85 12 [2,6,0,0,9,1,0,5,11,3,4] [] [] t157412 = true := by
  decide +kernel
def t157411 : CertTree := (.dual 5 [(1,p 0xb94940d1c318818c2),(2,p 0x1218c6)] [])
theorem t157411_ok : checkTreeNode 12 85 12 [2,6,0,0,9,1,11,5,0,3,4] [] [] t157411 = true := by
  decide +kernel
def t157410 : CertTree := (.branch false t186279 [(2,t186280),(6,t186281),(8,t186282)])
theorem t157410_ok : checkTreeNode 12 85 12 [2,6,0,11,9,1,0,5,0,3,4] [] [] t157410 = true := by
  dsimp only [t157410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186279_ok,t186280_ok,t186281_ok,t186282_ok]
  decide +kernel
def t157409 : CertTree := (.branch false t186275 [(3,t186276),(6,t186277),(8,t186278)])
theorem t157409_ok : checkTreeNode 12 85 12 [2,6,11,0,9,1,0,5,0,3,4] [] [] t157409 = true := by
  dsimp only [t157409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186275_ok,t186276_ok,t186277_ok,t186278_ok]
  decide +kernel
def t157408 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157408_ok : checkTreeNode 12 85 12 [2,6,0,0,9,1,0,5,0,3,4] [11] [] t157408 = true := by
  decide +kernel
def t157407 : CertTree := (.branch false t186271 [(2,t186272),(4,t186273),(8,t186274)])
theorem t157407_ok : checkTreeNode 12 85 12 [2,6,0,9,0,1,10,5,0,3,4] [] [] t157407 = true := by
  dsimp only [t157407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186271_ok,t186272_ok,t186273_ok,t186274_ok]
  decide +kernel
def t157406 : CertTree := (.branch false t186267 [(2,t186268),(6,t186269),(8,t186270)])
theorem t157406_ok : checkTreeNode 12 85 12 [2,6,0,9,10,1,0,5,0,3,4] [] [] t157406 = true := by
  dsimp only [t157406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186267_ok,t186268_ok,t186269_ok,t186270_ok]
  decide +kernel
def t157405 : CertTree := (.conflictDup 0 3 8 11)
theorem t157405_ok : checkTreeNode 12 85 12 [2,6,10,9,0,1,0,5,11,3,4] [] [] t157405 = true := by
  decide +kernel
def t157404 : CertTree := (.conflictDup 1 3 6 8)
theorem t157404_ok : checkTreeNode 12 85 12 [2,6,10,9,0,1,11,5,0,3,4] [] [] t157404 = true := by
  decide +kernel
def t157403 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t157403_ok : checkTreeNode 12 85 12 [2,6,10,9,11,1,0,5,0,3,4] [] [] t157403 = true := by
  decide +kernel
def t157402 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t157402_ok : checkTreeNode 12 85 12 [2,6,10,9,0,1,0,5,0,3,4] [11] [] t157402 = true := by
  decide +kernel
def t157401 : CertTree := (.branch false t186263 [(3,t186264),(6,t186265),(8,t186266)])
theorem t157401_ok : checkTreeNode 12 85 12 [2,6,9,0,10,1,0,5,0,3,4] [] [] t157401 = true := by
  dsimp only [t157401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186263_ok,t186264_ok,t186265_ok,t186266_ok]
  decide +kernel
def t157400 : CertTree := (.conflictDup 2 4 7 10)
theorem t157400_ok : checkTreeNode 12 85 12 [2,6,9,10,0,1,0,5,11,3,4] [] [] t157400 = true := by
  decide +kernel
def t157399 : CertTree := (.conflictDup 0 3 5 8)
theorem t157399_ok : checkTreeNode 12 85 12 [2,6,9,10,0,1,11,5,0,3,4] [] [] t157399 = true := by
  decide +kernel
def t157398 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t157398_ok : checkTreeNode 12 85 12 [2,6,9,10,11,1,0,5,0,3,4] [] [] t157398 = true := by
  decide +kernel
def t157397 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t157397_ok : checkTreeNode 12 85 12 [2,6,9,10,0,1,0,5,0,3,4] [11] [] t157397 = true := by
  decide +kernel
def t157396 : CertTree := (.conflictDup 5 7 8 10)
theorem t157396_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,11,10,9,3,4] [] [] t157396 = true := by
  decide +kernel
def t157395 : CertTree := (.conflictDup 3 5 8 11)
theorem t157395_ok : checkTreeNode 12 85 12 [2,6,0,5,11,1,0,10,9,3,4] [] [] t157395 = true := by
  decide +kernel
def t157394 : CertTree := (.conflictDup 2 4 8 11)
theorem t157394_ok : checkTreeNode 12 85 12 [2,6,11,5,0,1,0,10,9,3,4] [] [] t157394 = true := by
  decide +kernel
def t157393 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157393_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,0,10,9,3,4] [11] [] t157393 = true := by
  decide +kernel
def t157392 : CertTree := (.advance 8 10 t186262)
theorem t157392_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,10,0,9,3,4] [] [] t157392 = true := by
  dsimp only [t157392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186262_ok]
  decide +kernel
def t157391 : CertTree := (.dual 20 [(1,p 0x22414834418820c2),(2,p 0x1e314824418820c2)] [])
theorem t157391_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,11,9,10,3,4] [] [] t157391 = true := by
  decide +kernel
def t157390 : CertTree := (.conflictDup 3 6 8 11)
theorem t157390_ok : checkTreeNode 12 85 12 [2,6,0,5,11,1,0,9,10,3,4] [] [] t157390 = true := by
  decide +kernel
def t157389 : CertTree := (.conflictDup 1 3 8 11)
theorem t157389_ok : checkTreeNode 12 85 12 [2,6,11,5,0,1,0,9,10,3,4] [] [] t157389 = true := by
  decide +kernel
def t157388 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157388_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,0,9,10,3,4] [11] [] t157388 = true := by
  decide +kernel
def t157387 : CertTree := (.branch false t186258 [(2,t186259),(4,t186260),(8,t186261)])
theorem t157387_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,10,9,0,3,4] [] [] t157387 = true := by
  dsimp only [t157387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186258_ok,t186259_ok,t186260_ok,t186261_ok]
  decide +kernel
def t157386 : CertTree := (.branch false t186254 [(2,t186255),(6,t186256),(8,t186257)])
theorem t157386_ok : checkTreeNode 12 85 12 [2,6,0,5,10,1,0,9,0,3,4] [] [] t157386 = true := by
  dsimp only [t157386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186254_ok,t186255_ok,t186256_ok,t186257_ok]
  decide +kernel
def t157385 : CertTree := (.branch false t186250 [(2,t186251),(4,t186252),(7,t186253)])
theorem t157385_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,9,0,11,3,4] [] [] t157385 = true := by
  dsimp only [t157385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186250_ok,t186251_ok,t186252_ok,t186253_ok]
  decide +kernel
def t157384 : CertTree := (.branch false t186246 [(2,t186247),(4,t186248),(8,t186249)])
theorem t157384_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,9,11,0,3,4] [] [] t157384 = true := by
  dsimp only [t157384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186246_ok,t186247_ok,t186248_ok,t186249_ok]
  decide +kernel
def t157383 : CertTree := (.dual 10002 [(1429,p 0x1754841c420c24418820c2),(1428,p 0x54842018c6),(1429,p 0x4210)] [])
theorem t157383_ok : checkTreeNode 12 85 12 [2,6,0,5,11,1,9,0,0,3,4] [] [] t157383 = true := by
  decide +kernel
def t157382 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t157382_ok : checkTreeNode 12 85 12 [2,6,11,5,0,1,9,0,0,3,4] [] [] t157382 = true := by
  decide +kernel
def t157381 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157381_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,9,0,0,3,4] [11] [] t157381 = true := by
  decide +kernel
def t117480 : CertTree := (.branch false t157408 [(2,t157409),(3,t157410),(6,t157411),(8,t157412)])
theorem t117480_ok : checkTreeNode 12 85 11 [2,6,0,0,9,1,0,5,0,3,4] [] [] t117480 = true := by
  dsimp only [t117480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157408_ok,t157409_ok,t157410_ok,t157411_ok,t157412_ok]
  decide +kernel
def t117479 : CertTree := (.dual 5 [(1,p 0x1320e61a314824418818c2)] [])
theorem t117479_ok : checkTreeNode 12 85 11 [2,6,0,9,0,1,0,5,10,3,4] [] [] t117479 = true := by
  decide +kernel
def t117478 : CertTree := (.advance 5 7 t157407)
theorem t117478_ok : checkTreeNode 12 85 11 [2,6,0,9,0,1,10,5,0,3,4] [] [] t117478 = true := by
  dsimp only [t117478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157407_ok]
  decide +kernel
def t117477 : CertTree := (.advance 4 6 t157406)
theorem t117477_ok : checkTreeNode 12 85 11 [2,6,0,9,10,1,0,5,0,3,4] [] [] t117477 = true := by
  dsimp only [t117477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157406_ok]
  decide +kernel
def t117476 : CertTree := (.branch false t157402 [(4,t157403),(6,t157404),(8,t157405)])
theorem t117476_ok : checkTreeNode 12 85 11 [2,6,10,9,0,1,0,5,0,3,4] [] [] t117476 = true := by
  dsimp only [t117476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157402_ok,t157403_ok,t157404_ok,t157405_ok]
  decide +kernel
def t117475 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117475_ok : checkTreeNode 12 85 11 [2,6,0,9,0,1,0,5,0,3,4] [10] [] t117475 = true := by
  decide +kernel
def t117474 : CertTree := (.conflictDup 0 3 8 11)
theorem t117474_ok : checkTreeNode 12 85 11 [2,6,9,0,0,1,0,5,10,3,4] [] [] t117474 = true := by
  decide +kernel
def t117473 : CertTree := (.conflictDup 1 3 6 8)
theorem t117473_ok : checkTreeNode 12 85 11 [2,6,9,0,0,1,10,5,0,3,4] [] [] t117473 = true := by
  decide +kernel
def t117472 : CertTree := (.advance 4 6 t157401)
theorem t117472_ok : checkTreeNode 12 85 11 [2,6,9,0,10,1,0,5,0,3,4] [] [] t117472 = true := by
  dsimp only [t117472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157401_ok]
  decide +kernel
def t117471 : CertTree := (.branch false t157397 [(4,t157398),(6,t157399),(8,t157400)])
theorem t117471_ok : checkTreeNode 12 85 11 [2,6,9,10,0,1,0,5,0,3,4] [] [] t117471 = true := by
  dsimp only [t117471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157397_ok,t157398_ok,t157399_ok,t157400_ok]
  decide +kernel
def t117470 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t117470_ok : checkTreeNode 12 85 11 [2,6,9,0,0,1,0,5,0,3,4] [10] [] t117470 = true := by
  decide +kernel
def t117469 : CertTree := (.branch false t157393 [(2,t157394),(4,t157395),(6,t157396)])
theorem t117469_ok : checkTreeNode 12 85 11 [2,6,0,5,0,1,0,10,9,3,4] [] [] t117469 = true := by
  dsimp only [t117469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157393_ok,t157394_ok,t157395_ok,t157396_ok]
  decide +kernel
def t117468 : CertTree := (.advance 5 7 t157392)
theorem t117468_ok : checkTreeNode 12 85 11 [2,6,0,5,0,1,10,0,9,3,4] [] [] t117468 = true := by
  dsimp only [t117468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157392_ok]
  decide +kernel
def t117467 : CertTree := (.conflictDup 3 6 8 11)
theorem t117467_ok : checkTreeNode 12 85 11 [2,6,0,5,10,1,0,0,9,3,4] [] [] t117467 = true := by
  decide +kernel
def t117466 : CertTree := (.conflictDup 1 3 8 11)
theorem t117466_ok : checkTreeNode 12 85 11 [2,6,10,5,0,1,0,0,9,3,4] [] [] t117466 = true := by
  decide +kernel
def t117465 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t117465_ok : checkTreeNode 12 85 11 [2,6,0,5,0,1,0,0,9,3,4] [10] [] t117465 = true := by
  decide +kernel
def t117464 : CertTree := (.branch false t157388 [(2,t157389),(4,t157390),(6,t157391)])
theorem t117464_ok : checkTreeNode 12 85 11 [2,6,0,5,0,1,0,9,10,3,4] [] [] t117464 = true := by
  dsimp only [t117464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157388_ok,t157389_ok,t157390_ok,t157391_ok]
  decide +kernel
def t117463 : CertTree := (.advance 5 7 t157387)
theorem t117463_ok : checkTreeNode 12 85 11 [2,6,0,5,0,1,10,9,0,3,4] [] [] t117463 = true := by
  dsimp only [t117463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157387_ok]
  decide +kernel
def t117462 : CertTree := (.advance 4 6 t157386)
theorem t117462_ok : checkTreeNode 12 85 11 [2,6,0,5,10,1,0,9,0,3,4] [] [] t117462 = true := by
  dsimp only [t117462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157386_ok]
  decide +kernel
def t117461 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t117461_ok : checkTreeNode 12 85 11 [2,6,10,5,0,1,0,9,0,3,4] [] [] t117461 = true := by
  decide +kernel
def t117460 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117460_ok : checkTreeNode 12 85 11 [2,6,0,5,0,1,0,9,0,3,4] [10] [] t117460 = true := by
  decide +kernel
def t117459 : CertTree := (.branch false t157381 [(2,t157382),(4,t157383),(7,t157384),(8,t157385)])
theorem t117459_ok : checkTreeNode 12 85 11 [2,6,0,5,0,1,9,0,0,3,4] [] [] t117459 = true := by
  dsimp only [t117459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157381_ok,t157382_ok,t157383_ok,t157384_ok,t157385_ok]
  decide +kernel
def t78592 : CertTree := (.conflictDup 0 3 8 11)
theorem t78592_ok : checkTreeNode 12 85 10 [2,8,6,0,0,1,0,5,9,3,4] [] [] t78592 = true := by
  decide +kernel
def t78591 : CertTree := (.conflictDup 1 3 6 8)
theorem t78591_ok : checkTreeNode 12 85 10 [2,8,6,0,0,1,9,5,0,3,4] [] [] t78591 = true := by
  decide +kernel
def t78590 : CertTree := (.conflictDup 0 2 4 6)
theorem t78590_ok : checkTreeNode 12 85 10 [2,8,6,0,9,1,0,5,0,3,4] [] [] t78590 = true := by
  decide +kernel
def t78589 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t78589_ok : checkTreeNode 12 85 10 [2,8,6,9,0,1,0,5,0,3,4] [] [] t78589 = true := by
  decide +kernel
def t78588 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t78588_ok : checkTreeNode 12 85 10 [2,8,6,0,0,1,0,5,0,3,4] [9] [] t78588 = true := by
  decide +kernel
def t78587 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t78587_ok : checkTreeNode 12 85 10 [2,6,0,0,0,1,0,5,9,3,4] [] [] t78587 = true := by
  decide +kernel
def t78586 : CertTree := (.dual 9998 [(714,p 0xb96940b49c5a4c45134418820c2),(1429,p 0x25291a48e18c4),(1428,p 0x1218c6)] [])
theorem t78586_ok : checkTreeNode 12 85 10 [2,6,0,0,0,1,9,5,0,3,4] [] [] t78586 = true := by
  decide +kernel
def t78585 : CertTree := (.advance 4 6 t117480)
theorem t78585_ok : checkTreeNode 12 85 10 [2,6,0,0,9,1,0,5,0,3,4] [] [] t78585 = true := by
  dsimp only [t78585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117480_ok]
  decide +kernel
def t78584 : CertTree := (.branch false t117475 [(2,t117476),(4,t117477),(6,t117478),(8,t117479)])
theorem t78584_ok : checkTreeNode 12 85 10 [2,6,0,9,0,1,0,5,0,3,4] [] [] t78584 = true := by
  dsimp only [t78584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117475_ok,t117476_ok,t117477_ok,t117478_ok,t117479_ok]
  decide +kernel
def t78583 : CertTree := (.branch false t117470 [(3,t117471),(4,t117472),(6,t117473),(8,t117474)])
theorem t78583_ok : checkTreeNode 12 85 10 [2,6,9,0,0,1,0,5,0,3,4] [] [] t78583 = true := by
  dsimp only [t78583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117470_ok,t117471_ok,t117472_ok,t117473_ok,t117474_ok]
  decide +kernel
def t78582 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t78582_ok : checkTreeNode 12 85 10 [2,6,0,0,0,1,0,5,0,3,4] [9] [] t78582 = true := by
  decide +kernel
def t78581 : CertTree := (.branch false t117465 [(2,t117466),(4,t117467),(6,t117468),(7,t117469)])
theorem t78581_ok : checkTreeNode 12 85 10 [2,6,0,5,0,1,0,0,9,3,4] [] [] t78581 = true := by
  dsimp only [t78581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117465_ok,t117466_ok,t117467_ok,t117468_ok,t117469_ok]
  decide +kernel
def t78580 : CertTree := (.branch false t117460 [(2,t117461),(4,t117462),(6,t117463),(8,t117464)])
theorem t78580_ok : checkTreeNode 12 85 10 [2,6,0,5,0,1,0,9,0,3,4] [] [] t78580 = true := by
  dsimp only [t78580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117460_ok,t117461_ok,t117462_ok,t117463_ok,t117464_ok]
  decide +kernel
def t78579 : CertTree := (.advance 5 7 t117459)
theorem t78579_ok : checkTreeNode 12 85 10 [2,6,0,5,0,1,9,0,0,3,4] [] [] t78579 = true := by
  dsimp only [t78579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117459_ok]
  decide +kernel
def t78578 : CertTree := (.dual 40 [(1,p 0xbaeb96730939441c83c618830c2),(3,p 0xbae890730739439c834418820c2),(3,p 0x5d13c739818c6)] [])
theorem t78578_ok : checkTreeNode 12 85 10 [2,6,0,5,9,1,0,0,0,3,4] [] [] t78578 = true := by
  decide +kernel
def t78577 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t78577_ok : checkTreeNode 12 85 10 [2,6,9,5,0,1,0,0,0,3,4] [] [] t78577 = true := by
  decide +kernel
def t78576 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78576_ok : checkTreeNode 12 85 10 [2,6,0,5,0,1,0,0,0,3,4] [9] [] t78576 = true := by
  decide +kernel
def t78575 : CertTree := (.conflictDup 0 3 7 9)
theorem t78575_ok : checkTreeNode 12 85 10 [2,8,5,0,0,1,0,6,9,3,4] [] [] t78575 = true := by
  decide +kernel
def t78574 : CertTree := (.conflictDup 0 3 6 8)
theorem t78574_ok : checkTreeNode 12 85 10 [2,8,5,0,0,1,9,6,0,3,4] [] [] t78574 = true := by
  decide +kernel
def t78573 : CertTree := (.conflictDup 0 2 4 6)
theorem t78573_ok : checkTreeNode 12 85 10 [2,8,5,0,9,1,0,6,0,3,4] [] [] t78573 = true := by
  decide +kernel
def t78572 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t78572_ok : checkTreeNode 12 85 10 [2,8,5,9,0,1,0,6,0,3,4] [] [] t78572 = true := by
  decide +kernel
def t78571 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t78571_ok : checkTreeNode 12 85 10 [2,8,5,0,0,1,0,6,0,3,4] [9] [] t78571 = true := by
  decide +kernel
def t42754 : CertTree := (.dual 10003 [(357,p 0x2e49cc44d1483122082),(1072,p 0x2641cc3cd1483122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t42754_ok : checkTreeNode 12 85 9 [2,0,6,0,0,1,0,5,8,3,4] [] [] t42754 = true := by
  decide +kernel
def t42753 : CertTree := (.dual 10 [(1,p 0x5cb4a0524e44d1883122082),(1,p 0x525234910830e1882)] [])
theorem t42753_ok : checkTreeNode 12 85 9 [2,0,6,0,0,1,8,5,0,3,4] [] [] t42753 = true := by
  decide +kernel
def t42752 : CertTree := (.dual 10002 [(196,p 0xb9694172ce61672911c831a3082),(588,p 0xb96941120e610728d1883122082),(589,p 0xb96941120e60e728d10830e1882),(2156,p 0x1084)] [])
theorem t42752_ok : checkTreeNode 12 85 9 [2,0,6,0,8,1,0,5,0,3,4] [] [] t42752 = true := by
  decide +kernel
def t42751 : CertTree := (.dual 10002 [(238,p 0xb9694172ce622414820a31e3082),(1191,p 0x5cb4a0890730f18a4122082)] [])
theorem t42751_ok : checkTreeNode 12 85 9 [2,0,6,8,0,1,0,5,0,3,4] [] [] t42751 = true := by
  decide +kernel
def t42750 : CertTree := (.branch false t78588 [(3,t78589),(4,t78590),(6,t78591),(8,t78592)])
theorem t42750_ok : checkTreeNode 12 85 9 [2,8,6,0,0,1,0,5,0,3,4] [] [] t42750 = true := by
  dsimp only [t42750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78588_ok,t78589_ok,t78590_ok,t78591_ok,t78592_ok]
  decide +kernel
def t42749 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t42749_ok : checkTreeNode 12 85 9 [2,0,6,0,0,1,0,5,0,3,4] [8] [] t42749 = true := by
  decide +kernel
def t42748 : CertTree := (.branch false t78582 [(2,t78583),(3,t78584),(4,t78585),(6,t78586),(8,t78587)])
theorem t42748_ok : checkTreeNode 12 85 9 [2,6,0,0,0,1,0,5,0,3,4] [] [] t42748 = true := by
  dsimp only [t42748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78582_ok,t78583_ok,t78584_ok,t78585_ok,t78586_ok,t78587_ok]
  decide +kernel
def t42747 : CertTree := (.branch false t78576 [(2,t78577),(4,t78578),(6,t78579),(7,t78580),(8,t78581)])
theorem t42747_ok : checkTreeNode 12 85 9 [2,6,0,5,0,1,0,0,0,3,4] [] [] t42747 = true := by
  dsimp only [t42747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78576_ok,t78577_ok,t78578_ok,t78579_ok,t78580_ok,t78581_ok]
  decide +kernel
def t42746 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t42746_ok : checkTreeNode 12 85 9 [2,0,5,0,0,1,0,6,8,3,4] [] [] t42746 = true := by
  decide +kernel
def t42745 : CertTree := (.dual 10 [(1,p 0x5cb4a0524e44d1883122082),(1,p 0x525234910830e1882)] [])
theorem t42745_ok : checkTreeNode 12 85 9 [2,0,5,0,0,1,8,6,0,3,4] [] [] t42745 = true := by
  decide +kernel
def t42744 : CertTree := (.dual 10002 [(196,p 0xb9694172ce61672911c831a3082),(588,p 0xb96941120e610728d1883122082),(589,p 0xb96941120e60e728d10830e1882),(2156,p 0x1084)] [])
theorem t42744_ok : checkTreeNode 12 85 9 [2,0,5,0,8,1,0,6,0,3,4] [] [] t42744 = true := by
  decide +kernel
def t42743 : CertTree := (.dual 10002 [(238,p 0xb9694172ce622414820a31e3082),(1191,p 0x5cb4a0890730f18a4122082)] [])
theorem t42743_ok : checkTreeNode 12 85 9 [2,0,5,8,0,1,0,6,0,3,4] [] [] t42743 = true := by
  decide +kernel
def t42742 : CertTree := (.branch false t78571 [(3,t78572),(4,t78573),(6,t78574),(8,t78575)])
theorem t42742_ok : checkTreeNode 12 85 9 [2,8,5,0,0,1,0,6,0,3,4] [] [] t42742 = true := by
  dsimp only [t42742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78571_ok,t78572_ok,t78573_ok,t78574_ok,t78575_ok]
  decide +kernel
def t42741 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t42741_ok : checkTreeNode 12 85 9 [2,0,5,0,0,1,0,6,0,3,4] [8] [] t42741 = true := by
  decide +kernel
def t21429 : CertTree := (.branch false t42749 [(1,t42750),(3,t42751),(4,t42752),(6,t42753),(8,t42754)])
theorem t21429_ok : checkTreeNode 12 85 8 [2,0,6,0,0,1,0,5,0,3,4] [] [] t21429 = true := by
  dsimp only [t21429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42749_ok,t42750_ok,t42751_ok,t42752_ok,t42753_ok,t42754_ok]
  decide +kernel
def t21428 : CertTree := (.advance 0 2 t42748)
theorem t21428_ok : checkTreeNode 12 85 8 [2,6,0,0,0,1,0,5,0,3,4] [] [] t21428 = true := by
  dsimp only [t21428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42748_ok]
  decide +kernel
def t21427 : CertTree := (.advance 0 2 t42747)
theorem t21427_ok : checkTreeNode 12 85 8 [2,6,0,5,0,1,0,0,0,3,4] [] [] t21427 = true := by
  dsimp only [t21427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42747_ok]
  decide +kernel
def t21426 : CertTree := (.branch false t42741 [(1,t42742),(3,t42743),(4,t42744),(6,t42745),(8,t42746)])
theorem t21426_ok : checkTreeNode 12 85 8 [2,0,5,0,0,1,0,6,0,3,4] [] [] t21426 = true := by
  dsimp only [t21426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42741_ok,t42742_ok,t42743_ok,t42744_ok,t42745_ok,t42746_ok]
  decide +kernel
def t10315 : CertTree := (.dual 48 [(2,p 0x5c939889e6962882),(1,p 0x4c839879a5922082),(2,p 0x44839879a4922082),(3,p 0x44739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t10315_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,0,5,6,3,4] [] [] t10315 = true := by
  decide +kernel
def t10314 : CertTree := (.conflictDup 5 7 9 11)
theorem t10314_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,6,5,0,3,4] [] [] t10314 = true := by
  decide +kernel
def t10313 : CertTree := (.conflictDup 4 6 9 11)
theorem t10313_ok : checkTreeNode 12 85 7 [2,0,0,0,6,1,0,5,0,3,4] [] [] t10313 = true := by
  decide +kernel
def t10312 : CertTree := (.dual 10005 [(182,p 0x172d282e59cc4c829079a3082),(182,p 0x172d282e59cc44829069a3082),(909,p 0x172d282241cc3c62904922082)] [])
theorem t10312_ok : checkTreeNode 12 85 7 [2,0,0,6,0,1,0,5,0,3,4] [] [] t10312 = true := by
  decide +kernel
def t10311 : CertTree := (.advance 9 11 t21429)
theorem t10311_ok : checkTreeNode 12 85 7 [2,0,6,0,0,1,0,5,0,3,4] [] [] t10311 = true := by
  dsimp only [t10311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21429_ok]
  decide +kernel
def t10310 : CertTree := (.advance 9 11 t21428)
theorem t10310_ok : checkTreeNode 12 85 7 [2,6,0,0,0,1,0,5,0,3,4] [] [] t10310 = true := by
  dsimp only [t10310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21428_ok]
  decide +kernel
def t10309 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t10309_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,0,5,0,3,4] [6] [] t10309 = true := by
  decide +kernel
def t10308 : CertTree := (.dual 10000 [(357,p 0xbaa51cc3c72906922082),(714,p 0xba241cc3c62904922082),(358,p 0xa9e39cc34629048e1882),(357,p 0x2278e730629448a1082),(714,p 0x2278e730629438a1082)] [])
theorem t10308_ok : checkTreeNode 12 85 7 [2,0,0,5,0,1,0,0,6,3,4] [] [] t10308 = true := by
  decide +kernel
def t10307 : CertTree := (.dual 10005 [(182,p 0x172d282e59cc4c829079a3082),(182,p 0x172d282e59cc44829069a3082),(909,p 0x172d282241cc3c62904922082)] [])
theorem t10307_ok : checkTreeNode 12 85 7 [2,0,0,5,0,1,0,6,0,3,4] [] [] t10307 = true := by
  decide +kernel
def t10306 : CertTree := (.conflictDup 5 7 9 11)
theorem t10306_ok : checkTreeNode 12 85 7 [2,0,0,5,0,1,6,0,0,3,4] [] [] t10306 = true := by
  decide +kernel
def t10305 : CertTree := (.conflictDup 4 6 9 11)
theorem t10305_ok : checkTreeNode 12 85 7 [2,0,0,5,6,1,0,0,0,3,4] [] [] t10305 = true := by
  decide +kernel
def t10304 : CertTree := (.dual 10003 [(323,p 0x175d72ce62239481ca31a3082),(322,p 0x175d120e61e314818a3122082),(323,p 0xbae890730f18a4122082),(322,p 0xbaa890730f18a4122082),(323,p 0x1544f1ce60e1082)] [])
theorem t10304_ok : checkTreeNode 12 85 7 [2,0,6,5,0,1,0,0,0,3,4] [] [] t10304 = true := by
  decide +kernel
def t10303 : CertTree := (.advance 9 11 t21427)
theorem t10303_ok : checkTreeNode 12 85 7 [2,6,0,5,0,1,0,0,0,3,4] [] [] t10303 = true := by
  dsimp only [t10303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21427_ok]
  decide +kernel
def t10302 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t10302_ok : checkTreeNode 12 85 7 [2,0,0,5,0,1,0,0,0,3,4] [6] [] t10302 = true := by
  decide +kernel
def t10301 : CertTree := (.dual 10003 [(303,p 0xbae59cc4cf1c831a3082),(152,p 0xbaa49cc44d1883122082),(303,p 0xba641cc3cd1883122082),(1060,p 0x99e39cc34910830e1882)] [])
theorem t10301_ok : checkTreeNode 12 85 7 [2,0,5,0,0,1,0,0,6,3,4] [] [] t10301 = true := by
  decide +kernel
def t10300 : CertTree := (.advance 9 11 t21426)
theorem t10300_ok : checkTreeNode 12 85 7 [2,0,5,0,0,1,0,6,0,3,4] [] [] t10300 = true := by
  dsimp only [t10300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21426_ok]
  decide +kernel
def t10299 : CertTree := (.conflictDup 5 7 9 11)
theorem t10299_ok : checkTreeNode 12 85 7 [2,0,5,0,0,1,6,0,0,3,4] [] [] t10299 = true := by
  decide +kernel
def t10298 : CertTree := (.conflictDup 4 6 9 11)
theorem t10298_ok : checkTreeNode 12 85 7 [2,0,5,0,6,1,0,0,0,3,4] [] [] t10298 = true := by
  decide +kernel
def t10297 : CertTree := (.dual 10003 [(323,p 0x175d72ce62239481ca31a3082),(322,p 0x175d120e61e314818a3122082),(323,p 0xbae890730f18a4122082),(322,p 0xbaa890730f18a4122082),(323,p 0x1544f1ce60e1082)] [])
theorem t10297_ok : checkTreeNode 12 85 7 [2,0,5,6,0,1,0,0,0,3,4] [] [] t10297 = true := by
  decide +kernel
def t10296 : CertTree := (.dual 4 [(1,p 0x5d13c73986922106),(1,p 0x4d13c73986922106),(2,p 0x4210)] [])
theorem t10296_ok : checkTreeNode 12 85 7 [2,6,5,0,0,1,0,0,0,3,4] [] [] t10296 = true := by
  decide +kernel
def t10295 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t10295_ok : checkTreeNode 12 85 7 [2,0,5,0,0,1,0,0,0,3,4] [6] [] t10295 = true := by
  decide +kernel
def t4193 : CertTree := (.dual 10001 [(357,p 0x1754a39879e6922082),(357,p 0x174c939879a4922082),(715,p 0x133c739869a48e1882),(178,p 0x133c739869248e1882),(357,p 0x133c739869248a1082),(357,p 0x133c739869238a1082),(358,p 0x113c739869238a1082)] [])
theorem t4193_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,0,5,3,4] [] [] t4193 = true := by
  decide +kernel
def t4192 : CertTree := (.branch false t10309 [(1,t10310),(2,t10311),(3,t10312),(4,t10313),(6,t10314),(8,t10315)])
theorem t4192_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,5,0,3,4] [] [] t4192 = true := by
  dsimp only [t4192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10309_ok,t10310_ok,t10311_ok,t10312_ok,t10313_ok,t10314_ok,t10315_ok]
  decide +kernel
def t4191 : CertTree := (.dual 10000 [(526,p 0x2eb96838b41889e7922082),(790,p 0x2e890838841879a48e1882),(263,p 0x2e890838841879248e1882),(526,p 0x25291238a1082),(527,p 0x1238a1082),(526,p 0x1084)] [])
theorem t4191_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,5,0,0,3,4] [] [] t4191 = true := by
  decide +kernel
def t4190 : CertTree := (.dual 10003 [(159,p 0x2ebae59cc28e52279a3082),(317,p 0x2eba241cc20e51a6922082),(794,p 0x2eaa241cc1ce51a48e1882),(476,p 0x2e99e39cc1ce51a48e1882),(317,p 0x842038a1082),(794,p 0x1084)] [])
theorem t4190_ok : checkTreeNode 12 85 6 [2,0,0,0,5,1,0,0,0,3,4] [] [] t4190 = true := by
  decide +kernel
def t4189 : CertTree := (.branch false t10302 [(1,t10303),(2,t10304),(4,t10305),(6,t10306),(7,t10307),(8,t10308)])
theorem t4189_ok : checkTreeNode 12 85 6 [2,0,0,5,0,1,0,0,0,3,4] [] [] t4189 = true := by
  dsimp only [t4189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10302_ok,t10303_ok,t10304_ok,t10305_ok,t10306_ok,t10307_ok,t10308_ok]
  decide +kernel
def t4188 : CertTree := (.branch false t10295 [(1,t10296),(3,t10297),(4,t10298),(6,t10299),(7,t10300),(8,t10301)])
theorem t4188_ok : checkTreeNode 12 85 6 [2,0,5,0,0,1,0,0,0,3,4] [] [] t4188 = true := by
  dsimp only [t4188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10295_ok,t10296_ok,t10297_ok,t10298_ok,t10299_ok,t10300_ok,t10301_ok]
  decide +kernel
def t4187 : CertTree := (.conflictDup 0 2 9 11)
theorem t4187_ok : checkTreeNode 12 85 6 [2,5,0,0,0,1,0,0,0,3,4] [] [] t4187 = true := by
  decide +kernel
def t4186 : CertTree := (.dual 48 [(2,p 0x5d75c939889e6962882),(1,p 0x5d74c839879a5922082),(2,p 0x5d744839879a4922082),(3,p 0x5d144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t4186_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,0,0,3,4] [5] [] t4186 = true := by
  decide +kernel
def t1475 : CertTree := (.dual 48 [(2,p 0x175d75c939889e6962882),(1,p 0x175d74c839879a5922082),(2,p 0x175d744839879a4922082),(3,p 0x175d144739869638e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t1475_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,0,0,0,0,3] [4] [] t1475 = true := by
  decide +kernel
def t1474 : CertTree := (.branch false t4186 [(1,t4187),(2,t4188),(3,t4189),(4,t4190),(6,t4191),(7,t4192),(8,t4193)])
theorem t1474_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,0,0,0,3,4] [] [] t1474 = true := by
  dsimp only [t1474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4186_ok,t4187_ok,t4188_ok,t4189_ok,t4190_ok,t4191_ok,t4192_ok,t4193_ok]
  decide +kernel
end Pure12L85
