import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211020 : CertTree := (.conflictDup 4 7 7 11)
theorem t211020_ok : checkTreeNode 12 85 18 [1,8,12,3,16,10,4,17,6,5,2] [] [] t211020 = true := by
  decide +kernel
def t211019 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211019_ok : checkTreeNode 12 85 18 [1,8,12,3,16,10,4,0,6,5,2] [17] [] t211019 = true := by
  decide +kernel
def t210565 : CertTree := (.conflictDup 3 7 7 11)
theorem t210565_ok : checkTreeNode 12 85 17 [1,8,0,3,12,10,4,16,6,5,2] [] [] t210565 = true := by
  decide +kernel
def t210564 : CertTree := (.conflictDup 0 3 3 6)
theorem t210564_ok : checkTreeNode 12 85 17 [1,8,16,3,12,10,4,0,6,5,2] [] [] t210564 = true := by
  decide +kernel
def t210563 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210563_ok : checkTreeNode 12 85 17 [1,8,0,3,12,10,4,0,6,5,2] [16] [] t210563 = true := by
  decide +kernel
def t210562 : CertTree := (.conflictDup 1 3 6 8)
theorem t210562_ok : checkTreeNode 12 85 17 [1,8,12,3,0,10,4,16,6,5,2] [] [] t210562 = true := by
  decide +kernel
def t210561 : CertTree := (.branch false t211019 [(7,t211020)])
theorem t210561_ok : checkTreeNode 12 85 17 [1,8,12,3,16,10,4,0,6,5,2] [] [] t210561 = true := by
  dsimp only [t210561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211019_ok,t211020_ok]
  decide +kernel
def t210560 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t210560_ok : checkTreeNode 12 85 17 [1,8,12,3,0,10,4,0,6,5,2] [16] [] t210560 = true := by
  decide +kernel
def t209228 : CertTree := (.conflictDup 4 7 7 10)
theorem t209228_ok : checkTreeNode 12 85 16 [1,9,0,3,14,8,4,15,6,5,2] [] [] t209228 = true := by
  decide +kernel
def t209227 : CertTree := (.conflictDup 0 3 3 6)
theorem t209227_ok : checkTreeNode 12 85 16 [1,9,15,3,14,8,4,0,6,5,2] [] [] t209227 = true := by
  decide +kernel
def t209226 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209226_ok : checkTreeNode 12 85 16 [1,9,0,3,14,8,4,0,6,5,2] [15] [] t209226 = true := by
  decide +kernel
def t209225 : CertTree := (.conflictDup 1 4 7 10)
theorem t209225_ok : checkTreeNode 12 85 16 [1,9,14,3,0,8,4,15,6,5,2] [] [] t209225 = true := by
  decide +kernel
def t209224 : CertTree := (.conflictDup 0 4 4 7)
theorem t209224_ok : checkTreeNode 12 85 16 [1,9,14,3,15,8,4,0,6,5,2] [] [] t209224 = true := by
  decide +kernel
def t209223 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t209223_ok : checkTreeNode 12 85 16 [1,9,14,3,0,8,4,0,6,5,2] [15] [] t209223 = true := by
  decide +kernel
def t209222 : CertTree := (.branch false t210563 [(2,t210564),(7,t210565)])
theorem t209222_ok : checkTreeNode 12 85 16 [1,8,0,3,12,10,4,0,6,5,2] [] [] t209222 = true := by
  dsimp only [t209222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210563_ok,t210564_ok,t210565_ok]
  decide +kernel
def t209221 : CertTree := (.branch false t210560 [(4,t210561),(7,t210562)])
theorem t209221_ok : checkTreeNode 12 85 16 [1,8,12,3,0,10,4,0,6,5,2] [] [] t209221 = true := by
  dsimp only [t209221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210560_ok,t210561_ok,t210562_ok]
  decide +kernel
def t209220 : CertTree := (.conflictDup 0 4 7 9)
theorem t209220_ok : checkTreeNode 12 85 16 [1,12,8,3,0,6,4,15,9,5,2] [] [] t209220 = true := by
  decide +kernel
def t209219 : CertTree := (.conflictDup 0 3 4 6)
theorem t209219_ok : checkTreeNode 12 85 16 [1,12,8,3,15,6,4,0,9,5,2] [] [] t209219 = true := by
  decide +kernel
def t209218 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t209218_ok : checkTreeNode 12 85 16 [1,12,8,3,0,6,4,0,9,5,2] [15] [] t209218 = true := by
  decide +kernel
def t205011 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t205011_ok : checkTreeNode 12 85 15 [1,9,0,3,0,8,4,14,6,5,2] [] [] t205011 = true := by
  decide +kernel
def t205010 : CertTree := (.branch false t209226 [(2,t209227),(7,t209228)])
theorem t205010_ok : checkTreeNode 12 85 15 [1,9,0,3,14,8,4,0,6,5,2] [] [] t205010 = true := by
  dsimp only [t205010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209226_ok,t209227_ok,t209228_ok]
  decide +kernel
def t205009 : CertTree := (.branch false t209223 [(4,t209224),(7,t209225)])
theorem t205009_ok : checkTreeNode 12 85 15 [1,9,14,3,0,8,4,0,6,5,2] [] [] t205009 = true := by
  dsimp only [t205009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209223_ok,t209224_ok,t209225_ok]
  decide +kernel
def t205008 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t205008_ok : checkTreeNode 12 85 15 [1,9,0,3,0,8,4,0,6,5,2] [14] [] t205008 = true := by
  decide +kernel
def t205007 : CertTree := (.advance 3 5 t209222)
theorem t205007_ok : checkTreeNode 12 85 15 [1,8,0,3,12,10,4,0,6,5,2] [] [] t205007 = true := by
  dsimp only [t205007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209222_ok]
  decide +kernel
def t205006 : CertTree := (.advance 2 4 t209221)
theorem t205006_ok : checkTreeNode 12 85 15 [1,8,12,3,0,10,4,0,6,5,2] [] [] t205006 = true := by
  dsimp only [t205006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209221_ok]
  decide +kernel
def t205005 : CertTree := (.branch false t209218 [(4,t209219),(7,t209220)])
theorem t205005_ok : checkTreeNode 12 85 15 [1,12,8,3,0,6,4,0,9,5,2] [] [] t205005 = true := by
  dsimp only [t205005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209218_ok,t209219_ok,t209220_ok]
  decide +kernel
def t205004 : CertTree := (.conflictDup 4 7 7 9)
theorem t205004_ok : checkTreeNode 12 85 15 [1,10,0,3,6,12,4,14,8,5,2] [] [] t205004 = true := by
  decide +kernel
def t205003 : CertTree := (.conflictDup 0 3 3 7)
theorem t205003_ok : checkTreeNode 12 85 15 [1,10,14,3,6,12,4,0,8,5,2] [] [] t205003 = true := by
  decide +kernel
def t205002 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205002_ok : checkTreeNode 12 85 15 [1,10,0,3,6,12,4,0,8,5,2] [14] [] t205002 = true := by
  decide +kernel
def t194060 : CertTree := (.branch false t205008 [(2,t205009),(4,t205010),(7,t205011)])
theorem t194060_ok : checkTreeNode 12 85 14 [1,9,0,3,0,8,4,0,6,5,2] [] [] t194060 = true := by
  dsimp only [t194060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205008_ok,t205009_ok,t205010_ok,t205011_ok]
  decide +kernel
def t194059 : CertTree := (.advance 5 7 t205007)
theorem t194059_ok : checkTreeNode 12 85 14 [1,8,0,3,12,10,4,0,6,5,2] [] [] t194059 = true := by
  dsimp only [t194059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205007_ok]
  decide +kernel
def t194058 : CertTree := (.advance 5 7 t205006)
theorem t194058_ok : checkTreeNode 12 85 14 [1,8,12,3,0,10,4,0,6,5,2] [] [] t194058 = true := by
  dsimp only [t194058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205006_ok]
  decide +kernel
def t194057 : CertTree := (.conflictDup 0 3 8 11)
theorem t194057_ok : checkTreeNode 12 85 14 [1,8,11,3,12,0,4,6,13,5,2] [] [] t194057 = true := by
  decide +kernel
def t194056 : CertTree := (.conflictDup 0 4 5 8)
theorem t194056_ok : checkTreeNode 12 85 14 [1,8,11,3,12,13,4,6,0,5,2] [] [] t194056 = true := by
  decide +kernel
def t194055 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194055_ok : checkTreeNode 12 85 14 [1,8,11,3,12,0,4,6,0,5,2] [13] [] t194055 = true := by
  decide +kernel
def t194054 : CertTree := (.advance 8 10 t205005)
theorem t194054_ok : checkTreeNode 12 85 14 [1,12,8,3,0,6,4,0,9,5,2] [] [] t194054 = true := by
  dsimp only [t194054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205005_ok]
  decide +kernel
def t194053 : CertTree := (.conflictDup 0 4 7 9)
theorem t194053_ok : checkTreeNode 12 85 14 [1,8,12,3,0,6,4,13,11,5,2] [] [] t194053 = true := by
  decide +kernel
def t194052 : CertTree := (.conflictDup 3 5 8 10)
theorem t194052_ok : checkTreeNode 12 85 14 [1,8,12,3,13,6,4,0,11,5,2] [] [] t194052 = true := by
  decide +kernel
def t194051 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t194051_ok : checkTreeNode 12 85 14 [1,8,12,3,0,6,4,0,11,5,2] [13] [] t194051 = true := by
  decide +kernel
def t194050 : CertTree := (.conflictDup 4 6 8 11)
theorem t194050_ok : checkTreeNode 12 85 14 [1,8,0,3,13,6,4,11,12,5,2] [] [] t194050 = true := by
  decide +kernel
def t194049 : CertTree := (.conflictDup 1 3 5 8)
theorem t194049_ok : checkTreeNode 12 85 14 [1,8,13,3,0,6,4,11,12,5,2] [] [] t194049 = true := by
  decide +kernel
def t194048 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194048_ok : checkTreeNode 12 85 14 [1,8,0,3,0,6,4,11,12,5,2] [13] [] t194048 = true := by
  decide +kernel
def t194047 : CertTree := (.conflictDup 3 6 8 11)
theorem t194047_ok : checkTreeNode 12 85 14 [1,8,0,3,11,6,4,12,13,5,2] [] [] t194047 = true := by
  decide +kernel
def t194046 : CertTree := (.conflictDup 2 4 6 8)
theorem t194046_ok : checkTreeNode 12 85 14 [1,8,13,3,11,6,4,12,0,5,2] [] [] t194046 = true := by
  decide +kernel
def t194045 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194045_ok : checkTreeNode 12 85 14 [1,8,0,3,11,6,4,12,0,5,2] [13] [] t194045 = true := by
  decide +kernel
def t194044 : CertTree := (.branch false t205002 [(2,t205003),(7,t205004)])
theorem t194044_ok : checkTreeNode 12 85 14 [1,10,0,3,6,12,4,0,8,5,2] [] [] t194044 = true := by
  dsimp only [t194044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205002_ok,t205003_ok,t205004_ok]
  decide +kernel
def t172339 : CertTree := (.advance 8 11 t194060)
theorem t172339_ok : checkTreeNode 12 85 13 [1,9,0,3,0,8,4,0,6,5,2] [] [] t172339 = true := by
  dsimp only [t172339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194060_ok]
  decide +kernel
def t172338 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t172338_ok : checkTreeNode 12 85 13 [1,8,0,3,0,10,4,12,6,5,2] [] [] t172338 = true := by
  decide +kernel
def t172337 : CertTree := (.advance 8 11 t194059)
theorem t172337_ok : checkTreeNode 12 85 13 [1,8,0,3,12,10,4,0,6,5,2] [] [] t172337 = true := by
  dsimp only [t172337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194059_ok]
  decide +kernel
def t172336 : CertTree := (.advance 8 11 t194058)
theorem t172336_ok : checkTreeNode 12 85 13 [1,8,12,3,0,10,4,0,6,5,2] [] [] t172336 = true := by
  dsimp only [t172336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194058_ok]
  decide +kernel
def t172335 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t172335_ok : checkTreeNode 12 85 13 [1,8,0,3,0,10,4,0,6,5,2] [12] [] t172335 = true := by
  decide +kernel
def t172334 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t172334_ok : checkTreeNode 12 85 13 [1,8,0,3,0,11,4,6,12,5,2] [] [] t172334 = true := by
  decide +kernel
def t172333 : CertTree := (.conflictDup 3 5 5 7)
theorem t172333_ok : checkTreeNode 12 85 13 [1,8,0,3,12,11,4,6,0,5,2] [] [] t172333 = true := by
  decide +kernel
def t172332 : CertTree := (.conflictDup 0 3 5 8)
theorem t172332_ok : checkTreeNode 12 85 13 [1,8,12,3,0,11,4,6,0,5,2] [] [] t172332 = true := by
  decide +kernel
def t172331 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t172331_ok : checkTreeNode 12 85 13 [1,8,0,3,0,11,4,6,0,5,2] [12] [] t172331 = true := by
  decide +kernel
def t172330 : CertTree := (.conflictDup 1 3 8 11)
theorem t172330_ok : checkTreeNode 12 85 13 [1,8,11,3,0,0,4,6,12,5,2] [] [] t172330 = true := by
  decide +kernel
def t172329 : CertTree := (.conflictDup 1 4 5 8)
theorem t172329_ok : checkTreeNode 12 85 13 [1,8,11,3,0,12,4,6,0,5,2] [] [] t172329 = true := by
  decide +kernel
def t172328 : CertTree := (.branch false t194055 [(5,t194056),(8,t194057)])
theorem t172328_ok : checkTreeNode 12 85 13 [1,8,11,3,12,0,4,6,0,5,2] [] [] t172328 = true := by
  dsimp only [t172328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194055_ok,t194056_ok,t194057_ok]
  decide +kernel
def t172327 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t172327_ok : checkTreeNode 12 85 13 [1,8,11,3,0,0,4,6,0,5,2] [12] [] t172327 = true := by
  decide +kernel
def t172326 : CertTree := (.conflictDup 6 8 8 11)
theorem t172326_ok : checkTreeNode 12 85 13 [1,0,8,3,0,6,4,12,9,5,2] [] [] t172326 = true := by
  decide +kernel
def t172325 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t172325_ok : checkTreeNode 12 85 13 [1,0,8,3,12,6,4,0,9,5,2] [] [] t172325 = true := by
  decide +kernel
def t172324 : CertTree := (.advance 0 2 t194054)
theorem t172324_ok : checkTreeNode 12 85 13 [1,12,8,3,0,6,4,0,9,5,2] [] [] t172324 = true := by
  dsimp only [t172324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194054_ok]
  decide +kernel
def t172323 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t172323_ok : checkTreeNode 12 85 13 [1,0,8,3,0,6,4,0,9,5,2] [12] [] t172323 = true := by
  decide +kernel
def t172322 : CertTree := (.conflictDup 6 8 8 10)
theorem t172322_ok : checkTreeNode 12 85 13 [1,8,0,3,0,6,4,12,11,5,2] [] [] t172322 = true := by
  decide +kernel
def t172321 : CertTree := (.conflictDup 4 6 8 11)
theorem t172321_ok : checkTreeNode 12 85 13 [1,8,0,3,12,6,4,0,11,5,2] [] [] t172321 = true := by
  decide +kernel
def t172320 : CertTree := (.branch false t194051 [(4,t194052),(7,t194053)])
theorem t172320_ok : checkTreeNode 12 85 13 [1,8,12,3,0,6,4,0,11,5,2] [] [] t172320 = true := by
  dsimp only [t172320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194051_ok,t194052_ok,t194053_ok]
  decide +kernel
def t172319 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t172319_ok : checkTreeNode 12 85 13 [1,8,0,3,0,6,4,0,11,5,2] [12] [] t172319 = true := by
  decide +kernel
def t172318 : CertTree := (.branch false t194048 [(2,t194049),(4,t194050)])
theorem t172318_ok : checkTreeNode 12 85 13 [1,8,0,3,0,6,4,11,12,5,2] [] [] t172318 = true := by
  dsimp only [t172318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194048_ok,t194049_ok,t194050_ok]
  decide +kernel
def t172317 : CertTree := (.conflictDup 3 5 6 8)
theorem t172317_ok : checkTreeNode 12 85 13 [1,8,0,3,12,6,4,11,0,5,2] [] [] t172317 = true := by
  decide +kernel
def t172316 : CertTree := (.conflictDup 2 4 6 8)
theorem t172316_ok : checkTreeNode 12 85 13 [1,8,12,3,0,6,4,11,0,5,2] [] [] t172316 = true := by
  decide +kernel
def t172315 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t172315_ok : checkTreeNode 12 85 13 [1,8,0,3,0,6,4,11,0,5,2] [12] [] t172315 = true := by
  decide +kernel
def t172314 : CertTree := (.conflictDup 4 6 8 10)
theorem t172314_ok : checkTreeNode 12 85 13 [1,8,0,3,11,6,4,0,12,5,2] [] [] t172314 = true := by
  decide +kernel
def t172313 : CertTree := (.branch false t194045 [(2,t194046),(8,t194047)])
theorem t172313_ok : checkTreeNode 12 85 13 [1,8,0,3,11,6,4,12,0,5,2] [] [] t172313 = true := by
  dsimp only [t172313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194045_ok,t194046_ok,t194047_ok]
  decide +kernel
def t172312 : CertTree := (.conflictDup 0 3 4 7)
theorem t172312_ok : checkTreeNode 12 85 13 [1,8,12,3,11,6,4,0,0,5,2] [] [] t172312 = true := by
  decide +kernel
def t172311 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t172311_ok : checkTreeNode 12 85 13 [1,8,0,3,11,6,4,0,0,5,2] [12] [] t172311 = true := by
  decide +kernel
def t172310 : CertTree := (.conflictDup 1 3 8 11)
theorem t172310_ok : checkTreeNode 12 85 13 [1,8,11,3,0,6,4,0,12,5,2] [] [] t172310 = true := by
  decide +kernel
def t172309 : CertTree := (.conflictDup 1 4 5 8)
theorem t172309_ok : checkTreeNode 12 85 13 [1,8,11,3,0,6,4,12,0,5,2] [] [] t172309 = true := by
  decide +kernel
def t172308 : CertTree := (.conflictDup 1 4 4 7)
theorem t172308_ok : checkTreeNode 12 85 13 [1,8,11,3,12,6,4,0,0,5,2] [] [] t172308 = true := by
  decide +kernel
def t172307 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t172307_ok : checkTreeNode 12 85 13 [1,8,11,3,0,6,4,0,0,5,2] [12] [] t172307 = true := by
  decide +kernel
def t172306 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] [])
theorem t172306_ok : checkTreeNode 12 85 13 [1,10,0,3,6,0,4,12,8,5,2] [] [] t172306 = true := by
  decide +kernel
def t172305 : CertTree := (.advance 8 10 t194044)
theorem t172305_ok : checkTreeNode 12 85 13 [1,10,0,3,6,12,4,0,8,5,2] [] [] t172305 = true := by
  dsimp only [t172305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194044_ok]
  decide +kernel
def t172304 : CertTree := (.conflictDup 2 4 8 11)
theorem t172304_ok : checkTreeNode 12 85 13 [1,10,12,3,6,0,4,0,8,5,2] [] [] t172304 = true := by
  decide +kernel
def t172303 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172303_ok : checkTreeNode 12 85 13 [1,10,0,3,6,0,4,0,8,5,2] [12] [] t172303 = true := by
  decide +kernel
def t137766 : CertTree := (.advance 5 7 t172339)
theorem t137766_ok : checkTreeNode 12 85 12 [1,9,0,3,0,8,4,0,6,5,2] [] [] t137766 = true := by
  dsimp only [t137766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172339_ok]
  decide +kernel
def t137765 : CertTree := (.branch false t172335 [(2,t172336),(4,t172337),(7,t172338)])
theorem t137765_ok : checkTreeNode 12 85 12 [1,8,0,3,0,10,4,0,6,5,2] [] [] t137765 = true := by
  dsimp only [t137765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172335_ok,t172336_ok,t172337_ok,t172338_ok]
  decide +kernel
def t137764 : CertTree := (.dual 10003 [(357,p 0x9a231482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x1a314a),(357,p 0x294a)] [])
theorem t137764_ok : checkTreeNode 12 85 12 [1,8,0,3,0,0,4,6,11,5,2] [] [] t137764 = true := by
  decide +kernel
def t137763 : CertTree := (.branch false t172331 [(2,t172332),(4,t172333),(8,t172334)])
theorem t137763_ok : checkTreeNode 12 85 12 [1,8,0,3,0,11,4,6,0,5,2] [] [] t137763 = true := by
  dsimp only [t137763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172331_ok,t172332_ok,t172333_ok,t172334_ok]
  decide +kernel
def t137762 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t137762_ok : checkTreeNode 12 85 12 [1,8,0,3,11,0,4,6,0,5,2] [] [] t137762 = true := by
  decide +kernel
def t137761 : CertTree := (.branch false t172327 [(4,t172328),(5,t172329),(8,t172330)])
theorem t137761_ok : checkTreeNode 12 85 12 [1,8,11,3,0,0,4,6,0,5,2] [] [] t137761 = true := by
  dsimp only [t137761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172327_ok,t172328_ok,t172329_ok,t172330_ok]
  decide +kernel
def t137760 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137760_ok : checkTreeNode 12 85 12 [1,8,0,3,0,0,4,6,0,5,2] [11] [] t137760 = true := by
  decide +kernel
def t137759 : CertTree := (.conflictDup 6 8 8 11)
theorem t137759_ok : checkTreeNode 12 85 12 [1,0,9,3,0,6,4,11,8,5,2] [] [] t137759 = true := by
  decide +kernel
def t137758 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t137758_ok : checkTreeNode 12 85 12 [1,0,9,3,11,6,4,0,8,5,2] [] [] t137758 = true := by
  decide +kernel
def t137757 : CertTree := (.conflictDup 0 2 2 4)
theorem t137757_ok : checkTreeNode 12 85 12 [1,11,9,3,0,6,4,0,8,5,2] [] [] t137757 = true := by
  decide +kernel
def t137756 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t137756_ok : checkTreeNode 12 85 12 [1,0,9,3,0,6,4,0,8,5,2] [11] [] t137756 = true := by
  decide +kernel
def t137755 : CertTree := (.branch false t172323 [(1,t172324),(4,t172325),(7,t172326)])
theorem t137755_ok : checkTreeNode 12 85 12 [1,0,8,3,0,6,4,0,9,5,2] [] [] t137755 = true := by
  dsimp only [t137755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172323_ok,t172324_ok,t172325_ok,t172326_ok]
  decide +kernel
def t137754 : CertTree := (.branch false t172319 [(2,t172320),(4,t172321),(7,t172322)])
theorem t137754_ok : checkTreeNode 12 85 12 [1,8,0,3,0,6,4,0,11,5,2] [] [] t137754 = true := by
  dsimp only [t137754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172319_ok,t172320_ok,t172321_ok,t172322_ok]
  decide +kernel
def t137753 : CertTree := (.branch false t172315 [(2,t172316),(4,t172317),(8,t172318)])
theorem t137753_ok : checkTreeNode 12 85 12 [1,8,0,3,0,6,4,11,0,5,2] [] [] t137753 = true := by
  dsimp only [t137753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172315_ok,t172316_ok,t172317_ok,t172318_ok]
  decide +kernel
def t137752 : CertTree := (.branch false t172311 [(2,t172312),(7,t172313),(8,t172314)])
theorem t137752_ok : checkTreeNode 12 85 12 [1,8,0,3,11,6,4,0,0,5,2] [] [] t137752 = true := by
  dsimp only [t137752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172311_ok,t172312_ok,t172313_ok,t172314_ok]
  decide +kernel
def t137751 : CertTree := (.branch false t172307 [(4,t172308),(7,t172309),(8,t172310)])
theorem t137751_ok : checkTreeNode 12 85 12 [1,8,11,3,0,6,4,0,0,5,2] [] [] t137751 = true := by
  dsimp only [t137751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172307_ok,t172308_ok,t172309_ok,t172310_ok]
  decide +kernel
def t137750 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137750_ok : checkTreeNode 12 85 12 [1,8,0,3,0,6,4,0,0,5,2] [11] [] t137750 = true := by
  decide +kernel
def t137749 : CertTree := (.branch false t172303 [(2,t172304),(5,t172305),(7,t172306)])
theorem t137749_ok : checkTreeNode 12 85 12 [1,10,0,3,6,0,4,0,8,5,2] [] [] t137749 = true := by
  dsimp only [t137749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172303_ok,t172304_ok,t172305_ok,t172306_ok]
  decide +kernel
def t137748 : CertTree := (.conflictDup 6 8 8 11)
theorem t137748_ok : checkTreeNode 12 85 12 [1,0,6,3,0,10,4,11,8,5,2] [] [] t137748 = true := by
  decide +kernel
def t137747 : CertTree := (.conflictDup 3 5 5 7)
theorem t137747_ok : checkTreeNode 12 85 12 [1,0,6,3,11,10,4,0,8,5,2] [] [] t137747 = true := by
  decide +kernel
def t137746 : CertTree := (.dual 2 [(1,p 0x112107162948)] [])
theorem t137746_ok : checkTreeNode 12 85 12 [1,11,6,3,0,10,4,0,8,5,2] [] [] t137746 = true := by
  decide +kernel
def t137745 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t137745_ok : checkTreeNode 12 85 12 [1,0,6,3,0,10,4,0,8,5,2] [11] [] t137745 = true := by
  decide +kernel
def t137744 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t137744_ok : checkTreeNode 12 85 12 [1,0,6,3,0,10,4,8,11,5,2] [] [] t137744 = true := by
  decide +kernel
def t137743 : CertTree := (.conflictDup 3 5 5 7)
theorem t137743_ok : checkTreeNode 12 85 12 [1,0,6,3,11,10,4,8,0,5,2] [] [] t137743 = true := by
  decide +kernel
def t137742 : CertTree := (.conflictDup 0 2 6 8)
theorem t137742_ok : checkTreeNode 12 85 12 [1,11,6,3,0,10,4,8,0,5,2] [] [] t137742 = true := by
  decide +kernel
def t137741 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t137741_ok : checkTreeNode 12 85 12 [1,0,6,3,0,10,4,8,0,5,2] [11] [] t137741 = true := by
  decide +kernel
def t137740 : CertTree := (.conflictDup 6 8 8 10)
theorem t137740_ok : checkTreeNode 12 85 12 [1,0,6,3,0,8,4,11,10,5,2] [] [] t137740 = true := by
  decide +kernel
def t137739 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t137739_ok : checkTreeNode 12 85 12 [1,0,6,3,11,8,4,0,10,5,2] [] [] t137739 = true := by
  decide +kernel
def t137738 : CertTree := (.conflictDup 1 3 8 11)
theorem t137738_ok : checkTreeNode 12 85 12 [1,11,6,3,0,8,4,0,10,5,2] [] [] t137738 = true := by
  decide +kernel
def t137737 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t137737_ok : checkTreeNode 12 85 12 [1,0,6,3,0,8,4,0,10,5,2] [11] [] t137737 = true := by
  decide +kernel
def t137736 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t137736_ok : checkTreeNode 12 85 12 [1,0,6,3,0,8,4,10,11,5,2] [] [] t137736 = true := by
  decide +kernel
def t137735 : CertTree := (.conflictDup 3 5 6 8)
theorem t137735_ok : checkTreeNode 12 85 12 [1,0,6,3,11,8,4,10,0,5,2] [] [] t137735 = true := by
  decide +kernel
def t137734 : CertTree := (.conflictDup 0 2 5 7)
theorem t137734_ok : checkTreeNode 12 85 12 [1,11,6,3,0,8,4,10,0,5,2] [] [] t137734 = true := by
  decide +kernel
def t137733 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t137733_ok : checkTreeNode 12 85 12 [1,0,6,3,0,8,4,10,0,5,2] [11] [] t137733 = true := by
  decide +kernel
def t99216 : CertTree := (.advance 8 10 t137766)
theorem t99216_ok : checkTreeNode 12 85 11 [1,9,0,3,0,8,4,0,6,5,2] [] [] t99216 = true := by
  dsimp only [t99216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137766_ok]
  decide +kernel
def t99215 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t99215_ok : checkTreeNode 12 85 11 [1,8,0,3,0,0,4,10,6,5,2] [] [] t99215 = true := by
  decide +kernel
def t99214 : CertTree := (.advance 8 10 t137765)
theorem t99214_ok : checkTreeNode 12 85 11 [1,8,0,3,0,10,4,0,6,5,2] [] [] t99214 = true := by
  dsimp only [t99214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137765_ok]
  decide +kernel
def t99213 : CertTree := (.conflictDup 3 5 8 11)
theorem t99213_ok : checkTreeNode 12 85 11 [1,8,0,3,10,0,4,0,6,5,2] [] [] t99213 = true := by
  decide +kernel
def t99212 : CertTree := (.conflictDup 2 4 8 11)
theorem t99212_ok : checkTreeNode 12 85 11 [1,8,10,3,0,0,4,0,6,5,2] [] [] t99212 = true := by
  decide +kernel
def t99211 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t99211_ok : checkTreeNode 12 85 11 [1,8,0,3,0,0,4,0,6,5,2] [10] [] t99211 = true := by
  decide +kernel
def t99210 : CertTree := (.branch false t137760 [(2,t137761),(4,t137762),(5,t137763),(8,t137764)])
theorem t99210_ok : checkTreeNode 12 85 11 [1,8,0,3,0,0,4,6,0,5,2] [] [] t99210 = true := by
  dsimp only [t99210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137760_ok,t137761_ok,t137762_ok,t137763_ok,t137764_ok]
  decide +kernel
def t99209 : CertTree := (.branch false t137756 [(1,t137757),(4,t137758),(7,t137759)])
theorem t99209_ok : checkTreeNode 12 85 11 [1,0,9,3,0,6,4,0,8,5,2] [] [] t99209 = true := by
  dsimp only [t99209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137756_ok,t137757_ok,t137758_ok,t137759_ok]
  decide +kernel
def t99208 : CertTree := (.advance 2 4 t137755)
theorem t99208_ok : checkTreeNode 12 85 11 [1,0,8,3,0,6,4,0,9,5,2] [] [] t99208 = true := by
  dsimp only [t99208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137755_ok]
  decide +kernel
def t99207 : CertTree := (.branch false t137750 [(2,t137751),(4,t137752),(7,t137753),(8,t137754)])
theorem t99207_ok : checkTreeNode 12 85 11 [1,8,0,3,0,6,4,0,0,5,2] [] [] t99207 = true := by
  dsimp only [t99207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137750_ok,t137751_ok,t137752_ok,t137753_ok,t137754_ok]
  decide +kernel
def t99206 : CertTree := (.dual 9998 [(222,p 0x99062873106962882),(111,p 0x88e62873105922082),(889,p 0x88e62863105922082),(111,p 0x78e62863105922082),(389,p 0x1cc60a1082),(334,p 0x18c60a1082)] [])
theorem t99206_ok : checkTreeNode 12 85 11 [1,0,0,3,6,0,4,10,8,5,2] [] [] t99206 = true := by
  decide +kernel
def t99205 : CertTree := (.dual 2 [(1,p 0x44841c48a1082)] [])
theorem t99205_ok : checkTreeNode 12 85 11 [1,0,0,3,6,10,4,0,8,5,2] [] [] t99205 = true := by
  decide +kernel
def t99204 : CertTree := (.conflictDup 2 4 8 10)
theorem t99204_ok : checkTreeNode 12 85 11 [1,0,10,3,6,0,4,0,8,5,2] [] [] t99204 = true := by
  decide +kernel
def t99203 : CertTree := (.advance 0 2 t137749)
theorem t99203_ok : checkTreeNode 12 85 11 [1,10,0,3,6,0,4,0,8,5,2] [] [] t99203 = true := by
  dsimp only [t99203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137749_ok]
  decide +kernel
def t99202 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t99202_ok : checkTreeNode 12 85 11 [1,0,0,3,6,0,4,0,8,5,2] [10] [] t99202 = true := by
  decide +kernel
def t99201 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t99201_ok : checkTreeNode 12 85 11 [1,0,6,3,0,0,4,10,8,5,2] [] [] t99201 = true := by
  decide +kernel
def t99200 : CertTree := (.branch false t137745 [(1,t137746),(4,t137747),(7,t137748)])
theorem t99200_ok : checkTreeNode 12 85 11 [1,0,6,3,0,10,4,0,8,5,2] [] [] t99200 = true := by
  dsimp only [t99200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137745_ok,t137746_ok,t137747_ok,t137748_ok]
  decide +kernel
def t99199 : CertTree := (.conflictDup 3 5 8 10)
theorem t99199_ok : checkTreeNode 12 85 11 [1,0,6,3,10,0,4,0,8,5,2] [] [] t99199 = true := by
  decide +kernel
def t99198 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t99198_ok : checkTreeNode 12 85 11 [1,10,6,3,0,0,4,0,8,5,2] [] [] t99198 = true := by
  decide +kernel
def t99197 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t99197_ok : checkTreeNode 12 85 11 [1,0,6,3,0,0,4,0,8,5,2] [10] [] t99197 = true := by
  decide +kernel
def t99196 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t99196_ok : checkTreeNode 12 85 11 [1,0,6,3,0,0,4,8,10,5,2] [] [] t99196 = true := by
  decide +kernel
def t99195 : CertTree := (.branch false t137741 [(1,t137742),(4,t137743),(8,t137744)])
theorem t99195_ok : checkTreeNode 12 85 11 [1,0,6,3,0,10,4,8,0,5,2] [] [] t99195 = true := by
  dsimp only [t99195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137741_ok,t137742_ok,t137743_ok,t137744_ok]
  decide +kernel
def t99194 : CertTree := (.dual 10002 [(818,p 0x5cb4a05a4e44831439881cc3162882),(91,p 0x172d281693911cc5162882),(455,p 0xb92940f18c5122082)] [])
theorem t99194_ok : checkTreeNode 12 85 11 [1,0,6,3,10,0,4,8,0,5,2] [] [] t99194 = true := by
  decide +kernel
def t99193 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t99193_ok : checkTreeNode 12 85 11 [1,10,6,3,0,0,4,8,0,5,2] [] [] t99193 = true := by
  decide +kernel
def t99192 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t99192_ok : checkTreeNode 12 85 11 [1,0,6,3,0,0,4,8,0,5,2] [10] [] t99192 = true := by
  decide +kernel
def t99191 : CertTree := (.branch false t137737 [(1,t137738),(4,t137739),(7,t137740)])
theorem t99191_ok : checkTreeNode 12 85 11 [1,0,6,3,0,8,4,0,10,5,2] [] [] t99191 = true := by
  dsimp only [t99191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137737_ok,t137738_ok,t137739_ok,t137740_ok]
  decide +kernel
def t99190 : CertTree := (.branch false t137733 [(1,t137734),(4,t137735),(8,t137736)])
theorem t99190_ok : checkTreeNode 12 85 11 [1,0,6,3,0,8,4,10,0,5,2] [] [] t99190 = true := by
  dsimp only [t99190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137733_ok,t137734_ok,t137735_ok,t137736_ok]
  decide +kernel
def t99189 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t99189_ok : checkTreeNode 12 85 11 [1,0,6,3,10,8,4,0,0,5,2] [] [] t99189 = true := by
  decide +kernel
def t99188 : CertTree := (.dual 2 [(1,p 0x5512107162948)] [])
theorem t99188_ok : checkTreeNode 12 85 11 [1,10,6,3,0,8,4,0,0,5,2] [] [] t99188 = true := by
  decide +kernel
def t99187 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t99187_ok : checkTreeNode 12 85 11 [1,0,6,3,0,8,4,0,0,5,2] [10] [] t99187 = true := by
  decide +kernel
def t61279 : CertTree := (.conflictDup 6 8 8 11)
theorem t61279_ok : checkTreeNode 12 85 10 [1,0,0,3,0,8,4,9,6,5,2] [] [] t61279 = true := by
  decide +kernel
def t61278 : CertTree := (.conflictDup 3 5 5 7)
theorem t61278_ok : checkTreeNode 12 85 10 [1,0,0,3,9,8,4,0,6,5,2] [] [] t61278 = true := by
  decide +kernel
def t61277 : CertTree := (.conflictDup 2 4 5 7)
theorem t61277_ok : checkTreeNode 12 85 10 [1,0,9,3,0,8,4,0,6,5,2] [] [] t61277 = true := by
  decide +kernel
def t61276 : CertTree := (.advance 0 2 t99216)
theorem t61276_ok : checkTreeNode 12 85 10 [1,9,0,3,0,8,4,0,6,5,2] [] [] t61276 = true := by
  dsimp only [t61276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99216_ok]
  decide +kernel
def t61275 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t61275_ok : checkTreeNode 12 85 10 [1,0,0,3,0,8,4,0,6,5,2] [9] [] t61275 = true := by
  decide +kernel
def t61274 : CertTree := (.branch false t99211 [(2,t99212),(4,t99213),(5,t99214),(7,t99215)])
theorem t61274_ok : checkTreeNode 12 85 10 [1,8,0,3,0,0,4,0,6,5,2] [] [] t61274 = true := by
  dsimp only [t61274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99211_ok,t99212_ok,t99213_ok,t99214_ok,t99215_ok]
  decide +kernel
def t61273 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t61273_ok : checkTreeNode 12 85 10 [1,0,8,3,0,0,4,6,9,5,2] [] [] t61273 = true := by
  decide +kernel
def t61272 : CertTree := (.dual 9998 [(571,p 0x5cb4a05a4e2d262241481ca3162882),(286,p 0x5cb4a05a4e292622394818a3122082),(1857,p 0xa1082)] [])
theorem t61272_ok : checkTreeNode 12 85 10 [1,0,8,3,0,9,4,6,0,5,2] [] [] t61272 = true := by
  decide +kernel
def t61271 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t61271_ok : checkTreeNode 12 85 10 [1,0,8,3,9,0,4,6,0,5,2] [] [] t61271 = true := by
  decide +kernel
def t61270 : CertTree := (.conflictDup 0 2 6 8)
theorem t61270_ok : checkTreeNode 12 85 10 [1,9,8,3,0,0,4,6,0,5,2] [] [] t61270 = true := by
  decide +kernel
def t61269 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t61269_ok : checkTreeNode 12 85 10 [1,0,8,3,0,0,4,6,0,5,2] [9] [] t61269 = true := by
  decide +kernel
def t61268 : CertTree := (.advance 6 8 t99210)
theorem t61268_ok : checkTreeNode 12 85 10 [1,8,0,3,0,0,4,6,0,5,2] [] [] t61268 = true := by
  dsimp only [t61268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99210_ok]
  decide +kernel
def t61267 : CertTree := (.conflictDup 6 8 8 10)
theorem t61267_ok : checkTreeNode 12 85 10 [1,0,0,3,0,6,4,9,8,5,2] [] [] t61267 = true := by
  decide +kernel
def t61266 : CertTree := (.conflictDup 4 6 8 11)
theorem t61266_ok : checkTreeNode 12 85 10 [1,0,0,3,9,6,4,0,8,5,2] [] [] t61266 = true := by
  decide +kernel
def t61265 : CertTree := (.advance 5 7 t99209)
theorem t61265_ok : checkTreeNode 12 85 10 [1,0,9,3,0,6,4,0,8,5,2] [] [] t61265 = true := by
  dsimp only [t61265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99209_ok]
  decide +kernel
def t61264 : CertTree := (.conflictDup 0 2 5 7)
theorem t61264_ok : checkTreeNode 12 85 10 [1,9,0,3,0,6,4,0,8,5,2] [] [] t61264 = true := by
  decide +kernel
def t61263 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t61263_ok : checkTreeNode 12 85 10 [1,0,0,3,0,6,4,0,8,5,2] [9] [] t61263 = true := by
  decide +kernel
def t61262 : CertTree := (.advance 5 7 t99208)
theorem t61262_ok : checkTreeNode 12 85 10 [1,0,8,3,0,6,4,0,9,5,2] [] [] t61262 = true := by
  dsimp only [t61262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99208_ok]
  decide +kernel
def t61261 : CertTree := (.dual 9998 [(571,p 0x5cb4a05a4e2d262241481ca3162882),(286,p 0x5cb4a05a4e292622394818a3122082),(1857,p 0xa1082)] [])
theorem t61261_ok : checkTreeNode 12 85 10 [1,0,8,3,0,6,4,9,0,5,2] [] [] t61261 = true := by
  decide +kernel
def t61260 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t61260_ok : checkTreeNode 12 85 10 [1,0,8,3,9,6,4,0,0,5,2] [] [] t61260 = true := by
  decide +kernel
def t61259 : CertTree := (.conflictDup 0 2 5 7)
theorem t61259_ok : checkTreeNode 12 85 10 [1,9,8,3,0,6,4,0,0,5,2] [] [] t61259 = true := by
  decide +kernel
def t61258 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t61258_ok : checkTreeNode 12 85 10 [1,0,8,3,0,6,4,0,0,5,2] [9] [] t61258 = true := by
  decide +kernel
def t61257 : CertTree := (.advance 5 7 t99207)
theorem t61257_ok : checkTreeNode 12 85 10 [1,8,0,3,0,6,4,0,0,5,2] [] [] t61257 = true := by
  dsimp only [t61257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99207_ok]
  decide +kernel
def t61256 : CertTree := (.branch false t99202 [(1,t99203),(2,t99204),(5,t99205),(7,t99206)])
theorem t61256_ok : checkTreeNode 12 85 10 [1,0,0,3,6,0,4,0,8,5,2] [] [] t61256 = true := by
  dsimp only [t61256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99202_ok,t99203_ok,t99204_ok,t99205_ok,t99206_ok]
  decide +kernel
def t61255 : CertTree := (.branch false t99197 [(1,t99198),(4,t99199),(5,t99200),(7,t99201)])
theorem t61255_ok : checkTreeNode 12 85 10 [1,0,6,3,0,0,4,0,8,5,2] [] [] t61255 = true := by
  dsimp only [t61255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99197_ok,t99198_ok,t99199_ok,t99200_ok,t99201_ok]
  decide +kernel
def t61254 : CertTree := (.branch false t99192 [(1,t99193),(4,t99194),(5,t99195),(8,t99196)])
theorem t61254_ok : checkTreeNode 12 85 10 [1,0,6,3,0,0,4,8,0,5,2] [] [] t61254 = true := by
  dsimp only [t61254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99192_ok,t99193_ok,t99194_ok,t99195_ok,t99196_ok]
  decide +kernel
def t61253 : CertTree := (.branch false t99187 [(1,t99188),(4,t99189),(7,t99190),(8,t99191)])
theorem t61253_ok : checkTreeNode 12 85 10 [1,0,6,3,0,8,4,0,0,5,2] [] [] t61253 = true := by
  dsimp only [t61253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99187_ok,t99188_ok,t99189_ok,t99190_ok,t99191_ok]
  decide +kernel
def t32531 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t32531_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,4,8,6,5,2] [] [] t32531 = true := by
  decide +kernel
def t32530 : CertTree := (.branch false t61275 [(1,t61276),(2,t61277),(4,t61278),(7,t61279)])
theorem t32530_ok : checkTreeNode 12 85 9 [1,0,0,3,0,8,4,0,6,5,2] [] [] t32530 = true := by
  dsimp only [t32530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61275_ok,t61276_ok,t61277_ok,t61278_ok,t61279_ok]
  decide +kernel
def t32529 : CertTree := (.conflictDup 3 5 8 10)
theorem t32529_ok : checkTreeNode 12 85 9 [1,0,0,3,8,0,4,0,6,5,2] [] [] t32529 = true := by
  decide +kernel
def t32528 : CertTree := (.conflictDup 2 4 8 10)
theorem t32528_ok : checkTreeNode 12 85 9 [1,0,8,3,0,0,4,0,6,5,2] [] [] t32528 = true := by
  decide +kernel
def t32527 : CertTree := (.advance 0 2 t61274)
theorem t32527_ok : checkTreeNode 12 85 9 [1,8,0,3,0,0,4,0,6,5,2] [] [] t32527 = true := by
  dsimp only [t32527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61274_ok]
  decide +kernel
def t32526 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t32526_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,4,0,6,5,2] [8] [] t32526 = true := by
  decide +kernel
def t32525 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t32525_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,4,6,8,5,2] [] [] t32525 = true := by
  decide +kernel
def t32524 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906922082),(417,p 0x529438a1082),(1667,p 0x38a1082)] [])
theorem t32524_ok : checkTreeNode 12 85 9 [1,0,0,3,0,8,4,6,0,5,2] [] [] t32524 = true := by
  decide +kernel
def t32523 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t32523_ok : checkTreeNode 12 85 9 [1,0,0,3,8,0,4,6,0,5,2] [] [] t32523 = true := by
  decide +kernel
def t32522 : CertTree := (.branch false t61269 [(1,t61270),(4,t61271),(5,t61272),(8,t61273)])
theorem t32522_ok : checkTreeNode 12 85 9 [1,0,8,3,0,0,4,6,0,5,2] [] [] t32522 = true := by
  dsimp only [t32522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61269_ok,t61270_ok,t61271_ok,t61272_ok,t61273_ok]
  decide +kernel
def t32521 : CertTree := (.advance 0 2 t61268)
theorem t32521_ok : checkTreeNode 12 85 9 [1,8,0,3,0,0,4,6,0,5,2] [] [] t32521 = true := by
  dsimp only [t32521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61268_ok]
  decide +kernel
def t32520 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t32520_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,4,6,0,5,2] [8] [] t32520 = true := by
  decide +kernel
def t32519 : CertTree := (.branch false t61263 [(1,t61264),(2,t61265),(4,t61266),(7,t61267)])
theorem t32519_ok : checkTreeNode 12 85 9 [1,0,0,3,0,6,4,0,8,5,2] [] [] t32519 = true := by
  dsimp only [t32519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61263_ok,t61264_ok,t61265_ok,t61266_ok,t61267_ok]
  decide +kernel
def t32518 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906922082),(417,p 0x529438a1082),(1667,p 0x38a1082)] [])
theorem t32518_ok : checkTreeNode 12 85 9 [1,0,0,3,0,6,4,8,0,5,2] [] [] t32518 = true := by
  decide +kernel
def t32517 : CertTree := (.dual 9998 [(333,p 0xbae5a0e2d0610828841079a3082),(1223,p 0x2e890838841848e1882),(777,p 0x1744841c38a1082),(111,p 0x21080a1082)] [])
theorem t32517_ok : checkTreeNode 12 85 9 [1,0,0,3,8,6,4,0,0,5,2] [] [] t32517 = true := by
  decide +kernel
def t32516 : CertTree := (.branch false t61258 [(1,t61259),(4,t61260),(7,t61261),(8,t61262)])
theorem t32516_ok : checkTreeNode 12 85 9 [1,0,8,3,0,6,4,0,0,5,2] [] [] t32516 = true := by
  dsimp only [t32516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61258_ok,t61259_ok,t61260_ok,t61261_ok,t61262_ok]
  decide +kernel
def t32515 : CertTree := (.advance 0 2 t61257)
theorem t32515_ok : checkTreeNode 12 85 9 [1,8,0,3,0,6,4,0,0,5,2] [] [] t32515 = true := by
  dsimp only [t32515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61257_ok]
  decide +kernel
def t32514 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t32514_ok : checkTreeNode 12 85 9 [1,0,0,3,0,6,4,0,0,5,2] [8] [] t32514 = true := by
  decide +kernel
def t32513 : CertTree := (.advance 3 5 t61256)
theorem t32513_ok : checkTreeNode 12 85 9 [1,0,0,3,6,0,4,0,8,5,2] [] [] t32513 = true := by
  dsimp only [t32513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61256_ok]
  decide +kernel
def t32512 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t32512_ok : checkTreeNode 12 85 9 [1,0,0,3,6,0,4,8,0,5,2] [] [] t32512 = true := by
  decide +kernel
def t32511 : CertTree := (.dual 9998 [(333,p 0xbae5a0e2d0610828841079a3082),(1223,p 0x2e890838841848e1882),(777,p 0x1744841c38a1082),(111,p 0x21080a1082)] [])
theorem t32511_ok : checkTreeNode 12 85 9 [1,0,0,3,6,8,4,0,0,5,2] [] [] t32511 = true := by
  decide +kernel
def t32510 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t32510_ok : checkTreeNode 12 85 9 [1,0,8,3,6,0,4,0,0,5,2] [] [] t32510 = true := by
  decide +kernel
def t32509 : CertTree := (.conflictDup 0 2 3 5)
theorem t32509_ok : checkTreeNode 12 85 9 [1,8,0,3,6,0,4,0,0,5,2] [] [] t32509 = true := by
  decide +kernel
def t32508 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t32508_ok : checkTreeNode 12 85 9 [1,0,0,3,6,0,4,0,0,5,2] [8] [] t32508 = true := by
  decide +kernel
def t32507 : CertTree := (.advance 2 4 t61255)
theorem t32507_ok : checkTreeNode 12 85 9 [1,0,6,3,0,0,4,0,8,5,2] [] [] t32507 = true := by
  dsimp only [t32507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61255_ok]
  decide +kernel
def t32506 : CertTree := (.advance 2 4 t61254)
theorem t32506_ok : checkTreeNode 12 85 9 [1,0,6,3,0,0,4,8,0,5,2] [] [] t32506 = true := by
  dsimp only [t32506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61254_ok]
  decide +kernel
def t32505 : CertTree := (.advance 2 4 t61253)
theorem t32505_ok : checkTreeNode 12 85 9 [1,0,6,3,0,8,4,0,0,5,2] [] [] t32505 = true := by
  dsimp only [t32505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61253_ok]
  decide +kernel
def t32504 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t32504_ok : checkTreeNode 12 85 9 [1,0,6,3,8,0,4,0,0,5,2] [] [] t32504 = true := by
  decide +kernel
def t32503 : CertTree := (.conflictDup 0 2 2 4)
theorem t32503_ok : checkTreeNode 12 85 9 [1,8,6,3,0,0,4,0,0,5,2] [] [] t32503 = true := by
  decide +kernel
def t32502 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t32502_ok : checkTreeNode 12 85 9 [1,0,6,3,0,0,4,0,0,5,2] [8] [] t32502 = true := by
  decide +kernel
def t16307 : CertTree := (.branch false t32526 [(1,t32527),(2,t32528),(4,t32529),(5,t32530),(7,t32531)])
theorem t16307_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,4,0,6,5,2] [] [] t16307 = true := by
  dsimp only [t16307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32526_ok,t32527_ok,t32528_ok,t32529_ok,t32530_ok,t32531_ok]
  decide +kernel
def t16306 : CertTree := (.branch false t32520 [(1,t32521),(2,t32522),(4,t32523),(5,t32524),(8,t32525)])
theorem t16306_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,4,6,0,5,2] [] [] t16306 = true := by
  dsimp only [t16306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32520_ok,t32521_ok,t32522_ok,t32523_ok,t32524_ok,t32525_ok]
  decide +kernel
def t16305 : CertTree := (.branch false t32514 [(1,t32515),(2,t32516),(4,t32517),(7,t32518),(8,t32519)])
theorem t16305_ok : checkTreeNode 12 85 8 [1,0,0,3,0,6,4,0,0,5,2] [] [] t16305 = true := by
  dsimp only [t16305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32514_ok,t32515_ok,t32516_ok,t32517_ok,t32518_ok,t32519_ok]
  decide +kernel
def t16304 : CertTree := (.branch false t32508 [(1,t32509),(2,t32510),(5,t32511),(7,t32512),(8,t32513)])
theorem t16304_ok : checkTreeNode 12 85 8 [1,0,0,3,6,0,4,0,0,5,2] [] [] t16304 = true := by
  dsimp only [t16304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32508_ok,t32509_ok,t32510_ok,t32511_ok,t32512_ok,t32513_ok]
  decide +kernel
def t16303 : CertTree := (.branch false t32502 [(1,t32503),(4,t32504),(5,t32505),(7,t32506),(8,t32507)])
theorem t16303_ok : checkTreeNode 12 85 8 [1,0,6,3,0,0,4,0,0,5,2] [] [] t16303 = true := by
  dsimp only [t16303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32502_ok,t32503_ok,t32504_ok,t32505_ok,t32506_ok,t32507_ok]
  decide +kernel
def t7539 : CertTree := (.advance 9 11 t16307)
theorem t7539_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,4,0,6,5,2] [] [] t7539 = true := by
  dsimp only [t7539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16307_ok]
  decide +kernel
def t7538 : CertTree := (.advance 9 11 t16306)
theorem t7538_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,4,6,0,5,2] [] [] t7538 = true := by
  dsimp only [t7538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16306_ok]
  decide +kernel
def t7537 : CertTree := (.advance 9 11 t16305)
theorem t7537_ok : checkTreeNode 12 85 7 [1,0,0,3,0,6,4,0,0,5,2] [] [] t7537 = true := by
  dsimp only [t7537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16305_ok]
  decide +kernel
def t7536 : CertTree := (.advance 9 11 t16304)
theorem t7536_ok : checkTreeNode 12 85 7 [1,0,0,3,6,0,4,0,0,5,2] [] [] t7536 = true := by
  dsimp only [t7536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16304_ok]
  decide +kernel
def t7535 : CertTree := (.advance 9 11 t16303)
theorem t7535_ok : checkTreeNode 12 85 7 [1,0,6,3,0,0,4,0,0,5,2] [] [] t7535 = true := by
  dsimp only [t7535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16303_ok]
  decide +kernel
def t7534 : CertTree := (.conflictDup 0 2 9 11)
theorem t7534_ok : checkTreeNode 12 85 7 [1,6,0,3,0,0,4,0,0,5,2] [] [] t7534 = true := by
  decide +kernel
def t7533 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t7533_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,4,0,0,5,2] [6] [] t7533 = true := by
  decide +kernel
def t2929 : CertTree := (.dual 48 [(2,p 0xbae5a505d34472906962882),(1,p 0xbae5a504d13c62905922082),(2,p 0xbae5a504513c62904922082),(3,p 0x2e5a5244f34529038e1882),(1,p 0x5a943cd14a50a1082)] [])
theorem t2929_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,4,0,0,2] [5] [] t2929 = true := by
  decide +kernel
def t2928 : CertTree := (.branch false t7533 [(1,t7534),(2,t7535),(4,t7536),(5,t7537),(7,t7538),(8,t7539)])
theorem t2928_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,4,0,0,5,2] [] [] t2928 = true := by
  dsimp only [t2928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7533_ok,t7534_ok,t7535_ok,t7536_ok,t7537_ok,t7538_ok,t7539_ok]
  decide +kernel
end Pure12L85
