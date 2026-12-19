import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228742 : CertTree := (.conflictDup 2 5 7 10)
theorem t228742_ok : checkTreeNode 11 72 17 [1,3,9,11,10,5,2,16,8,6] [] [] t228742 = true := by
  decide +kernel
def t228741 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t228741_ok : checkTreeNode 11 72 17 [1,3,9,11,10,5,2,0,8,6] [16] [] t228741 = true := by
  decide +kernel
def t228740 : CertTree := (.conflictDup 2 5 7 10)
theorem t228740_ok : checkTreeNode 11 72 17 [1,3,9,11,10,5,2,16,6,8] [] [] t228740 = true := by
  decide +kernel
def t228739 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228739_ok : checkTreeNode 11 72 17 [1,3,9,11,10,5,2,0,6,8] [16] [] t228739 = true := by
  decide +kernel
def t226287 : CertTree := (.branch false t228741 [(7,t228742)])
theorem t226287_ok : checkTreeNode 11 72 16 [1,3,9,11,10,5,2,0,8,6] [] [] t226287 = true := by
  dsimp only [t226287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228741_ok,t228742_ok]
  decide +kernel
def t226286 : CertTree := (.conflictDup 0 4 7 9)
theorem t226286_ok : checkTreeNode 11 72 16 [1,3,9,10,11,5,2,15,8,6] [] [] t226286 = true := by
  decide +kernel
def t226285 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226285_ok : checkTreeNode 11 72 16 [1,3,9,10,11,5,2,0,8,6] [15] [] t226285 = true := by
  decide +kernel
def t226284 : CertTree := (.branch false t228739 [(7,t228740)])
theorem t226284_ok : checkTreeNode 11 72 16 [1,3,9,11,10,5,2,0,6,8] [] [] t226284 = true := by
  dsimp only [t226284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228739_ok,t228740_ok]
  decide +kernel
def t226283 : CertTree := (.conflictDup 3 5 7 9)
theorem t226283_ok : checkTreeNode 11 72 16 [1,3,9,10,11,5,2,15,6,8] [] [] t226283 = true := by
  decide +kernel
def t226282 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226282_ok : checkTreeNode 11 72 16 [1,3,9,10,11,5,2,0,6,8] [15] [] t226282 = true := by
  decide +kernel
def t221374 : CertTree := (.advance 4 6 t226287)
theorem t221374_ok : checkTreeNode 11 72 15 [1,3,9,11,10,5,2,0,8,6] [] [] t221374 = true := by
  dsimp only [t221374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226287_ok]
  decide +kernel
def t221373 : CertTree := (.branch false t226285 [(7,t226286)])
theorem t221373_ok : checkTreeNode 11 72 15 [1,3,9,10,11,5,2,0,8,6] [] [] t221373 = true := by
  dsimp only [t221373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226285_ok,t226286_ok]
  decide +kernel
def t221372 : CertTree := (.advance 4 6 t226284)
theorem t221372_ok : checkTreeNode 11 72 15 [1,3,9,11,10,5,2,0,6,8] [] [] t221372 = true := by
  dsimp only [t221372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226284_ok]
  decide +kernel
def t221371 : CertTree := (.branch false t226282 [(7,t226283)])
theorem t221371_ok : checkTreeNode 11 72 15 [1,3,9,10,11,5,2,0,6,8] [] [] t221371 = true := by
  dsimp only [t221371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226282_ok,t226283_ok]
  decide +kernel
def t210036 : CertTree := (.advance 8 10 t221374)
theorem t210036_ok : checkTreeNode 11 72 14 [1,3,9,11,10,5,2,0,8,6] [] [] t210036 = true := by
  dsimp only [t210036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221374_ok]
  decide +kernel
def t210035 : CertTree := (.advance 8 10 t221373)
theorem t210035_ok : checkTreeNode 11 72 14 [1,3,9,10,11,5,2,0,8,6] [] [] t210035 = true := by
  dsimp only [t210035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221373_ok]
  decide +kernel
def t210034 : CertTree := (.conflictDup 6 8 8 10)
theorem t210034_ok : checkTreeNode 11 72 14 [1,3,8,10,0,5,2,13,9,6] [] [] t210034 = true := by
  decide +kernel
def t210033 : CertTree := (.conflictDup 2 4 4 6)
theorem t210033_ok : checkTreeNode 11 72 14 [1,3,8,10,13,5,2,0,9,6] [] [] t210033 = true := by
  decide +kernel
def t210032 : CertTree := (.dual 1 [] [])
theorem t210032_ok : checkTreeNode 11 72 14 [1,3,8,10,0,5,2,0,9,6] [13] [] t210032 = true := by
  decide +kernel
def t210031 : CertTree := (.conflictDup 1 4 5 8)
theorem t210031_ok : checkTreeNode 11 72 14 [1,3,8,9,0,5,2,13,10,6] [] [] t210031 = true := by
  decide +kernel
def t210030 : CertTree := (.conflictDup 1 4 4 7)
theorem t210030_ok : checkTreeNode 11 72 14 [1,3,8,9,13,5,2,0,10,6] [] [] t210030 = true := by
  decide +kernel
def t210029 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210029_ok : checkTreeNode 11 72 14 [1,3,8,9,0,5,2,0,10,6] [13] [] t210029 = true := by
  decide +kernel
def t210028 : CertTree := (.advance 8 10 t221372)
theorem t210028_ok : checkTreeNode 11 72 14 [1,3,9,11,10,5,2,0,6,8] [] [] t210028 = true := by
  dsimp only [t210028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221372_ok]
  decide +kernel
def t210027 : CertTree := (.advance 8 10 t221371)
theorem t210027_ok : checkTreeNode 11 72 14 [1,3,9,10,11,5,2,0,6,8] [] [] t210027 = true := by
  dsimp only [t210027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221371_ok]
  decide +kernel
def t188019 : CertTree := (.advance 0 3 t210036)
theorem t188019_ok : checkTreeNode 11 72 13 [1,3,9,11,10,5,2,0,8,6] [] [] t188019 = true := by
  dsimp only [t188019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210036_ok]
  decide +kernel
def t188018 : CertTree := (.advance 0 3 t210035)
theorem t188018_ok : checkTreeNode 11 72 13 [1,3,9,10,11,5,2,0,8,6] [] [] t188018 = true := by
  dsimp only [t188018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210035_ok]
  decide +kernel
def t188017 : CertTree := (.branch false t210032 [(4,t210033),(7,t210034)])
theorem t188017_ok : checkTreeNode 11 72 13 [1,3,8,10,0,5,2,0,9,6] [] [] t188017 = true := by
  dsimp only [t188017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210032_ok,t210033_ok,t210034_ok]
  decide +kernel
def t188016 : CertTree := (.branch false t210029 [(4,t210030),(7,t210031)])
theorem t188016_ok : checkTreeNode 11 72 13 [1,3,8,9,0,5,2,0,10,6] [] [] t188016 = true := by
  dsimp only [t188016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210029_ok,t210030_ok,t210031_ok]
  decide +kernel
def t188015 : CertTree := (.advance 0 3 t210028)
theorem t188015_ok : checkTreeNode 11 72 13 [1,3,9,11,10,5,2,0,6,8] [] [] t188015 = true := by
  dsimp only [t188015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210028_ok]
  decide +kernel
def t188014 : CertTree := (.advance 0 3 t210027)
theorem t188014_ok : checkTreeNode 11 72 13 [1,3,9,10,11,5,2,0,6,8] [] [] t188014 = true := by
  dsimp only [t188014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210027_ok]
  decide +kernel
def t157282 : CertTree := (.conflictDup 3 5 5 8)
theorem t157282_ok : checkTreeNode 11 72 12 [1,3,0,10,8,11,2,5,9,6] [] [] t157282 = true := by
  decide +kernel
def t157281 : CertTree := (.conflictDup 0 3 8 10)
theorem t157281_ok : checkTreeNode 11 72 12 [1,3,11,10,8,0,2,5,9,6] [] [] t157281 = true := by
  decide +kernel
def t157280 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157280_ok : checkTreeNode 11 72 12 [1,3,0,10,8,0,2,5,9,6] [11] [] t157280 = true := by
  decide +kernel
def t157279 : CertTree := (.conflictDup 3 5 8 10)
theorem t157279_ok : checkTreeNode 11 72 12 [1,3,10,9,8,0,2,5,11,6] [] [] t157279 = true := by
  decide +kernel
def t157278 : CertTree := (.conflictDup 1 3 5 7)
theorem t157278_ok : checkTreeNode 11 72 12 [1,3,10,9,8,11,2,5,0,6] [] [] t157278 = true := by
  decide +kernel
def t157277 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t157277_ok : checkTreeNode 11 72 12 [1,3,10,9,8,0,2,5,0,6] [11] [] t157277 = true := by
  decide +kernel
def t157276 : CertTree := (.conflictDup 1 4 7 10)
theorem t157276_ok : checkTreeNode 11 72 12 [1,3,9,10,8,0,2,5,11,6] [] [] t157276 = true := by
  decide +kernel
def t157275 : CertTree := (.conflictDup 3 5 5 8)
theorem t157275_ok : checkTreeNode 11 72 12 [1,3,9,10,8,11,2,5,0,6] [] [] t157275 = true := by
  decide +kernel
def t157274 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t157274_ok : checkTreeNode 11 72 12 [1,3,9,10,8,0,2,5,0,6] [11] [] t157274 = true := by
  decide +kernel
def t157273 : CertTree := (.conflictDup 3 5 5 8)
theorem t157273_ok : checkTreeNode 11 72 12 [1,3,0,8,10,11,2,5,9,6] [] [] t157273 = true := by
  decide +kernel
def t157272 : CertTree := (.conflictDup 0 3 8 10)
theorem t157272_ok : checkTreeNode 11 72 12 [1,3,11,8,10,0,2,5,9,6] [] [] t157272 = true := by
  decide +kernel
def t157271 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157271_ok : checkTreeNode 11 72 12 [1,3,0,8,10,0,2,5,9,6] [11] [] t157271 = true := by
  decide +kernel
def t157270 : CertTree := (.conflictDup 3 5 8 10)
theorem t157270_ok : checkTreeNode 11 72 12 [1,3,10,8,9,0,2,5,11,6] [] [] t157270 = true := by
  decide +kernel
def t157269 : CertTree := (.conflictDup 2 4 5 8)
theorem t157269_ok : checkTreeNode 11 72 12 [1,3,10,8,9,11,2,5,0,6] [] [] t157269 = true := by
  decide +kernel
def t157268 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t157268_ok : checkTreeNode 11 72 12 [1,3,10,8,9,0,2,5,0,6] [11] [] t157268 = true := by
  decide +kernel
def t157267 : CertTree := (.conflictDup 3 5 7 9)
theorem t157267_ok : checkTreeNode 11 72 12 [1,3,0,9,10,5,2,11,8,6] [] [] t157267 = true := by
  decide +kernel
def t157266 : CertTree := (.conflictDup 1 3 8 10)
theorem t157266_ok : checkTreeNode 11 72 12 [1,3,11,9,10,5,2,0,8,6] [] [] t157266 = true := by
  decide +kernel
def t157265 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157265_ok : checkTreeNode 11 72 12 [1,3,0,9,10,5,2,0,8,6] [11] [] t157265 = true := by
  decide +kernel
def t157264 : CertTree := (.conflictDup 0 3 6 8)
theorem t157264_ok : checkTreeNode 11 72 12 [1,3,9,0,10,5,2,11,8,6] [] [] t157264 = true := by
  decide +kernel
def t157263 : CertTree := (.advance 1 3 t188019)
theorem t157263_ok : checkTreeNode 11 72 12 [1,3,9,11,10,5,2,0,8,6] [] [] t157263 = true := by
  dsimp only [t157263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188019_ok]
  decide +kernel
def t157262 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t157262_ok : checkTreeNode 11 72 12 [1,3,9,0,10,5,2,0,8,6] [11] [] t157262 = true := by
  decide +kernel
def t157261 : CertTree := (.conflictDup 2 4 7 9)
theorem t157261_ok : checkTreeNode 11 72 12 [1,3,9,10,0,5,2,11,8,6] [] [] t157261 = true := by
  decide +kernel
def t157260 : CertTree := (.advance 1 3 t188018)
theorem t157260_ok : checkTreeNode 11 72 12 [1,3,9,10,11,5,2,0,8,6] [] [] t157260 = true := by
  dsimp only [t157260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188018_ok]
  decide +kernel
def t157259 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t157259_ok : checkTreeNode 11 72 12 [1,3,9,10,0,5,2,0,8,6] [11] [] t157259 = true := by
  decide +kernel
def t157258 : CertTree := (.conflictDup 4 6 6 8)
theorem t157258_ok : checkTreeNode 11 72 12 [1,3,0,9,8,5,2,11,10,6] [] [] t157258 = true := by
  decide +kernel
def t157257 : CertTree := (.conflictDup 0 3 4 7)
theorem t157257_ok : checkTreeNode 11 72 12 [1,3,11,9,8,5,2,0,10,6] [] [] t157257 = true := by
  decide +kernel
def t157256 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157256_ok : checkTreeNode 11 72 12 [1,3,0,9,8,5,2,0,10,6] [11] [] t157256 = true := by
  decide +kernel
def t157255 : CertTree := (.conflictDup 3 5 7 9)
theorem t157255_ok : checkTreeNode 11 72 12 [1,3,0,8,11,5,2,10,9,6] [] [] t157255 = true := by
  decide +kernel
def t157254 : CertTree := (.conflictDup 0 3 8 10)
theorem t157254_ok : checkTreeNode 11 72 12 [1,3,11,8,0,5,2,10,9,6] [] [] t157254 = true := by
  decide +kernel
def t157253 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t157253_ok : checkTreeNode 11 72 12 [1,3,0,8,0,5,2,10,9,6] [11] [] t157253 = true := by
  decide +kernel
def t157252 : CertTree := (.conflictDup 0 4 6 9)
theorem t157252_ok : checkTreeNode 11 72 12 [1,3,10,8,0,5,2,11,9,6] [] [] t157252 = true := by
  decide +kernel
def t157251 : CertTree := (.conflictDup 2 4 4 7)
theorem t157251_ok : checkTreeNode 11 72 12 [1,3,10,8,11,5,2,0,9,6] [] [] t157251 = true := by
  decide +kernel
def t157250 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t157250_ok : checkTreeNode 11 72 12 [1,3,10,8,0,5,2,0,9,6] [11] [] t157250 = true := by
  decide +kernel
def t157249 : CertTree := (.conflictDup 0 4 7 9)
theorem t157249_ok : checkTreeNode 11 72 12 [1,3,9,8,0,5,2,11,10,6] [] [] t157249 = true := by
  decide +kernel
def t157248 : CertTree := (.conflictDup 4 6 8 10)
theorem t157248_ok : checkTreeNode 11 72 12 [1,3,9,8,11,5,2,0,10,6] [] [] t157248 = true := by
  decide +kernel
def t157247 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t157247_ok : checkTreeNode 11 72 12 [1,3,9,8,0,5,2,0,10,6] [11] [] t157247 = true := by
  decide +kernel
def t157246 : CertTree := (.advance 0 3 t188017)
theorem t157246_ok : checkTreeNode 11 72 12 [1,3,8,10,0,5,2,0,9,6] [] [] t157246 = true := by
  dsimp only [t157246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188017_ok]
  decide +kernel
def t157245 : CertTree := (.advance 0 3 t188016)
theorem t157245_ok : checkTreeNode 11 72 12 [1,3,8,9,0,5,2,0,10,6] [] [] t157245 = true := by
  dsimp only [t157245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188016_ok]
  decide +kernel
def t157244 : CertTree := (.conflictDup 4 7 7 9)
theorem t157244_ok : checkTreeNode 11 72 12 [1,3,0,9,10,5,2,11,6,8] [] [] t157244 = true := by
  decide +kernel
def t157243 : CertTree := (.conflictDup 1 3 8 10)
theorem t157243_ok : checkTreeNode 11 72 12 [1,3,11,9,10,5,2,0,6,8] [] [] t157243 = true := by
  decide +kernel
def t157242 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157242_ok : checkTreeNode 11 72 12 [1,3,0,9,10,5,2,0,6,8] [11] [] t157242 = true := by
  decide +kernel
def t157241 : CertTree := (.conflictDup 4 7 7 9)
theorem t157241_ok : checkTreeNode 11 72 12 [1,3,9,0,10,5,2,11,6,8] [] [] t157241 = true := by
  decide +kernel
def t157240 : CertTree := (.advance 1 3 t188015)
theorem t157240_ok : checkTreeNode 11 72 12 [1,3,9,11,10,5,2,0,6,8] [] [] t157240 = true := by
  dsimp only [t157240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188015_ok]
  decide +kernel
def t157239 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t157239_ok : checkTreeNode 11 72 12 [1,3,9,0,10,5,2,0,6,8] [11] [] t157239 = true := by
  decide +kernel
def t157238 : CertTree := (.conflictDup 2 4 6 9)
theorem t157238_ok : checkTreeNode 11 72 12 [1,3,9,10,0,5,2,11,6,8] [] [] t157238 = true := by
  decide +kernel
def t157237 : CertTree := (.advance 1 3 t188014)
theorem t157237_ok : checkTreeNode 11 72 12 [1,3,9,10,11,5,2,0,6,8] [] [] t157237 = true := by
  dsimp only [t157237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188014_ok]
  decide +kernel
def t157236 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t157236_ok : checkTreeNode 11 72 12 [1,3,9,10,0,5,2,0,6,8] [11] [] t157236 = true := by
  decide +kernel
def t120273 : CertTree := (.conflictDup 4 7 7 10)
theorem t120273_ok : checkTreeNode 11 72 11 [1,3,0,0,8,10,2,5,9,6] [] [] t120273 = true := by
  decide +kernel
def t120272 : CertTree := (.branch false t157280 [(2,t157281),(5,t157282)])
theorem t120272_ok : checkTreeNode 11 72 11 [1,3,0,10,8,0,2,5,9,6] [] [] t120272 = true := by
  dsimp only [t120272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157280_ok,t157281_ok,t157282_ok]
  decide +kernel
def t120271 : CertTree := (.conflictDup 0 3 7 9)
theorem t120271_ok : checkTreeNode 11 72 11 [1,3,10,0,8,0,2,5,9,6] [] [] t120271 = true := by
  decide +kernel
def t120270 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120270_ok : checkTreeNode 11 72 11 [1,3,0,0,8,0,2,5,9,6] [10] [] t120270 = true := by
  decide +kernel
def t120269 : CertTree := (.conflictDup 3 5 6 9)
theorem t120269_ok : checkTreeNode 11 72 11 [1,3,0,9,8,0,2,5,10,6] [] [] t120269 = true := by
  decide +kernel
def t120268 : CertTree := (.conflictDup 3 5 5 8)
theorem t120268_ok : checkTreeNode 11 72 11 [1,3,0,9,8,10,2,5,0,6] [] [] t120268 = true := by
  decide +kernel
def t120267 : CertTree := (.branch false t157277 [(5,t157278),(8,t157279)])
theorem t120267_ok : checkTreeNode 11 72 11 [1,3,10,9,8,0,2,5,0,6] [] [] t120267 = true := by
  dsimp only [t120267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157277_ok,t157278_ok,t157279_ok]
  decide +kernel
def t120266 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120266_ok : checkTreeNode 11 72 11 [1,3,0,9,8,0,2,5,0,6] [10] [] t120266 = true := by
  decide +kernel
def t120265 : CertTree := (.dual 5 [(1,p 0x44731458841842082102)] [])
theorem t120265_ok : checkTreeNode 11 72 11 [1,3,9,0,8,0,2,5,10,6] [] [] t120265 = true := by
  decide +kernel
def t120264 : CertTree := (.conflictDup 1 3 5 7)
theorem t120264_ok : checkTreeNode 11 72 11 [1,3,9,0,8,10,2,5,0,6] [] [] t120264 = true := by
  decide +kernel
def t120263 : CertTree := (.branch false t157274 [(5,t157275),(8,t157276)])
theorem t120263_ok : checkTreeNode 11 72 11 [1,3,9,10,8,0,2,5,0,6] [] [] t120263 = true := by
  dsimp only [t120263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157274_ok,t157275_ok,t157276_ok]
  decide +kernel
def t120262 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t120262_ok : checkTreeNode 11 72 11 [1,3,9,0,8,0,2,5,0,6] [10] [] t120262 = true := by
  decide +kernel
def t120261 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t120261_ok : checkTreeNode 11 72 11 [1,3,0,8,0,10,2,5,9,6] [] [] t120261 = true := by
  decide +kernel
def t120260 : CertTree := (.branch false t157271 [(2,t157272),(5,t157273)])
theorem t120260_ok : checkTreeNode 11 72 11 [1,3,0,8,10,0,2,5,9,6] [] [] t120260 = true := by
  dsimp only [t120260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157271_ok,t157272_ok,t157273_ok]
  decide +kernel
def t120259 : CertTree := (.conflictDup 0 3 7 9)
theorem t120259_ok : checkTreeNode 11 72 11 [1,3,10,8,0,0,2,5,9,6] [] [] t120259 = true := by
  decide +kernel
def t120258 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t120258_ok : checkTreeNode 11 72 11 [1,3,0,8,0,0,2,5,9,6] [10] [] t120258 = true := by
  decide +kernel
def t120257 : CertTree := (.conflictDup 3 5 6 9)
theorem t120257_ok : checkTreeNode 11 72 11 [1,3,0,8,9,0,2,5,10,6] [] [] t120257 = true := by
  decide +kernel
def t120256 : CertTree := (.conflictDup 3 5 5 8)
theorem t120256_ok : checkTreeNode 11 72 11 [1,3,0,8,9,10,2,5,0,6] [] [] t120256 = true := by
  decide +kernel
def t120255 : CertTree := (.branch false t157268 [(5,t157269),(8,t157270)])
theorem t120255_ok : checkTreeNode 11 72 11 [1,3,10,8,9,0,2,5,0,6] [] [] t120255 = true := by
  dsimp only [t120255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157268_ok,t157269_ok,t157270_ok]
  decide +kernel
def t120254 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120254_ok : checkTreeNode 11 72 11 [1,3,0,8,9,0,2,5,0,6] [10] [] t120254 = true := by
  decide +kernel
def t120253 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t120253_ok : checkTreeNode 11 72 11 [1,3,0,9,0,5,2,10,8,6] [] [] t120253 = true := by
  decide +kernel
def t120252 : CertTree := (.branch false t157265 [(2,t157266),(7,t157267)])
theorem t120252_ok : checkTreeNode 11 72 11 [1,3,0,9,10,5,2,0,8,6] [] [] t120252 = true := by
  dsimp only [t120252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157265_ok,t157266_ok,t157267_ok]
  decide +kernel
def t120251 : CertTree := (.conflictDup 0 3 8 10)
theorem t120251_ok : checkTreeNode 11 72 11 [1,3,10,9,0,5,2,0,8,6] [] [] t120251 = true := by
  decide +kernel
def t120250 : CertTree := (.dual 9 [(1,p 0x2a520e25061e314824418820c2),(1,p 0x10840629418c6),(2,p 0x529418c6)] [])
theorem t120250_ok : checkTreeNode 11 72 11 [1,3,0,9,0,5,2,0,8,6] [10] [] t120250 = true := by
  decide +kernel
def t120249 : CertTree := (.conflictDup 1 3 6 8)
theorem t120249_ok : checkTreeNode 11 72 11 [1,3,9,0,0,5,2,10,8,6] [] [] t120249 = true := by
  decide +kernel
def t120248 : CertTree := (.branch false t157262 [(3,t157263),(7,t157264)])
theorem t120248_ok : checkTreeNode 11 72 11 [1,3,9,0,10,5,2,0,8,6] [] [] t120248 = true := by
  dsimp only [t120248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157262_ok,t157263_ok,t157264_ok]
  decide +kernel
def t120247 : CertTree := (.branch false t157259 [(4,t157260),(7,t157261)])
theorem t120247_ok : checkTreeNode 11 72 11 [1,3,9,10,0,5,2,0,8,6] [] [] t120247 = true := by
  dsimp only [t120247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157259_ok,t157260_ok,t157261_ok]
  decide +kernel
def t120246 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t120246_ok : checkTreeNode 11 72 11 [1,3,9,0,0,5,2,0,8,6] [10] [] t120246 = true := by
  decide +kernel
def t120245 : CertTree := (.branch false t157256 [(2,t157257),(7,t157258)])
theorem t120245_ok : checkTreeNode 11 72 11 [1,3,0,9,8,5,2,0,10,6] [] [] t120245 = true := by
  dsimp only [t120245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157256_ok,t157257_ok,t157258_ok]
  decide +kernel
def t120244 : CertTree := (.conflictDup 3 5 5 8)
theorem t120244_ok : checkTreeNode 11 72 11 [1,3,0,9,8,5,2,10,0,6] [] [] t120244 = true := by
  decide +kernel
def t120243 : CertTree := (.conflictDup 1 3 4 6)
theorem t120243_ok : checkTreeNode 11 72 11 [1,3,10,9,8,5,2,0,0,6] [] [] t120243 = true := by
  decide +kernel
def t120242 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t120242_ok : checkTreeNode 11 72 11 [1,3,0,9,8,5,2,0,0,6] [10] [] t120242 = true := by
  decide +kernel
def t120241 : CertTree := (.branch false t157253 [(2,t157254),(4,t157255)])
theorem t120241_ok : checkTreeNode 11 72 11 [1,3,0,8,0,5,2,10,9,6] [] [] t120241 = true := by
  dsimp only [t120241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157253_ok,t157254_ok,t157255_ok]
  decide +kernel
def t120240 : CertTree := (.conflictDup 4 6 8 10)
theorem t120240_ok : checkTreeNode 11 72 11 [1,3,0,8,10,5,2,0,9,6] [] [] t120240 = true := by
  decide +kernel
def t120239 : CertTree := (.branch false t157250 [(4,t157251),(7,t157252)])
theorem t120239_ok : checkTreeNode 11 72 11 [1,3,10,8,0,5,2,0,9,6] [] [] t120239 = true := by
  dsimp only [t120239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157250_ok,t157251_ok,t157252_ok]
  decide +kernel
def t120238 : CertTree := (.dual 9 [(1,p 0x2a520e25061e314824418820c2),(1,p 0x10840629418c6),(2,p 0x529418c6)] [])
theorem t120238_ok : checkTreeNode 11 72 11 [1,3,0,8,0,5,2,0,9,6] [10] [] t120238 = true := by
  decide +kernel
def t120237 : CertTree := (.conflictDup 5 8 8 10)
theorem t120237_ok : checkTreeNode 11 72 11 [1,3,0,8,0,5,2,9,10,6] [] [] t120237 = true := by
  decide +kernel
def t120236 : CertTree := (.dual 6 [(1,p 0xa94940949c4a4c24418820c2)] [])
theorem t120236_ok : checkTreeNode 11 72 11 [1,3,0,8,10,5,2,9,0,6] [] [] t120236 = true := by
  decide +kernel
def t120235 : CertTree := (.dual 4 [(1,p 0x2a4a5025271e2948)] [])
theorem t120235_ok : checkTreeNode 11 72 11 [1,3,10,8,0,5,2,9,0,6] [] [] t120235 = true := by
  decide +kernel
def t120234 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t120234_ok : checkTreeNode 11 72 11 [1,3,0,8,0,5,2,9,0,6] [10] [] t120234 = true := by
  decide +kernel
def t120233 : CertTree := (.conflictDup 4 7 8 10)
theorem t120233_ok : checkTreeNode 11 72 11 [1,3,0,8,9,5,2,0,10,6] [] [] t120233 = true := by
  decide +kernel
def t120232 : CertTree := (.conflictDup 3 5 5 8)
theorem t120232_ok : checkTreeNode 11 72 11 [1,3,0,8,9,5,2,10,0,6] [] [] t120232 = true := by
  decide +kernel
def t120231 : CertTree := (.conflictDup 0 3 4 6)
theorem t120231_ok : checkTreeNode 11 72 11 [1,3,10,8,9,5,2,0,0,6] [] [] t120231 = true := by
  decide +kernel
def t120230 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t120230_ok : checkTreeNode 11 72 11 [1,3,0,8,9,5,2,0,0,6] [10] [] t120230 = true := by
  decide +kernel
def t120229 : CertTree := (.branch false t157247 [(4,t157248),(7,t157249)])
theorem t120229_ok : checkTreeNode 11 72 11 [1,3,9,8,0,5,2,0,10,6] [] [] t120229 = true := by
  dsimp only [t120229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157247_ok,t157248_ok,t157249_ok]
  decide +kernel
def t120228 : CertTree := (.conflictDup 1 3 6 8)
theorem t120228_ok : checkTreeNode 11 72 11 [1,3,9,8,0,5,2,10,0,6] [] [] t120228 = true := by
  decide +kernel
def t120227 : CertTree := (.conflictDup 2 4 4 7)
theorem t120227_ok : checkTreeNode 11 72 11 [1,3,9,8,10,5,2,0,0,6] [] [] t120227 = true := by
  decide +kernel
def t120226 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t120226_ok : checkTreeNode 11 72 11 [1,3,9,8,0,5,2,0,0,6] [10] [] t120226 = true := by
  decide +kernel
def t120225 : CertTree := (.conflictDup 0 3 6 8)
theorem t120225_ok : checkTreeNode 11 72 11 [1,3,8,0,0,5,2,10,9,6] [] [] t120225 = true := by
  decide +kernel
def t120224 : CertTree := (.conflictDup 4 6 8 10)
theorem t120224_ok : checkTreeNode 11 72 11 [1,3,8,0,10,5,2,0,9,6] [] [] t120224 = true := by
  decide +kernel
def t120223 : CertTree := (.advance 1 3 t157246)
theorem t120223_ok : checkTreeNode 11 72 11 [1,3,8,10,0,5,2,0,9,6] [] [] t120223 = true := by
  dsimp only [t120223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157246_ok]
  decide +kernel
def t120222 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t120222_ok : checkTreeNode 11 72 11 [1,3,8,0,0,5,2,0,9,6] [10] [] t120222 = true := by
  decide +kernel
def t120221 : CertTree := (.advance 1 3 t157245)
theorem t120221_ok : checkTreeNode 11 72 11 [1,3,8,9,0,5,2,0,10,6] [] [] t120221 = true := by
  dsimp only [t120221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157245_ok]
  decide +kernel
def t120220 : CertTree := (.conflictDup 0 3 6 8)
theorem t120220_ok : checkTreeNode 11 72 11 [1,3,8,9,0,5,2,10,0,6] [] [] t120220 = true := by
  decide +kernel
def t120219 : CertTree := (.conflictDup 2 4 4 7)
theorem t120219_ok : checkTreeNode 11 72 11 [1,3,8,9,10,5,2,0,0,6] [] [] t120219 = true := by
  decide +kernel
def t120218 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t120218_ok : checkTreeNode 11 72 11 [1,3,8,9,0,5,2,0,0,6] [10] [] t120218 = true := by
  decide +kernel
def t120217 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t120217_ok : checkTreeNode 11 72 11 [1,3,0,9,0,5,2,10,6,8] [] [] t120217 = true := by
  decide +kernel
def t120216 : CertTree := (.branch false t157242 [(2,t157243),(7,t157244)])
theorem t120216_ok : checkTreeNode 11 72 11 [1,3,0,9,10,5,2,0,6,8] [] [] t120216 = true := by
  dsimp only [t120216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157242_ok,t157243_ok,t157244_ok]
  decide +kernel
def t120215 : CertTree := (.conflictDup 0 3 8 10)
theorem t120215_ok : checkTreeNode 11 72 11 [1,3,10,9,0,5,2,0,6,8] [] [] t120215 = true := by
  decide +kernel
def t120214 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t120214_ok : checkTreeNode 11 72 11 [1,3,0,9,0,5,2,0,6,8] [10] [] t120214 = true := by
  decide +kernel
def t120213 : CertTree := (.conflictDup 1 3 6 8)
theorem t120213_ok : checkTreeNode 11 72 11 [1,3,9,0,0,5,2,10,6,8] [] [] t120213 = true := by
  decide +kernel
def t120212 : CertTree := (.branch false t157239 [(3,t157240),(7,t157241)])
theorem t120212_ok : checkTreeNode 11 72 11 [1,3,9,0,10,5,2,0,6,8] [] [] t120212 = true := by
  dsimp only [t120212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157239_ok,t157240_ok,t157241_ok]
  decide +kernel
def t120211 : CertTree := (.branch false t157236 [(4,t157237),(7,t157238)])
theorem t120211_ok : checkTreeNode 11 72 11 [1,3,9,10,0,5,2,0,6,8] [] [] t120211 = true := by
  dsimp only [t120211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157236_ok,t157237_ok,t157238_ok]
  decide +kernel
def t120210 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t120210_ok : checkTreeNode 11 72 11 [1,3,9,0,0,5,2,0,6,8] [10] [] t120210 = true := by
  decide +kernel
def t81735 : CertTree := (.branch false t120270 [(2,t120271),(3,t120272),(5,t120273)])
theorem t81735_ok : checkTreeNode 11 72 10 [1,3,0,0,8,0,2,5,9,6] [] [] t81735 = true := by
  dsimp only [t81735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120270_ok,t120271_ok,t120272_ok,t120273_ok]
  decide +kernel
def t81734 : CertTree := (.dual 13 [(1,p 0x2a5250292712930f2c418820c2),(1,p 0x15292814938b24418820c2)] [])
theorem t81734_ok : checkTreeNode 11 72 10 [1,3,0,0,8,9,2,5,0,6] [] [] t81734 = true := by
  decide +kernel
def t81733 : CertTree := (.branch false t120266 [(2,t120267),(5,t120268),(8,t120269)])
theorem t81733_ok : checkTreeNode 11 72 10 [1,3,0,9,8,0,2,5,0,6] [] [] t81733 = true := by
  dsimp only [t81733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120266_ok,t120267_ok,t120268_ok,t120269_ok]
  decide +kernel
def t81732 : CertTree := (.branch false t120262 [(3,t120263),(5,t120264),(8,t120265)])
theorem t81732_ok : checkTreeNode 11 72 10 [1,3,9,0,8,0,2,5,0,6] [] [] t81732 = true := by
  dsimp only [t81732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120262_ok,t120263_ok,t120264_ok,t120265_ok]
  decide +kernel
def t81731 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t81731_ok : checkTreeNode 11 72 10 [1,3,0,0,8,0,2,5,0,6] [9] [] t81731 = true := by
  decide +kernel
def t81730 : CertTree := (.branch false t120258 [(2,t120259),(4,t120260),(5,t120261)])
theorem t81730_ok : checkTreeNode 11 72 10 [1,3,0,8,0,0,2,5,9,6] [] [] t81730 = true := by
  dsimp only [t81730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120258_ok,t120259_ok,t120260_ok,t120261_ok]
  decide +kernel
def t81729 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t81729_ok : checkTreeNode 11 72 10 [1,3,0,8,0,9,2,5,0,6] [] [] t81729 = true := by
  decide +kernel
def t81728 : CertTree := (.branch false t120254 [(2,t120255),(5,t120256),(8,t120257)])
theorem t81728_ok : checkTreeNode 11 72 10 [1,3,0,8,9,0,2,5,0,6] [] [] t81728 = true := by
  dsimp only [t81728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120254_ok,t120255_ok,t120256_ok,t120257_ok]
  decide +kernel
def t81727 : CertTree := (.dual 10003 [(417,p 0x54a4a0524e4d11ca40a51852882942),(833,p 0x1529281493913c52902946),(417,p 0xa94940949c89e2948)] [])
theorem t81727_ok : checkTreeNode 11 72 10 [1,3,9,8,0,0,2,5,0,6] [] [] t81727 = true := by
  decide +kernel
def t81726 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t81726_ok : checkTreeNode 11 72 10 [1,3,0,8,0,0,2,5,0,6] [9] [] t81726 = true := by
  decide +kernel
def t81725 : CertTree := (.dual 10001 [(909,p 0x44f24418820c2),(455,p 0x3cd24418820c2),(454,p 0x3c924318818c2)] [])
theorem t81725_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,2,9,8,6] [] [] t81725 = true := by
  decide +kernel
def t81724 : CertTree := (.conflictDup 4 6 8 10)
theorem t81724_ok : checkTreeNode 11 72 10 [1,3,0,0,9,5,2,0,8,6] [] [] t81724 = true := by
  decide +kernel
def t81723 : CertTree := (.branch false t120250 [(2,t120251),(4,t120252),(7,t120253)])
theorem t81723_ok : checkTreeNode 11 72 10 [1,3,0,9,0,5,2,0,8,6] [] [] t81723 = true := by
  dsimp only [t81723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120250_ok,t120251_ok,t120252_ok,t120253_ok]
  decide +kernel
def t81722 : CertTree := (.branch false t120246 [(3,t120247),(4,t120248),(7,t120249)])
theorem t81722_ok : checkTreeNode 11 72 10 [1,3,9,0,0,5,2,0,8,6] [] [] t81722 = true := by
  dsimp only [t81722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120246_ok,t120247_ok,t120248_ok,t120249_ok]
  decide +kernel
def t81721 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t81721_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,2,0,8,6] [9] [] t81721 = true := by
  decide +kernel
def t81720 : CertTree := (.conflictDup 4 7 8 10)
theorem t81720_ok : checkTreeNode 11 72 10 [1,3,0,0,8,5,2,0,9,6] [] [] t81720 = true := by
  decide +kernel
def t81719 : CertTree := (.dual 9999 [(1333,p 0x2a5250292712930f24418820c2),(667,p 0x1294891c318818c2)] [])
theorem t81719_ok : checkTreeNode 11 72 10 [1,3,0,0,8,5,2,9,0,6] [] [] t81719 = true := by
  decide +kernel
def t81718 : CertTree := (.branch false t120242 [(2,t120243),(7,t120244),(8,t120245)])
theorem t81718_ok : checkTreeNode 11 72 10 [1,3,0,9,8,5,2,0,0,6] [] [] t81718 = true := by
  dsimp only [t81718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120242_ok,t120243_ok,t120244_ok,t120245_ok]
  decide +kernel
def t81717 : CertTree := (.conflictDup 0 3 4 6)
theorem t81717_ok : checkTreeNode 11 72 10 [1,3,9,0,8,5,2,0,0,6] [] [] t81717 = true := by
  decide +kernel
def t81716 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t81716_ok : checkTreeNode 11 72 10 [1,3,0,0,8,5,2,0,0,6] [9] [] t81716 = true := by
  decide +kernel
def t81715 : CertTree := (.branch false t120238 [(2,t120239),(4,t120240),(7,t120241)])
theorem t81715_ok : checkTreeNode 11 72 10 [1,3,0,8,0,5,2,0,9,6] [] [] t81715 = true := by
  dsimp only [t81715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120238_ok,t120239_ok,t120240_ok,t120241_ok]
  decide +kernel
def t81714 : CertTree := (.branch false t120234 [(2,t120235),(4,t120236),(8,t120237)])
theorem t81714_ok : checkTreeNode 11 72 10 [1,3,0,8,0,5,2,9,0,6] [] [] t81714 = true := by
  dsimp only [t81714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120234_ok,t120235_ok,t120236_ok,t120237_ok]
  decide +kernel
def t81713 : CertTree := (.branch false t120230 [(2,t120231),(7,t120232),(8,t120233)])
theorem t81713_ok : checkTreeNode 11 72 10 [1,3,0,8,9,5,2,0,0,6] [] [] t81713 = true := by
  dsimp only [t81713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120230_ok,t120231_ok,t120232_ok,t120233_ok]
  decide +kernel
def t81712 : CertTree := (.branch false t120226 [(4,t120227),(7,t120228),(8,t120229)])
theorem t81712_ok : checkTreeNode 11 72 10 [1,3,9,8,0,5,2,0,0,6] [] [] t81712 = true := by
  dsimp only [t81712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120226_ok,t120227_ok,t120228_ok,t120229_ok]
  decide +kernel
def t81711 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t81711_ok : checkTreeNode 11 72 10 [1,3,0,8,0,5,2,0,0,6] [9] [] t81711 = true := by
  decide +kernel
def t81710 : CertTree := (.branch false t120222 [(3,t120223),(4,t120224),(7,t120225)])
theorem t81710_ok : checkTreeNode 11 72 10 [1,3,8,0,0,5,2,0,9,6] [] [] t81710 = true := by
  dsimp only [t81710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120222_ok,t120223_ok,t120224_ok,t120225_ok]
  decide +kernel
def t81709 : CertTree := (.conflictDup 1 3 6 8)
theorem t81709_ok : checkTreeNode 11 72 10 [1,3,8,0,0,5,2,9,0,6] [] [] t81709 = true := by
  decide +kernel
def t81708 : CertTree := (.dual 10005 [(417,p 0x555290714830a41488e41872083902),(833,p 0x2a89083884182108),(2083,p 0x5484202108)] [])
theorem t81708_ok : checkTreeNode 11 72 10 [1,3,8,0,9,5,2,0,0,6] [] [] t81708 = true := by
  decide +kernel
def t81707 : CertTree := (.branch false t120218 [(4,t120219),(7,t120220),(8,t120221)])
theorem t81707_ok : checkTreeNode 11 72 10 [1,3,8,9,0,5,2,0,0,6] [] [] t81707 = true := by
  dsimp only [t81707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120218_ok,t120219_ok,t120220_ok,t120221_ok]
  decide +kernel
def t81706 : CertTree := (.dual 30 [(1,p 0xaaa520e29062278c41852082902),(2,p 0xaaa520e21061e68a41842082102),(2,p 0x1529081a2908),(1,p 0x2929162108)] [])
theorem t81706_ok : checkTreeNode 11 72 10 [1,3,8,0,0,5,2,0,0,6] [9] [] t81706 = true := by
  decide +kernel
def t81705 : CertTree := (.dual 10 [(1,p 0x3cd24418820c2),(1,p 0x3491c318818c2),(1,p 0x59218c6),(2,p 0x162108)] [])
theorem t81705_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,2,9,6,8] [] [] t81705 = true := by
  decide +kernel
def t81704 : CertTree := (.conflictDup 4 6 8 10)
theorem t81704_ok : checkTreeNode 11 72 10 [1,3,0,0,9,5,2,0,6,8] [] [] t81704 = true := by
  decide +kernel
def t81703 : CertTree := (.branch false t120214 [(2,t120215),(4,t120216),(7,t120217)])
theorem t81703_ok : checkTreeNode 11 72 10 [1,3,0,9,0,5,2,0,6,8] [] [] t81703 = true := by
  dsimp only [t81703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120214_ok,t120215_ok,t120216_ok,t120217_ok]
  decide +kernel
def t81702 : CertTree := (.branch false t120210 [(3,t120211),(4,t120212),(7,t120213)])
theorem t81702_ok : checkTreeNode 11 72 10 [1,3,9,0,0,5,2,0,6,8] [] [] t81702 = true := by
  dsimp only [t81702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120210_ok,t120211_ok,t120212_ok,t120213_ok]
  decide +kernel
def t81701 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t81701_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,2,0,6,8] [9] [] t81701 = true := by
  decide +kernel
def t47853 : CertTree := (.dual 4 [(1,p 0x1134b24318818c2),(1,p 0x162108)] [])
theorem t47853_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,2,5,8,6] [] [] t47853 = true := by
  decide +kernel
def t47852 : CertTree := (.dual 9999 [(690,p 0xa94940a49c4a4c44f2c418820c2),(689,p 0xa94940a49c4a4c44d24418820c2),(345,p 0x4a522c91c318818c2)] [])
theorem t47852_ok : checkTreeNode 11 72 9 [1,3,0,0,0,8,2,5,0,6] [] [] t47852 = true := by
  decide +kernel
def t47851 : CertTree := (.branch false t81731 [(2,t81732),(3,t81733),(5,t81734),(8,t81735)])
theorem t47851_ok : checkTreeNode 11 72 9 [1,3,0,0,8,0,2,5,0,6] [] [] t47851 = true := by
  dsimp only [t47851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81731_ok,t81732_ok,t81733_ok,t81734_ok,t81735_ok]
  decide +kernel
def t47850 : CertTree := (.branch false t81726 [(2,t81727),(4,t81728),(5,t81729),(8,t81730)])
theorem t47850_ok : checkTreeNode 11 72 9 [1,3,0,8,0,0,2,5,0,6] [] [] t47850 = true := by
  dsimp only [t47850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81726_ok,t81727_ok,t81728_ok,t81729_ok,t81730_ok]
  decide +kernel
def t47849 : CertTree := (.dual 6 [(1,p 0xa94940a49c8a258a41842082102)] [])
theorem t47849_ok : checkTreeNode 11 72 9 [1,3,8,0,0,0,2,5,0,6] [] [] t47849 = true := by
  decide +kernel
def t47848 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t47848_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,2,5,0,6] [8] [] t47848 = true := by
  decide +kernel
def t47847 : CertTree := (.branch false t81721 [(2,t81722),(3,t81723),(4,t81724),(7,t81725)])
theorem t47847_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,2,0,8,6] [] [] t47847 = true := by
  dsimp only [t47847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81721_ok,t81722_ok,t81723_ok,t81724_ok,t81725_ok]
  decide +kernel
def t47846 : CertTree := (.dual 9999 [(690,p 0xa94940a49c4a4c44f2c418820c2),(689,p 0xa94940a49c4a4c44d24418820c2),(345,p 0x4a522c91c318818c2)] [])
theorem t47846_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,2,8,0,6] [] [] t47846 = true := by
  decide +kernel
def t47845 : CertTree := (.branch false t81716 [(2,t81717),(3,t81718),(7,t81719),(8,t81720)])
theorem t47845_ok : checkTreeNode 11 72 9 [1,3,0,0,8,5,2,0,0,6] [] [] t47845 = true := by
  dsimp only [t47845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81716_ok,t81717_ok,t81718_ok,t81719_ok,t81720_ok]
  decide +kernel
def t47844 : CertTree := (.branch false t81711 [(2,t81712),(4,t81713),(7,t81714),(8,t81715)])
theorem t47844_ok : checkTreeNode 11 72 9 [1,3,0,8,0,5,2,0,0,6] [] [] t47844 = true := by
  dsimp only [t47844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81711_ok,t81712_ok,t81713_ok,t81714_ok,t81715_ok]
  decide +kernel
def t47843 : CertTree := (.branch false t81706 [(3,t81707),(4,t81708),(7,t81709),(8,t81710)])
theorem t47843_ok : checkTreeNode 11 72 9 [1,3,8,0,0,5,2,0,0,6] [] [] t47843 = true := by
  dsimp only [t47843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81706_ok,t81707_ok,t81708_ok,t81709_ok,t81710_ok]
  decide +kernel
def t47842 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t47842_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,2,0,0,6] [8] [] t47842 = true := by
  decide +kernel
def t47841 : CertTree := (.branch false t81701 [(2,t81702),(3,t81703),(4,t81704),(7,t81705)])
theorem t47841_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,2,0,6,8] [] [] t47841 = true := by
  dsimp only [t47841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81701_ok,t81702_ok,t81703_ok,t81704_ok,t81705_ok]
  decide +kernel
def t47840 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t47840_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,2,8,6,0] [] [] t47840 = true := by
  decide +kernel
def t47839 : CertTree := (.dual 10003 [(246,p 0x1529492a520e29061282913c718838c2),(656,p 0x1529492a520e250610828f2c418820c2),(573,p 0x54a52489083891c318818c2)] [])
theorem t47839_ok : checkTreeNode 11 72 9 [1,3,0,0,8,5,2,0,6,0] [] [] t47839 = true := by
  decide +kernel
def t47838 : CertTree := (.dual 10002 [(833,p 0x1529492a4a0e25061e394824418820c2),(834,p 0x152949264a0e21061e394824418820c2)] [])
theorem t47838_ok : checkTreeNode 11 72 9 [1,3,0,8,0,5,2,0,6,0] [] [] t47838 = true := by
  decide +kernel
def t47837 : CertTree := (.dual 10001 [(1667,p 0x152949264a0e21061e58841842082102),(833,p 0xa94a49121071e2108),(833,p 0x294a162108)] [])
theorem t47837_ok : checkTreeNode 11 72 9 [1,3,8,0,0,5,2,0,6,0] [] [] t47837 = true := by
  decide +kernel
def t47836 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t47836_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,2,0,6,0] [8] [] t47836 = true := by
  decide +kernel
def t24071 : CertTree := (.branch false t47848 [(2,t47849),(3,t47850),(4,t47851),(5,t47852),(8,t47853)])
theorem t24071_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,2,5,0,6] [] [] t24071 = true := by
  dsimp only [t24071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47848_ok,t47849_ok,t47850_ok,t47851_ok,t47852_ok,t47853_ok]
  decide +kernel
def t24070 : CertTree := (.branch false t47842 [(2,t47843),(3,t47844),(4,t47845),(7,t47846),(8,t47847)])
theorem t24070_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,2,0,0,6] [] [] t24070 = true := by
  dsimp only [t24070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47842_ok,t47843_ok,t47844_ok,t47845_ok,t47846_ok,t47847_ok]
  decide +kernel
def t24069 : CertTree := (.branch false t47836 [(2,t47837),(3,t47838),(4,t47839),(7,t47840),(9,t47841)])
theorem t24069_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,2,0,6,0] [] [] t24069 = true := by
  dsimp only [t24069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47836_ok,t47837_ok,t47838_ok,t47839_ok,t47840_ok,t47841_ok]
  decide +kernel
def t9502 : CertTree := (.advance 6 8 t24071)
theorem t9502_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,2,5,0,6] [] [] t9502 = true := by
  dsimp only [t9502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24071_ok]
  decide +kernel
def t9501 : CertTree := (.dual 9 [(1,p 0x2a5292294814a3933cb24418820c2),(1,p 0x15294914a40f34b1c318818c2),(2,p 0x294a162108)] [])
theorem t9501_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,2,5,6,0] [] [] t9501 = true := by
  decide +kernel
def t9500 : CertTree := (.dual 6 [(1,p 0x2aa94940949c4a4c44d24418820c2)] [])
theorem t9500_ok : checkTreeNode 11 72 7 [1,3,0,0,0,6,2,5,0,0] [] [] t9500 = true := by
  decide +kernel
def t9499 : CertTree := (.dual 25 [(1,p 0x2aa94940a49c992628f2c518828c2),(1,p 0x2aa94940a49c990628d2c518828c2),(1,p 0x2aa94940a49c990628b2c418820c2),(3,p 0x2a4a52),(10,p 0x5294)] [])
theorem t9499_ok : checkTreeNode 11 72 7 [1,3,0,0,6,0,2,5,0,0] [] [] t9499 = true := by
  decide +kernel
def t9498 : CertTree := (.dual 10001 [(426,p 0x2aa94940a49c9a239482c418820c2),(851,p 0x2aa94940a49c89e31482c418820c2),(212,p 0x2aa94940a49c89e294824418818c2),(639,p 0x5494a4294a),(3404,p 0x5294)] [])
theorem t9498_ok : checkTreeNode 11 72 7 [1,3,0,6,0,0,2,5,0,0] [] [] t9498 = true := by
  decide +kernel
def t9497 : CertTree := (.dual 9997 [(247,p 0x2aa94940a49c9a268a41852082902),(185,p 0x2aa94940a49c9a258a41852082902),(617,p 0x2aa94940a49c9a258a41842082102),(247,p 0x2aa94940a49c8a258a41842082102),(185,p 0x2aa94940a49c89e58a41842082102),(62,p 0x5494a4294a)] [])
theorem t9497_ok : checkTreeNode 11 72 7 [1,3,6,0,0,0,2,5,0,0] [] [] t9497 = true := by
  decide +kernel
def t9496 : CertTree := (.dual 30 [(1,p 0x555292814939544f34518828c2),(2,p 0x55529281493913cd2c418820c2),(2,p 0x2aa94940f34b1c318818c2),(1,p 0x54a4a46962108),(9,p 0x5294)] [])
theorem t9496_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,2,5,0,0] [6] [] t9496 = true := by
  decide +kernel
def t9495 : CertTree := (.advance 5 7 t24070)
theorem t9495_ok : checkTreeNode 11 72 7 [1,3,0,0,0,5,2,0,0,6] [] [] t9495 = true := by
  dsimp only [t9495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24070_ok]
  decide +kernel
def t9494 : CertTree := (.advance 5 7 t24069)
theorem t9494_ok : checkTreeNode 11 72 7 [1,3,0,0,0,5,2,0,6,0] [] [] t9494 = true := by
  dsimp only [t9494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24069_ok]
  decide +kernel
def t9493 : CertTree := (.dual 6 [(1,p 0x2aa94940949c4a4c44d24418820c2)] [])
theorem t9493_ok : checkTreeNode 11 72 7 [1,3,0,0,0,5,2,6,0,0] [] [] t9493 = true := by
  decide +kernel
def t9492 : CertTree := (.dual 10002 [(244,p 0x2aaaa520e29061482913c718838c2),(488,p 0x2aaaa520e250612828f2c418820c2),(975,p 0xaaa890838b1c318818c2),(1708,p 0x2a4a52)] [])
theorem t9492_ok : checkTreeNode 11 72 7 [1,3,0,0,6,5,2,0,0,0] [] [] t9492 = true := by
  decide +kernel
def t9491 : CertTree := (.dual 10005 [(159,p 0x2aaaa520e29062239483c718838c2),(1111,p 0x2aaaa4a0e25061e394824418820c2),(159,p 0x2aaa6420e21061e314824418820c2),(1587,p 0x2a4a52),(3968,p 0x5294)] [])
theorem t9491_ok : checkTreeNode 11 72 7 [1,3,0,6,0,5,2,0,0,0] [] [] t9491 = true := by
  decide +kernel
def t9490 : CertTree := (.dual 2 [(1,p 0x55321081a2108),(1,p 0x154c84202108)] [])
theorem t9490_ok : checkTreeNode 11 72 7 [1,3,6,0,0,5,2,0,0,0] [] [] t9490 = true := by
  decide +kernel
def t9489 : CertTree := (.dual 30 [(1,p 0x55554a41c520c44f34518828c2),(2,p 0x55554a41c420c3cd2c418820c2),(2,p 0xaaa521034b1c318818c2),(1,p 0x152929162108),(9,p 0x5294)] [])
theorem t9489_ok : checkTreeNode 11 72 7 [1,3,0,0,0,5,2,0,0,0] [6] [] t9489 = true := by
  decide +kernel
def t2978 : CertTree := (.dual 30 [(1,p 0x2aa9483954472906962882),(2,p 0x2aa9483913c62905922082),(2,p 0xa94840f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t2978_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,2,0,0,4] [5] [] t2978 = true := by
  decide +kernel
def t2904 : CertTree := (.branch false t9496 [(2,t9497),(3,t9498),(4,t9499),(5,t9500),(8,t9501),(9,t9502)])
theorem t2904_ok : checkTreeNode 11 72 6 [1,3,0,0,0,0,2,5,0,0] [] [] t2904 = true := by
  dsimp only [t2904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9496_ok,t9497_ok,t9498_ok,t9499_ok,t9500_ok,t9501_ok,t9502_ok]
  decide +kernel
def t2903 : CertTree := (.branch false t9489 [(2,t9490),(3,t9491),(4,t9492),(7,t9493),(8,t9494),(9,t9495)])
theorem t2903_ok : checkTreeNode 11 72 6 [1,3,0,0,0,5,2,0,0,0] [] [] t2903 = true := by
  dsimp only [t2903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9489_ok,t9490_ok,t9491_ok,t9492_ok,t9493_ok,t9494_ok,t9495_ok]
  decide +kernel
end Pure11L72
