import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229989 : CertTree := (.conflictDup 4 7 7 10)
theorem t229989_ok : checkTreeNode 11 72 18 [1,6,9,11,10,4,8,17,2,3] [13] [] t229989 = true := by
  decide +kernel
def t229988 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229988_ok : checkTreeNode 11 72 18 [1,6,9,11,10,4,8,0,2,3] [17,13] [] t229988 = true := by
  decide +kernel
def t229987 : CertTree := (.conflictDup 4 7 7 10)
theorem t229987_ok : checkTreeNode 11 72 18 [1,6,9,11,8,4,10,17,2,3] [13] [] t229987 = true := by
  decide +kernel
def t229986 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229986_ok : checkTreeNode 11 72 18 [1,6,9,11,8,4,10,0,2,3] [17,13] [] t229986 = true := by
  decide +kernel
def t228961 : CertTree := (.branch false t229988 [(7,t229989)])
theorem t228961_ok : checkTreeNode 11 72 17 [1,6,9,11,10,4,8,0,2,3] [13] [] t228961 = true := by
  dsimp only [t228961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229988_ok,t229989_ok]
  decide +kernel
def t228960 : CertTree := (.branch false t229986 [(7,t229987)])
theorem t228960_ok : checkTreeNode 11 72 17 [1,6,9,11,8,4,10,0,2,3] [13] [] t228960 = true := by
  dsimp only [t228960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229986_ok,t229987_ok]
  decide +kernel
def t226711 : CertTree := (.conflictDup 3 6 6 9)
theorem t226711_ok : checkTreeNode 11 72 16 [1,6,11,9,12,4,15,8,2,3] [14] [] t226711 = true := by
  decide +kernel
def t226710 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226710_ok : checkTreeNode 11 72 16 [1,6,11,9,12,4,0,8,2,3] [15,14] [] t226710 = true := by
  decide +kernel
def t226709 : CertTree := (.conflictDup 2 4 7 10)
theorem t226709_ok : checkTreeNode 11 72 16 [1,6,11,9,10,4,8,15,2,3] [13] [] t226709 = true := by
  decide +kernel
def t226708 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226708_ok : checkTreeNode 11 72 16 [1,6,11,9,10,4,8,0,2,3] [15,13] [] t226708 = true := by
  decide +kernel
def t226707 : CertTree := (.advance 0 3 t228961)
theorem t226707_ok : checkTreeNode 11 72 16 [1,6,9,11,10,4,8,0,2,3] [13] [] t226707 = true := by
  dsimp only [t226707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228961_ok]
  decide +kernel
def t226706 : CertTree := (.conflictDup 1 4 6 10)
theorem t226706_ok : checkTreeNode 11 72 16 [1,6,13,10,8,4,15,9,2,3] [] [] t226706 = true := by
  decide +kernel
def t226705 : CertTree := (.dual 1 [] [])
theorem t226705_ok : checkTreeNode 11 72 16 [1,6,13,10,8,4,0,9,2,3] [15] [] t226705 = true := by
  decide +kernel
def t226704 : CertTree := (.conflictDup 1 4 6 10)
theorem t226704_ok : checkTreeNode 11 72 16 [1,6,10,13,8,4,15,9,2,3] [] [] t226704 = true := by
  decide +kernel
def t226703 : CertTree := (.dual 1 [] [])
theorem t226703_ok : checkTreeNode 11 72 16 [1,6,10,13,8,4,0,9,2,3] [15] [] t226703 = true := by
  decide +kernel
def t226702 : CertTree := (.advance 0 3 t228960)
theorem t226702_ok : checkTreeNode 11 72 16 [1,6,9,11,8,4,10,0,2,3] [13] [] t226702 = true := by
  dsimp only [t226702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228960_ok]
  decide +kernel
def t226701 : CertTree := (.conflictDup 2 4 7 10)
theorem t226701_ok : checkTreeNode 11 72 16 [1,6,12,8,9,4,10,15,2,3] [11] [] t226701 = true := by
  decide +kernel
def t226700 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226700_ok : checkTreeNode 11 72 16 [1,6,12,8,9,4,10,0,2,3] [15,11] [] t226700 = true := by
  decide +kernel
def t222296 : CertTree := (.conflictDup 1 4 6 10)
theorem t222296_ok : checkTreeNode 11 72 15 [1,6,12,9,11,4,14,8,2,3] [] [] t222296 = true := by
  decide +kernel
def t222295 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t222295_ok : checkTreeNode 11 72 15 [1,6,12,9,11,4,0,8,2,3] [14] [] t222295 = true := by
  decide +kernel
def t222294 : CertTree := (.conflictDup 0 4 6 10)
theorem t222294_ok : checkTreeNode 11 72 15 [1,6,11,9,12,4,14,8,2,3] [] [] t222294 = true := by
  decide +kernel
def t222293 : CertTree := (.branch false t226710 [(6,t226711)])
theorem t222293_ok : checkTreeNode 11 72 15 [1,6,11,9,12,4,0,8,2,3] [14] [] t222293 = true := by
  dsimp only [t222293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226710_ok,t226711_ok]
  decide +kernel
def t222292 : CertTree := (.branch false t226708 [(7,t226709)])
theorem t222292_ok : checkTreeNode 11 72 15 [1,6,11,9,10,4,8,0,2,3] [13] [] t222292 = true := by
  dsimp only [t222292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226708_ok,t226709_ok]
  decide +kernel
def t222291 : CertTree := (.conflictDup 2 4 7 10)
theorem t222291_ok : checkTreeNode 11 72 15 [1,6,10,9,11,4,8,14,2,3] [13] [] t222291 = true := by
  decide +kernel
def t222290 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222290_ok : checkTreeNode 11 72 15 [1,6,10,9,11,4,8,0,2,3] [14,13] [] t222290 = true := by
  decide +kernel
def t222289 : CertTree := (.advance 1 3 t226707)
theorem t222289_ok : checkTreeNode 11 72 15 [1,6,9,11,10,4,8,0,2,3] [13] [] t222289 = true := by
  dsimp only [t222289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226707_ok]
  decide +kernel
def t222288 : CertTree := (.branch false t226705 [(6,t226706)])
theorem t222288_ok : checkTreeNode 11 72 15 [1,6,13,10,8,4,0,9,2,3] [] [] t222288 = true := by
  dsimp only [t222288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226705_ok,t226706_ok]
  decide +kernel
def t222287 : CertTree := (.branch false t226703 [(6,t226704)])
theorem t222287_ok : checkTreeNode 11 72 15 [1,6,10,13,8,4,0,9,2,3] [] [] t222287 = true := by
  dsimp only [t222287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226703_ok,t226704_ok]
  decide +kernel
def t222286 : CertTree := (.conflictDup 1 3 7 10)
theorem t222286_ok : checkTreeNode 11 72 15 [1,6,13,9,8,4,11,14,2,3] [10] [] t222286 = true := by
  decide +kernel
def t222285 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222285_ok : checkTreeNode 11 72 15 [1,6,13,9,8,4,11,0,2,3] [14,10] [] t222285 = true := by
  decide +kernel
def t222284 : CertTree := (.advance 1 3 t226702)
theorem t222284_ok : checkTreeNode 11 72 15 [1,6,9,11,8,4,10,0,2,3] [13] [] t222284 = true := by
  dsimp only [t222284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226702_ok]
  decide +kernel
def t222283 : CertTree := (.branch false t226700 [(7,t226701)])
theorem t222283_ok : checkTreeNode 11 72 15 [1,6,12,8,9,4,10,0,2,3] [11] [] t222283 = true := by
  dsimp only [t222283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226700_ok,t226701_ok]
  decide +kernel
def t222282 : CertTree := (.conflictDup 0 3 7 10)
theorem t222282_ok : checkTreeNode 11 72 15 [1,6,12,8,9,4,11,14,2,3] [10] [] t222282 = true := by
  decide +kernel
def t222281 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222281_ok : checkTreeNode 11 72 15 [1,6,12,8,9,4,11,0,2,3] [14,10] [] t222281 = true := by
  decide +kernel
def t212059 : CertTree := (.branch false t222295 [(6,t222296)])
theorem t212059_ok : checkTreeNode 11 72 14 [1,6,12,9,11,4,0,8,2,3] [] [] t212059 = true := by
  dsimp only [t212059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222295_ok,t222296_ok]
  decide +kernel
def t212058 : CertTree := (.branch false t222293 [(6,t222294)])
theorem t212058_ok : checkTreeNode 11 72 14 [1,6,11,9,12,4,0,8,2,3] [] [] t212058 = true := by
  dsimp only [t212058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222293_ok,t222294_ok]
  decide +kernel
def t212057 : CertTree := (.conflictDup 4 6 6 8)
theorem t212057_ok : checkTreeNode 11 72 14 [1,6,0,10,13,4,8,9,2,3] [] [] t212057 = true := by
  decide +kernel
def t212056 : CertTree := (.conflictDup 1 3 6 9)
theorem t212056_ok : checkTreeNode 11 72 14 [1,6,13,10,0,4,8,9,2,3] [] [] t212056 = true := by
  decide +kernel
def t212055 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t212055_ok : checkTreeNode 11 72 14 [1,6,0,10,0,4,8,9,2,3] [13] [] t212055 = true := by
  decide +kernel
def t212054 : CertTree := (.conflictDup 0 3 7 10)
theorem t212054_ok : checkTreeNode 11 72 14 [1,6,11,9,10,4,8,13,2,3] [] [] t212054 = true := by
  decide +kernel
def t212053 : CertTree := (.advance 4 6 t222292)
theorem t212053_ok : checkTreeNode 11 72 14 [1,6,11,9,10,4,8,0,2,3] [13] [] t212053 = true := by
  dsimp only [t212053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222292_ok]
  decide +kernel
def t212052 : CertTree := (.conflictDup 3 6 6 9)
theorem t212052_ok : checkTreeNode 11 72 14 [1,6,0,9,10,4,8,13,2,3] [11] [] t212052 = true := by
  decide +kernel
def t212051 : CertTree := (.conflictDup 2 4 4 7)
theorem t212051_ok : checkTreeNode 11 72 14 [1,6,13,9,10,4,8,0,2,3] [11] [] t212051 = true := by
  decide +kernel
def t212050 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212050_ok : checkTreeNode 11 72 14 [1,6,0,9,10,4,8,0,2,3] [13,11] [] t212050 = true := by
  decide +kernel
def t212049 : CertTree := (.conflictDup 4 6 7 9)
theorem t212049_ok : checkTreeNode 11 72 14 [1,6,10,9,11,4,8,13,2,3] [] [] t212049 = true := by
  decide +kernel
def t212048 : CertTree := (.branch false t222290 [(7,t222291)])
theorem t212048_ok : checkTreeNode 11 72 14 [1,6,10,9,11,4,8,0,2,3] [13] [] t212048 = true := by
  dsimp only [t212048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222290_ok,t222291_ok]
  decide +kernel
def t212047 : CertTree := (.conflictDup 0 4 6 10)
theorem t212047_ok : checkTreeNode 11 72 14 [1,6,10,9,0,4,8,13,2,3] [11] [] t212047 = true := by
  decide +kernel
def t212046 : CertTree := (.conflictDup 1 4 4 7)
theorem t212046_ok : checkTreeNode 11 72 14 [1,6,10,9,13,4,8,0,2,3] [11] [] t212046 = true := by
  decide +kernel
def t212045 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t212045_ok : checkTreeNode 11 72 14 [1,6,10,9,0,4,8,0,2,3] [13,11] [] t212045 = true := by
  decide +kernel
def t212044 : CertTree := (.conflictDup 4 6 7 9)
theorem t212044_ok : checkTreeNode 11 72 14 [1,6,0,9,11,4,8,13,2,3] [10] [] t212044 = true := by
  decide +kernel
def t212043 : CertTree := (.conflictDup 0 3 3 5)
theorem t212043_ok : checkTreeNode 11 72 14 [1,6,13,9,11,4,8,0,2,3] [10] [] t212043 = true := by
  decide +kernel
def t212042 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212042_ok : checkTreeNode 11 72 14 [1,6,0,9,11,4,8,0,2,3] [13,10] [] t212042 = true := by
  decide +kernel
def t212041 : CertTree := (.conflictDup 0 3 7 10)
theorem t212041_ok : checkTreeNode 11 72 14 [1,6,11,9,0,4,8,13,2,3] [10] [] t212041 = true := by
  decide +kernel
def t212040 : CertTree := (.conflictDup 1 3 4 6)
theorem t212040_ok : checkTreeNode 11 72 14 [1,6,11,9,13,4,8,0,2,3] [10] [] t212040 = true := by
  decide +kernel
def t212039 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t212039_ok : checkTreeNode 11 72 14 [1,6,11,9,0,4,8,0,2,3] [13,10] [] t212039 = true := by
  decide +kernel
def t212038 : CertTree := (.conflictDup 1 3 7 9)
theorem t212038_ok : checkTreeNode 11 72 14 [1,6,9,11,10,4,8,13,2,3] [] [] t212038 = true := by
  decide +kernel
def t212037 : CertTree := (.advance 4 6 t222289)
theorem t212037_ok : checkTreeNode 11 72 14 [1,6,9,11,10,4,8,0,2,3] [13] [] t212037 = true := by
  dsimp only [t212037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222289_ok]
  decide +kernel
def t212036 : CertTree := (.conflictDup 1 3 7 9)
theorem t212036_ok : checkTreeNode 11 72 14 [1,6,9,10,0,4,8,13,2,3] [11] [] t212036 = true := by
  decide +kernel
def t212035 : CertTree := (.conflictDup 1 4 4 7)
theorem t212035_ok : checkTreeNode 11 72 14 [1,6,9,10,13,4,8,0,2,3] [11] [] t212035 = true := by
  decide +kernel
def t212034 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t212034_ok : checkTreeNode 11 72 14 [1,6,9,10,0,4,8,0,2,3] [13,11] [] t212034 = true := by
  decide +kernel
def t212033 : CertTree := (.conflictDup 3 6 6 8)
theorem t212033_ok : checkTreeNode 11 72 14 [1,6,0,10,8,4,13,9,2,3] [] [] t212033 = true := by
  decide +kernel
def t212032 : CertTree := (.advance 7 10 t222288)
theorem t212032_ok : checkTreeNode 11 72 14 [1,6,13,10,8,4,0,9,2,3] [] [] t212032 = true := by
  dsimp only [t212032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222288_ok]
  decide +kernel
def t212031 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t212031_ok : checkTreeNode 11 72 14 [1,6,0,10,8,4,0,9,2,3] [13] [] t212031 = true := by
  decide +kernel
def t212030 : CertTree := (.conflictDup 0 3 5 7)
theorem t212030_ok : checkTreeNode 11 72 14 [1,6,10,0,8,4,13,9,2,3] [] [] t212030 = true := by
  decide +kernel
def t212029 : CertTree := (.advance 7 10 t222287)
theorem t212029_ok : checkTreeNode 11 72 14 [1,6,10,13,8,4,0,9,2,3] [] [] t212029 = true := by
  dsimp only [t212029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222287_ok]
  decide +kernel
def t212028 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t212028_ok : checkTreeNode 11 72 14 [1,6,10,0,8,4,0,9,2,3] [13] [] t212028 = true := by
  decide +kernel
def t212027 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t212027_ok : checkTreeNode 11 72 14 [1,6,0,9,8,4,10,13,2,3] [11] [] t212027 = true := by
  decide +kernel
def t212026 : CertTree := (.conflictDup 2 4 4 7)
theorem t212026_ok : checkTreeNode 11 72 14 [1,6,13,9,8,4,10,0,2,3] [11] [] t212026 = true := by
  decide +kernel
def t212025 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212025_ok : checkTreeNode 11 72 14 [1,6,0,9,8,4,10,0,2,3] [13,11] [] t212025 = true := by
  decide +kernel
def t212024 : CertTree := (.conflictDup 5 7 7 9)
theorem t212024_ok : checkTreeNode 11 72 14 [1,6,0,9,8,4,11,13,2,3] [10] [] t212024 = true := by
  decide +kernel
def t212023 : CertTree := (.branch false t222285 [(7,t222286)])
theorem t212023_ok : checkTreeNode 11 72 14 [1,6,13,9,8,4,11,0,2,3] [10] [] t212023 = true := by
  dsimp only [t212023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222285_ok,t222286_ok]
  decide +kernel
def t212022 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212022_ok : checkTreeNode 11 72 14 [1,6,0,9,8,4,11,0,2,3] [13,10] [] t212022 = true := by
  decide +kernel
def t212021 : CertTree := (.conflictDup 1 3 7 9)
theorem t212021_ok : checkTreeNode 11 72 14 [1,6,9,11,8,4,10,13,2,3] [] [] t212021 = true := by
  decide +kernel
def t212020 : CertTree := (.advance 5 7 t222284)
theorem t212020_ok : checkTreeNode 11 72 14 [1,6,9,11,8,4,10,0,2,3] [13] [] t212020 = true := by
  dsimp only [t212020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222284_ok]
  decide +kernel
def t212019 : CertTree := (.advance 5 7 t222283)
theorem t212019_ok : checkTreeNode 11 72 14 [1,6,12,8,9,4,10,0,2,3] [11] [] t212019 = true := by
  dsimp only [t212019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222283_ok]
  decide +kernel
def t212018 : CertTree := (.branch false t222281 [(7,t222282)])
theorem t212018_ok : checkTreeNode 11 72 14 [1,6,12,8,9,4,11,0,2,3] [10] [] t212018 = true := by
  dsimp only [t212018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222281_ok,t222282_ok]
  decide +kernel
def t191780 : CertTree := (.conflictDup 3 5 6 9)
theorem t191780_ok : checkTreeNode 11 72 13 [1,6,0,9,12,4,11,8,2,3] [] [] t191780 = true := by
  decide +kernel
def t191779 : CertTree := (.conflictDup 2 4 6 9)
theorem t191779_ok : checkTreeNode 11 72 13 [1,6,12,9,0,4,11,8,2,3] [] [] t191779 = true := by
  decide +kernel
def t191778 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t191778_ok : checkTreeNode 11 72 13 [1,6,0,9,0,4,11,8,2,3] [12] [] t191778 = true := by
  decide +kernel
def t191777 : CertTree := (.conflictDup 3 5 6 8)
theorem t191777_ok : checkTreeNode 11 72 13 [1,6,0,9,11,4,12,8,2,3] [] [] t191777 = true := by
  decide +kernel
def t191776 : CertTree := (.advance 7 10 t212059)
theorem t191776_ok : checkTreeNode 11 72 13 [1,6,12,9,11,4,0,8,2,3] [] [] t191776 = true := by
  dsimp only [t191776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212059_ok]
  decide +kernel
def t191775 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t191775_ok : checkTreeNode 11 72 13 [1,6,0,9,11,4,0,8,2,3] [12] [] t191775 = true := by
  decide +kernel
def t191774 : CertTree := (.conflictDup 2 4 6 8)
theorem t191774_ok : checkTreeNode 11 72 13 [1,6,11,9,0,4,12,8,2,3] [] [] t191774 = true := by
  decide +kernel
def t191773 : CertTree := (.advance 7 10 t212058)
theorem t191773_ok : checkTreeNode 11 72 13 [1,6,11,9,12,4,0,8,2,3] [] [] t191773 = true := by
  dsimp only [t191773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212058_ok]
  decide +kernel
def t191772 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t191772_ok : checkTreeNode 11 72 13 [1,6,11,9,0,4,0,8,2,3] [12] [] t191772 = true := by
  decide +kernel
def t191771 : CertTree := (.conflictDup 2 4 6 8)
theorem t191771_ok : checkTreeNode 11 72 13 [1,6,9,11,0,4,12,8,2,3] [] [] t191771 = true := by
  decide +kernel
def t191770 : CertTree := (.conflictDup 0 3 4 6)
theorem t191770_ok : checkTreeNode 11 72 13 [1,6,9,11,12,4,0,8,2,3] [] [] t191770 = true := by
  decide +kernel
def t191769 : CertTree := (.dual 8 [(1,p 0x2239cc3452902946),(1,p 0x447398314a),(2,p 0x739c294a)] [])
theorem t191769_ok : checkTreeNode 11 72 13 [1,6,9,11,0,4,0,8,2,3] [12] [] t191769 = true := by
  decide +kernel
def t191768 : CertTree := (.branch false t212055 [(2,t212056),(4,t212057)])
theorem t191768_ok : checkTreeNode 11 72 13 [1,6,0,10,0,4,8,9,2,3] [] [] t191768 = true := by
  dsimp only [t191768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212055_ok,t212056_ok,t212057_ok]
  decide +kernel
def t191767 : CertTree := (.branch false t212053 [(7,t212054)])
theorem t191767_ok : checkTreeNode 11 72 13 [1,6,11,9,10,4,8,0,2,3] [] [] t191767 = true := by
  dsimp only [t191767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212053_ok,t212054_ok]
  decide +kernel
def t191766 : CertTree := (.branch false t212050 [(2,t212051),(7,t212052)])
theorem t191766_ok : checkTreeNode 11 72 13 [1,6,0,9,10,4,8,0,2,3] [11] [] t191766 = true := by
  dsimp only [t191766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212050_ok,t212051_ok,t212052_ok]
  decide +kernel
def t191765 : CertTree := (.branch false t212048 [(7,t212049)])
theorem t191765_ok : checkTreeNode 11 72 13 [1,6,10,9,11,4,8,0,2,3] [] [] t191765 = true := by
  dsimp only [t191765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212048_ok,t212049_ok]
  decide +kernel
def t191764 : CertTree := (.branch false t212045 [(4,t212046),(7,t212047)])
theorem t191764_ok : checkTreeNode 11 72 13 [1,6,10,9,0,4,8,0,2,3] [11] [] t191764 = true := by
  dsimp only [t191764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212045_ok,t212046_ok,t212047_ok]
  decide +kernel
def t191763 : CertTree := (.branch false t212042 [(2,t212043),(7,t212044)])
theorem t191763_ok : checkTreeNode 11 72 13 [1,6,0,9,11,4,8,0,2,3] [10] [] t191763 = true := by
  dsimp only [t191763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212042_ok,t212043_ok,t212044_ok]
  decide +kernel
def t191762 : CertTree := (.branch false t212039 [(4,t212040),(7,t212041)])
theorem t191762_ok : checkTreeNode 11 72 13 [1,6,11,9,0,4,8,0,2,3] [10] [] t191762 = true := by
  dsimp only [t191762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212039_ok,t212040_ok,t212041_ok]
  decide +kernel
def t191761 : CertTree := (.branch false t212037 [(7,t212038)])
theorem t191761_ok : checkTreeNode 11 72 13 [1,6,9,11,10,4,8,0,2,3] [] [] t191761 = true := by
  dsimp only [t191761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212037_ok,t212038_ok]
  decide +kernel
def t191760 : CertTree := (.branch false t212034 [(4,t212035),(7,t212036)])
theorem t191760_ok : checkTreeNode 11 72 13 [1,6,9,10,0,4,8,0,2,3] [11] [] t191760 = true := by
  dsimp only [t191760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212034_ok,t212035_ok,t212036_ok]
  decide +kernel
def t191759 : CertTree := (.branch false t212031 [(2,t212032),(6,t212033)])
theorem t191759_ok : checkTreeNode 11 72 13 [1,6,0,10,8,4,0,9,2,3] [] [] t191759 = true := by
  dsimp only [t191759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212031_ok,t212032_ok,t212033_ok]
  decide +kernel
def t191758 : CertTree := (.branch false t212028 [(3,t212029),(6,t212030)])
theorem t191758_ok : checkTreeNode 11 72 13 [1,6,10,0,8,4,0,9,2,3] [] [] t191758 = true := by
  dsimp only [t191758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212028_ok,t212029_ok,t212030_ok]
  decide +kernel
def t191757 : CertTree := (.branch false t212025 [(2,t212026),(7,t212027)])
theorem t191757_ok : checkTreeNode 11 72 13 [1,6,0,9,8,4,10,0,2,3] [11] [] t191757 = true := by
  dsimp only [t191757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212025_ok,t212026_ok,t212027_ok]
  decide +kernel
def t191756 : CertTree := (.branch false t212022 [(2,t212023),(7,t212024)])
theorem t191756_ok : checkTreeNode 11 72 13 [1,6,0,9,8,4,11,0,2,3] [10] [] t191756 = true := by
  dsimp only [t191756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212022_ok,t212023_ok,t212024_ok]
  decide +kernel
def t191755 : CertTree := (.branch false t212020 [(7,t212021)])
theorem t191755_ok : checkTreeNode 11 72 13 [1,6,9,11,8,4,10,0,2,3] [] [] t191755 = true := by
  dsimp only [t191755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212020_ok,t212021_ok]
  decide +kernel
def t191754 : CertTree := (.conflictDup 0 4 5 8)
theorem t191754_ok : checkTreeNode 11 72 13 [1,6,10,8,0,4,12,9,2,3] [] [] t191754 = true := by
  decide +kernel
def t191753 : CertTree := (.conflictDup 1 3 4 6)
theorem t191753_ok : checkTreeNode 11 72 13 [1,6,10,8,12,4,0,9,2,3] [] [] t191753 = true := by
  decide +kernel
def t191752 : CertTree := (.dual 3 [(1,p 0xf1ce61a2948)] [])
theorem t191752_ok : checkTreeNode 11 72 13 [1,6,10,8,0,4,0,9,2,3] [12] [] t191752 = true := by
  decide +kernel
def t191751 : CertTree := (.conflictDup 4 6 7 9)
theorem t191751_ok : checkTreeNode 11 72 13 [1,6,0,8,10,4,9,12,2,3] [11] [] t191751 = true := by
  decide +kernel
def t191750 : CertTree := (.conflictDup 1 3 3 5)
theorem t191750_ok : checkTreeNode 11 72 13 [1,6,12,8,10,4,9,0,2,3] [11] [] t191750 = true := by
  decide +kernel
def t191749 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191749_ok : checkTreeNode 11 72 13 [1,6,0,8,10,4,9,0,2,3] [12,11] [] t191749 = true := by
  decide +kernel
def t191748 : CertTree := (.conflictDup 0 3 7 10)
theorem t191748_ok : checkTreeNode 11 72 13 [1,6,10,8,0,4,9,12,2,3] [11] [] t191748 = true := by
  decide +kernel
def t191747 : CertTree := (.conflictDup 0 4 4 7)
theorem t191747_ok : checkTreeNode 11 72 13 [1,6,10,8,12,4,9,0,2,3] [11] [] t191747 = true := by
  decide +kernel
def t191746 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191746_ok : checkTreeNode 11 72 13 [1,6,10,8,0,4,9,0,2,3] [12,11] [] t191746 = true := by
  decide +kernel
def t191745 : CertTree := (.conflictDup 3 6 6 9)
theorem t191745_ok : checkTreeNode 11 72 13 [1,6,0,8,11,4,9,12,2,3] [10] [] t191745 = true := by
  decide +kernel
def t191744 : CertTree := (.conflictDup 0 3 3 5)
theorem t191744_ok : checkTreeNode 11 72 13 [1,6,12,8,11,4,9,0,2,3] [10] [] t191744 = true := by
  decide +kernel
def t191743 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191743_ok : checkTreeNode 11 72 13 [1,6,0,8,11,4,9,0,2,3] [12,10] [] t191743 = true := by
  decide +kernel
def t191742 : CertTree := (.conflictDup 1 3 7 10)
theorem t191742_ok : checkTreeNode 11 72 13 [1,6,11,8,0,4,9,12,2,3] [10] [] t191742 = true := by
  decide +kernel
def t191741 : CertTree := (.conflictDup 1 4 4 7)
theorem t191741_ok : checkTreeNode 11 72 13 [1,6,11,8,12,4,9,0,2,3] [10] [] t191741 = true := by
  decide +kernel
def t191740 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191740_ok : checkTreeNode 11 72 13 [1,6,11,8,0,4,9,0,2,3] [12,10] [] t191740 = true := by
  decide +kernel
def t191739 : CertTree := (.conflictDup 3 5 7 10)
theorem t191739_ok : checkTreeNode 11 72 13 [1,6,0,8,9,4,10,12,2,3] [11] [] t191739 = true := by
  decide +kernel
def t191738 : CertTree := (.advance 4 6 t212019)
theorem t191738_ok : checkTreeNode 11 72 13 [1,6,12,8,9,4,10,0,2,3] [11] [] t191738 = true := by
  dsimp only [t191738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212019_ok]
  decide +kernel
def t191737 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191737_ok : checkTreeNode 11 72 13 [1,6,0,8,9,4,10,0,2,3] [12,11] [] t191737 = true := by
  decide +kernel
def t191736 : CertTree := (.conflictDup 3 5 7 10)
theorem t191736_ok : checkTreeNode 11 72 13 [1,6,0,8,9,4,11,12,2,3] [10] [] t191736 = true := by
  decide +kernel
def t191735 : CertTree := (.advance 4 6 t212018)
theorem t191735_ok : checkTreeNode 11 72 13 [1,6,12,8,9,4,11,0,2,3] [10] [] t191735 = true := by
  dsimp only [t191735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212018_ok]
  decide +kernel
def t191734 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191734_ok : checkTreeNode 11 72 13 [1,6,0,8,9,4,11,0,2,3] [12,10] [] t191734 = true := by
  decide +kernel
def t191733 : CertTree := (.conflictDup 2 4 7 10)
theorem t191733_ok : checkTreeNode 11 72 13 [1,6,9,8,0,4,10,12,2,3] [11] [] t191733 = true := by
  decide +kernel
def t191732 : CertTree := (.conflictDup 0 3 4 6)
theorem t191732_ok : checkTreeNode 11 72 13 [1,6,9,8,12,4,10,0,2,3] [11] [] t191732 = true := by
  decide +kernel
def t191731 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191731_ok : checkTreeNode 11 72 13 [1,6,9,8,0,4,10,0,2,3] [12,11] [] t191731 = true := by
  decide +kernel
def t191730 : CertTree := (.conflictDup 5 7 7 9)
theorem t191730_ok : checkTreeNode 11 72 13 [1,6,0,8,11,4,10,12,2,3] [9] [] t191730 = true := by
  decide +kernel
def t191729 : CertTree := (.conflictDup 0 3 3 5)
theorem t191729_ok : checkTreeNode 11 72 13 [1,6,12,8,11,4,10,0,2,3] [9] [] t191729 = true := by
  decide +kernel
def t191728 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191728_ok : checkTreeNode 11 72 13 [1,6,0,8,11,4,10,0,2,3] [12,9] [] t191728 = true := by
  decide +kernel
def t191727 : CertTree := (.conflictDup 1 3 7 10)
theorem t191727_ok : checkTreeNode 11 72 13 [1,6,11,8,0,4,10,12,2,3] [9] [] t191727 = true := by
  decide +kernel
def t191726 : CertTree := (.conflictDup 0 4 4 7)
theorem t191726_ok : checkTreeNode 11 72 13 [1,6,11,8,12,4,10,0,2,3] [9] [] t191726 = true := by
  decide +kernel
def t191725 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191725_ok : checkTreeNode 11 72 13 [1,6,11,8,0,4,10,0,2,3] [12,9] [] t191725 = true := by
  decide +kernel
def t191724 : CertTree := (.conflictDup 4 6 7 9)
theorem t191724_ok : checkTreeNode 11 72 13 [1,6,0,8,10,4,11,12,2,3] [9] [] t191724 = true := by
  decide +kernel
def t191723 : CertTree := (.conflictDup 1 3 3 5)
theorem t191723_ok : checkTreeNode 11 72 13 [1,6,12,8,10,4,11,0,2,3] [9] [] t191723 = true := by
  decide +kernel
def t191722 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191722_ok : checkTreeNode 11 72 13 [1,6,0,8,10,4,11,0,2,3] [12,9] [] t191722 = true := by
  decide +kernel
def t162399 : CertTree := (.branch false t191778 [(2,t191779),(4,t191780)])
theorem t162399_ok : checkTreeNode 11 72 12 [1,6,0,9,0,4,11,8,2,3] [] [] t162399 = true := by
  dsimp only [t162399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191778_ok,t191779_ok,t191780_ok]
  decide +kernel
def t162398 : CertTree := (.branch false t191775 [(2,t191776),(6,t191777)])
theorem t162398_ok : checkTreeNode 11 72 12 [1,6,0,9,11,4,0,8,2,3] [] [] t162398 = true := by
  dsimp only [t162398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191775_ok,t191776_ok,t191777_ok]
  decide +kernel
def t162397 : CertTree := (.branch false t191772 [(4,t191773),(6,t191774)])
theorem t162397_ok : checkTreeNode 11 72 12 [1,6,11,9,0,4,0,8,2,3] [] [] t162397 = true := by
  dsimp only [t162397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191772_ok,t191773_ok,t191774_ok]
  decide +kernel
def t162396 : CertTree := (.dual 10003 [(667,p 0x1528e61e314824418820c2),(2000,p 0xf1ce61a29481c318818c2)] [])
theorem t162396_ok : checkTreeNode 11 72 12 [1,6,0,9,0,4,0,8,2,3] [11] [] t162396 = true := by
  decide +kernel
def t162395 : CertTree := (.conflictDup 1 3 5 7)
theorem t162395_ok : checkTreeNode 11 72 12 [1,6,9,0,0,4,11,8,2,3] [] [] t162395 = true := by
  decide +kernel
def t162394 : CertTree := (.conflictDup 1 3 4 6)
theorem t162394_ok : checkTreeNode 11 72 12 [1,6,9,0,11,4,0,8,2,3] [] [] t162394 = true := by
  decide +kernel
def t162393 : CertTree := (.branch false t191769 [(4,t191770),(6,t191771)])
theorem t162393_ok : checkTreeNode 11 72 12 [1,6,9,11,0,4,0,8,2,3] [] [] t162393 = true := by
  dsimp only [t162393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191769_ok,t191770_ok,t191771_ok]
  decide +kernel
def t162392 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t162392_ok : checkTreeNode 11 72 12 [1,6,9,0,0,4,0,8,2,3] [11] [] t162392 = true := by
  decide +kernel
def t162391 : CertTree := (.advance 5 7 t191768)
theorem t162391_ok : checkTreeNode 11 72 12 [1,6,0,10,0,4,8,9,2,3] [] [] t162391 = true := by
  dsimp only [t162391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191768_ok]
  decide +kernel
def t162390 : CertTree := (.conflictDup 4 6 7 9)
theorem t162390_ok : checkTreeNode 11 72 12 [1,6,0,10,9,4,8,11,2,3] [] [] t162390 = true := by
  decide +kernel
def t162389 : CertTree := (.conflictDup 2 4 4 7)
theorem t162389_ok : checkTreeNode 11 72 12 [1,6,11,10,9,4,8,0,2,3] [] [] t162389 = true := by
  decide +kernel
def t162388 : CertTree := (.dual 2 [(1,p 0x942018c6),(1,p 0x18c6)] [])
theorem t162388_ok : checkTreeNode 11 72 12 [1,6,0,10,9,4,8,0,2,3] [11] [] t162388 = true := by
  decide +kernel
def t162387 : CertTree := (.conflictDup 1 3 7 10)
theorem t162387_ok : checkTreeNode 11 72 12 [1,6,10,0,9,4,8,11,2,3] [] [] t162387 = true := by
  decide +kernel
def t162386 : CertTree := (.conflictDup 2 4 4 7)
theorem t162386_ok : checkTreeNode 11 72 12 [1,6,10,11,9,4,8,0,2,3] [] [] t162386 = true := by
  decide +kernel
def t162385 : CertTree := (.dual 2 [(1,p 0x94202108),(1,p 0x2108)] [])
theorem t162385_ok : checkTreeNode 11 72 12 [1,6,10,0,9,4,8,0,2,3] [11] [] t162385 = true := by
  decide +kernel
def t162384 : CertTree := (.conflictDup 3 5 6 8)
theorem t162384_ok : checkTreeNode 11 72 12 [1,6,0,9,10,4,8,11,2,3] [] [] t162384 = true := by
  decide +kernel
def t162383 : CertTree := (.advance 5 7 t191767)
theorem t162383_ok : checkTreeNode 11 72 12 [1,6,11,9,10,4,8,0,2,3] [] [] t162383 = true := by
  dsimp only [t162383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191767_ok]
  decide +kernel
def t162382 : CertTree := (.advance 5 7 t191766)
theorem t162382_ok : checkTreeNode 11 72 12 [1,6,0,9,10,4,8,0,2,3] [11] [] t162382 = true := by
  dsimp only [t162382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191766_ok]
  decide +kernel
def t162381 : CertTree := (.conflictDup 1 3 7 10)
theorem t162381_ok : checkTreeNode 11 72 12 [1,6,10,9,0,4,8,11,2,3] [] [] t162381 = true := by
  decide +kernel
def t162380 : CertTree := (.advance 5 7 t191765)
theorem t162380_ok : checkTreeNode 11 72 12 [1,6,10,9,11,4,8,0,2,3] [] [] t162380 = true := by
  dsimp only [t162380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191765_ok]
  decide +kernel
def t162379 : CertTree := (.advance 5 7 t191764)
theorem t162379_ok : checkTreeNode 11 72 12 [1,6,10,9,0,4,8,0,2,3] [11] [] t162379 = true := by
  dsimp only [t162379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191764_ok]
  decide +kernel
def t162378 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t162378_ok : checkTreeNode 11 72 12 [1,6,0,9,0,4,8,11,2,3] [10] [] t162378 = true := by
  decide +kernel
def t162377 : CertTree := (.advance 5 7 t191763)
theorem t162377_ok : checkTreeNode 11 72 12 [1,6,0,9,11,4,8,0,2,3] [10] [] t162377 = true := by
  dsimp only [t162377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191763_ok]
  decide +kernel
def t162376 : CertTree := (.advance 5 7 t191762)
theorem t162376_ok : checkTreeNode 11 72 12 [1,6,11,9,0,4,8,0,2,3] [10] [] t162376 = true := by
  dsimp only [t162376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191762_ok]
  decide +kernel
def t162375 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t162375_ok : checkTreeNode 11 72 12 [1,6,0,9,0,4,8,0,2,3] [11,10] [] t162375 = true := by
  decide +kernel
def t162374 : CertTree := (.conflictDup 0 3 7 10)
theorem t162374_ok : checkTreeNode 11 72 12 [1,6,9,0,10,4,8,11,2,3] [] [] t162374 = true := by
  decide +kernel
def t162373 : CertTree := (.advance 5 7 t191761)
theorem t162373_ok : checkTreeNode 11 72 12 [1,6,9,11,10,4,8,0,2,3] [] [] t162373 = true := by
  dsimp only [t162373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191761_ok]
  decide +kernel
def t162372 : CertTree := (.dual 2 [(1,p 0x94202108),(1,p 0x2108)] [])
theorem t162372_ok : checkTreeNode 11 72 12 [1,6,9,0,10,4,8,0,2,3] [11] [] t162372 = true := by
  decide +kernel
def t162371 : CertTree := (.conflictDup 0 3 7 10)
theorem t162371_ok : checkTreeNode 11 72 12 [1,6,9,10,0,4,8,11,2,3] [] [] t162371 = true := by
  decide +kernel
def t162370 : CertTree := (.conflictDup 1 3 4 6)
theorem t162370_ok : checkTreeNode 11 72 12 [1,6,9,10,11,4,8,0,2,3] [] [] t162370 = true := by
  decide +kernel
def t162369 : CertTree := (.advance 5 7 t191760)
theorem t162369_ok : checkTreeNode 11 72 12 [1,6,9,10,0,4,8,0,2,3] [11] [] t162369 = true := by
  dsimp only [t162369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191760_ok]
  decide +kernel
def t162368 : CertTree := (.advance 4 6 t191759)
theorem t162368_ok : checkTreeNode 11 72 12 [1,6,0,10,8,4,0,9,2,3] [] [] t162368 = true := by
  dsimp only [t162368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191759_ok]
  decide +kernel
def t162367 : CertTree := (.advance 4 6 t191758)
theorem t162367_ok : checkTreeNode 11 72 12 [1,6,10,0,8,4,0,9,2,3] [] [] t162367 = true := by
  dsimp only [t162367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191758_ok]
  decide +kernel
def t162366 : CertTree := (.conflictDup 5 7 7 9)
theorem t162366_ok : checkTreeNode 11 72 12 [1,6,0,10,8,4,9,11,2,3] [] [] t162366 = true := by
  decide +kernel
def t162365 : CertTree := (.conflictDup 2 4 4 7)
theorem t162365_ok : checkTreeNode 11 72 12 [1,6,11,10,8,4,9,0,2,3] [] [] t162365 = true := by
  decide +kernel
def t162364 : CertTree := (.dual 2 [(1,p 0x942018c6),(1,p 0x18c6)] [])
theorem t162364_ok : checkTreeNode 11 72 12 [1,6,0,10,8,4,9,0,2,3] [11] [] t162364 = true := by
  decide +kernel
def t162363 : CertTree := (.conflictDup 1 3 7 10)
theorem t162363_ok : checkTreeNode 11 72 12 [1,6,10,0,8,4,9,11,2,3] [] [] t162363 = true := by
  decide +kernel
def t162362 : CertTree := (.conflictDup 2 4 4 7)
theorem t162362_ok : checkTreeNode 11 72 12 [1,6,10,11,8,4,9,0,2,3] [] [] t162362 = true := by
  decide +kernel
def t162361 : CertTree := (.dual 5 [(1,p 0xa4202908),(1,p 0x94202908),(1,p 0x2108)] [])
theorem t162361_ok : checkTreeNode 11 72 12 [1,6,10,0,8,4,9,0,2,3] [11] [] t162361 = true := by
  decide +kernel
def t162360 : CertTree := (.conflictDup 3 6 6 8)
theorem t162360_ok : checkTreeNode 11 72 12 [1,6,0,9,8,4,10,11,2,3] [] [] t162360 = true := by
  decide +kernel
def t162359 : CertTree := (.conflictDup 1 3 3 5)
theorem t162359_ok : checkTreeNode 11 72 12 [1,6,11,9,8,4,10,0,2,3] [] [] t162359 = true := by
  decide +kernel
def t162358 : CertTree := (.advance 4 6 t191757)
theorem t162358_ok : checkTreeNode 11 72 12 [1,6,0,9,8,4,10,0,2,3] [11] [] t162358 = true := by
  dsimp only [t162358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191757_ok]
  decide +kernel
def t162357 : CertTree := (.dual 2 [(1,p 0x3c739818c6),(1,p 0x18c6)] [])
theorem t162357_ok : checkTreeNode 11 72 12 [1,6,0,9,8,4,0,11,2,3] [10] [] t162357 = true := by
  decide +kernel
def t162356 : CertTree := (.advance 4 6 t191756)
theorem t162356_ok : checkTreeNode 11 72 12 [1,6,0,9,8,4,11,0,2,3] [10] [] t162356 = true := by
  dsimp only [t162356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191756_ok]
  decide +kernel
def t162355 : CertTree := (.conflictDup 1 3 3 5)
theorem t162355_ok : checkTreeNode 11 72 12 [1,6,11,9,8,4,0,0,2,3] [10] [] t162355 = true := by
  decide +kernel
def t162354 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t162354_ok : checkTreeNode 11 72 12 [1,6,0,9,8,4,0,0,2,3] [11,10] [] t162354 = true := by
  decide +kernel
def t162353 : CertTree := (.conflictDup 0 3 7 10)
theorem t162353_ok : checkTreeNode 11 72 12 [1,6,9,0,8,4,10,11,2,3] [] [] t162353 = true := by
  decide +kernel
def t162352 : CertTree := (.advance 4 6 t191755)
theorem t162352_ok : checkTreeNode 11 72 12 [1,6,9,11,8,4,10,0,2,3] [] [] t162352 = true := by
  dsimp only [t162352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191755_ok]
  decide +kernel
def t162351 : CertTree := (.dual 5 [(1,p 0xa4202908),(1,p 0x94202908),(1,p 0x2108)] [])
theorem t162351_ok : checkTreeNode 11 72 12 [1,6,9,0,8,4,10,0,2,3] [11] [] t162351 = true := by
  decide +kernel
def t162350 : CertTree := (.conflictDup 0 3 7 10)
theorem t162350_ok : checkTreeNode 11 72 12 [1,6,9,10,8,4,0,11,2,3] [] [] t162350 = true := by
  decide +kernel
def t162349 : CertTree := (.conflictDup 1 3 5 7)
theorem t162349_ok : checkTreeNode 11 72 12 [1,6,9,10,8,4,11,0,2,3] [] [] t162349 = true := by
  decide +kernel
def t162348 : CertTree := (.dual 9 [(1,p 0x153c739839ca),(2,p 0xa9e39cc)] [])
theorem t162348_ok : checkTreeNode 11 72 12 [1,6,9,10,8,4,0,0,2,3] [11] [] t162348 = true := by
  decide +kernel
def t162347 : CertTree := (.branch false t191752 [(4,t191753),(6,t191754)])
theorem t162347_ok : checkTreeNode 11 72 12 [1,6,10,8,0,4,0,9,2,3] [] [] t162347 = true := by
  dsimp only [t162347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191752_ok,t191753_ok,t191754_ok]
  decide +kernel
def t162346 : CertTree := (.conflictDup 4 6 7 10)
theorem t162346_ok : checkTreeNode 11 72 12 [1,6,0,8,11,4,9,10,2,3] [] [] t162346 = true := by
  decide +kernel
def t162345 : CertTree := (.conflictDup 2 4 6 8)
theorem t162345_ok : checkTreeNode 11 72 12 [1,6,11,8,0,4,9,10,2,3] [] [] t162345 = true := by
  decide +kernel
def t162344 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t162344_ok : checkTreeNode 11 72 12 [1,6,0,8,0,4,9,10,2,3] [11] [] t162344 = true := by
  decide +kernel
def t162343 : CertTree := (.conflictDup 5 7 7 9)
theorem t162343_ok : checkTreeNode 11 72 12 [1,6,0,8,10,4,9,11,2,3] [] [] t162343 = true := by
  decide +kernel
def t162342 : CertTree := (.conflictDup 0 3 3 5)
theorem t162342_ok : checkTreeNode 11 72 12 [1,6,11,8,10,4,9,0,2,3] [] [] t162342 = true := by
  decide +kernel
def t162341 : CertTree := (.branch false t191749 [(2,t191750),(7,t191751)])
theorem t162341_ok : checkTreeNode 11 72 12 [1,6,0,8,10,4,9,0,2,3] [11] [] t162341 = true := by
  dsimp only [t162341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191749_ok,t191750_ok,t191751_ok]
  decide +kernel
def t162340 : CertTree := (.conflictDup 1 3 7 10)
theorem t162340_ok : checkTreeNode 11 72 12 [1,6,10,8,0,4,9,11,2,3] [] [] t162340 = true := by
  decide +kernel
def t162339 : CertTree := (.conflictDup 1 4 4 7)
theorem t162339_ok : checkTreeNode 11 72 12 [1,6,10,8,11,4,9,0,2,3] [] [] t162339 = true := by
  decide +kernel
def t162338 : CertTree := (.branch false t191746 [(4,t191747),(7,t191748)])
theorem t162338_ok : checkTreeNode 11 72 12 [1,6,10,8,0,4,9,0,2,3] [11] [] t162338 = true := by
  dsimp only [t162338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191746_ok,t191747_ok,t191748_ok]
  decide +kernel
def t162337 : CertTree := (.conflictDup 5 7 7 9)
theorem t162337_ok : checkTreeNode 11 72 12 [1,6,0,8,0,4,9,11,2,3] [10] [] t162337 = true := by
  decide +kernel
def t162336 : CertTree := (.branch false t191743 [(2,t191744),(7,t191745)])
theorem t162336_ok : checkTreeNode 11 72 12 [1,6,0,8,11,4,9,0,2,3] [10] [] t162336 = true := by
  dsimp only [t162336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191743_ok,t191744_ok,t191745_ok]
  decide +kernel
def t162335 : CertTree := (.branch false t191740 [(4,t191741),(7,t191742)])
theorem t162335_ok : checkTreeNode 11 72 12 [1,6,11,8,0,4,9,0,2,3] [10] [] t162335 = true := by
  dsimp only [t162335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191740_ok,t191741_ok,t191742_ok]
  decide +kernel
def t162334 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t162334_ok : checkTreeNode 11 72 12 [1,6,0,8,0,4,9,0,2,3] [11,10] [] t162334 = true := by
  decide +kernel
def t162333 : CertTree := (.conflictDup 5 7 7 10)
theorem t162333_ok : checkTreeNode 11 72 12 [1,6,0,8,9,4,11,10,2,3] [] [] t162333 = true := by
  decide +kernel
def t162332 : CertTree := (.conflictDup 1 3 3 5)
theorem t162332_ok : checkTreeNode 11 72 12 [1,6,11,8,9,4,0,10,2,3] [] [] t162332 = true := by
  decide +kernel
def t162331 : CertTree := (.dual 2 [(1,p 0x3c739818c6),(1,p 0x18c6)] [])
theorem t162331_ok : checkTreeNode 11 72 12 [1,6,0,8,9,4,0,10,2,3] [11] [] t162331 = true := by
  decide +kernel
def t162330 : CertTree := (.conflictDup 4 6 7 9)
theorem t162330_ok : checkTreeNode 11 72 12 [1,6,0,8,9,4,10,11,2,3] [] [] t162330 = true := by
  decide +kernel
def t162329 : CertTree := (.conflictDup 1 3 3 5)
theorem t162329_ok : checkTreeNode 11 72 12 [1,6,11,8,9,4,10,0,2,3] [] [] t162329 = true := by
  decide +kernel
def t162328 : CertTree := (.branch false t191737 [(2,t191738),(7,t191739)])
theorem t162328_ok : checkTreeNode 11 72 12 [1,6,0,8,9,4,10,0,2,3] [11] [] t162328 = true := by
  dsimp only [t162328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191737_ok,t191738_ok,t191739_ok]
  decide +kernel
def t162327 : CertTree := (.conflictDup 4 6 7 9)
theorem t162327_ok : checkTreeNode 11 72 12 [1,6,0,8,9,4,0,11,2,3] [10] [] t162327 = true := by
  decide +kernel
def t162326 : CertTree := (.branch false t191734 [(2,t191735),(7,t191736)])
theorem t162326_ok : checkTreeNode 11 72 12 [1,6,0,8,9,4,11,0,2,3] [10] [] t162326 = true := by
  dsimp only [t162326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191734_ok,t191735_ok,t191736_ok]
  decide +kernel
def t162325 : CertTree := (.conflictDup 1 3 3 5)
theorem t162325_ok : checkTreeNode 11 72 12 [1,6,11,8,9,4,0,0,2,3] [10] [] t162325 = true := by
  decide +kernel
def t162324 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t162324_ok : checkTreeNode 11 72 12 [1,6,0,8,9,4,0,0,2,3] [11,10] [] t162324 = true := by
  decide +kernel
def t162323 : CertTree := (.conflictDup 0 3 7 10)
theorem t162323_ok : checkTreeNode 11 72 12 [1,6,9,8,0,4,10,11,2,3] [] [] t162323 = true := by
  decide +kernel
def t162322 : CertTree := (.conflictDup 1 3 4 6)
theorem t162322_ok : checkTreeNode 11 72 12 [1,6,9,8,11,4,10,0,2,3] [] [] t162322 = true := by
  decide +kernel
def t162321 : CertTree := (.branch false t191731 [(4,t191732),(7,t191733)])
theorem t162321_ok : checkTreeNode 11 72 12 [1,6,9,8,0,4,10,0,2,3] [11] [] t162321 = true := by
  dsimp only [t162321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191731_ok,t191732_ok,t191733_ok]
  decide +kernel
def t162320 : CertTree := (.conflictDup 0 3 7 10)
theorem t162320_ok : checkTreeNode 11 72 12 [1,6,9,8,10,4,0,11,2,3] [] [] t162320 = true := by
  decide +kernel
def t162319 : CertTree := (.conflictDup 1 3 5 7)
theorem t162319_ok : checkTreeNode 11 72 12 [1,6,9,8,10,4,11,0,2,3] [] [] t162319 = true := by
  decide +kernel
def t162318 : CertTree := (.dual 9 [(1,p 0x153c739839ca),(2,p 0xa9e39cc)] [])
theorem t162318_ok : checkTreeNode 11 72 12 [1,6,9,8,10,4,0,0,2,3] [11] [] t162318 = true := by
  decide +kernel
def t162317 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t162317_ok : checkTreeNode 11 72 12 [1,6,0,8,0,4,10,11,2,3] [9] [] t162317 = true := by
  decide +kernel
def t162316 : CertTree := (.branch false t191728 [(2,t191729),(7,t191730)])
theorem t162316_ok : checkTreeNode 11 72 12 [1,6,0,8,11,4,10,0,2,3] [9] [] t162316 = true := by
  dsimp only [t162316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191728_ok,t191729_ok,t191730_ok]
  decide +kernel
def t162315 : CertTree := (.branch false t191725 [(4,t191726),(7,t191727)])
theorem t162315_ok : checkTreeNode 11 72 12 [1,6,11,8,0,4,10,0,2,3] [9] [] t162315 = true := by
  dsimp only [t162315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191725_ok,t191726_ok,t191727_ok]
  decide +kernel
def t162314 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t162314_ok : checkTreeNode 11 72 12 [1,6,0,8,0,4,10,0,2,3] [11,9] [] t162314 = true := by
  decide +kernel
def t162313 : CertTree := (.dual 4 [(1,p 0x1e39cc1c318818c2),(1,p 0x3c739818c6)] [])
theorem t162313_ok : checkTreeNode 11 72 12 [1,6,0,8,10,4,0,11,2,3] [9] [] t162313 = true := by
  decide +kernel
def t162312 : CertTree := (.branch false t191722 [(2,t191723),(7,t191724)])
theorem t162312_ok : checkTreeNode 11 72 12 [1,6,0,8,10,4,11,0,2,3] [9] [] t162312 = true := by
  dsimp only [t162312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191722_ok,t191723_ok,t191724_ok]
  decide +kernel
def t162311 : CertTree := (.conflictDup 0 3 3 5)
theorem t162311_ok : checkTreeNode 11 72 12 [1,6,11,8,10,4,0,0,2,3] [9] [] t162311 = true := by
  decide +kernel
def t162310 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t162310_ok : checkTreeNode 11 72 12 [1,6,0,8,10,4,0,0,2,3] [11,9] [] t162310 = true := by
  decide +kernel
def t162309 : CertTree := (.conflictDup 5 7 7 9)
theorem t162309_ok : checkTreeNode 11 72 12 [1,6,8,10,0,4,9,11,2,3] [] [] t162309 = true := by
  decide +kernel
def t162308 : CertTree := (.conflictDup 1 4 4 7)
theorem t162308_ok : checkTreeNode 11 72 12 [1,6,8,10,11,4,9,0,2,3] [] [] t162308 = true := by
  decide +kernel
def t162307 : CertTree := (.dual 2 [(1,p 0x9420314a)] [])
theorem t162307_ok : checkTreeNode 11 72 12 [1,6,8,10,0,4,9,0,2,3] [11] [] t162307 = true := by
  decide +kernel
def t162306 : CertTree := (.conflictDup 4 6 7 9)
theorem t162306_ok : checkTreeNode 11 72 12 [1,6,8,10,9,4,0,11,2,3] [] [] t162306 = true := by
  decide +kernel
def t162305 : CertTree := (.conflictDup 0 3 5 7)
theorem t162305_ok : checkTreeNode 11 72 12 [1,6,8,10,9,4,11,0,2,3] [] [] t162305 = true := by
  decide +kernel
def t162304 : CertTree := (.dual 9 [(1,p 0x153c739839ca),(2,p 0xa9e39cc)] [])
theorem t162304_ok : checkTreeNode 11 72 12 [1,6,8,10,9,4,0,0,2,3] [11] [] t162304 = true := by
  decide +kernel
def t125979 : CertTree := (.branch false t162396 [(2,t162397),(4,t162398),(6,t162399)])
theorem t125979_ok : checkTreeNode 11 72 11 [1,6,0,9,0,4,0,8,2,3] [] [] t125979 = true := by
  dsimp only [t125979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162396_ok,t162397_ok,t162398_ok,t162399_ok]
  decide +kernel
def t125978 : CertTree := (.branch false t162392 [(3,t162393),(4,t162394),(6,t162395)])
theorem t125978_ok : checkTreeNode 11 72 11 [1,6,9,0,0,4,0,8,2,3] [] [] t125978 = true := by
  dsimp only [t125978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162392_ok,t162393_ok,t162394_ok,t162395_ok]
  decide +kernel
def t125977 : CertTree := (.conflictDup 4 6 7 10)
theorem t125977_ok : checkTreeNode 11 72 11 [1,6,0,0,10,4,8,9,2,3] [] [] t125977 = true := by
  decide +kernel
def t125976 : CertTree := (.advance 7 9 t162391)
theorem t125976_ok : checkTreeNode 11 72 11 [1,6,0,10,0,4,8,9,2,3] [] [] t125976 = true := by
  dsimp only [t125976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162391_ok]
  decide +kernel
def t125975 : CertTree := (.conflictDup 0 3 6 8)
theorem t125975_ok : checkTreeNode 11 72 11 [1,6,10,0,0,4,8,9,2,3] [] [] t125975 = true := by
  decide +kernel
def t125974 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t125974_ok : checkTreeNode 11 72 11 [1,6,0,0,0,4,8,9,2,3] [10] [] t125974 = true := by
  decide +kernel
def t125973 : CertTree := (.conflictDup 5 7 7 9)
theorem t125973_ok : checkTreeNode 11 72 11 [1,6,0,0,9,4,8,10,2,3] [] [] t125973 = true := by
  decide +kernel
def t125972 : CertTree := (.branch false t162388 [(2,t162389),(7,t162390)])
theorem t125972_ok : checkTreeNode 11 72 11 [1,6,0,10,9,4,8,0,2,3] [] [] t125972 = true := by
  dsimp only [t125972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162388_ok,t162389_ok,t162390_ok]
  decide +kernel
def t125971 : CertTree := (.branch false t162385 [(3,t162386),(7,t162387)])
theorem t125971_ok : checkTreeNode 11 72 11 [1,6,10,0,9,4,8,0,2,3] [] [] t125971 = true := by
  dsimp only [t125971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162385_ok,t162386_ok,t162387_ok]
  decide +kernel
def t125970 : CertTree := (.dual 2 [(1,p 0x25081218c6),(1,p 0x1218c6)] [])
theorem t125970_ok : checkTreeNode 11 72 11 [1,6,0,0,9,4,8,0,2,3] [10] [] t125970 = true := by
  decide +kernel
def t125969 : CertTree := (.conflictDup 5 7 7 9)
theorem t125969_ok : checkTreeNode 11 72 11 [1,6,0,9,0,4,8,10,2,3] [] [] t125969 = true := by
  decide +kernel
def t125968 : CertTree := (.branch false t162382 [(2,t162383),(7,t162384)])
theorem t125968_ok : checkTreeNode 11 72 11 [1,6,0,9,10,4,8,0,2,3] [] [] t125968 = true := by
  dsimp only [t125968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162382_ok,t162383_ok,t162384_ok]
  decide +kernel
def t125967 : CertTree := (.branch false t162379 [(4,t162380),(7,t162381)])
theorem t125967_ok : checkTreeNode 11 72 11 [1,6,10,9,0,4,8,0,2,3] [] [] t125967 = true := by
  dsimp only [t125967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162379_ok,t162380_ok,t162381_ok]
  decide +kernel
def t125966 : CertTree := (.branch false t162375 [(2,t162376),(4,t162377),(7,t162378)])
theorem t125966_ok : checkTreeNode 11 72 11 [1,6,0,9,0,4,8,0,2,3] [10] [] t125966 = true := by
  dsimp only [t125966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162375_ok,t162376_ok,t162377_ok,t162378_ok]
  decide +kernel
def t125965 : CertTree := (.conflictDup 1 3 7 10)
theorem t125965_ok : checkTreeNode 11 72 11 [1,6,9,0,0,4,8,10,2,3] [] [] t125965 = true := by
  decide +kernel
def t125964 : CertTree := (.branch false t162372 [(3,t162373),(7,t162374)])
theorem t125964_ok : checkTreeNode 11 72 11 [1,6,9,0,10,4,8,0,2,3] [] [] t125964 = true := by
  dsimp only [t125964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162372_ok,t162373_ok,t162374_ok]
  decide +kernel
def t125963 : CertTree := (.branch false t162369 [(4,t162370),(7,t162371)])
theorem t125963_ok : checkTreeNode 11 72 11 [1,6,9,10,0,4,8,0,2,3] [] [] t125963 = true := by
  dsimp only [t125963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162369_ok,t162370_ok,t162371_ok]
  decide +kernel
def t125962 : CertTree := (.dual 2 [(1,p 0x25081a2108)] [])
theorem t125962_ok : checkTreeNode 11 72 11 [1,6,9,0,0,4,8,0,2,3] [10] [] t125962 = true := by
  decide +kernel
def t125961 : CertTree := (.conflictDup 5 7 7 10)
theorem t125961_ok : checkTreeNode 11 72 11 [1,6,0,0,8,4,10,9,2,3] [] [] t125961 = true := by
  decide +kernel
def t125960 : CertTree := (.advance 7 9 t162368)
theorem t125960_ok : checkTreeNode 11 72 11 [1,6,0,10,8,4,0,9,2,3] [] [] t125960 = true := by
  dsimp only [t125960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162368_ok]
  decide +kernel
def t125959 : CertTree := (.advance 7 9 t162367)
theorem t125959_ok : checkTreeNode 11 72 11 [1,6,10,0,8,4,0,9,2,3] [] [] t125959 = true := by
  dsimp only [t125959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162367_ok]
  decide +kernel
def t125958 : CertTree := (.dual 2 [(2,p 0x1218c6)] [])
theorem t125958_ok : checkTreeNode 11 72 11 [1,6,0,0,8,4,0,9,2,3] [10] [] t125958 = true := by
  decide +kernel
def t125957 : CertTree := (.conflictDup 4 6 7 9)
theorem t125957_ok : checkTreeNode 11 72 11 [1,6,0,0,8,4,9,10,2,3] [] [] t125957 = true := by
  decide +kernel
def t125956 : CertTree := (.branch false t162364 [(2,t162365),(7,t162366)])
theorem t125956_ok : checkTreeNode 11 72 11 [1,6,0,10,8,4,9,0,2,3] [] [] t125956 = true := by
  dsimp only [t125956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162364_ok,t162365_ok,t162366_ok]
  decide +kernel
def t125955 : CertTree := (.branch false t162361 [(3,t162362),(7,t162363)])
theorem t125955_ok : checkTreeNode 11 72 11 [1,6,10,0,8,4,9,0,2,3] [] [] t125955 = true := by
  dsimp only [t125955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162361_ok,t162362_ok,t162363_ok]
  decide +kernel
def t125954 : CertTree := (.dual 2 [(1,p 0x25081218c6),(1,p 0x1218c6)] [])
theorem t125954_ok : checkTreeNode 11 72 11 [1,6,0,0,8,4,9,0,2,3] [10] [] t125954 = true := by
  decide +kernel
def t125953 : CertTree := (.conflictDup 4 6 7 9)
theorem t125953_ok : checkTreeNode 11 72 11 [1,6,0,9,8,4,0,10,2,3] [] [] t125953 = true := by
  decide +kernel
def t125952 : CertTree := (.branch false t162358 [(2,t162359),(7,t162360)])
theorem t125952_ok : checkTreeNode 11 72 11 [1,6,0,9,8,4,10,0,2,3] [] [] t125952 = true := by
  dsimp only [t125952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162358_ok,t162359_ok,t162360_ok]
  decide +kernel
def t125951 : CertTree := (.conflictDup 0 3 3 5)
theorem t125951_ok : checkTreeNode 11 72 11 [1,6,10,9,8,4,0,0,2,3] [] [] t125951 = true := by
  decide +kernel
def t125950 : CertTree := (.branch false t162354 [(2,t162355),(6,t162356),(7,t162357)])
theorem t125950_ok : checkTreeNode 11 72 11 [1,6,0,9,8,4,0,0,2,3] [10] [] t125950 = true := by
  dsimp only [t125950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162354_ok,t162355_ok,t162356_ok,t162357_ok]
  decide +kernel
def t125949 : CertTree := (.conflictDup 1 3 7 10)
theorem t125949_ok : checkTreeNode 11 72 11 [1,6,9,0,8,4,0,10,2,3] [] [] t125949 = true := by
  decide +kernel
def t125948 : CertTree := (.branch false t162351 [(3,t162352),(7,t162353)])
theorem t125948_ok : checkTreeNode 11 72 11 [1,6,9,0,8,4,10,0,2,3] [] [] t125948 = true := by
  dsimp only [t125948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162351_ok,t162352_ok,t162353_ok]
  decide +kernel
def t125947 : CertTree := (.branch false t162348 [(6,t162349),(7,t162350)])
theorem t125947_ok : checkTreeNode 11 72 11 [1,6,9,10,8,4,0,0,2,3] [] [] t125947 = true := by
  dsimp only [t125947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162348_ok,t162349_ok,t162350_ok]
  decide +kernel
def t125946 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t125946_ok : checkTreeNode 11 72 11 [1,6,9,0,8,4,0,0,2,3] [10] [] t125946 = true := by
  decide +kernel
def t125945 : CertTree := (.conflictDup 5 7 7 10)
theorem t125945_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,10,9,2,3] [] [] t125945 = true := by
  decide +kernel
def t125944 : CertTree := (.conflictDup 4 6 7 10)
theorem t125944_ok : checkTreeNode 11 72 11 [1,6,0,8,10,4,0,9,2,3] [] [] t125944 = true := by
  decide +kernel
def t125943 : CertTree := (.advance 7 9 t162347)
theorem t125943_ok : checkTreeNode 11 72 11 [1,6,10,8,0,4,0,9,2,3] [] [] t125943 = true := by
  dsimp only [t125943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162347_ok]
  decide +kernel
def t125942 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t125942_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,0,9,2,3] [10] [] t125942 = true := by
  decide +kernel
def t125941 : CertTree := (.branch false t162344 [(2,t162345),(4,t162346)])
theorem t125941_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,9,10,2,3] [] [] t125941 = true := by
  dsimp only [t125941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162344_ok,t162345_ok,t162346_ok]
  decide +kernel
def t125940 : CertTree := (.branch false t162341 [(2,t162342),(7,t162343)])
theorem t125940_ok : checkTreeNode 11 72 11 [1,6,0,8,10,4,9,0,2,3] [] [] t125940 = true := by
  dsimp only [t125940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162341_ok,t162342_ok,t162343_ok]
  decide +kernel
def t125939 : CertTree := (.branch false t162338 [(4,t162339),(7,t162340)])
theorem t125939_ok : checkTreeNode 11 72 11 [1,6,10,8,0,4,9,0,2,3] [] [] t125939 = true := by
  dsimp only [t125939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162338_ok,t162339_ok,t162340_ok]
  decide +kernel
def t125938 : CertTree := (.branch false t162334 [(2,t162335),(4,t162336),(7,t162337)])
theorem t125938_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,9,0,2,3] [10] [] t125938 = true := by
  dsimp only [t125938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162334_ok,t162335_ok,t162336_ok,t162337_ok]
  decide +kernel
def t125937 : CertTree := (.branch false t162331 [(2,t162332),(6,t162333)])
theorem t125937_ok : checkTreeNode 11 72 11 [1,6,0,8,9,4,0,10,2,3] [] [] t125937 = true := by
  dsimp only [t125937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162331_ok,t162332_ok,t162333_ok]
  decide +kernel
def t125936 : CertTree := (.branch false t162328 [(2,t162329),(7,t162330)])
theorem t125936_ok : checkTreeNode 11 72 11 [1,6,0,8,9,4,10,0,2,3] [] [] t125936 = true := by
  dsimp only [t125936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162328_ok,t162329_ok,t162330_ok]
  decide +kernel
def t125935 : CertTree := (.conflictDup 0 3 3 5)
theorem t125935_ok : checkTreeNode 11 72 11 [1,6,10,8,9,4,0,0,2,3] [] [] t125935 = true := by
  decide +kernel
def t125934 : CertTree := (.branch false t162324 [(2,t162325),(6,t162326),(7,t162327)])
theorem t125934_ok : checkTreeNode 11 72 11 [1,6,0,8,9,4,0,0,2,3] [10] [] t125934 = true := by
  dsimp only [t125934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162324_ok,t162325_ok,t162326_ok,t162327_ok]
  decide +kernel
def t125933 : CertTree := (.conflictDup 1 3 7 10)
theorem t125933_ok : checkTreeNode 11 72 11 [1,6,9,8,0,4,0,10,2,3] [] [] t125933 = true := by
  decide +kernel
def t125932 : CertTree := (.branch false t162321 [(4,t162322),(7,t162323)])
theorem t125932_ok : checkTreeNode 11 72 11 [1,6,9,8,0,4,10,0,2,3] [] [] t125932 = true := by
  dsimp only [t125932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162321_ok,t162322_ok,t162323_ok]
  decide +kernel
def t125931 : CertTree := (.branch false t162318 [(6,t162319),(7,t162320)])
theorem t125931_ok : checkTreeNode 11 72 11 [1,6,9,8,10,4,0,0,2,3] [] [] t125931 = true := by
  dsimp only [t125931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162318_ok,t162319_ok,t162320_ok]
  decide +kernel
def t125930 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t125930_ok : checkTreeNode 11 72 11 [1,6,9,8,0,4,0,0,2,3] [10] [] t125930 = true := by
  decide +kernel
def t125929 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t125929_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,0,10,2,3] [9] [] t125929 = true := by
  decide +kernel
def t125928 : CertTree := (.branch false t162314 [(2,t162315),(4,t162316),(7,t162317)])
theorem t125928_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,10,0,2,3] [9] [] t125928 = true := by
  dsimp only [t125928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162314_ok,t162315_ok,t162316_ok,t162317_ok]
  decide +kernel
def t125927 : CertTree := (.branch false t162310 [(2,t162311),(6,t162312),(7,t162313)])
theorem t125927_ok : checkTreeNode 11 72 11 [1,6,0,8,10,4,0,0,2,3] [9] [] t125927 = true := by
  dsimp only [t125927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162310_ok,t162311_ok,t162312_ok,t162313_ok]
  decide +kernel
def t125926 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t125926_ok : checkTreeNode 11 72 11 [1,6,10,8,0,4,0,0,2,3] [9] [] t125926 = true := by
  decide +kernel
def t125925 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t125925_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,0,0,2,3] [10,9] [] t125925 = true := by
  decide +kernel
def t125924 : CertTree := (.conflictDup 0 3 7 10)
theorem t125924_ok : checkTreeNode 11 72 11 [1,6,8,0,0,4,9,10,2,3] [] [] t125924 = true := by
  decide +kernel
def t125923 : CertTree := (.conflictDup 1 3 4 6)
theorem t125923_ok : checkTreeNode 11 72 11 [1,6,8,0,10,4,9,0,2,3] [] [] t125923 = true := by
  decide +kernel
def t125922 : CertTree := (.branch false t162307 [(4,t162308),(7,t162309)])
theorem t125922_ok : checkTreeNode 11 72 11 [1,6,8,10,0,4,9,0,2,3] [] [] t125922 = true := by
  dsimp only [t125922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162307_ok,t162308_ok,t162309_ok]
  decide +kernel
def t125921 : CertTree := (.dual 2 [(1,p 0x25081a2108)] [])
theorem t125921_ok : checkTreeNode 11 72 11 [1,6,8,0,0,4,9,0,2,3] [10] [] t125921 = true := by
  decide +kernel
def t125920 : CertTree := (.conflictDup 0 3 7 10)
theorem t125920_ok : checkTreeNode 11 72 11 [1,6,8,0,9,4,0,10,2,3] [] [] t125920 = true := by
  decide +kernel
def t125919 : CertTree := (.conflictDup 1 3 5 7)
theorem t125919_ok : checkTreeNode 11 72 11 [1,6,8,0,9,4,10,0,2,3] [] [] t125919 = true := by
  decide +kernel
def t125918 : CertTree := (.branch false t162304 [(6,t162305),(7,t162306)])
theorem t125918_ok : checkTreeNode 11 72 11 [1,6,8,10,9,4,0,0,2,3] [] [] t125918 = true := by
  dsimp only [t125918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162304_ok,t162305_ok,t162306_ok]
  decide +kernel
def t125917 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t125917_ok : checkTreeNode 11 72 11 [1,6,8,0,9,4,0,0,2,3] [10] [] t125917 = true := by
  decide +kernel
def t125916 : CertTree := (.conflictDup 0 3 7 10)
theorem t125916_ok : checkTreeNode 11 72 11 [1,6,8,9,0,4,0,10,2,3] [] [] t125916 = true := by
  decide +kernel
def t125915 : CertTree := (.conflictDup 1 3 5 7)
theorem t125915_ok : checkTreeNode 11 72 11 [1,6,8,9,0,4,10,0,2,3] [] [] t125915 = true := by
  decide +kernel
def t125914 : CertTree := (.conflictDup 1 3 4 6)
theorem t125914_ok : checkTreeNode 11 72 11 [1,6,8,9,10,4,0,0,2,3] [] [] t125914 = true := by
  decide +kernel
def t125913 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t125913_ok : checkTreeNode 11 72 11 [1,6,8,9,0,4,0,0,2,3] [10] [] t125913 = true := by
  decide +kernel
def t86952 : CertTree := (.conflictDup 5 7 7 10)
theorem t86952_ok : checkTreeNode 11 72 10 [1,6,0,0,0,4,9,8,2,3] [] [] t86952 = true := by
  decide +kernel
def t86951 : CertTree := (.conflictDup 4 6 7 10)
theorem t86951_ok : checkTreeNode 11 72 10 [1,6,0,0,9,4,0,8,2,3] [] [] t86951 = true := by
  decide +kernel
def t86950 : CertTree := (.advance 7 9 t125979)
theorem t86950_ok : checkTreeNode 11 72 10 [1,6,0,9,0,4,0,8,2,3] [] [] t86950 = true := by
  dsimp only [t86950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125979_ok]
  decide +kernel
def t86949 : CertTree := (.advance 7 9 t125978)
theorem t86949_ok : checkTreeNode 11 72 10 [1,6,9,0,0,4,0,8,2,3] [] [] t86949 = true := by
  dsimp only [t86949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125978_ok]
  decide +kernel
def t86948 : CertTree := (.dual 4 [(1,p 0x1e39cc34b1c318818c2),(1,p 0x3c739859218c6)] [])
theorem t86948_ok : checkTreeNode 11 72 10 [1,6,0,0,0,4,0,8,2,3] [9] [] t86948 = true := by
  decide +kernel
def t86947 : CertTree := (.branch false t125974 [(2,t125975),(3,t125976),(4,t125977)])
theorem t86947_ok : checkTreeNode 11 72 10 [1,6,0,0,0,4,8,9,2,3] [] [] t86947 = true := by
  dsimp only [t86947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125974_ok,t125975_ok,t125976_ok,t125977_ok]
  decide +kernel
def t86946 : CertTree := (.branch false t125970 [(2,t125971),(3,t125972),(7,t125973)])
theorem t86946_ok : checkTreeNode 11 72 10 [1,6,0,0,9,4,8,0,2,3] [] [] t86946 = true := by
  dsimp only [t86946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125970_ok,t125971_ok,t125972_ok,t125973_ok]
  decide +kernel
def t86945 : CertTree := (.branch false t125966 [(2,t125967),(4,t125968),(7,t125969)])
theorem t86945_ok : checkTreeNode 11 72 10 [1,6,0,9,0,4,8,0,2,3] [] [] t86945 = true := by
  dsimp only [t86945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125966_ok,t125967_ok,t125968_ok,t125969_ok]
  decide +kernel
def t86944 : CertTree := (.branch false t125962 [(3,t125963),(4,t125964),(7,t125965)])
theorem t86944_ok : checkTreeNode 11 72 10 [1,6,9,0,0,4,8,0,2,3] [] [] t86944 = true := by
  dsimp only [t86944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125962_ok,t125963_ok,t125964_ok,t125965_ok]
  decide +kernel
def t86943 : CertTree := (.dual 10000 [(909,p 0x54a41c520c3cd24418820c2),(909,p 0x942069218c6),(3637,p 0x59218c6)] [])
theorem t86943_ok : checkTreeNode 11 72 10 [1,6,0,0,0,4,8,0,2,3] [9] [] t86943 = true := by
  decide +kernel
def t86942 : CertTree := (.branch false t125958 [(2,t125959),(3,t125960),(6,t125961)])
theorem t86942_ok : checkTreeNode 11 72 10 [1,6,0,0,8,4,0,9,2,3] [] [] t86942 = true := by
  dsimp only [t86942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125958_ok,t125959_ok,t125960_ok,t125961_ok]
  decide +kernel
def t86941 : CertTree := (.branch false t125954 [(2,t125955),(3,t125956),(7,t125957)])
theorem t86941_ok : checkTreeNode 11 72 10 [1,6,0,0,8,4,9,0,2,3] [] [] t86941 = true := by
  dsimp only [t86941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125954_ok,t125955_ok,t125956_ok,t125957_ok]
  decide +kernel
def t86940 : CertTree := (.branch false t125950 [(2,t125951),(6,t125952),(7,t125953)])
theorem t86940_ok : checkTreeNode 11 72 10 [1,6,0,9,8,4,0,0,2,3] [] [] t86940 = true := by
  dsimp only [t86940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125950_ok,t125951_ok,t125952_ok,t125953_ok]
  decide +kernel
def t86939 : CertTree := (.branch false t125946 [(3,t125947),(6,t125948),(7,t125949)])
theorem t86939_ok : checkTreeNode 11 72 10 [1,6,9,0,8,4,0,0,2,3] [] [] t86939 = true := by
  dsimp only [t86939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125946_ok,t125947_ok,t125948_ok,t125949_ok]
  decide +kernel
def t86938 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t86938_ok : checkTreeNode 11 72 10 [1,6,0,0,8,4,0,0,2,3] [9] [] t86938 = true := by
  decide +kernel
def t86937 : CertTree := (.branch false t125942 [(2,t125943),(4,t125944),(6,t125945)])
theorem t86937_ok : checkTreeNode 11 72 10 [1,6,0,8,0,4,0,9,2,3] [] [] t86937 = true := by
  dsimp only [t86937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125942_ok,t125943_ok,t125944_ok,t125945_ok]
  decide +kernel
def t86936 : CertTree := (.branch false t125938 [(2,t125939),(4,t125940),(7,t125941)])
theorem t86936_ok : checkTreeNode 11 72 10 [1,6,0,8,0,4,9,0,2,3] [] [] t86936 = true := by
  dsimp only [t86936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125938_ok,t125939_ok,t125940_ok,t125941_ok]
  decide +kernel
def t86935 : CertTree := (.branch false t125934 [(2,t125935),(6,t125936),(7,t125937)])
theorem t86935_ok : checkTreeNode 11 72 10 [1,6,0,8,9,4,0,0,2,3] [] [] t86935 = true := by
  dsimp only [t86935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125934_ok,t125935_ok,t125936_ok,t125937_ok]
  decide +kernel
def t86934 : CertTree := (.branch false t125930 [(4,t125931),(6,t125932),(7,t125933)])
theorem t86934_ok : checkTreeNode 11 72 10 [1,6,9,8,0,4,0,0,2,3] [] [] t86934 = true := by
  dsimp only [t86934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125930_ok,t125931_ok,t125932_ok,t125933_ok]
  decide +kernel
def t86933 : CertTree := (.branch false t125925 [(2,t125926),(4,t125927),(6,t125928),(7,t125929)])
theorem t86933_ok : checkTreeNode 11 72 10 [1,6,0,8,0,4,0,0,2,3] [9] [] t86933 = true := by
  dsimp only [t86933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125925_ok,t125926_ok,t125927_ok,t125928_ok,t125929_ok]
  decide +kernel
def t86932 : CertTree := (.conflictDup 1 3 7 10)
theorem t86932_ok : checkTreeNode 11 72 10 [1,6,8,0,0,4,0,9,2,3] [] [] t86932 = true := by
  decide +kernel
def t86931 : CertTree := (.branch false t125921 [(3,t125922),(4,t125923),(7,t125924)])
theorem t86931_ok : checkTreeNode 11 72 10 [1,6,8,0,0,4,9,0,2,3] [] [] t86931 = true := by
  dsimp only [t86931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125921_ok,t125922_ok,t125923_ok,t125924_ok]
  decide +kernel
def t86930 : CertTree := (.branch false t125917 [(3,t125918),(6,t125919),(7,t125920)])
theorem t86930_ok : checkTreeNode 11 72 10 [1,6,8,0,9,4,0,0,2,3] [] [] t86930 = true := by
  dsimp only [t86930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125917_ok,t125918_ok,t125919_ok,t125920_ok]
  decide +kernel
def t86929 : CertTree := (.branch false t125913 [(4,t125914),(6,t125915),(7,t125916)])
theorem t86929_ok : checkTreeNode 11 72 10 [1,6,8,9,0,4,0,0,2,3] [] [] t86929 = true := by
  dsimp only [t86929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125913_ok,t125914_ok,t125915_ok,t125916_ok]
  decide +kernel
def t86928 : CertTree := (.dual 10000 [(3333,p 0x153c73986922106),(3334,p 0x1ce7162108)] [])
theorem t86928_ok : checkTreeNode 11 72 10 [1,6,8,0,0,4,0,0,2,3] [9] [] t86928 = true := by
  decide +kernel
def t52214 : CertTree := (.branch false t86948 [(2,t86949),(3,t86950),(4,t86951),(6,t86952)])
theorem t52214_ok : checkTreeNode 11 72 9 [1,6,0,0,0,4,0,8,2,3] [] [] t52214 = true := by
  dsimp only [t52214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86948_ok,t86949_ok,t86950_ok,t86951_ok,t86952_ok]
  decide +kernel
def t52213 : CertTree := (.branch false t86943 [(2,t86944),(3,t86945),(4,t86946),(7,t86947)])
theorem t52213_ok : checkTreeNode 11 72 9 [1,6,0,0,0,4,8,0,2,3] [] [] t52213 = true := by
  dsimp only [t52213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86943_ok,t86944_ok,t86945_ok,t86946_ok,t86947_ok]
  decide +kernel
def t52212 : CertTree := (.branch false t86938 [(2,t86939),(3,t86940),(6,t86941),(7,t86942)])
theorem t52212_ok : checkTreeNode 11 72 9 [1,6,0,0,8,4,0,0,2,3] [] [] t52212 = true := by
  dsimp only [t52212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86938_ok,t86939_ok,t86940_ok,t86941_ok,t86942_ok]
  decide +kernel
def t52211 : CertTree := (.branch false t86933 [(2,t86934),(4,t86935),(6,t86936),(7,t86937)])
theorem t52211_ok : checkTreeNode 11 72 9 [1,6,0,8,0,4,0,0,2,3] [] [] t52211 = true := by
  dsimp only [t52211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86933_ok,t86934_ok,t86935_ok,t86936_ok,t86937_ok]
  decide +kernel
def t52210 : CertTree := (.branch false t86928 [(3,t86929),(4,t86930),(6,t86931),(7,t86932)])
theorem t52210_ok : checkTreeNode 11 72 9 [1,6,8,0,0,4,0,0,2,3] [] [] t52210 = true := by
  dsimp only [t52210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86928_ok,t86929_ok,t86930_ok,t86931_ok,t86932_ok]
  decide +kernel
def t52209 : CertTree := (.dual 5 [(1,p 0xa9e39cc34b24318818c2),(1,p 0x133c739869218c6),(1,p 0x739c2108)] [])
theorem t52209_ok : checkTreeNode 11 72 9 [1,6,0,0,0,4,0,0,2,3] [8] [] t52209 = true := by
  decide +kernel
def t26772 : CertTree := (.branch false t52209 [(2,t52210),(3,t52211),(4,t52212),(6,t52213),(7,t52214)])
theorem t26772_ok : checkTreeNode 11 72 8 [1,6,0,0,0,4,0,0,2,3] [] [] t26772 = true := by
  dsimp only [t26772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52209_ok,t52210_ok,t52211_ok,t52212_ok,t52213_ok,t52214_ok]
  decide +kernel
def t11037 : CertTree := (.advance 0 2 t26772)
theorem t11037_ok : checkTreeNode 11 72 7 [1,6,0,0,0,4,0,0,2,3] [] [] t11037 = true := by
  dsimp only [t11037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26772_ok]
  decide +kernel
end Pure11L72
