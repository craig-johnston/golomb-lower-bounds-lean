import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230407 : CertTree := (.conflictDup 2 4 6 9)
theorem t230407_ok : checkTreeNode 11 72 19 [1,10,3,18,7,5,4,15,2,6] [] [] t230407 = true := by
  decide +kernel
def t230406 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230406_ok : checkTreeNode 11 72 19 [1,10,3,0,7,5,4,15,2,6] [18] [] t230406 = true := by
  decide +kernel
def t229958 : CertTree := (.branch false t230406 [(3,t230407)])
theorem t229958_ok : checkTreeNode 11 72 18 [1,10,3,0,7,5,4,15,2,6] [] [] t229958 = true := by
  dsimp only [t229958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230406_ok,t230407_ok]
  decide +kernel
def t229957 : CertTree := (.conflictDup 2 5 7 10)
theorem t229957_ok : checkTreeNode 11 72 18 [1,10,3,15,7,5,4,17,2,6] [] [] t229957 = true := by
  decide +kernel
def t229956 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t229956_ok : checkTreeNode 11 72 18 [1,10,3,15,7,5,4,0,2,6] [17] [] t229956 = true := by
  decide +kernel
def t228883 : CertTree := (.conflictDup 4 6 7 10)
theorem t228883_ok : checkTreeNode 11 72 17 [1,10,3,6,15,8,4,16,2,5] [] [] t228883 = true := by
  decide +kernel
def t228882 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228882_ok : checkTreeNode 11 72 17 [1,10,3,6,15,8,4,0,2,5] [16] [] t228882 = true := by
  decide +kernel
def t228881 : CertTree := (.advance 7 9 t229958)
theorem t228881_ok : checkTreeNode 11 72 17 [1,10,3,0,7,5,4,15,2,6] [] [] t228881 = true := by
  dsimp only [t228881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229958_ok]
  decide +kernel
def t228880 : CertTree := (.branch false t229956 [(7,t229957)])
theorem t228880_ok : checkTreeNode 11 72 17 [1,10,3,15,7,5,4,0,2,6] [] [] t228880 = true := by
  dsimp only [t228880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229956_ok,t229957_ok]
  decide +kernel
def t226539 : CertTree := (.conflictDup 2 4 6 8)
theorem t226539_ok : checkTreeNode 11 72 16 [1,8,3,15,13,6,4,14,2,5] [] [] t226539 = true := by
  decide +kernel
def t226538 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t226538_ok : checkTreeNode 11 72 16 [1,8,3,0,13,6,4,14,2,5] [15] [] t226538 = true := by
  decide +kernel
def t226537 : CertTree := (.conflictDup 2 4 7 9)
theorem t226537_ok : checkTreeNode 11 72 16 [1,8,3,14,13,6,4,15,2,5] [] [] t226537 = true := by
  decide +kernel
def t226536 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226536_ok : checkTreeNode 11 72 16 [1,8,3,14,13,6,4,0,2,5] [15] [] t226536 = true := by
  decide +kernel
def t226535 : CertTree := (.conflictDup 0 4 7 10)
theorem t226535_ok : checkTreeNode 11 72 16 [1,8,3,10,6,14,4,15,2,5] [] [] t226535 = true := by
  decide +kernel
def t226534 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226534_ok : checkTreeNode 11 72 16 [1,8,3,10,6,14,4,0,2,5] [15] [] t226534 = true := by
  decide +kernel
def t226533 : CertTree := (.conflictDup 1 4 6 8)
theorem t226533_ok : checkTreeNode 11 72 16 [1,10,3,6,0,8,4,15,2,5] [] [] t226533 = true := by
  decide +kernel
def t226532 : CertTree := (.branch false t228882 [(7,t228883)])
theorem t226532_ok : checkTreeNode 11 72 16 [1,10,3,6,15,8,4,0,2,5] [] [] t226532 = true := by
  dsimp only [t226532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228882_ok,t228883_ok]
  decide +kernel
def t226531 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t226531_ok : checkTreeNode 11 72 16 [1,10,3,6,0,8,4,0,2,5] [15] [] t226531 = true := by
  decide +kernel
def t226530 : CertTree := (.advance 4 7 t228881)
theorem t226530_ok : checkTreeNode 11 72 16 [1,10,3,0,7,5,4,15,2,6] [] [] t226530 = true := by
  dsimp only [t226530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228881_ok]
  decide +kernel
def t226529 : CertTree := (.advance 4 7 t228880)
theorem t226529_ok : checkTreeNode 11 72 16 [1,10,3,15,7,5,4,0,2,6] [] [] t226529 = true := by
  dsimp only [t226529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228880_ok]
  decide +kernel
def t226528 : CertTree := (.dual 12 [(1,p 0x15290714830a41478e41852082902)] [])
theorem t226528_ok : checkTreeNode 11 72 16 [1,10,3,0,7,5,4,0,2,6] [15] [] t226528 = true := by
  decide +kernel
def t221918 : CertTree := (.branch false t226538 [(3,t226539)])
theorem t221918_ok : checkTreeNode 11 72 15 [1,8,3,0,13,6,4,14,2,5] [] [] t221918 = true := by
  dsimp only [t221918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226538_ok,t226539_ok]
  decide +kernel
def t221917 : CertTree := (.branch false t226536 [(7,t226537)])
theorem t221917_ok : checkTreeNode 11 72 15 [1,8,3,14,13,6,4,0,2,5] [] [] t221917 = true := by
  dsimp only [t221917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226536_ok,t226537_ok]
  decide +kernel
def t221916 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t221916_ok : checkTreeNode 11 72 15 [1,8,3,0,13,6,4,0,2,5] [14] [] t221916 = true := by
  decide +kernel
def t221915 : CertTree := (.conflictDup 2 4 7 9)
theorem t221915_ok : checkTreeNode 11 72 15 [1,8,3,13,0,6,4,14,2,5] [] [] t221915 = true := by
  decide +kernel
def t221914 : CertTree := (.conflictDup 1 4 4 7)
theorem t221914_ok : checkTreeNode 11 72 15 [1,8,3,13,14,6,4,0,2,5] [] [] t221914 = true := by
  decide +kernel
def t221913 : CertTree := (.dual 4 [(1,p 0x264a0e)] [])
theorem t221913_ok : checkTreeNode 11 72 15 [1,8,3,13,0,6,4,0,2,5] [14] [] t221913 = true := by
  decide +kernel
def t221912 : CertTree := (.conflictDup 1 4 7 10)
theorem t221912_ok : checkTreeNode 11 72 15 [1,8,3,10,6,0,4,14,2,5] [] [] t221912 = true := by
  decide +kernel
def t221911 : CertTree := (.branch false t226534 [(7,t226535)])
theorem t221911_ok : checkTreeNode 11 72 15 [1,8,3,10,6,14,4,0,2,5] [] [] t221911 = true := by
  dsimp only [t221911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226534_ok,t226535_ok]
  decide +kernel
def t221910 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t221910_ok : checkTreeNode 11 72 15 [1,8,3,10,6,0,4,0,2,5] [14] [] t221910 = true := by
  decide +kernel
def t221909 : CertTree := (.branch false t226531 [(4,t226532),(7,t226533)])
theorem t221909_ok : checkTreeNode 11 72 15 [1,10,3,6,0,8,4,0,2,5] [] [] t221909 = true := by
  dsimp only [t221909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226531_ok,t226532_ok,t226533_ok]
  decide +kernel
def t221908 : CertTree := (.branch false t226528 [(3,t226529),(7,t226530)])
theorem t221908_ok : checkTreeNode 11 72 15 [1,10,3,0,7,5,4,0,2,6] [] [] t221908 = true := by
  dsimp only [t221908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226528_ok,t226529_ok,t226530_ok]
  decide +kernel
def t211134 : CertTree := (.dual 2 [(1,p 0x5922106)] [])
theorem t211134_ok : checkTreeNode 11 72 14 [1,8,3,0,0,6,4,13,2,5] [] [] t211134 = true := by
  decide +kernel
def t211133 : CertTree := (.branch false t221916 [(3,t221917),(7,t221918)])
theorem t211133_ok : checkTreeNode 11 72 14 [1,8,3,0,13,6,4,0,2,5] [] [] t211133 = true := by
  dsimp only [t211133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221916_ok,t221917_ok,t221918_ok]
  decide +kernel
def t211132 : CertTree := (.branch false t221913 [(4,t221914),(7,t221915)])
theorem t211132_ok : checkTreeNode 11 72 14 [1,8,3,13,0,6,4,0,2,5] [] [] t211132 = true := by
  dsimp only [t211132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221913_ok,t221914_ok,t221915_ok]
  decide +kernel
def t211131 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t211131_ok : checkTreeNode 11 72 14 [1,8,3,0,0,6,4,0,2,5] [13] [] t211131 = true := by
  decide +kernel
def t211130 : CertTree := (.conflictDup 4 7 7 10)
theorem t211130_ok : checkTreeNode 11 72 14 [1,8,3,0,6,10,4,13,2,5] [] [] t211130 = true := by
  decide +kernel
def t211129 : CertTree := (.conflictDup 2 4 4 6)
theorem t211129_ok : checkTreeNode 11 72 14 [1,8,3,13,6,10,4,0,2,5] [] [] t211129 = true := by
  decide +kernel
def t211128 : CertTree := (.dual 10001 [(1429,p 0x152507162906),(1428,p 0x2508162106)] [])
theorem t211128_ok : checkTreeNode 11 72 14 [1,8,3,0,6,10,4,0,2,5] [13] [] t211128 = true := by
  decide +kernel
def t211127 : CertTree := (.branch false t221910 [(5,t221911),(7,t221912)])
theorem t211127_ok : checkTreeNode 11 72 14 [1,8,3,10,6,0,4,0,2,5] [] [] t211127 = true := by
  dsimp only [t211127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221910_ok,t221911_ok,t221912_ok]
  decide +kernel
def t211126 : CertTree := (.advance 0 3 t221909)
theorem t211126_ok : checkTreeNode 11 72 14 [1,10,3,6,0,8,4,0,2,5] [] [] t211126 = true := by
  dsimp only [t211126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221909_ok]
  decide +kernel
def t211125 : CertTree := (.advance 0 3 t221908)
theorem t211125_ok : checkTreeNode 11 72 14 [1,10,3,0,7,5,4,0,2,6] [] [] t211125 = true := by
  dsimp only [t211125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221908_ok]
  decide +kernel
def t211124 : CertTree := (.conflictDup 1 4 7 10)
theorem t211124_ok : checkTreeNode 11 72 14 [1,11,3,7,0,5,4,13,2,6] [] [] t211124 = true := by
  decide +kernel
def t211123 : CertTree := (.conflictDup 0 4 4 7)
theorem t211123_ok : checkTreeNode 11 72 14 [1,11,3,7,13,5,4,0,2,6] [] [] t211123 = true := by
  decide +kernel
def t211122 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t211122_ok : checkTreeNode 11 72 14 [1,11,3,7,0,5,4,0,2,6] [13] [] t211122 = true := by
  decide +kernel
def t190079 : CertTree := (.conflictDup 4 7 7 10)
theorem t190079_ok : checkTreeNode 11 72 13 [1,0,3,8,9,6,4,12,2,5] [] [] t190079 = true := by
  decide +kernel
def t190078 : CertTree := (.conflictDup 1 3 4 6)
theorem t190078_ok : checkTreeNode 11 72 13 [1,12,3,8,9,6,4,0,2,5] [] [] t190078 = true := by
  decide +kernel
def t190077 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190077_ok : checkTreeNode 11 72 13 [1,0,3,8,9,6,4,0,2,5] [12] [] t190077 = true := by
  decide +kernel
def t190076 : CertTree := (.branch false t211131 [(3,t211132),(4,t211133),(7,t211134)])
theorem t190076_ok : checkTreeNode 11 72 13 [1,8,3,0,0,6,4,0,2,5] [] [] t190076 = true := by
  dsimp only [t190076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211131_ok,t211132_ok,t211133_ok,t211134_ok]
  decide +kernel
def t190075 : CertTree := (.branch false t211128 [(3,t211129),(7,t211130)])
theorem t190075_ok : checkTreeNode 11 72 13 [1,8,3,0,6,10,4,0,2,5] [] [] t190075 = true := by
  dsimp only [t190075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211128_ok,t211129_ok,t211130_ok]
  decide +kernel
def t190074 : CertTree := (.advance 2 4 t211127)
theorem t190074_ok : checkTreeNode 11 72 13 [1,8,3,10,6,0,4,0,2,5] [] [] t190074 = true := by
  dsimp only [t190074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211127_ok]
  decide +kernel
def t190073 : CertTree := (.advance 1 3 t211126)
theorem t190073_ok : checkTreeNode 11 72 13 [1,10,3,6,0,8,4,0,2,5] [] [] t190073 = true := by
  dsimp only [t190073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211126_ok]
  decide +kernel
def t190072 : CertTree := (.advance 1 3 t211125)
theorem t190072_ok : checkTreeNode 11 72 13 [1,10,3,0,7,5,4,0,2,6] [] [] t190072 = true := by
  dsimp only [t190072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211125_ok]
  decide +kernel
def t190071 : CertTree := (.branch false t211122 [(4,t211123),(7,t211124)])
theorem t190071_ok : checkTreeNode 11 72 13 [1,11,3,7,0,5,4,0,2,6] [] [] t190071 = true := by
  dsimp only [t190071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211122_ok,t211123_ok,t211124_ok]
  decide +kernel
def t160284 : CertTree := (.conflictDup 4 7 7 10)
theorem t160284_ok : checkTreeNode 11 72 12 [1,0,3,9,8,6,4,11,2,5] [] [] t160284 = true := by
  decide +kernel
def t160283 : CertTree := (.conflictDup 1 3 4 6)
theorem t160283_ok : checkTreeNode 11 72 12 [1,11,3,9,8,6,4,0,2,5] [] [] t160283 = true := by
  decide +kernel
def t160282 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160282_ok : checkTreeNode 11 72 12 [1,0,3,9,8,6,4,0,2,5] [11] [] t160282 = true := by
  decide +kernel
def t160281 : CertTree := (.branch false t190077 [(1,t190078),(7,t190079)])
theorem t160281_ok : checkTreeNode 11 72 12 [1,0,3,8,9,6,4,0,2,5] [] [] t160281 = true := by
  dsimp only [t160281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190077_ok,t190078_ok,t190079_ok]
  decide +kernel
def t160280 : CertTree := (.advance 0 3 t190076)
theorem t160280_ok : checkTreeNode 11 72 12 [1,8,3,0,0,6,4,0,2,5] [] [] t160280 = true := by
  dsimp only [t160280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190076_ok]
  decide +kernel
def t160279 : CertTree := (.advance 0 3 t190075)
theorem t160279_ok : checkTreeNode 11 72 12 [1,8,3,0,6,10,4,0,2,5] [] [] t160279 = true := by
  dsimp only [t160279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190075_ok]
  decide +kernel
def t160278 : CertTree := (.advance 0 3 t190074)
theorem t160278_ok : checkTreeNode 11 72 12 [1,8,3,10,6,0,4,0,2,5] [] [] t160278 = true := by
  dsimp only [t160278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190074_ok]
  decide +kernel
def t160277 : CertTree := (.conflictDup 4 6 7 10)
theorem t160277_ok : checkTreeNode 11 72 12 [1,0,3,6,10,8,4,11,2,5] [] [] t160277 = true := by
  decide +kernel
def t160276 : CertTree := (.conflictDup 0 2 5 7)
theorem t160276_ok : checkTreeNode 11 72 12 [1,11,3,6,10,8,4,0,2,5] [] [] t160276 = true := by
  decide +kernel
def t160275 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160275_ok : checkTreeNode 11 72 12 [1,0,3,6,10,8,4,0,2,5] [11] [] t160275 = true := by
  decide +kernel
def t160274 : CertTree := (.advance 5 7 t190073)
theorem t160274_ok : checkTreeNode 11 72 12 [1,10,3,6,0,8,4,0,2,5] [] [] t160274 = true := by
  dsimp only [t160274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190073_ok]
  decide +kernel
def t160273 : CertTree := (.advance 4 6 t190072)
theorem t160273_ok : checkTreeNode 11 72 12 [1,10,3,0,7,5,4,0,2,6] [] [] t160273 = true := by
  dsimp only [t160273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190072_ok]
  decide +kernel
def t160272 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t160272_ok : checkTreeNode 11 72 12 [1,0,3,7,0,5,4,11,2,6] [] [] t160272 = true := by
  decide +kernel
def t160271 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t160271_ok : checkTreeNode 11 72 12 [1,0,3,7,11,5,4,0,2,6] [] [] t160271 = true := by
  decide +kernel
def t160270 : CertTree := (.advance 0 2 t190071)
theorem t160270_ok : checkTreeNode 11 72 12 [1,11,3,7,0,5,4,0,2,6] [] [] t160270 = true := by
  dsimp only [t160270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190071_ok]
  decide +kernel
def t160269 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t160269_ok : checkTreeNode 11 72 12 [1,0,3,7,0,5,4,0,2,6] [11] [] t160269 = true := by
  decide +kernel
def t123951 : CertTree := (.branch false t160282 [(1,t160283),(7,t160284)])
theorem t123951_ok : checkTreeNode 11 72 11 [1,0,3,9,8,6,4,0,2,5] [] [] t123951 = true := by
  dsimp only [t123951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160282_ok,t160283_ok,t160284_ok]
  decide +kernel
def t123950 : CertTree := (.advance 2 4 t160281)
theorem t123950_ok : checkTreeNode 11 72 11 [1,0,3,8,9,6,4,0,2,5] [] [] t123950 = true := by
  dsimp only [t123950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160281_ok]
  decide +kernel
def t123949 : CertTree := (.advance 1 3 t160280)
theorem t123949_ok : checkTreeNode 11 72 11 [1,8,3,0,0,6,4,0,2,5] [] [] t123949 = true := by
  dsimp only [t123949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160280_ok]
  decide +kernel
def t123948 : CertTree := (.conflictDup 0 3 7 9)
theorem t123948_ok : checkTreeNode 11 72 11 [1,8,3,0,6,0,4,10,2,5] [] [] t123948 = true := by
  decide +kernel
def t123947 : CertTree := (.advance 1 3 t160279)
theorem t123947_ok : checkTreeNode 11 72 11 [1,8,3,0,6,10,4,0,2,5] [] [] t123947 = true := by
  dsimp only [t123947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160279_ok]
  decide +kernel
def t123946 : CertTree := (.advance 1 3 t160278)
theorem t123946_ok : checkTreeNode 11 72 11 [1,8,3,10,6,0,4,0,2,5] [] [] t123946 = true := by
  dsimp only [t123946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160278_ok]
  decide +kernel
def t123945 : CertTree := (.dual 10000 [(833,p 0x2a520e3c731458a41842082102),(1667,p 0x990838f1cc5162106)] [])
theorem t123945_ok : checkTreeNode 11 72 11 [1,8,3,0,6,0,4,0,2,5] [10] [] t123945 = true := by
  decide +kernel
def t123944 : CertTree := (.conflictDup 5 7 7 9)
theorem t123944_ok : checkTreeNode 11 72 11 [1,0,3,6,0,8,4,10,2,5] [] [] t123944 = true := by
  decide +kernel
def t123943 : CertTree := (.branch false t160275 [(1,t160276),(7,t160277)])
theorem t123943_ok : checkTreeNode 11 72 11 [1,0,3,6,10,8,4,0,2,5] [] [] t123943 = true := by
  dsimp only [t123943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160275_ok,t160276_ok,t160277_ok]
  decide +kernel
def t123942 : CertTree := (.advance 0 2 t160274)
theorem t123942_ok : checkTreeNode 11 72 11 [1,10,3,6,0,8,4,0,2,5] [] [] t123942 = true := by
  dsimp only [t123942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160274_ok]
  decide +kernel
def t123941 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t123941_ok : checkTreeNode 11 72 11 [1,0,3,6,0,8,4,0,2,5] [10] [] t123941 = true := by
  decide +kernel
def t123940 : CertTree := (.conflictDup 2 5 7 10)
theorem t123940_ok : checkTreeNode 11 72 11 [1,0,3,6,8,0,4,10,2,5] [] [] t123940 = true := by
  decide +kernel
def t123939 : CertTree := (.conflictDup 3 5 5 7)
theorem t123939_ok : checkTreeNode 11 72 11 [1,0,3,6,8,10,4,0,2,5] [] [] t123939 = true := by
  decide +kernel
def t123938 : CertTree := (.conflictDup 0 3 3 5)
theorem t123938_ok : checkTreeNode 11 72 11 [1,10,3,6,8,0,4,0,2,5] [] [] t123938 = true := by
  decide +kernel
def t123937 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t123937_ok : checkTreeNode 11 72 11 [1,0,3,6,8,0,4,0,2,5] [10] [] t123937 = true := by
  decide +kernel
def t123936 : CertTree := (.conflictDup 4 6 7 9)
theorem t123936_ok : checkTreeNode 11 72 11 [1,0,3,0,7,5,4,10,2,6] [] [] t123936 = true := by
  decide +kernel
def t123935 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t123935_ok : checkTreeNode 11 72 11 [1,0,3,10,7,5,4,0,2,6] [] [] t123935 = true := by
  decide +kernel
def t123934 : CertTree := (.advance 0 2 t160273)
theorem t123934_ok : checkTreeNode 11 72 11 [1,10,3,0,7,5,4,0,2,6] [] [] t123934 = true := by
  dsimp only [t123934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160273_ok]
  decide +kernel
def t123933 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t123933_ok : checkTreeNode 11 72 11 [1,0,3,0,7,5,4,0,2,6] [10] [] t123933 = true := by
  decide +kernel
def t123932 : CertTree := (.branch false t160269 [(1,t160270),(4,t160271),(7,t160272)])
theorem t123932_ok : checkTreeNode 11 72 11 [1,0,3,7,0,5,4,0,2,6] [] [] t123932 = true := by
  dsimp only [t123932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160269_ok,t160270_ok,t160271_ok,t160272_ok]
  decide +kernel
def t85098 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t85098_ok : checkTreeNode 11 72 10 [1,0,3,0,8,6,4,9,2,5] [] [] t85098 = true := by
  decide +kernel
def t85097 : CertTree := (.advance 5 7 t123951)
theorem t85097_ok : checkTreeNode 11 72 10 [1,0,3,9,8,6,4,0,2,5] [] [] t85097 = true := by
  dsimp only [t85097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123951_ok]
  decide +kernel
def t85096 : CertTree := (.conflictDup 0 2 5 7)
theorem t85096_ok : checkTreeNode 11 72 10 [1,9,3,0,8,6,4,0,2,5] [] [] t85096 = true := by
  decide +kernel
def t85095 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t85095_ok : checkTreeNode 11 72 10 [1,0,3,0,8,6,4,0,2,5] [9] [] t85095 = true := by
  decide +kernel
def t85094 : CertTree := (.conflictDup 2 4 7 9)
theorem t85094_ok : checkTreeNode 11 72 10 [1,0,3,8,0,6,4,9,2,5] [] [] t85094 = true := by
  decide +kernel
def t85093 : CertTree := (.advance 5 7 t123950)
theorem t85093_ok : checkTreeNode 11 72 10 [1,0,3,8,9,6,4,0,2,5] [] [] t85093 = true := by
  dsimp only [t85093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123950_ok]
  decide +kernel
def t85092 : CertTree := (.conflictDup 0 2 5 7)
theorem t85092_ok : checkTreeNode 11 72 10 [1,9,3,8,0,6,4,0,2,5] [] [] t85092 = true := by
  decide +kernel
def t85091 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85091_ok : checkTreeNode 11 72 10 [1,0,3,8,0,6,4,0,2,5] [9] [] t85091 = true := by
  decide +kernel
def t85090 : CertTree := (.advance 5 7 t123949)
theorem t85090_ok : checkTreeNode 11 72 10 [1,8,3,0,0,6,4,0,2,5] [] [] t85090 = true := by
  dsimp only [t85090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123949_ok]
  decide +kernel
def t85089 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t85089_ok : checkTreeNode 11 72 10 [1,0,3,0,6,8,4,9,2,5] [] [] t85089 = true := by
  decide +kernel
def t85088 : CertTree := (.conflictDup 2 4 5 7)
theorem t85088_ok : checkTreeNode 11 72 10 [1,0,3,9,6,8,4,0,2,5] [] [] t85088 = true := by
  decide +kernel
def t85087 : CertTree := (.conflictDup 1 3 5 7)
theorem t85087_ok : checkTreeNode 11 72 10 [1,9,3,0,6,8,4,0,2,5] [] [] t85087 = true := by
  decide +kernel
def t85086 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t85086_ok : checkTreeNode 11 72 10 [1,0,3,0,6,8,4,0,2,5] [9] [] t85086 = true := by
  decide +kernel
def t85085 : CertTree := (.conflictDup 2 4 7 9)
theorem t85085_ok : checkTreeNode 11 72 10 [1,0,3,8,6,0,4,9,2,5] [] [] t85085 = true := by
  decide +kernel
def t85084 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t85084_ok : checkTreeNode 11 72 10 [1,0,3,8,6,9,4,0,2,5] [] [] t85084 = true := by
  decide +kernel
def t85083 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t85083_ok : checkTreeNode 11 72 10 [1,9,3,8,6,0,4,0,2,5] [] [] t85083 = true := by
  decide +kernel
def t85082 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85082_ok : checkTreeNode 11 72 10 [1,0,3,8,6,0,4,0,2,5] [9] [] t85082 = true := by
  decide +kernel
def t85081 : CertTree := (.branch false t123945 [(3,t123946),(5,t123947),(7,t123948)])
theorem t85081_ok : checkTreeNode 11 72 10 [1,8,3,0,6,0,4,0,2,5] [] [] t85081 = true := by
  dsimp only [t85081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123945_ok,t123946_ok,t123947_ok,t123948_ok]
  decide +kernel
def t85080 : CertTree := (.branch false t123941 [(1,t123942),(4,t123943),(7,t123944)])
theorem t85080_ok : checkTreeNode 11 72 10 [1,0,3,6,0,8,4,0,2,5] [] [] t85080 = true := by
  dsimp only [t85080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123941_ok,t123942_ok,t123943_ok,t123944_ok]
  decide +kernel
def t85079 : CertTree := (.branch false t123937 [(1,t123938),(5,t123939),(7,t123940)])
theorem t85079_ok : checkTreeNode 11 72 10 [1,0,3,6,8,0,4,0,2,5] [] [] t85079 = true := by
  dsimp only [t85079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123937_ok,t123938_ok,t123939_ok,t123940_ok]
  decide +kernel
def t85078 : CertTree := (.branch false t123933 [(1,t123934),(3,t123935),(7,t123936)])
theorem t85078_ok : checkTreeNode 11 72 10 [1,0,3,0,7,5,4,0,2,6] [] [] t85078 = true := by
  dsimp only [t85078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123933_ok,t123934_ok,t123935_ok,t123936_ok]
  decide +kernel
def t85077 : CertTree := (.advance 2 4 t123932)
theorem t85077_ok : checkTreeNode 11 72 10 [1,0,3,7,0,5,4,0,2,6] [] [] t85077 = true := by
  dsimp only [t85077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123932_ok]
  decide +kernel
def t85076 : CertTree := (.conflictDup 5 7 7 9)
theorem t85076_ok : checkTreeNode 11 72 10 [1,0,3,0,5,7,4,9,2,6] [] [] t85076 = true := by
  decide +kernel
def t85075 : CertTree := (.conflictDup 2 4 4 6)
theorem t85075_ok : checkTreeNode 11 72 10 [1,0,3,9,5,7,4,0,2,6] [] [] t85075 = true := by
  decide +kernel
def t85074 : CertTree := (.conflictDup 1 3 4 6)
theorem t85074_ok : checkTreeNode 11 72 10 [1,9,3,0,5,7,4,0,2,6] [] [] t85074 = true := by
  decide +kernel
def t85073 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t85073_ok : checkTreeNode 11 72 10 [1,0,3,0,5,7,4,0,2,6] [9] [] t85073 = true := by
  decide +kernel
def t85072 : CertTree := (.conflictDup 2 5 6 9)
theorem t85072_ok : checkTreeNode 11 72 10 [1,0,3,7,5,0,4,9,2,6] [] [] t85072 = true := by
  decide +kernel
def t85071 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t85071_ok : checkTreeNode 11 72 10 [1,0,3,7,5,9,4,0,2,6] [] [] t85071 = true := by
  decide +kernel
def t85070 : CertTree := (.conflictDup 1 3 3 5)
theorem t85070_ok : checkTreeNode 11 72 10 [1,9,3,7,5,0,4,0,2,6] [] [] t85070 = true := by
  decide +kernel
def t85069 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85069_ok : checkTreeNode 11 72 10 [1,0,3,7,5,0,4,0,2,6] [9] [] t85069 = true := by
  decide +kernel
def t50877 : CertTree := (.conflictDup 5 7 7 9)
theorem t50877_ok : checkTreeNode 11 72 9 [1,0,3,0,0,6,4,8,2,5] [] [] t50877 = true := by
  decide +kernel
def t50876 : CertTree := (.branch false t85095 [(1,t85096),(3,t85097),(7,t85098)])
theorem t50876_ok : checkTreeNode 11 72 9 [1,0,3,0,8,6,4,0,2,5] [] [] t50876 = true := by
  dsimp only [t50876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85095_ok,t85096_ok,t85097_ok,t85098_ok]
  decide +kernel
def t50875 : CertTree := (.branch false t85091 [(1,t85092),(4,t85093),(7,t85094)])
theorem t50875_ok : checkTreeNode 11 72 9 [1,0,3,8,0,6,4,0,2,5] [] [] t50875 = true := by
  dsimp only [t50875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85091_ok,t85092_ok,t85093_ok,t85094_ok]
  decide +kernel
def t50874 : CertTree := (.advance 0 2 t85090)
theorem t50874_ok : checkTreeNode 11 72 9 [1,8,3,0,0,6,4,0,2,5] [] [] t50874 = true := by
  dsimp only [t50874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85090_ok]
  decide +kernel
def t50873 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t50873_ok : checkTreeNode 11 72 9 [1,0,3,0,0,6,4,0,2,5] [8] [] t50873 = true := by
  decide +kernel
def t50872 : CertTree := (.dual 10000 [(714,p 0x88e628d1483122082),(715,p 0x78e628b14830e1882),(714,p 0x78e628b10830e1882)] [])
theorem t50872_ok : checkTreeNode 11 72 9 [1,0,3,0,6,0,4,8,2,5] [] [] t50872 = true := by
  decide +kernel
def t50871 : CertTree := (.branch false t85086 [(1,t85087),(3,t85088),(7,t85089)])
theorem t50871_ok : checkTreeNode 11 72 9 [1,0,3,0,6,8,4,0,2,5] [] [] t50871 = true := by
  dsimp only [t50871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85086_ok,t85087_ok,t85088_ok,t85089_ok]
  decide +kernel
def t50870 : CertTree := (.branch false t85082 [(1,t85083),(5,t85084),(7,t85085)])
theorem t50870_ok : checkTreeNode 11 72 9 [1,0,3,8,6,0,4,0,2,5] [] [] t50870 = true := by
  dsimp only [t50870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85082_ok,t85083_ok,t85084_ok,t85085_ok]
  decide +kernel
def t50869 : CertTree := (.advance 0 2 t85081)
theorem t50869_ok : checkTreeNode 11 72 9 [1,8,3,0,6,0,4,0,2,5] [] [] t50869 = true := by
  dsimp only [t50869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85081_ok]
  decide +kernel
def t50868 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t50868_ok : checkTreeNode 11 72 9 [1,0,3,0,6,0,4,0,2,5] [8] [] t50868 = true := by
  decide +kernel
def t50867 : CertTree := (.dual 10004 [(455,p 0xaa2394814a3122082),(1818,p 0x896294814a30e1882)] [])
theorem t50867_ok : checkTreeNode 11 72 9 [1,0,3,6,0,0,4,8,2,5] [] [] t50867 = true := by
  decide +kernel
def t50866 : CertTree := (.advance 2 4 t85080)
theorem t50866_ok : checkTreeNode 11 72 9 [1,0,3,6,0,8,4,0,2,5] [] [] t50866 = true := by
  dsimp only [t50866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85080_ok]
  decide +kernel
def t50865 : CertTree := (.advance 2 4 t85079)
theorem t50865_ok : checkTreeNode 11 72 9 [1,0,3,6,8,0,4,0,2,5] [] [] t50865 = true := by
  dsimp only [t50865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85079_ok]
  decide +kernel
def t50864 : CertTree := (.conflictDup 0 2 2 4)
theorem t50864_ok : checkTreeNode 11 72 9 [1,8,3,6,0,0,4,0,2,5] [] [] t50864 = true := by
  decide +kernel
def t50863 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t50863_ok : checkTreeNode 11 72 9 [1,0,3,6,0,0,4,0,2,5] [8] [] t50863 = true := by
  decide +kernel
def t50862 : CertTree := (.advance 5 7 t85078)
theorem t50862_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,4,0,2,6] [] [] t50862 = true := by
  dsimp only [t50862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85078_ok]
  decide +kernel
def t50861 : CertTree := (.advance 5 7 t85077)
theorem t50861_ok : checkTreeNode 11 72 9 [1,0,3,7,0,5,4,0,2,6] [] [] t50861 = true := by
  dsimp only [t50861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85077_ok]
  decide +kernel
def t50860 : CertTree := (.branch false t85073 [(1,t85074),(3,t85075),(7,t85076)])
theorem t50860_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,4,0,2,6] [] [] t50860 = true := by
  dsimp only [t50860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85073_ok,t85074_ok,t85075_ok,t85076_ok]
  decide +kernel
def t50859 : CertTree := (.branch false t85069 [(1,t85070),(5,t85071),(7,t85072)])
theorem t50859_ok : checkTreeNode 11 72 9 [1,0,3,7,5,0,4,0,2,6] [] [] t50859 = true := by
  dsimp only [t50859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85069_ok,t85070_ok,t85071_ok,t85072_ok]
  decide +kernel
def t50858 : CertTree := (.conflictDup 5 7 7 9)
theorem t50858_ok : checkTreeNode 11 72 9 [1,0,3,0,5,6,4,8,2,7] [] [] t50858 = true := by
  decide +kernel
def t50857 : CertTree := (.conflictDup 2 4 4 6)
theorem t50857_ok : checkTreeNode 11 72 9 [1,0,3,8,5,6,4,0,2,7] [] [] t50857 = true := by
  decide +kernel
def t50856 : CertTree := (.conflictDup 0 2 8 10)
theorem t50856_ok : checkTreeNode 11 72 9 [1,8,3,0,5,6,4,0,2,7] [] [] t50856 = true := by
  decide +kernel
def t50855 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t50855_ok : checkTreeNode 11 72 9 [1,0,3,0,5,6,4,0,2,7] [8] [] t50855 = true := by
  decide +kernel
def t50854 : CertTree := (.conflictDup 0 3 8 10)
theorem t50854_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,4,0,2,8] [] [] t50854 = true := by
  decide +kernel
def t50853 : CertTree := (.conflictDup 0 3 7 9)
theorem t50853_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,4,8,2,0] [] [] t50853 = true := by
  decide +kernel
def t50852 : CertTree := (.dual 10004 [(417,p 0xa94a495290712830941478e41862083102),(1666,p 0xa94a4894202108),(2500,p 0xa94a4884202108)] [])
theorem t50852_ok : checkTreeNode 11 72 9 [1,6,3,0,5,8,4,0,2,0] [] [] t50852 = true := by
  decide +kernel
def t50851 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t50851_ok : checkTreeNode 11 72 9 [1,6,3,8,5,0,4,0,2,0] [] [] t50851 = true := by
  decide +kernel
def t50850 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t50850_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,4,0,2,0] [8] [] t50850 = true := by
  decide +kernel
def t26090 : CertTree := (.branch false t50873 [(1,t50874),(3,t50875),(4,t50876),(7,t50877)])
theorem t26090_ok : checkTreeNode 11 72 8 [1,0,3,0,0,6,4,0,2,5] [] [] t26090 = true := by
  dsimp only [t26090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50873_ok,t50874_ok,t50875_ok,t50876_ok,t50877_ok]
  decide +kernel
def t26089 : CertTree := (.branch false t50868 [(1,t50869),(3,t50870),(5,t50871),(7,t50872)])
theorem t26089_ok : checkTreeNode 11 72 8 [1,0,3,0,6,0,4,0,2,5] [] [] t26089 = true := by
  dsimp only [t26089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50868_ok,t50869_ok,t50870_ok,t50871_ok,t50872_ok]
  decide +kernel
def t26088 : CertTree := (.branch false t50863 [(1,t50864),(4,t50865),(5,t50866),(7,t50867)])
theorem t26088_ok : checkTreeNode 11 72 8 [1,0,3,6,0,0,4,0,2,5] [] [] t26088 = true := by
  dsimp only [t26088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50863_ok,t50864_ok,t50865_ok,t50866_ok,t50867_ok]
  decide +kernel
def t26087 : CertTree := (.conflictDup 5 7 7 9)
theorem t26087_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,4,7,2,6] [] [] t26087 = true := by
  decide +kernel
def t26086 : CertTree := (.advance 8 10 t50862)
theorem t26086_ok : checkTreeNode 11 72 8 [1,0,3,0,7,5,4,0,2,6] [] [] t26086 = true := by
  dsimp only [t26086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50862_ok]
  decide +kernel
def t26085 : CertTree := (.advance 8 10 t50861)
theorem t26085_ok : checkTreeNode 11 72 8 [1,0,3,7,0,5,4,0,2,6] [] [] t26085 = true := by
  dsimp only [t26085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50861_ok]
  decide +kernel
def t26084 : CertTree := (.conflictDup 0 2 8 10)
theorem t26084_ok : checkTreeNode 11 72 8 [1,7,3,0,0,5,4,0,2,6] [] [] t26084 = true := by
  decide +kernel
def t26083 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t26083_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,4,0,2,6] [7] [] t26083 = true := by
  decide +kernel
def t26082 : CertTree := (.conflictDup 5 7 8 10)
theorem t26082_ok : checkTreeNode 11 72 8 [1,0,3,0,6,5,4,0,2,7] [] [] t26082 = true := by
  decide +kernel
def t26081 : CertTree := (.conflictDup 5 7 7 9)
theorem t26081_ok : checkTreeNode 11 72 8 [1,0,3,0,6,5,4,7,2,0] [] [] t26081 = true := by
  decide +kernel
def t26080 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c2105162882),(2,p 0x1529492a520e2106122082),(2,p 0x2a529229080e1882),(1,p 0x1529490a1082),(9,p 0x5294)] [])
theorem t26080_ok : checkTreeNode 11 72 8 [1,0,3,7,6,5,4,0,2,0] [] [] t26080 = true := by
  decide +kernel
def t26079 : CertTree := (.conflictDup 0 3 4 6)
theorem t26079_ok : checkTreeNode 11 72 8 [1,7,3,0,6,5,4,0,2,0] [] [] t26079 = true := by
  decide +kernel
def t26078 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26078_ok : checkTreeNode 11 72 8 [1,0,3,0,6,5,4,0,2,0] [7] [] t26078 = true := by
  decide +kernel
def t26077 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t26077_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,4,7,2,6] [] [] t26077 = true := by
  decide +kernel
def t26076 : CertTree := (.advance 8 10 t50860)
theorem t26076_ok : checkTreeNode 11 72 8 [1,0,3,0,5,7,4,0,2,6] [] [] t26076 = true := by
  dsimp only [t26076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50860_ok]
  decide +kernel
def t26075 : CertTree := (.advance 8 10 t50859)
theorem t26075_ok : checkTreeNode 11 72 8 [1,0,3,7,5,0,4,0,2,6] [] [] t26075 = true := by
  dsimp only [t26075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50859_ok]
  decide +kernel
def t26074 : CertTree := (.conflictDup 0 2 8 10)
theorem t26074_ok : checkTreeNode 11 72 8 [1,7,3,0,5,0,4,0,2,6] [] [] t26074 = true := by
  decide +kernel
def t26073 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t26073_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,4,0,2,6] [7] [] t26073 = true := by
  decide +kernel
def t26072 : CertTree := (.branch false t50855 [(1,t50856),(3,t50857),(7,t50858)])
theorem t26072_ok : checkTreeNode 11 72 8 [1,0,3,0,5,6,4,0,2,7] [] [] t26072 = true := by
  dsimp only [t26072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50855_ok,t50856_ok,t50857_ok,t50858_ok]
  decide +kernel
def t26071 : CertTree := (.conflictDup 4 6 6 8)
theorem t26071_ok : checkTreeNode 11 72 8 [1,0,3,0,5,6,4,7,2,0] [] [] t26071 = true := by
  decide +kernel
def t26070 : CertTree := (.conflictDup 2 4 5 7)
theorem t26070_ok : checkTreeNode 11 72 8 [1,0,3,7,5,6,4,0,2,0] [] [] t26070 = true := by
  decide +kernel
def t26069 : CertTree := (.conflictDup 1 3 5 7)
theorem t26069_ok : checkTreeNode 11 72 8 [1,7,3,0,5,6,4,0,2,0] [] [] t26069 = true := by
  decide +kernel
def t26068 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26068_ok : checkTreeNode 11 72 8 [1,0,3,0,5,6,4,0,2,0] [7] [] t26068 = true := by
  decide +kernel
def t26067 : CertTree := (.branch false t50850 [(3,t50851),(5,t50852),(7,t50853),(9,t50854)])
theorem t26067_ok : checkTreeNode 11 72 8 [1,6,3,0,5,0,4,0,2,0] [] [] t26067 = true := by
  dsimp only [t26067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50850_ok,t50851_ok,t50852_ok,t50853_ok,t50854_ok]
  decide +kernel
def t10636 : CertTree := (.dual 10000 [(833,p 0x113cb14830e1882),(834,p 0xf34b10830e1882),(833,p 0xf2cb10830a1082),(833,p 0x3cb14840a1082)] [])
theorem t10636_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,4,6,2,5] [] [] t10636 = true := by
  decide +kernel
def t10635 : CertTree := (.advance 8 10 t26090)
theorem t10635_ok : checkTreeNode 11 72 7 [1,0,3,0,0,6,4,0,2,5] [] [] t10635 = true := by
  dsimp only [t10635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26090_ok]
  decide +kernel
def t10634 : CertTree := (.advance 8 10 t26089)
theorem t10634_ok : checkTreeNode 11 72 7 [1,0,3,0,6,0,4,0,2,5] [] [] t10634 = true := by
  dsimp only [t10634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26089_ok]
  decide +kernel
def t10633 : CertTree := (.advance 8 10 t26088)
theorem t10633_ok : checkTreeNode 11 72 7 [1,0,3,6,0,0,4,0,2,5] [] [] t10633 = true := by
  dsimp only [t10633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26088_ok]
  decide +kernel
def t10632 : CertTree := (.conflictDup 0 2 8 10)
theorem t10632_ok : checkTreeNode 11 72 7 [1,6,3,0,0,0,4,0,2,5] [] [] t10632 = true := by
  decide +kernel
def t10631 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t10631_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,4,0,2,5] [6] [] t10631 = true := by
  decide +kernel
def t10630 : CertTree := (.branch false t26083 [(1,t26084),(3,t26085),(4,t26086),(7,t26087)])
theorem t10630_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,4,0,2,6] [] [] t10630 = true := by
  dsimp only [t10630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26083_ok,t26084_ok,t26085_ok,t26086_ok,t26087_ok]
  decide +kernel
def t10629 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t10629_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,4,6,2,0] [] [] t10629 = true := by
  decide +kernel
def t10628 : CertTree := (.branch false t26078 [(1,t26079),(3,t26080),(7,t26081),(9,t26082)])
theorem t10628_ok : checkTreeNode 11 72 7 [1,0,3,0,6,5,4,0,2,0] [] [] t10628 = true := by
  dsimp only [t10628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26078_ok,t26079_ok,t26080_ok,t26081_ok,t26082_ok]
  decide +kernel
def t10627 : CertTree := (.conflictDup 2 4 5 7)
theorem t10627_ok : checkTreeNode 11 72 7 [1,0,3,6,0,5,4,0,2,0] [] [] t10627 = true := by
  decide +kernel
def t10626 : CertTree := (.conflictDup 1 3 5 7)
theorem t10626_ok : checkTreeNode 11 72 7 [1,6,3,0,0,5,4,0,2,0] [] [] t10626 = true := by
  decide +kernel
def t10625 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t10625_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,4,0,2,0] [6] [] t10625 = true := by
  decide +kernel
def t10624 : CertTree := (.branch false t26073 [(1,t26074),(3,t26075),(5,t26076),(7,t26077)])
theorem t10624_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,4,0,2,6] [] [] t10624 = true := by
  dsimp only [t10624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26073_ok,t26074_ok,t26075_ok,t26076_ok,t26077_ok]
  decide +kernel
def t10623 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t10623_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,4,6,2,0] [] [] t10623 = true := by
  decide +kernel
def t10622 : CertTree := (.branch false t26068 [(1,t26069),(3,t26070),(7,t26071),(9,t26072)])
theorem t10622_ok : checkTreeNode 11 72 7 [1,0,3,0,5,6,4,0,2,0] [] [] t10622 = true := by
  dsimp only [t10622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26068_ok,t26069_ok,t26070_ok,t26071_ok,t26072_ok]
  decide +kernel
def t10621 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10621_ok : checkTreeNode 11 72 7 [1,0,3,6,5,0,4,0,2,0] [] [] t10621 = true := by
  decide +kernel
def t10620 : CertTree := (.advance 0 2 t26067)
theorem t10620_ok : checkTreeNode 11 72 7 [1,6,3,0,5,0,4,0,2,0] [] [] t10620 = true := by
  dsimp only [t10620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26067_ok]
  decide +kernel
def t10619 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t10619_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,4,0,2,0] [6] [] t10619 = true := by
  decide +kernel
def t10618 : CertTree := (.conflictDup 2 4 8 10)
theorem t10618_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,4,0,2,6] [] [] t10618 = true := by
  decide +kernel
def t10617 : CertTree := (.conflictDup 2 4 7 9)
theorem t10617_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,4,6,2,0] [] [] t10617 = true := by
  decide +kernel
def t10616 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(1,p 0x1529490a1082)] [])
theorem t10616_ok : checkTreeNode 11 72 7 [1,0,3,5,0,6,4,0,2,0] [] [] t10616 = true := by
  decide +kernel
def t10615 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10615_ok : checkTreeNode 11 72 7 [1,0,3,5,6,0,4,0,2,0] [] [] t10615 = true := by
  decide +kernel
def t10614 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t10614_ok : checkTreeNode 11 72 7 [1,6,3,5,0,0,4,0,2,0] [] [] t10614 = true := by
  decide +kernel
def t10613 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394818a3162882),(2,p 0x2a529254a41c89e314814a3122082),(2,p 0x54a52452103cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t10613_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,4,0,2,0] [6] [] t10613 = true := by
  decide +kernel
def t3339 : CertTree := (.branch false t10631 [(1,t10632),(3,t10633),(4,t10634),(5,t10635),(7,t10636)])
theorem t3339_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,4,0,2,5] [] [] t3339 = true := by
  dsimp only [t3339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10631_ok,t10632_ok,t10633_ok,t10634_ok,t10635_ok,t10636_ok]
  decide +kernel
def t3338 : CertTree := (.dual 10001 [(833,p 0x2a5292294814a3913cd1483122082),(834,p 0x2a5292294814a3913cb14830e1882),(833,p 0x2a529234b10840a1082),(1667,p 0x5294)] [])
theorem t3338_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,4,5,2,0] [] [] t3338 = true := by
  decide +kernel
def t3337 : CertTree := (.branch false t10625 [(1,t10626),(3,t10627),(4,t10628),(7,t10629),(9,t10630)])
theorem t3337_ok : checkTreeNode 11 72 6 [1,0,3,0,0,5,4,0,2,0] [] [] t3337 = true := by
  dsimp only [t3337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10625_ok,t10626_ok,t10627_ok,t10628_ok,t10629_ok,t10630_ok]
  decide +kernel
def t3336 : CertTree := (.branch false t10619 [(1,t10620),(3,t10621),(5,t10622),(7,t10623),(9,t10624)])
theorem t3336_ok : checkTreeNode 11 72 6 [1,0,3,0,5,0,4,0,2,0] [] [] t3336 = true := by
  dsimp only [t3336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10619_ok,t10620_ok,t10621_ok,t10622_ok,t10623_ok,t10624_ok]
  decide +kernel
def t3335 : CertTree := (.branch false t10613 [(1,t10614),(4,t10615),(5,t10616),(7,t10617),(9,t10618)])
theorem t3335_ok : checkTreeNode 11 72 6 [1,0,3,5,0,0,4,0,2,0] [] [] t3335 = true := by
  dsimp only [t3335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10613_ok,t10614_ok,t10615_ok,t10616_ok,t10617_ok,t10618_ok]
  decide +kernel
def t3334 : CertTree := (.dual 9 [(1,p 0x2a529254941c79e58a41842082102),(1,p 0xa94a49325071e6922106),(1,p 0x54a5246962108),(1,p 0x1529491a294a)] [])
theorem t3334_ok : checkTreeNode 11 72 6 [1,5,3,0,0,0,4,0,2,0] [] [] t3334 = true := by
  decide +kernel
def t3333 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f1883162882),(2,p 0x54a524a9483913cd1483122082),(2,p 0x54a52452103cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t3333_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,4,0,2,0] [5] [] t3333 = true := by
  decide +kernel
def t739 : CertTree := (.branch false t3333 [(1,t3334),(3,t3335),(4,t3336),(5,t3337),(7,t3338),(9,t3339)])
theorem t739_ok : checkTreeNode 11 72 5 [1,0,3,0,0,0,4,0,2,0] [] [] t739 = true := by
  dsimp only [t739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3333_ok,t3334_ok,t3335_ok,t3336_ok,t3337_ok,t3338_ok,t3339_ok]
  decide +kernel
end Pure11L72
