import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230375 : CertTree := (.conflictDup 1 4 6 10)
theorem t230375_ok : checkTreeNode 11 72 19 [1,10,3,18,6,2,15,7,5,4] [] [] t230375 = true := by
  decide +kernel
def t230374 : CertTree := (.dual 1 [] [])
theorem t230374_ok : checkTreeNode 11 72 19 [1,10,3,0,6,2,15,7,5,4] [18] [] t230374 = true := by
  decide +kernel
def t229917 : CertTree := (.branch false t230374 [(3,t230375)])
theorem t229917_ok : checkTreeNode 11 72 18 [1,10,3,0,6,2,15,7,5,4] [] [] t229917 = true := by
  dsimp only [t229917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230374_ok,t230375_ok]
  decide +kernel
def t229916 : CertTree := (.conflictDup 0 4 6 9)
theorem t229916_ok : checkTreeNode 11 72 18 [1,10,3,15,6,2,17,7,5,4] [] [] t229916 = true := by
  decide +kernel
def t229915 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t229915_ok : checkTreeNode 11 72 18 [1,10,3,15,6,2,0,7,5,4] [17] [] t229915 = true := by
  decide +kernel
def t228684 : CertTree := (.conflictDup 2 5 6 9)
theorem t228684_ok : checkTreeNode 11 72 17 [1,5,9,3,16,2,8,13,7,4] [] [] t228684 = true := by
  decide +kernel
def t228683 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t228683_ok : checkTreeNode 11 72 17 [1,5,9,3,0,2,8,13,7,4] [16] [] t228683 = true := by
  decide +kernel
def t228682 : CertTree := (.advance 5 7 t229917)
theorem t228682_ok : checkTreeNode 11 72 17 [1,10,3,0,6,2,15,7,5,4] [] [] t228682 = true := by
  dsimp only [t228682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229917_ok]
  decide +kernel
def t228681 : CertTree := (.branch false t229915 [(6,t229916)])
theorem t228681_ok : checkTreeNode 11 72 17 [1,10,3,15,6,2,0,7,5,4] [] [] t228681 = true := by
  dsimp only [t228681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229915_ok,t229916_ok]
  decide +kernel
def t226191 : CertTree := (.branch false t228683 [(4,t228684)])
theorem t226191_ok : checkTreeNode 11 72 16 [1,5,9,3,0,2,8,13,7,4] [] [] t226191 = true := by
  dsimp only [t226191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228683_ok,t228684_ok]
  decide +kernel
def t226190 : CertTree := (.conflictDup 2 4 7 9)
theorem t226190_ok : checkTreeNode 11 72 16 [1,5,15,3,11,2,7,10,8,4] [] [] t226190 = true := by
  decide +kernel
def t226189 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226189_ok : checkTreeNode 11 72 16 [1,5,0,3,11,2,7,10,8,4] [15] [] t226189 = true := by
  decide +kernel
def t226188 : CertTree := (.advance 7 10 t228682)
theorem t226188_ok : checkTreeNode 11 72 16 [1,10,3,0,6,2,15,7,5,4] [] [] t226188 = true := by
  dsimp only [t226188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228682_ok]
  decide +kernel
def t226187 : CertTree := (.advance 7 10 t228681)
theorem t226187_ok : checkTreeNode 11 72 16 [1,10,3,15,6,2,0,7,5,4] [] [] t226187 = true := by
  dsimp only [t226187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228681_ok]
  decide +kernel
def t226186 : CertTree := (.dual 2 [(1,p 0x1ce7122106)] [])
theorem t226186_ok : checkTreeNode 11 72 16 [1,10,3,0,6,2,0,7,5,4] [15] [] t226186 = true := by
  decide +kernel
def t221165 : CertTree := (.advance 0 3 t226191)
theorem t221165_ok : checkTreeNode 11 72 15 [1,5,9,3,0,2,8,13,7,4] [] [] t221165 = true := by
  dsimp only [t221165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226191_ok]
  decide +kernel
def t221164 : CertTree := (.branch false t226189 [(2,t226190)])
theorem t221164_ok : checkTreeNode 11 72 15 [1,5,0,3,11,2,7,10,8,4] [] [] t221164 = true := by
  dsimp only [t221164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226189_ok,t226190_ok]
  decide +kernel
def t221160 : CertTree := (.branch false t226186 [(3,t226187),(6,t226188)])
theorem t221160_ok : checkTreeNode 11 72 15 [1,10,3,0,6,2,0,7,5,4] [] [] t221160 = true := by
  dsimp only [t221160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226186_ok,t226187_ok,t226188_ok]
  decide +kernel
def t209575 : CertTree := (.conflictDup 5 7 7 10)
theorem t209575_ok : checkTreeNode 11 72 14 [1,7,9,3,0,2,13,5,6,4] [] [] t209575 = true := by
  decide +kernel
def t209574 : CertTree := (.conflictDup 4 6 7 10)
theorem t209574_ok : checkTreeNode 11 72 14 [1,7,9,3,13,2,0,5,6,4] [] [] t209574 = true := by
  decide +kernel
def t209573 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t209573_ok : checkTreeNode 11 72 14 [1,7,9,3,0,2,0,5,6,4] [13] [] t209573 = true := by
  decide +kernel
def t209572 : CertTree := (.conflictDup 0 4 5 8)
theorem t209572_ok : checkTreeNode 11 72 14 [1,10,6,3,0,2,5,13,8,4] [] [] t209572 = true := by
  decide +kernel
def t209571 : CertTree := (.conflictDup 0 4 4 7)
theorem t209571_ok : checkTreeNode 11 72 14 [1,10,6,3,13,2,5,0,8,4] [] [] t209571 = true := by
  decide +kernel
def t209570 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209570_ok : checkTreeNode 11 72 14 [1,10,6,3,0,2,5,0,8,4] [13] [] t209570 = true := by
  decide +kernel
def t209569 : CertTree := (.conflictDup 1 4 7 9)
theorem t209569_ok : checkTreeNode 11 72 14 [1,11,5,3,0,2,7,13,6,4] [] [] t209569 = true := by
  decide +kernel
def t209568 : CertTree := (.conflictDup 1 3 3 5)
theorem t209568_ok : checkTreeNode 11 72 14 [1,11,5,3,13,2,7,0,6,4] [] [] t209568 = true := by
  decide +kernel
def t209567 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209567_ok : checkTreeNode 11 72 14 [1,11,5,3,0,2,7,0,6,4] [13] [] t209567 = true := by
  decide +kernel
def t209566 : CertTree := (.advance 1 3 t221165)
theorem t209566_ok : checkTreeNode 11 72 14 [1,5,9,3,0,2,8,13,7,4] [] [] t209566 = true := by
  dsimp only [t209566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221165_ok]
  decide +kernel
def t209565 : CertTree := (.conflictDup 0 3 4 6)
theorem t209565_ok : checkTreeNode 11 72 14 [1,5,9,3,13,2,8,0,7,4] [] [] t209565 = true := by
  decide +kernel
def t209564 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209564_ok : checkTreeNode 11 72 14 [1,5,9,3,0,2,8,0,7,4] [13] [] t209564 = true := by
  decide +kernel
def t209563 : CertTree := (.advance 3 5 t221164)
theorem t209563_ok : checkTreeNode 11 72 14 [1,5,0,3,11,2,7,10,8,4] [] [] t209563 = true := by
  dsimp only [t209563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221164_ok]
  decide +kernel
def t209562 : CertTree := (.conflictDup 5 7 8 10)
theorem t209562_ok : checkTreeNode 11 72 14 [1,5,0,3,7,2,13,8,11,4] [] [] t209562 = true := by
  decide +kernel
def t209561 : CertTree := (.conflictDup 2 5 7 10)
theorem t209561_ok : checkTreeNode 11 72 14 [1,5,13,3,7,2,0,8,11,4] [] [] t209561 = true := by
  decide +kernel
def t209560 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t209560_ok : checkTreeNode 11 72 14 [1,5,0,3,7,2,0,8,11,4] [13] [] t209560 = true := by
  decide +kernel
def t209546 : CertTree := (.conflictDup 0 4 7 10)
theorem t209546_ok : checkTreeNode 11 72 14 [1,11,3,7,0,2,6,13,5,4] [] [] t209546 = true := by
  decide +kernel
def t209545 : CertTree := (.conflictDup 1 4 4 7)
theorem t209545_ok : checkTreeNode 11 72 14 [1,11,3,7,13,2,6,0,5,4] [] [] t209545 = true := by
  decide +kernel
def t209544 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209544_ok : checkTreeNode 11 72 14 [1,11,3,7,0,2,6,0,5,4] [13] [] t209544 = true := by
  decide +kernel
def t209543 : CertTree := (.advance 0 3 t221160)
theorem t209543_ok : checkTreeNode 11 72 14 [1,10,3,0,6,2,0,7,5,4] [] [] t209543 = true := by
  dsimp only [t209543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221160_ok]
  decide +kernel
def t187212 : CertTree := (.branch false t209573 [(4,t209574),(6,t209575)])
theorem t187212_ok : checkTreeNode 11 72 13 [1,7,9,3,0,2,0,5,6,4] [] [] t187212 = true := by
  dsimp only [t187212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209573_ok,t209574_ok,t209575_ok]
  decide +kernel
def t187211 : CertTree := (.conflictDup 4 7 7 9)
theorem t187211_ok : checkTreeNode 11 72 13 [1,8,0,3,11,2,5,12,6,4] [] [] t187211 = true := by
  decide +kernel
def t187210 : CertTree := (.conflictDup 0 3 3 7)
theorem t187210_ok : checkTreeNode 11 72 13 [1,8,12,3,11,2,5,0,6,4] [] [] t187210 = true := by
  decide +kernel
def t187209 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t187209_ok : checkTreeNode 11 72 13 [1,8,0,3,11,2,5,0,6,4] [12] [] t187209 = true := by
  decide +kernel
def t187208 : CertTree := (.conflictDup 1 4 7 10)
theorem t187208_ok : checkTreeNode 11 72 13 [1,8,11,3,0,2,5,12,6,4] [] [] t187208 = true := by
  decide +kernel
def t187207 : CertTree := (.conflictDup 1 3 4 7)
theorem t187207_ok : checkTreeNode 11 72 13 [1,8,11,3,12,2,5,0,6,4] [] [] t187207 = true := by
  decide +kernel
def t187206 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187206_ok : checkTreeNode 11 72 13 [1,8,11,3,0,2,5,0,6,4] [12] [] t187206 = true := by
  decide +kernel
def t187205 : CertTree := (.branch false t209570 [(4,t209571),(7,t209572)])
theorem t187205_ok : checkTreeNode 11 72 13 [1,10,6,3,0,2,5,0,8,4] [] [] t187205 = true := by
  dsimp only [t187205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209570_ok,t209571_ok,t209572_ok]
  decide +kernel
def t187204 : CertTree := (.branch false t209567 [(4,t209568),(7,t209569)])
theorem t187204_ok : checkTreeNode 11 72 13 [1,11,5,3,0,2,7,0,6,4] [] [] t187204 = true := by
  dsimp only [t187204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209567_ok,t209568_ok,t209569_ok]
  decide +kernel
def t187203 : CertTree := (.conflictDup 3 6 6 8)
theorem t187203_ok : checkTreeNode 11 72 13 [1,5,0,3,12,2,8,9,7,4] [] [] t187203 = true := by
  decide +kernel
def t187202 : CertTree := (.conflictDup 1 4 7 10)
theorem t187202_ok : checkTreeNode 11 72 13 [1,5,12,3,0,2,8,9,7,4] [] [] t187202 = true := by
  decide +kernel
def t187201 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t187201_ok : checkTreeNode 11 72 13 [1,5,0,3,0,2,8,9,7,4] [12] [] t187201 = true := by
  decide +kernel
def t187200 : CertTree := (.branch false t209564 [(4,t209565),(7,t209566)])
theorem t187200_ok : checkTreeNode 11 72 13 [1,5,9,3,0,2,8,0,7,4] [] [] t187200 = true := by
  dsimp only [t187200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209564_ok,t209565_ok,t209566_ok]
  decide +kernel
def t187199 : CertTree := (.advance 4 6 t209563)
theorem t187199_ok : checkTreeNode 11 72 13 [1,5,0,3,11,2,7,10,8,4] [] [] t187199 = true := by
  dsimp only [t187199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209563_ok]
  decide +kernel
def t187198 : CertTree := (.branch false t209560 [(2,t209561),(6,t209562)])
theorem t187198_ok : checkTreeNode 11 72 13 [1,5,0,3,7,2,0,8,11,4] [] [] t187198 = true := by
  dsimp only [t187198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209560_ok,t209561_ok,t209562_ok]
  decide +kernel
def t187159 : CertTree := (.branch false t209544 [(4,t209545),(7,t209546)])
theorem t187159_ok : checkTreeNode 11 72 13 [1,11,3,7,0,2,6,0,5,4] [] [] t187159 = true := by
  dsimp only [t187159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209544_ok,t209545_ok,t209546_ok]
  decide +kernel
def t187158 : CertTree := (.advance 1 3 t209543)
theorem t187158_ok : checkTreeNode 11 72 13 [1,10,3,0,6,2,0,7,5,4] [] [] t187158 = true := by
  dsimp only [t187158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209543_ok]
  decide +kernel
def t156197 : CertTree := (.advance 2 4 t187212)
theorem t156197_ok : checkTreeNode 11 72 12 [1,7,9,3,0,2,0,5,6,4] [] [] t156197 = true := by
  dsimp only [t156197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187212_ok]
  decide +kernel
def t156196 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t156196_ok : checkTreeNode 11 72 12 [1,8,0,3,0,2,5,11,6,4] [] [] t156196 = true := by
  decide +kernel
def t156195 : CertTree := (.branch false t187209 [(2,t187210),(7,t187211)])
theorem t156195_ok : checkTreeNode 11 72 12 [1,8,0,3,11,2,5,0,6,4] [] [] t156195 = true := by
  dsimp only [t156195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187209_ok,t187210_ok,t187211_ok]
  decide +kernel
def t156194 : CertTree := (.branch false t187206 [(4,t187207),(7,t187208)])
theorem t156194_ok : checkTreeNode 11 72 12 [1,8,11,3,0,2,5,0,6,4] [] [] t156194 = true := by
  dsimp only [t156194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187206_ok,t187207_ok,t187208_ok]
  decide +kernel
def t156193 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t156193_ok : checkTreeNode 11 72 12 [1,8,0,3,0,2,5,0,6,4] [11] [] t156193 = true := by
  decide +kernel
def t156192 : CertTree := (.advance 8 10 t187205)
theorem t156192_ok : checkTreeNode 11 72 12 [1,10,6,3,0,2,5,0,8,4] [] [] t156192 = true := by
  dsimp only [t156192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187205_ok]
  decide +kernel
def t156191 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t156191_ok : checkTreeNode 11 72 12 [1,0,5,3,0,2,7,11,6,4] [] [] t156191 = true := by
  decide +kernel
def t156190 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t156190_ok : checkTreeNode 11 72 12 [1,0,5,3,11,2,7,0,6,4] [] [] t156190 = true := by
  decide +kernel
def t156189 : CertTree := (.advance 0 2 t187204)
theorem t156189_ok : checkTreeNode 11 72 12 [1,11,5,3,0,2,7,0,6,4] [] [] t156189 = true := by
  dsimp only [t156189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187204_ok]
  decide +kernel
def t156188 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t156188_ok : checkTreeNode 11 72 12 [1,0,5,3,0,2,7,0,6,4] [11] [] t156188 = true := by
  decide +kernel
def t156187 : CertTree := (.branch false t187201 [(2,t187202),(4,t187203)])
theorem t156187_ok : checkTreeNode 11 72 12 [1,5,0,3,0,2,8,9,7,4] [] [] t156187 = true := by
  dsimp only [t156187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187201_ok,t187202_ok,t187203_ok]
  decide +kernel
def t156186 : CertTree := (.advance 2 4 t187200)
theorem t156186_ok : checkTreeNode 11 72 12 [1,5,9,3,0,2,8,0,7,4] [] [] t156186 = true := by
  dsimp only [t156186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187200_ok]
  decide +kernel
def t156185 : CertTree := (.conflictDup 4 6 8 10)
theorem t156185_ok : checkTreeNode 11 72 12 [1,5,0,3,11,2,8,7,9,4] [] [] t156185 = true := by
  decide +kernel
def t156184 : CertTree := (.conflictDup 0 4 7 10)
theorem t156184_ok : checkTreeNode 11 72 12 [1,5,11,3,0,2,8,7,9,4] [] [] t156184 = true := by
  decide +kernel
def t156183 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156183_ok : checkTreeNode 11 72 12 [1,5,0,3,0,2,8,7,9,4] [11] [] t156183 = true := by
  decide +kernel
def t156182 : CertTree := (.advance 8 10 t187199)
theorem t156182_ok : checkTreeNode 11 72 12 [1,5,0,3,11,2,7,10,8,4] [] [] t156182 = true := by
  dsimp only [t156182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187199_ok]
  decide +kernel
def t156181 : CertTree := (.conflictDup 0 3 6 8)
theorem t156181_ok : checkTreeNode 11 72 12 [1,5,11,3,0,2,7,10,8,4] [] [] t156181 = true := by
  decide +kernel
def t156180 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t156180_ok : checkTreeNode 11 72 12 [1,5,0,3,0,2,7,10,8,4] [11] [] t156180 = true := by
  decide +kernel
def t156179 : CertTree := (.conflictDup 0 4 7 9)
theorem t156179_ok : checkTreeNode 11 72 12 [1,5,10,3,0,2,7,11,8,4] [] [] t156179 = true := by
  decide +kernel
def t156178 : CertTree := (.conflictDup 2 4 4 6)
theorem t156178_ok : checkTreeNode 11 72 12 [1,5,10,3,11,2,7,0,8,4] [] [] t156178 = true := by
  decide +kernel
def t156177 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t156177_ok : checkTreeNode 11 72 12 [1,5,10,3,0,2,7,0,8,4] [11] [] t156177 = true := by
  decide +kernel
def t156176 : CertTree := (.conflictDup 3 5 8 10)
theorem t156176_ok : checkTreeNode 11 72 12 [1,5,0,3,11,2,7,8,10,4] [] [] t156176 = true := by
  decide +kernel
def t156175 : CertTree := (.conflictDup 2 4 8 10)
theorem t156175_ok : checkTreeNode 11 72 12 [1,5,11,3,0,2,7,8,10,4] [] [] t156175 = true := by
  decide +kernel
def t156174 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156174_ok : checkTreeNode 11 72 12 [1,5,0,3,0,2,7,8,10,4] [11] [] t156174 = true := by
  decide +kernel
def t156173 : CertTree := (.advance 3 6 t187198)
theorem t156173_ok : checkTreeNode 11 72 12 [1,5,0,3,7,2,0,8,11,4] [] [] t156173 = true := by
  dsimp only [t156173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187198_ok]
  decide +kernel
def t156172 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(2308,p 0x4a52)] [])
theorem t156172_ok : checkTreeNode 11 72 12 [1,5,0,3,7,2,11,8,0,4] [] [] t156172 = true := by
  decide +kernel
def t156171 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t156171_ok : checkTreeNode 11 72 12 [1,5,11,3,7,2,0,8,0,4] [] [] t156171 = true := by
  decide +kernel
def t156170 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t156170_ok : checkTreeNode 11 72 12 [1,5,0,3,7,2,0,8,0,4] [11] [] t156170 = true := by
  decide +kernel
def t156118 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t156118_ok : checkTreeNode 11 72 12 [1,0,3,7,0,2,6,11,5,4] [] [] t156118 = true := by
  decide +kernel
def t156117 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t156117_ok : checkTreeNode 11 72 12 [1,0,3,7,11,2,6,0,5,4] [] [] t156117 = true := by
  decide +kernel
def t156116 : CertTree := (.advance 0 2 t187159)
theorem t156116_ok : checkTreeNode 11 72 12 [1,11,3,7,0,2,6,0,5,4] [] [] t156116 = true := by
  dsimp only [t156116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187159_ok]
  decide +kernel
def t156115 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t156115_ok : checkTreeNode 11 72 12 [1,0,3,7,0,2,6,0,5,4] [11] [] t156115 = true := by
  decide +kernel
def t156114 : CertTree := (.advance 7 9 t187158)
theorem t156114_ok : checkTreeNode 11 72 12 [1,10,3,0,6,2,0,7,5,4] [] [] t156114 = true := by
  dsimp only [t156114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187158_ok]
  decide +kernel
def t118973 : CertTree := (.advance 7 9 t156197)
theorem t118973_ok : checkTreeNode 11 72 11 [1,7,9,3,0,2,0,5,6,4] [] [] t118973 = true := by
  dsimp only [t118973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156197_ok]
  decide +kernel
def t118972 : CertTree := (.conflictDup 4 6 8 10)
theorem t118972_ok : checkTreeNode 11 72 11 [1,6,0,3,10,2,9,5,8,4] [] [] t118972 = true := by
  decide +kernel
def t118971 : CertTree := (.conflictDup 0 3 7 10)
theorem t118971_ok : checkTreeNode 11 72 11 [1,6,10,3,0,2,9,5,8,4] [] [] t118971 = true := by
  decide +kernel
def t118970 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118970_ok : checkTreeNode 11 72 11 [1,6,0,3,0,2,9,5,8,4] [10] [] t118970 = true := by
  decide +kernel
def t118969 : CertTree := (.branch false t156193 [(2,t156194),(4,t156195),(7,t156196)])
theorem t118969_ok : checkTreeNode 11 72 11 [1,8,0,3,0,2,5,0,6,4] [] [] t118969 = true := by
  dsimp only [t118969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156193_ok,t156194_ok,t156195_ok,t156196_ok]
  decide +kernel
def t118968 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t118968_ok : checkTreeNode 11 72 11 [1,0,6,3,0,2,5,10,8,4] [] [] t118968 = true := by
  decide +kernel
def t118967 : CertTree := (.conflictDup 4 6 8 10)
theorem t118967_ok : checkTreeNode 11 72 11 [1,0,6,3,10,2,5,0,8,4] [] [] t118967 = true := by
  decide +kernel
def t118966 : CertTree := (.advance 0 2 t156192)
theorem t118966_ok : checkTreeNode 11 72 11 [1,10,6,3,0,2,5,0,8,4] [] [] t118966 = true := by
  dsimp only [t118966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156192_ok]
  decide +kernel
def t118965 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t118965_ok : checkTreeNode 11 72 11 [1,0,6,3,0,2,5,0,8,4] [10] [] t118965 = true := by
  decide +kernel
def t118964 : CertTree := (.branch false t156188 [(1,t156189),(4,t156190),(7,t156191)])
theorem t118964_ok : checkTreeNode 11 72 11 [1,0,5,3,0,2,7,0,6,4] [] [] t118964 = true := by
  dsimp only [t118964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156188_ok,t156189_ok,t156190_ok,t156191_ok]
  decide +kernel
def t118963 : CertTree := (.advance 8 10 t156187)
theorem t118963_ok : checkTreeNode 11 72 11 [1,5,0,3,0,2,8,9,7,4] [] [] t118963 = true := by
  dsimp only [t118963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156187_ok]
  decide +kernel
def t118962 : CertTree := (.advance 8 10 t156186)
theorem t118962_ok : checkTreeNode 11 72 11 [1,5,9,3,0,2,8,0,7,4] [] [] t118962 = true := by
  dsimp only [t118962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156186_ok]
  decide +kernel
def t118961 : CertTree := (.conflictDup 4 6 8 10)
theorem t118961_ok : checkTreeNode 11 72 11 [1,5,0,3,10,2,9,7,8,4] [] [] t118961 = true := by
  decide +kernel
def t118960 : CertTree := (.conflictDup 0 4 7 10)
theorem t118960_ok : checkTreeNode 11 72 11 [1,5,10,3,0,2,9,7,8,4] [] [] t118960 = true := by
  decide +kernel
def t118959 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118959_ok : checkTreeNode 11 72 11 [1,5,0,3,0,2,9,7,8,4] [10] [] t118959 = true := by
  decide +kernel
def t118958 : CertTree := (.branch false t156183 [(2,t156184),(4,t156185)])
theorem t118958_ok : checkTreeNode 11 72 11 [1,5,0,3,0,2,8,7,9,4] [] [] t118958 = true := by
  dsimp only [t118958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156183_ok,t156184_ok,t156185_ok]
  decide +kernel
def t118957 : CertTree := (.branch false t156180 [(2,t156181),(4,t156182)])
theorem t118957_ok : checkTreeNode 11 72 11 [1,5,0,3,0,2,7,10,8,4] [] [] t118957 = true := by
  dsimp only [t118957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156180_ok,t156181_ok,t156182_ok]
  decide +kernel
def t118956 : CertTree := (.conflictDup 4 6 8 10)
theorem t118956_ok : checkTreeNode 11 72 11 [1,5,0,3,10,2,7,0,8,4] [] [] t118956 = true := by
  decide +kernel
def t118955 : CertTree := (.branch false t156177 [(4,t156178),(7,t156179)])
theorem t118955_ok : checkTreeNode 11 72 11 [1,5,10,3,0,2,7,0,8,4] [] [] t118955 = true := by
  dsimp only [t118955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156177_ok,t156178_ok,t156179_ok]
  decide +kernel
def t118954 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t118954_ok : checkTreeNode 11 72 11 [1,5,0,3,0,2,7,0,8,4] [10] [] t118954 = true := by
  decide +kernel
def t118953 : CertTree := (.branch false t156174 [(2,t156175),(4,t156176)])
theorem t118953_ok : checkTreeNode 11 72 11 [1,5,0,3,0,2,7,8,10,4] [] [] t118953 = true := by
  dsimp only [t118953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156174_ok,t156175_ok,t156176_ok]
  decide +kernel
def t118952 : CertTree := (.conflictDup 3 6 6 8)
theorem t118952_ok : checkTreeNode 11 72 11 [1,5,0,3,10,2,7,8,0,4] [] [] t118952 = true := by
  decide +kernel
def t118951 : CertTree := (.conflictDup 1 3 6 8)
theorem t118951_ok : checkTreeNode 11 72 11 [1,5,10,3,0,2,7,8,0,4] [] [] t118951 = true := by
  decide +kernel
def t118950 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t118950_ok : checkTreeNode 11 72 11 [1,5,0,3,0,2,7,8,0,4] [10] [] t118950 = true := by
  decide +kernel
def t118949 : CertTree := (.conflictDup 0 3 8 10)
theorem t118949_ok : checkTreeNode 11 72 11 [1,5,8,3,0,2,7,0,10,4] [] [] t118949 = true := by
  decide +kernel
def t118948 : CertTree := (.conflictDup 0 4 6 8)
theorem t118948_ok : checkTreeNode 11 72 11 [1,5,8,3,0,2,7,10,0,4] [] [] t118948 = true := by
  decide +kernel
def t118947 : CertTree := (.conflictDup 1 3 3 5)
theorem t118947_ok : checkTreeNode 11 72 11 [1,5,8,3,10,2,7,0,0,4] [] [] t118947 = true := by
  decide +kernel
def t118946 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t118946_ok : checkTreeNode 11 72 11 [1,5,8,3,0,2,7,0,0,4] [10] [] t118946 = true := by
  decide +kernel
def t118945 : CertTree := (.branch false t156170 [(2,t156171),(6,t156172),(8,t156173)])
theorem t118945_ok : checkTreeNode 11 72 11 [1,5,0,3,7,2,0,8,0,4] [] [] t118945 = true := by
  dsimp only [t118945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156170_ok,t156171_ok,t156172_ok,t156173_ok]
  decide +kernel
def t118878 : CertTree := (.branch false t156115 [(1,t156116),(4,t156117),(7,t156118)])
theorem t118878_ok : checkTreeNode 11 72 11 [1,0,3,7,0,2,6,0,5,4] [] [] t118878 = true := by
  dsimp only [t118878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156115_ok,t156116_ok,t156117_ok,t156118_ok]
  decide +kernel
def t118877 : CertTree := (.conflictDup 5 7 7 9)
theorem t118877_ok : checkTreeNode 11 72 11 [1,0,3,0,6,2,10,7,5,4] [] [] t118877 = true := by
  decide +kernel
def t118876 : CertTree := (.conflictDup 3 5 7 10)
theorem t118876_ok : checkTreeNode 11 72 11 [1,0,3,10,6,2,0,7,5,4] [] [] t118876 = true := by
  decide +kernel
def t118875 : CertTree := (.advance 0 2 t156114)
theorem t118875_ok : checkTreeNode 11 72 11 [1,10,3,0,6,2,0,7,5,4] [] [] t118875 = true := by
  dsimp only [t118875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156114_ok]
  decide +kernel
def t118874 : CertTree := (.dual 10001 [(1667,p 0x131ce60e728d14830e1882),(833,p 0x1e39cc14840e1882)] [])
theorem t118874_ok : checkTreeNode 11 72 11 [1,0,3,0,6,2,0,7,5,4] [10] [] t118874 = true := by
  decide +kernel
def t80495 : CertTree := (.conflictDup 5 7 7 9)
theorem t80495_ok : checkTreeNode 11 72 10 [1,7,0,3,0,2,9,5,6,4] [] [] t80495 = true := by
  decide +kernel
def t80494 : CertTree := (.conflictDup 4 6 7 9)
theorem t80494_ok : checkTreeNode 11 72 10 [1,7,0,3,9,2,0,5,6,4] [] [] t80494 = true := by
  decide +kernel
def t80493 : CertTree := (.advance 8 10 t118973)
theorem t80493_ok : checkTreeNode 11 72 10 [1,7,9,3,0,2,0,5,6,4] [] [] t80493 = true := by
  dsimp only [t80493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118973_ok]
  decide +kernel
def t80492 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t80492_ok : checkTreeNode 11 72 10 [1,7,0,3,0,2,0,5,6,4] [9] [] t80492 = true := by
  decide +kernel
def t80491 : CertTree := (.branch false t118970 [(2,t118971),(4,t118972)])
theorem t80491_ok : checkTreeNode 11 72 10 [1,6,0,3,0,2,9,5,8,4] [] [] t80491 = true := by
  dsimp only [t80491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118970_ok,t118971_ok,t118972_ok]
  decide +kernel
def t80490 : CertTree := (.conflictDup 3 5 8 10)
theorem t80490_ok : checkTreeNode 11 72 10 [1,6,0,3,9,2,0,5,8,4] [] [] t80490 = true := by
  decide +kernel
def t80489 : CertTree := (.conflictDup 2 4 8 10)
theorem t80489_ok : checkTreeNode 11 72 10 [1,6,9,3,0,2,0,5,8,4] [] [] t80489 = true := by
  decide +kernel
def t80488 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t80488_ok : checkTreeNode 11 72 10 [1,6,0,3,0,2,0,5,8,4] [9] [] t80488 = true := by
  decide +kernel
def t80487 : CertTree := (.conflictDup 6 8 8 10)
theorem t80487_ok : checkTreeNode 11 72 10 [1,6,0,3,0,2,8,5,9,4] [] [] t80487 = true := by
  decide +kernel
def t80486 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t80486_ok : checkTreeNode 11 72 10 [1,6,0,3,9,2,8,5,0,4] [] [] t80486 = true := by
  decide +kernel
def t80485 : CertTree := (.conflictDup 1 3 5 8)
theorem t80485_ok : checkTreeNode 11 72 10 [1,6,9,3,0,2,8,5,0,4] [] [] t80485 = true := by
  decide +kernel
def t80484 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t80484_ok : checkTreeNode 11 72 10 [1,6,0,3,0,2,8,5,0,4] [9] [] t80484 = true := by
  decide +kernel
def t80483 : CertTree := (.conflictDup 3 6 8 10)
theorem t80483_ok : checkTreeNode 11 72 10 [1,6,0,3,8,2,0,5,9,4] [] [] t80483 = true := by
  decide +kernel
def t80482 : CertTree := (.conflictDup 3 5 5 7)
theorem t80482_ok : checkTreeNode 11 72 10 [1,6,0,3,8,2,9,5,0,4] [] [] t80482 = true := by
  decide +kernel
def t80481 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t80481_ok : checkTreeNode 11 72 10 [1,6,9,3,8,2,0,5,0,4] [] [] t80481 = true := by
  decide +kernel
def t80480 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t80480_ok : checkTreeNode 11 72 10 [1,6,0,3,8,2,0,5,0,4] [9] [] t80480 = true := by
  decide +kernel
def t80479 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t80479_ok : checkTreeNode 11 72 10 [1,0,8,3,0,2,5,9,6,4] [] [] t80479 = true := by
  decide +kernel
def t80478 : CertTree := (.conflictDup 2 4 4 6)
theorem t80478_ok : checkTreeNode 11 72 10 [1,0,8,3,9,2,5,0,6,4] [] [] t80478 = true := by
  decide +kernel
def t80477 : CertTree := (.conflictDup 0 2 8 10)
theorem t80477_ok : checkTreeNode 11 72 10 [1,9,8,3,0,2,5,0,6,4] [] [] t80477 = true := by
  decide +kernel
def t80476 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80476_ok : checkTreeNode 11 72 10 [1,0,8,3,0,2,5,0,6,4] [9] [] t80476 = true := by
  decide +kernel
def t80475 : CertTree := (.advance 8 10 t118969)
theorem t80475_ok : checkTreeNode 11 72 10 [1,8,0,3,0,2,5,0,6,4] [] [] t80475 = true := by
  dsimp only [t80475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118969_ok]
  decide +kernel
def t80474 : CertTree := (.branch false t118965 [(1,t118966),(4,t118967),(7,t118968)])
theorem t80474_ok : checkTreeNode 11 72 10 [1,0,6,3,0,2,5,0,8,4] [] [] t80474 = true := by
  dsimp only [t80474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118965_ok,t118966_ok,t118967_ok,t118968_ok]
  decide +kernel
def t80473 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t80473_ok : checkTreeNode 11 72 10 [1,0,5,3,0,2,9,7,6,4] [] [] t80473 = true := by
  decide +kernel
def t80472 : CertTree := (.conflictDup 2 5 7 10)
theorem t80472_ok : checkTreeNode 11 72 10 [1,0,5,3,9,2,0,7,6,4] [] [] t80472 = true := by
  decide +kernel
def t80471 : CertTree := (.conflictDup 0 2 8 10)
theorem t80471_ok : checkTreeNode 11 72 10 [1,9,5,3,0,2,0,7,6,4] [] [] t80471 = true := by
  decide +kernel
def t80470 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t80470_ok : checkTreeNode 11 72 10 [1,0,5,3,0,2,0,7,6,4] [9] [] t80470 = true := by
  decide +kernel
def t80469 : CertTree := (.advance 8 10 t118964)
theorem t80469_ok : checkTreeNode 11 72 10 [1,0,5,3,0,2,7,0,6,4] [] [] t80469 = true := by
  dsimp only [t80469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118964_ok]
  decide +kernel
def t80468 : CertTree := (.conflictDup 5 7 8 10)
theorem t80468_ok : checkTreeNode 11 72 10 [1,0,5,3,0,2,9,6,7,4] [] [] t80468 = true := by
  decide +kernel
def t80467 : CertTree := (.conflictDup 4 6 8 10)
theorem t80467_ok : checkTreeNode 11 72 10 [1,0,5,3,9,2,0,6,7,4] [] [] t80467 = true := by
  decide +kernel
def t80466 : CertTree := (.conflictDup 1 4 7 10)
theorem t80466_ok : checkTreeNode 11 72 10 [1,9,5,3,0,2,0,6,7,4] [] [] t80466 = true := by
  decide +kernel
def t80465 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t80465_ok : checkTreeNode 11 72 10 [1,0,5,3,0,2,0,6,7,4] [9] [] t80465 = true := by
  decide +kernel
def t80464 : CertTree := (.conflictDup 5 7 8 10)
theorem t80464_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,9,8,7,4] [] [] t80464 = true := by
  decide +kernel
def t80463 : CertTree := (.conflictDup 4 6 8 10)
theorem t80463_ok : checkTreeNode 11 72 10 [1,5,0,3,9,2,0,8,7,4] [] [] t80463 = true := by
  decide +kernel
def t80462 : CertTree := (.conflictDup 0 3 7 9)
theorem t80462_ok : checkTreeNode 11 72 10 [1,5,9,3,0,2,0,8,7,4] [] [] t80462 = true := by
  decide +kernel
def t80461 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t80461_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,0,8,7,4] [9] [] t80461 = true := by
  decide +kernel
def t80460 : CertTree := (.advance 5 7 t118963)
theorem t80460_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,8,9,7,4] [] [] t80460 = true := by
  dsimp only [t80460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118963_ok]
  decide +kernel
def t80459 : CertTree := (.conflictDup 4 6 8 10)
theorem t80459_ok : checkTreeNode 11 72 10 [1,5,0,3,9,2,8,0,7,4] [] [] t80459 = true := by
  decide +kernel
def t80458 : CertTree := (.advance 5 7 t118962)
theorem t80458_ok : checkTreeNode 11 72 10 [1,5,9,3,0,2,8,0,7,4] [] [] t80458 = true := by
  dsimp only [t80458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118962_ok]
  decide +kernel
def t80457 : CertTree := (.dual 10001 [(641,p 0x2a520e290622394834518828c2),(385,p 0x2a520e21061e31482c418820c2),(128,p 0x29081a31482c418820c2)] [])
theorem t80457_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,8,0,7,4] [9] [] t80457 = true := by
  decide +kernel
def t80456 : CertTree := (.branch false t118959 [(2,t118960),(4,t118961)])
theorem t80456_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,9,7,8,4] [] [] t80456 = true := by
  dsimp only [t80456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118959_ok,t118960_ok,t118961_ok]
  decide +kernel
def t80455 : CertTree := (.conflictDup 3 5 8 10)
theorem t80455_ok : checkTreeNode 11 72 10 [1,5,0,3,9,2,0,7,8,4] [] [] t80455 = true := by
  decide +kernel
def t80454 : CertTree := (.conflictDup 2 4 8 10)
theorem t80454_ok : checkTreeNode 11 72 10 [1,5,9,3,0,2,0,7,8,4] [] [] t80454 = true := by
  decide +kernel
def t80453 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t80453_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,0,7,8,4] [9] [] t80453 = true := by
  decide +kernel
def t80452 : CertTree := (.advance 5 7 t118958)
theorem t80452_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,8,7,9,4] [] [] t80452 = true := by
  dsimp only [t80452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118958_ok]
  decide +kernel
def t80451 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c2c418820c2)] [])
theorem t80451_ok : checkTreeNode 11 72 10 [1,5,0,3,9,2,8,7,0,4] [] [] t80451 = true := by
  decide +kernel
def t80450 : CertTree := (.conflictDup 0 3 6 8)
theorem t80450_ok : checkTreeNode 11 72 10 [1,5,9,3,0,2,8,7,0,4] [] [] t80450 = true := by
  decide +kernel
def t80449 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t80449_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,8,7,0,4] [9] [] t80449 = true := by
  decide +kernel
def t80448 : CertTree := (.conflictDup 3 6 8 10)
theorem t80448_ok : checkTreeNode 11 72 10 [1,5,0,3,8,2,0,7,9,4] [] [] t80448 = true := by
  decide +kernel
def t80447 : CertTree := (.conflictDup 3 5 5 7)
theorem t80447_ok : checkTreeNode 11 72 10 [1,5,0,3,8,2,9,7,0,4] [] [] t80447 = true := by
  decide +kernel
def t80446 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t80446_ok : checkTreeNode 11 72 10 [1,5,9,3,8,2,0,7,0,4] [] [] t80446 = true := by
  decide +kernel
def t80445 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t80445_ok : checkTreeNode 11 72 10 [1,5,0,3,8,2,0,7,0,4] [9] [] t80445 = true := by
  decide +kernel
def t80444 : CertTree := (.branch false t118954 [(2,t118955),(4,t118956),(7,t118957)])
theorem t80444_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,7,0,8,4] [] [] t80444 = true := by
  dsimp only [t80444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118954_ok,t118955_ok,t118956_ok,t118957_ok]
  decide +kernel
def t80443 : CertTree := (.branch false t118950 [(2,t118951),(4,t118952),(8,t118953)])
theorem t80443_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,7,8,0,4] [] [] t80443 = true := by
  dsimp only [t80443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118950_ok,t118951_ok,t118952_ok,t118953_ok]
  decide +kernel
def t80442 : CertTree := (.branch false t118946 [(4,t118947),(7,t118948),(8,t118949)])
theorem t80442_ok : checkTreeNode 11 72 10 [1,5,8,3,0,2,7,0,0,4] [] [] t80442 = true := by
  dsimp only [t80442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118946_ok,t118947_ok,t118948_ok,t118949_ok]
  decide +kernel
def t80441 : CertTree := (.advance 3 5 t118945)
theorem t80441_ok : checkTreeNode 11 72 10 [1,5,0,3,7,2,0,8,0,4] [] [] t80441 = true := by
  dsimp only [t80441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118945_ok]
  decide +kernel
def t80344 : CertTree := (.advance 2 4 t118878)
theorem t80344_ok : checkTreeNode 11 72 10 [1,0,3,7,0,2,6,0,5,4] [] [] t80344 = true := by
  dsimp only [t80344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118878_ok]
  decide +kernel
def t80343 : CertTree := (.branch false t118874 [(1,t118875),(3,t118876),(6,t118877)])
theorem t80343_ok : checkTreeNode 11 72 10 [1,0,3,0,6,2,0,7,5,4] [] [] t80343 = true := by
  dsimp only [t80343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118874_ok,t118875_ok,t118876_ok,t118877_ok]
  decide +kernel
def t46833 : CertTree := (.branch false t80492 [(2,t80493),(4,t80494),(6,t80495)])
theorem t46833_ok : checkTreeNode 11 72 9 [1,7,0,3,0,2,0,5,6,4] [] [] t46833 = true := by
  dsimp only [t46833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80492_ok,t80493_ok,t80494_ok,t80495_ok]
  decide +kernel
def t46832 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t46832_ok : checkTreeNode 11 72 9 [1,0,6,3,0,2,8,5,7,4] [] [] t46832 = true := by
  decide +kernel
def t46831 : CertTree := (.conflictDup 3 5 8 10)
theorem t46831_ok : checkTreeNode 11 72 9 [1,0,6,3,8,2,0,5,7,4] [] [] t46831 = true := by
  decide +kernel
def t46830 : CertTree := (.conflictDup 0 2 2 4)
theorem t46830_ok : checkTreeNode 11 72 9 [1,8,6,3,0,2,0,5,7,4] [] [] t46830 = true := by
  decide +kernel
def t46829 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t46829_ok : checkTreeNode 11 72 9 [1,0,6,3,0,2,0,5,7,4] [8] [] t46829 = true := by
  decide +kernel
def t46828 : CertTree := (.branch false t80488 [(2,t80489),(4,t80490),(6,t80491)])
theorem t46828_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,0,5,8,4] [] [] t46828 = true := by
  dsimp only [t46828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80488_ok,t80489_ok,t80490_ok,t80491_ok]
  decide +kernel
def t46827 : CertTree := (.branch false t80484 [(2,t80485),(4,t80486),(8,t80487)])
theorem t46827_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,8,5,0,4] [] [] t46827 = true := by
  dsimp only [t46827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80484_ok,t80485_ok,t80486_ok,t80487_ok]
  decide +kernel
def t46826 : CertTree := (.branch false t80480 [(2,t80481),(6,t80482),(8,t80483)])
theorem t46826_ok : checkTreeNode 11 72 9 [1,6,0,3,8,2,0,5,0,4] [] [] t46826 = true := by
  dsimp only [t46826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80480_ok,t80481_ok,t80482_ok,t80483_ok]
  decide +kernel
def t46825 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t46825_ok : checkTreeNode 11 72 9 [1,6,8,3,0,2,0,5,0,4] [] [] t46825 = true := by
  decide +kernel
def t46824 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t46824_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,0,5,0,4] [8] [] t46824 = true := by
  decide +kernel
def t46823 : CertTree := (.dual 6 [(1,p 0x3c72904922082)] [])
theorem t46823_ok : checkTreeNode 11 72 9 [1,0,0,3,0,2,5,8,6,4] [] [] t46823 = true := by
  decide +kernel
def t46822 : CertTree := (.conflictDup 4 6 8 10)
theorem t46822_ok : checkTreeNode 11 72 9 [1,0,0,3,8,2,5,0,6,4] [] [] t46822 = true := by
  decide +kernel
def t46821 : CertTree := (.branch false t80476 [(1,t80477),(4,t80478),(7,t80479)])
theorem t46821_ok : checkTreeNode 11 72 9 [1,0,8,3,0,2,5,0,6,4] [] [] t46821 = true := by
  dsimp only [t46821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80476_ok,t80477_ok,t80478_ok,t80479_ok]
  decide +kernel
def t46820 : CertTree := (.advance 0 2 t80475)
theorem t46820_ok : checkTreeNode 11 72 9 [1,8,0,3,0,2,5,0,6,4] [] [] t46820 = true := by
  dsimp only [t46820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80475_ok]
  decide +kernel
def t46819 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t46819_ok : checkTreeNode 11 72 9 [1,0,0,3,0,2,5,0,6,4] [8] [] t46819 = true := by
  decide +kernel
def t46818 : CertTree := (.advance 2 4 t80474)
theorem t46818_ok : checkTreeNode 11 72 9 [1,0,6,3,0,2,5,0,8,4] [] [] t46818 = true := by
  dsimp only [t46818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80474_ok]
  decide +kernel
def t46817 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e29261e394818a3122082),(834,p 0xa94940d18a4122082)] [])
theorem t46817_ok : checkTreeNode 11 72 9 [1,0,6,3,0,2,5,8,0,4] [] [] t46817 = true := by
  decide +kernel
def t46816 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t46816_ok : checkTreeNode 11 72 9 [1,0,6,3,8,2,5,0,0,4] [] [] t46816 = true := by
  decide +kernel
def t46815 : CertTree := (.conflictDup 0 2 2 4)
theorem t46815_ok : checkTreeNode 11 72 9 [1,8,6,3,0,2,5,0,0,4] [] [] t46815 = true := by
  decide +kernel
def t46814 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t46814_ok : checkTreeNode 11 72 9 [1,0,6,3,0,2,5,0,0,4] [8] [] t46814 = true := by
  decide +kernel
def t46813 : CertTree := (.branch false t80470 [(1,t80471),(4,t80472),(6,t80473)])
theorem t46813_ok : checkTreeNode 11 72 9 [1,0,5,3,0,2,0,7,6,4] [] [] t46813 = true := by
  dsimp only [t46813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80470_ok,t80471_ok,t80472_ok,t80473_ok]
  decide +kernel
def t46812 : CertTree := (.advance 5 7 t80469)
theorem t46812_ok : checkTreeNode 11 72 9 [1,0,5,3,0,2,7,0,6,4] [] [] t46812 = true := by
  dsimp only [t46812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80469_ok]
  decide +kernel
def t46811 : CertTree := (.branch false t80465 [(1,t80466),(4,t80467),(6,t80468)])
theorem t46811_ok : checkTreeNode 11 72 9 [1,0,5,3,0,2,0,6,7,4] [] [] t46811 = true := by
  dsimp only [t46811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80465_ok,t80466_ok,t80467_ok,t80468_ok]
  decide +kernel
def t46810 : CertTree := (.branch false t80461 [(2,t80462),(4,t80463),(6,t80464)])
theorem t46810_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,0,8,7,4] [] [] t46810 = true := by
  dsimp only [t46810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80461_ok,t80462_ok,t80463_ok,t80464_ok]
  decide +kernel
def t46809 : CertTree := (.branch false t80457 [(2,t80458),(4,t80459),(7,t80460)])
theorem t46809_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,8,0,7,4] [] [] t46809 = true := by
  dsimp only [t46809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80457_ok,t80458_ok,t80459_ok,t80460_ok]
  decide +kernel
def t46808 : CertTree := (.conflictDup 3 5 8 10)
theorem t46808_ok : checkTreeNode 11 72 9 [1,5,0,3,8,2,0,0,7,4] [] [] t46808 = true := by
  decide +kernel
def t46807 : CertTree := (.conflictDup 2 4 8 10)
theorem t46807_ok : checkTreeNode 11 72 9 [1,5,8,3,0,2,0,0,7,4] [] [] t46807 = true := by
  decide +kernel
def t46806 : CertTree := (.dual 7 [(1,p 0x55320e61e39482c418820c2)] [])
theorem t46806_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,0,0,7,4] [8] [] t46806 = true := by
  decide +kernel
def t46805 : CertTree := (.branch false t80453 [(2,t80454),(4,t80455),(6,t80456)])
theorem t46805_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,0,7,8,4] [] [] t46805 = true := by
  dsimp only [t46805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80453_ok,t80454_ok,t80455_ok,t80456_ok]
  decide +kernel
def t46804 : CertTree := (.branch false t80449 [(2,t80450),(4,t80451),(8,t80452)])
theorem t46804_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,8,7,0,4] [] [] t46804 = true := by
  dsimp only [t46804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80449_ok,t80450_ok,t80451_ok,t80452_ok]
  decide +kernel
def t46803 : CertTree := (.branch false t80445 [(2,t80446),(6,t80447),(8,t80448)])
theorem t46803_ok : checkTreeNode 11 72 9 [1,5,0,3,8,2,0,7,0,4] [] [] t46803 = true := by
  dsimp only [t46803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80445_ok,t80446_ok,t80447_ok,t80448_ok]
  decide +kernel
def t46802 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t46802_ok : checkTreeNode 11 72 9 [1,5,8,3,0,2,0,7,0,4] [] [] t46802 = true := by
  decide +kernel
def t46801 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t46801_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,0,7,0,4] [8] [] t46801 = true := by
  decide +kernel
def t46800 : CertTree := (.advance 5 7 t80444)
theorem t46800_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,7,0,8,4] [] [] t46800 = true := by
  dsimp only [t46800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80444_ok]
  decide +kernel
def t46799 : CertTree := (.advance 5 7 t80443)
theorem t46799_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,7,8,0,4] [] [] t46799 = true := by
  dsimp only [t46799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80443_ok]
  decide +kernel
def t46798 : CertTree := (.dual 9998 [(526,p 0x555290714830a41442083c718838c2),(527,p 0x1544841c18c6),(1579,p 0x54842018c6),(526,p 0x264210)] [])
theorem t46798_ok : checkTreeNode 11 72 9 [1,5,0,3,8,2,7,0,0,4] [] [] t46798 = true := by
  decide +kernel
def t46797 : CertTree := (.advance 5 7 t80442)
theorem t46797_ok : checkTreeNode 11 72 9 [1,5,8,3,0,2,7,0,0,4] [] [] t46797 = true := by
  dsimp only [t46797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80442_ok]
  decide +kernel
def t46796 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t46796_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,7,0,0,4] [8] [] t46796 = true := by
  decide +kernel
def t46795 : CertTree := (.conflictDup 3 6 8 10)
theorem t46795_ok : checkTreeNode 11 72 9 [1,5,0,3,7,2,0,0,8,4] [] [] t46795 = true := by
  decide +kernel
def t46794 : CertTree := (.advance 4 6 t80441)
theorem t46794_ok : checkTreeNode 11 72 9 [1,5,0,3,7,2,0,8,0,4] [] [] t46794 = true := by
  dsimp only [t46794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80441_ok]
  decide +kernel
def t46793 : CertTree := (.conflictDup 3 5 5 7)
theorem t46793_ok : checkTreeNode 11 72 9 [1,5,0,3,7,2,8,0,0,4] [] [] t46793 = true := by
  decide +kernel
def t46792 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t46792_ok : checkTreeNode 11 72 9 [1,5,8,3,7,2,0,0,0,4] [] [] t46792 = true := by
  decide +kernel
def t46791 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t46791_ok : checkTreeNode 11 72 9 [1,5,0,3,7,2,0,0,0,4] [8] [] t46791 = true := by
  decide +kernel
def t46689 : CertTree := (.conflictDup 2 4 5 7)
theorem t46689_ok : checkTreeNode 11 72 9 [1,0,3,7,0,2,8,6,5,4] [] [] t46689 = true := by
  decide +kernel
def t46688 : CertTree := (.conflictDup 3 5 7 10)
theorem t46688_ok : checkTreeNode 11 72 9 [1,0,3,7,8,2,0,6,5,4] [] [] t46688 = true := by
  decide +kernel
def t46687 : CertTree := (.conflictDup 0 2 8 10)
theorem t46687_ok : checkTreeNode 11 72 9 [1,8,3,7,0,2,0,6,5,4] [] [] t46687 = true := by
  decide +kernel
def t46686 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t46686_ok : checkTreeNode 11 72 9 [1,0,3,7,0,2,0,6,5,4] [8] [] t46686 = true := by
  decide +kernel
def t46685 : CertTree := (.advance 8 10 t80344)
theorem t46685_ok : checkTreeNode 11 72 9 [1,0,3,7,0,2,6,0,5,4] [] [] t46685 = true := by
  dsimp only [t46685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80344_ok]
  decide +kernel
def t46684 : CertTree := (.advance 8 10 t80343)
theorem t46684_ok : checkTreeNode 11 72 9 [1,0,3,0,6,2,0,7,5,4] [] [] t46684 = true := by
  dsimp only [t46684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80343_ok]
  decide +kernel
def t23387 : CertTree := (.dual 20 [(1,p 0x4482905922082),(1,p 0x3c62905922082),(1,p 0x3c62904922082),(1,p 0xa1082)] [])
theorem t23387_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,7,5,6,4] [] [] t23387 = true := by
  decide +kernel
def t23386 : CertTree := (.conflictDup 3 5 8 10)
theorem t23386_ok : checkTreeNode 11 72 8 [1,0,0,3,7,2,0,5,6,4] [] [] t23386 = true := by
  decide +kernel
def t23385 : CertTree := (.conflictDup 2 4 8 10)
theorem t23385_ok : checkTreeNode 11 72 8 [1,0,7,3,0,2,0,5,6,4] [] [] t23385 = true := by
  decide +kernel
def t23384 : CertTree := (.advance 0 2 t46833)
theorem t23384_ok : checkTreeNode 11 72 8 [1,7,0,3,0,2,0,5,6,4] [] [] t23384 = true := by
  dsimp only [t23384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46833_ok]
  decide +kernel
def t23383 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23383_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,0,5,6,4] [7] [] t23383 = true := by
  decide +kernel
def t23382 : CertTree := (.branch false t46829 [(1,t46830),(4,t46831),(6,t46832)])
theorem t23382_ok : checkTreeNode 11 72 8 [1,0,6,3,0,2,0,5,7,4] [] [] t23382 = true := by
  dsimp only [t23382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46829_ok,t46830_ok,t46831_ok,t46832_ok]
  decide +kernel
def t23381 : CertTree := (.conflictDup 2 4 5 7)
theorem t23381_ok : checkTreeNode 11 72 8 [1,0,6,3,0,2,7,5,0,4] [] [] t23381 = true := by
  decide +kernel
def t23380 : CertTree := (.conflictDup 2 4 4 6)
theorem t23380_ok : checkTreeNode 11 72 8 [1,0,6,3,7,2,0,5,0,4] [] [] t23380 = true := by
  decide +kernel
def t23379 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t23379_ok : checkTreeNode 11 72 8 [1,7,6,3,0,2,0,5,0,4] [] [] t23379 = true := by
  decide +kernel
def t23378 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t23378_ok : checkTreeNode 11 72 8 [1,0,6,3,0,2,0,5,0,4] [7] [] t23378 = true := by
  decide +kernel
def t23377 : CertTree := (.branch false t46824 [(2,t46825),(4,t46826),(6,t46827),(8,t46828)])
theorem t23377_ok : checkTreeNode 11 72 8 [1,6,0,3,0,2,0,5,0,4] [] [] t23377 = true := by
  dsimp only [t23377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46824_ok,t46825_ok,t46826_ok,t46827_ok,t46828_ok]
  decide +kernel
def t23376 : CertTree := (.branch false t46819 [(1,t46820),(2,t46821),(4,t46822),(7,t46823)])
theorem t23376_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,5,0,6,4] [] [] t23376 = true := by
  dsimp only [t23376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46819_ok,t46820_ok,t46821_ok,t46822_ok,t46823_ok]
  decide +kernel
def t23375 : CertTree := (.branch false t46814 [(1,t46815),(4,t46816),(7,t46817),(8,t46818)])
theorem t23375_ok : checkTreeNode 11 72 8 [1,0,6,3,0,2,5,0,0,4] [] [] t23375 = true := by
  dsimp only [t23375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46814_ok,t46815_ok,t46816_ok,t46817_ok,t46818_ok]
  decide +kernel
def t23374 : CertTree := (.advance 2 4 t46813)
theorem t23374_ok : checkTreeNode 11 72 8 [1,0,5,3,0,2,0,7,6,4] [] [] t23374 = true := by
  dsimp only [t23374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46813_ok]
  decide +kernel
def t23373 : CertTree := (.advance 2 4 t46812)
theorem t23373_ok : checkTreeNode 11 72 8 [1,0,5,3,0,2,7,0,6,4] [] [] t23373 = true := by
  dsimp only [t23373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46812_ok]
  decide +kernel
def t23372 : CertTree := (.conflictDup 3 5 8 10)
theorem t23372_ok : checkTreeNode 11 72 8 [1,0,5,3,7,2,0,0,6,4] [] [] t23372 = true := by
  decide +kernel
def t23371 : CertTree := (.conflictDup 0 2 2 4)
theorem t23371_ok : checkTreeNode 11 72 8 [1,7,5,3,0,2,0,0,6,4] [] [] t23371 = true := by
  decide +kernel
def t23370 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23370_ok : checkTreeNode 11 72 8 [1,0,5,3,0,2,0,0,6,4] [7] [] t23370 = true := by
  decide +kernel
def t23369 : CertTree := (.advance 2 4 t46811)
theorem t23369_ok : checkTreeNode 11 72 8 [1,0,5,3,0,2,0,6,7,4] [] [] t23369 = true := by
  dsimp only [t23369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46811_ok]
  decide +kernel
def t23368 : CertTree := (.dual 8 [(1,p 0x54a4a0524e29261e394818a3122082),(1,p 0xa1082)] [])
theorem t23368_ok : checkTreeNode 11 72 8 [1,0,5,3,0,2,7,6,0,4] [] [] t23368 = true := by
  decide +kernel
def t23367 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t23367_ok : checkTreeNode 11 72 8 [1,0,5,3,7,2,0,6,0,4] [] [] t23367 = true := by
  decide +kernel
def t23366 : CertTree := (.conflictDup 0 2 2 4)
theorem t23366_ok : checkTreeNode 11 72 8 [1,7,5,3,0,2,0,6,0,4] [] [] t23366 = true := by
  decide +kernel
def t23365 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t23365_ok : checkTreeNode 11 72 8 [1,0,5,3,0,2,0,6,0,4] [7] [] t23365 = true := by
  decide +kernel
def t23364 : CertTree := (.branch false t46806 [(2,t46807),(4,t46808),(6,t46809),(7,t46810)])
theorem t23364_ok : checkTreeNode 11 72 8 [1,5,0,3,0,2,0,0,7,4] [] [] t23364 = true := by
  dsimp only [t23364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46806_ok,t46807_ok,t46808_ok,t46809_ok,t46810_ok]
  decide +kernel
def t23363 : CertTree := (.branch false t46801 [(2,t46802),(4,t46803),(6,t46804),(8,t46805)])
theorem t23363_ok : checkTreeNode 11 72 8 [1,5,0,3,0,2,0,7,0,4] [] [] t23363 = true := by
  dsimp only [t23363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46801_ok,t46802_ok,t46803_ok,t46804_ok,t46805_ok]
  decide +kernel
def t23362 : CertTree := (.branch false t46796 [(2,t46797),(4,t46798),(7,t46799),(8,t46800)])
theorem t23362_ok : checkTreeNode 11 72 8 [1,5,0,3,0,2,7,0,0,4] [] [] t23362 = true := by
  dsimp only [t23362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46796_ok,t46797_ok,t46798_ok,t46799_ok,t46800_ok]
  decide +kernel
def t23361 : CertTree := (.branch false t46791 [(2,t46792),(6,t46793),(7,t46794),(8,t46795)])
theorem t23361_ok : checkTreeNode 11 72 8 [1,5,0,3,7,2,0,0,0,4] [] [] t23361 = true := by
  dsimp only [t23361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46791_ok,t46792_ok,t46793_ok,t46794_ok,t46795_ok]
  decide +kernel
def t23360 : CertTree := (.dual 3 [(1,p 0x154d11ce61a2948)] [])
theorem t23360_ok : checkTreeNode 11 72 8 [1,5,7,3,0,2,0,0,0,4] [] [] t23360 = true := by
  decide +kernel
def t23359 : CertTree := (.dual 10000 [(526,p 0x1555528e622394834518828c2),(527,p 0x1555520e61e31482c418820c2),(175,p 0x155511ce61a314824418820c2),(351,p 0x4c8420294a)] [])
theorem t23359_ok : checkTreeNode 11 72 8 [1,5,0,3,0,2,0,0,0,4] [7] [] t23359 = true := by
  decide +kernel
def t23286 : CertTree := (.conflictDup 5 7 8 10)
theorem t23286_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,7,6,5,4] [] [] t23286 = true := by
  decide +kernel
def t23285 : CertTree := (.conflictDup 4 6 8 10)
theorem t23285_ok : checkTreeNode 11 72 8 [1,0,3,0,7,2,0,6,5,4] [] [] t23285 = true := by
  decide +kernel
def t23284 : CertTree := (.branch false t46686 [(1,t46687),(4,t46688),(6,t46689)])
theorem t23284_ok : checkTreeNode 11 72 8 [1,0,3,7,0,2,0,6,5,4] [] [] t23284 = true := by
  dsimp only [t23284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46686_ok,t46687_ok,t46688_ok,t46689_ok]
  decide +kernel
def t23283 : CertTree := (.conflictDup 0 3 7 9)
theorem t23283_ok : checkTreeNode 11 72 8 [1,7,3,0,0,2,0,6,5,4] [] [] t23283 = true := by
  decide +kernel
def t23282 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t23282_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,0,6,5,4] [7] [] t23282 = true := by
  decide +kernel
def t23281 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t23281_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,6,7,5,4] [] [] t23281 = true := by
  decide +kernel
def t23280 : CertTree := (.conflictDup 4 6 8 10)
theorem t23280_ok : checkTreeNode 11 72 8 [1,0,3,0,7,2,6,0,5,4] [] [] t23280 = true := by
  decide +kernel
def t23279 : CertTree := (.advance 5 7 t46685)
theorem t23279_ok : checkTreeNode 11 72 8 [1,0,3,7,0,2,6,0,5,4] [] [] t23279 = true := by
  dsimp only [t23279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46685_ok]
  decide +kernel
def t23278 : CertTree := (.conflictDup 0 2 5 7)
theorem t23278_ok : checkTreeNode 11 72 8 [1,7,3,0,0,2,6,0,5,4] [] [] t23278 = true := by
  decide +kernel
def t23277 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t23277_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,6,0,5,4] [7] [] t23277 = true := by
  decide +kernel
def t23276 : CertTree := (.advance 4 6 t46684)
theorem t23276_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,0,7,5,4] [] [] t23276 = true := by
  dsimp only [t23276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46684_ok]
  decide +kernel
def t23275 : CertTree := (.conflictDup 5 7 8 10)
theorem t23275_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,7,0,5,4] [] [] t23275 = true := by
  decide +kernel
def t23274 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t23274_ok : checkTreeNode 11 72 8 [1,0,3,7,6,2,0,0,5,4] [] [] t23274 = true := by
  decide +kernel
def t23273 : CertTree := (.conflictDup 0 2 4 6)
theorem t23273_ok : checkTreeNode 11 72 8 [1,7,3,0,6,2,0,0,5,4] [] [] t23273 = true := by
  decide +kernel
def t23272 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t23272_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,0,0,5,4] [7] [] t23272 = true := by
  decide +kernel
def t9101 : CertTree := (.branch false t23383 [(1,t23384),(2,t23385),(4,t23386),(6,t23387)])
theorem t9101_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,0,5,6,4] [] [] t9101 = true := by
  dsimp only [t9101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23383_ok,t23384_ok,t23385_ok,t23386_ok,t23387_ok]
  decide +kernel
def t9100 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c4472906922082),(417,p 0xa94940a49c524c3c72904922082),(417,p 0x48a1082),(833,p 0xa1082)] [])
theorem t9100_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,6,5,0,4] [] [] t9100 = true := by
  decide +kernel
def t9099 : CertTree := (.dual 9999 [(769,p 0xa94941528e612728839069a3082),(769,p 0x5494a038a1082),(193,p 0x1525280a1082),(192,p 0x25290a1082)] [])
theorem t9099_ok : checkTreeNode 11 72 7 [1,0,0,3,6,2,0,5,0,4] [] [] t9099 = true := by
  decide +kernel
def t9098 : CertTree := (.branch false t23378 [(1,t23379),(4,t23380),(6,t23381),(8,t23382)])
theorem t9098_ok : checkTreeNode 11 72 7 [1,0,6,3,0,2,0,5,0,4] [] [] t9098 = true := by
  dsimp only [t9098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23378_ok,t23379_ok,t23380_ok,t23381_ok,t23382_ok]
  decide +kernel
def t9097 : CertTree := (.advance 0 2 t23377)
theorem t9097_ok : checkTreeNode 11 72 7 [1,6,0,3,0,2,0,5,0,4] [] [] t9097 = true := by
  dsimp only [t9097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23377_ok]
  decide +kernel
def t9096 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t9096_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,0,5,0,4] [6] [] t9096 = true := by
  decide +kernel
def t9095 : CertTree := (.advance 5 7 t23376)
theorem t9095_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,5,0,6,4] [] [] t9095 = true := by
  dsimp only [t9095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23376_ok]
  decide +kernel
def t9094 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c4472906922082),(417,p 0xa94940a49c524c3c72904922082),(417,p 0x48a1082),(833,p 0xa1082)] [])
theorem t9094_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,5,6,0,4] [] [] t9094 = true := by
  decide +kernel
def t9093 : CertTree := (.dual 9996 [(581,p 0xaaa520e290614828841079a3082),(407,p 0x555210710830841438e1882),(1221,p 0xa4a438a1082),(58,p 0x29290a1082)] [])
theorem t9093_ok : checkTreeNode 11 72 7 [1,0,0,3,6,2,5,0,0,4] [] [] t9093 = true := by
  decide +kernel
def t9092 : CertTree := (.advance 5 7 t23375)
theorem t9092_ok : checkTreeNode 11 72 7 [1,0,6,3,0,2,5,0,0,4] [] [] t9092 = true := by
  dsimp only [t9092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23375_ok]
  decide +kernel
def t9091 : CertTree := (.conflictDup 0 2 5 7)
theorem t9091_ok : checkTreeNode 11 72 7 [1,6,0,3,0,2,5,0,0,4] [] [] t9091 = true := by
  decide +kernel
def t9090 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t9090_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,5,0,0,4] [6] [] t9090 = true := by
  decide +kernel
def t9089 : CertTree := (.branch false t23370 [(1,t23371),(4,t23372),(6,t23373),(7,t23374)])
theorem t9089_ok : checkTreeNode 11 72 7 [1,0,5,3,0,2,0,0,6,4] [] [] t9089 = true := by
  dsimp only [t9089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23370_ok,t23371_ok,t23372_ok,t23373_ok,t23374_ok]
  decide +kernel
def t9088 : CertTree := (.branch false t23365 [(1,t23366),(4,t23367),(6,t23368),(8,t23369)])
theorem t9088_ok : checkTreeNode 11 72 7 [1,0,5,3,0,2,0,6,0,4] [] [] t9088 = true := by
  dsimp only [t9088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23365_ok,t23366_ok,t23367_ok,t23368_ok,t23369_ok]
  decide +kernel
def t9087 : CertTree := (.conflictDup 2 4 5 7)
theorem t9087_ok : checkTreeNode 11 72 7 [1,0,5,3,0,2,6,0,0,4] [] [] t9087 = true := by
  decide +kernel
def t9086 : CertTree := (.conflictDup 2 4 4 6)
theorem t9086_ok : checkTreeNode 11 72 7 [1,0,5,3,6,2,0,0,0,4] [] [] t9086 = true := by
  decide +kernel
def t9085 : CertTree := (.dual 10000 [(833,p 0x1555120e61a3148),(834,p 0x154d120e61a3148),(833,p 0x154cf1ce61a2948),(833,p 0x5513c7398294a)] [])
theorem t9085_ok : checkTreeNode 11 72 7 [1,6,5,3,0,2,0,0,0,4] [] [] t9085 = true := by
  decide +kernel
def t9084 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t9084_ok : checkTreeNode 11 72 7 [1,0,5,3,0,2,0,0,0,4] [6] [] t9084 = true := by
  decide +kernel
def t9083 : CertTree := (.branch false t23359 [(2,t23360),(4,t23361),(6,t23362),(7,t23363),(8,t23364)])
theorem t9083_ok : checkTreeNode 11 72 7 [1,5,0,3,0,2,0,0,0,4] [] [] t9083 = true := by
  dsimp only [t9083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23359_ok,t23360_ok,t23361_ok,t23362_ok,t23363_ok,t23364_ok]
  decide +kernel
def t9030 : CertTree := (.branch false t23282 [(1,t23283),(3,t23284),(4,t23285),(6,t23286)])
theorem t9030_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,0,6,5,4] [] [] t9030 = true := by
  dsimp only [t9030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23282_ok,t23283_ok,t23284_ok,t23285_ok,t23286_ok]
  decide +kernel
def t9029 : CertTree := (.branch false t23277 [(1,t23278),(3,t23279),(4,t23280),(7,t23281)])
theorem t9029_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,6,0,5,4] [] [] t9029 = true := by
  dsimp only [t9029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23277_ok,t23278_ok,t23279_ok,t23280_ok,t23281_ok]
  decide +kernel
def t9028 : CertTree := (.branch false t23272 [(1,t23273),(3,t23274),(6,t23275),(7,t23276)])
theorem t9028_ok : checkTreeNode 11 72 7 [1,0,3,0,6,2,0,0,5,4] [] [] t9028 = true := by
  dsimp only [t9028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23272_ok,t23273_ok,t23274_ok,t23275_ok,t23276_ok]
  decide +kernel
def t9027 : CertTree := (.conflictDup 2 4 8 10)
theorem t9027_ok : checkTreeNode 11 72 7 [1,0,3,6,0,2,0,0,5,4] [] [] t9027 = true := by
  decide +kernel
def t9026 : CertTree := (.conflictDup 1 3 8 10)
theorem t9026_ok : checkTreeNode 11 72 7 [1,6,3,0,0,2,0,0,5,4] [] [] t9026 = true := by
  decide +kernel
def t9025 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t9025_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,0,0,5,4] [6] [] t9025 = true := by
  decide +kernel
def t2768 : CertTree := (.branch false t9096 [(1,t9097),(2,t9098),(4,t9099),(6,t9100),(8,t9101)])
theorem t2768_ok : checkTreeNode 11 72 6 [1,0,0,3,0,2,0,5,0,4] [] [] t2768 = true := by
  dsimp only [t2768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9096_ok,t9097_ok,t9098_ok,t9099_ok,t9100_ok,t9101_ok]
  decide +kernel
def t2767 : CertTree := (.branch false t9090 [(1,t9091),(2,t9092),(4,t9093),(7,t9094),(8,t9095)])
theorem t2767_ok : checkTreeNode 11 72 6 [1,0,0,3,0,2,5,0,0,4] [] [] t2767 = true := by
  dsimp only [t2767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9090_ok,t9091_ok,t9092_ok,t9093_ok,t9094_ok,t9095_ok]
  decide +kernel
def t2766 : CertTree := (.dual 16 [(1,p 0x1555528e612728839079a3082),(1,p 0x154c739c38a1082),(1,p 0x1544739c38a1082),(1,p 0x54842038a1082)] [])
theorem t2766_ok : checkTreeNode 11 72 6 [1,0,0,3,5,2,0,0,0,4] [] [] t2766 = true := by
  decide +kernel
def t2765 : CertTree := (.branch false t9084 [(1,t9085),(4,t9086),(6,t9087),(7,t9088),(8,t9089)])
theorem t2765_ok : checkTreeNode 11 72 6 [1,0,5,3,0,2,0,0,0,4] [] [] t2765 = true := by
  dsimp only [t2765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9084_ok,t9085_ok,t9086_ok,t9087_ok,t9088_ok,t9089_ok]
  decide +kernel
def t2764 : CertTree := (.advance 0 2 t9083)
theorem t2764_ok : checkTreeNode 11 72 6 [1,5,0,3,0,2,0,0,0,4] [] [] t2764 = true := by
  dsimp only [t2764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9083_ok]
  decide +kernel
def t2763 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc4472906962882),(2,p 0x2aaaa41cc3c62905922082),(2,p 0x2aa9e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t2763_ok : checkTreeNode 11 72 6 [1,0,0,3,0,2,0,0,0,4] [5] [] t2763 = true := by
  decide +kernel
def t2733 : CertTree := (.branch false t9025 [(1,t9026),(3,t9027),(4,t9028),(6,t9029),(7,t9030)])
theorem t2733_ok : checkTreeNode 11 72 6 [1,0,3,0,0,2,0,0,5,4] [] [] t2733 = true := by
  dsimp only [t2733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9025_ok,t9026_ok,t9027_ok,t9028_ok,t9029_ok,t9030_ok]
  decide +kernel
end Pure11L72
