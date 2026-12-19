import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226638 : CertTree := (.conflictDup 0 3 6 9)
theorem t226638_ok : checkTreeNode 11 72 16 [1,6,13,4,8,10,15,3,2,9] [] [] t226638 = true := by
  decide +kernel
def t226637 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226637_ok : checkTreeNode 11 72 16 [1,6,13,4,8,10,0,3,2,9] [15] [] t226637 = true := by
  decide +kernel
def t222148 : CertTree := (.conflictDup 1 4 6 10)
theorem t222148_ok : checkTreeNode 11 72 15 [1,9,12,4,13,7,14,3,2,6] [] [] t222148 = true := by
  decide +kernel
def t222147 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t222147_ok : checkTreeNode 11 72 15 [1,9,12,4,13,7,0,3,2,6] [14] [] t222147 = true := by
  decide +kernel
def t222146 : CertTree := (.conflictDup 2 5 6 10)
theorem t222146_ok : checkTreeNode 11 72 15 [1,6,12,4,11,9,14,3,2,8] [] [] t222146 = true := by
  decide +kernel
def t222145 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t222145_ok : checkTreeNode 11 72 15 [1,6,12,4,11,9,0,3,2,8] [14] [] t222145 = true := by
  decide +kernel
def t222144 : CertTree := (.branch false t226637 [(6,t226638)])
theorem t222144_ok : checkTreeNode 11 72 15 [1,6,13,4,8,10,0,3,2,9] [] [] t222144 = true := by
  dsimp only [t222144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226637_ok,t226638_ok]
  decide +kernel
def t211731 : CertTree := (.conflictDup 3 5 6 9)
theorem t211731_ok : checkTreeNode 11 72 14 [1,9,0,4,13,7,12,3,2,6] [] [] t211731 = true := by
  decide +kernel
def t211730 : CertTree := (.conflictDup 0 3 6 10)
theorem t211730_ok : checkTreeNode 11 72 14 [1,9,13,4,0,7,12,3,2,6] [] [] t211730 = true := by
  decide +kernel
def t211729 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t211729_ok : checkTreeNode 11 72 14 [1,9,0,4,0,7,12,3,2,6] [13] [] t211729 = true := by
  decide +kernel
def t211728 : CertTree := (.conflictDup 3 5 6 8)
theorem t211728_ok : checkTreeNode 11 72 14 [1,9,0,4,12,7,13,3,2,6] [] [] t211728 = true := by
  decide +kernel
def t211727 : CertTree := (.conflictDup 0 3 3 6)
theorem t211727_ok : checkTreeNode 11 72 14 [1,9,13,4,12,7,0,3,2,6] [] [] t211727 = true := by
  decide +kernel
def t211726 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t211726_ok : checkTreeNode 11 72 14 [1,9,0,4,12,7,0,3,2,6] [13] [] t211726 = true := by
  decide +kernel
def t211725 : CertTree := (.conflictDup 2 4 6 8)
theorem t211725_ok : checkTreeNode 11 72 14 [1,9,12,4,0,7,13,3,2,6] [] [] t211725 = true := by
  decide +kernel
def t211724 : CertTree := (.branch false t222147 [(6,t222148)])
theorem t211724_ok : checkTreeNode 11 72 14 [1,9,12,4,13,7,0,3,2,6] [] [] t211724 = true := by
  dsimp only [t211724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222147_ok,t222148_ok]
  decide +kernel
def t211723 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t211723_ok : checkTreeNode 11 72 14 [1,9,12,4,0,7,0,3,2,6] [13] [] t211723 = true := by
  decide +kernel
def t211722 : CertTree := (.branch false t222145 [(6,t222146)])
theorem t211722_ok : checkTreeNode 11 72 14 [1,6,12,4,11,9,0,3,2,8] [] [] t211722 = true := by
  dsimp only [t211722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222145_ok,t222146_ok]
  decide +kernel
def t211721 : CertTree := (.conflictDup 4 6 6 9)
theorem t211721_ok : checkTreeNode 11 72 14 [1,6,0,4,8,10,13,3,2,9] [] [] t211721 = true := by
  decide +kernel
def t211720 : CertTree := (.advance 7 10 t222144)
theorem t211720_ok : checkTreeNode 11 72 14 [1,6,13,4,8,10,0,3,2,9] [] [] t211720 = true := by
  dsimp only [t211720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222144_ok]
  decide +kernel
def t211719 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t211719_ok : checkTreeNode 11 72 14 [1,6,0,4,8,10,0,3,2,9] [13] [] t211719 = true := by
  decide +kernel
def t191163 : CertTree := (.conflictDup 2 5 6 10)
theorem t191163_ok : checkTreeNode 11 72 13 [1,0,10,4,9,7,12,3,2,6] [] [] t191163 = true := by
  decide +kernel
def t191162 : CertTree := (.conflictDup 0 2 3 5)
theorem t191162_ok : checkTreeNode 11 72 13 [1,12,10,4,9,7,0,3,2,6] [] [] t191162 = true := by
  decide +kernel
def t191161 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191161_ok : checkTreeNode 11 72 13 [1,0,10,4,9,7,0,3,2,6] [12] [] t191161 = true := by
  decide +kernel
def t191160 : CertTree := (.conflictDup 2 5 6 10)
theorem t191160_ok : checkTreeNode 11 72 13 [1,0,9,4,10,7,12,3,2,6] [] [] t191160 = true := by
  decide +kernel
def t191159 : CertTree := (.conflictDup 1 3 3 6)
theorem t191159_ok : checkTreeNode 11 72 13 [1,12,9,4,10,7,0,3,2,6] [] [] t191159 = true := by
  decide +kernel
def t191158 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191158_ok : checkTreeNode 11 72 13 [1,0,9,4,10,7,0,3,2,6] [12] [] t191158 = true := by
  decide +kernel
def t191157 : CertTree := (.branch false t211729 [(2,t211730),(4,t211731)])
theorem t191157_ok : checkTreeNode 11 72 13 [1,9,0,4,0,7,12,3,2,6] [] [] t191157 = true := by
  dsimp only [t191157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211729_ok,t211730_ok,t211731_ok]
  decide +kernel
def t191156 : CertTree := (.branch false t211726 [(2,t211727),(6,t211728)])
theorem t191156_ok : checkTreeNode 11 72 13 [1,9,0,4,12,7,0,3,2,6] [] [] t191156 = true := by
  dsimp only [t191156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211726_ok,t211727_ok,t211728_ok]
  decide +kernel
def t191155 : CertTree := (.branch false t211723 [(4,t211724),(6,t211725)])
theorem t191155_ok : checkTreeNode 11 72 13 [1,9,12,4,0,7,0,3,2,6] [] [] t191155 = true := by
  dsimp only [t191155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211723_ok,t211724_ok,t211725_ok]
  decide +kernel
def t191154 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t191154_ok : checkTreeNode 11 72 13 [1,9,0,4,0,7,0,3,2,6] [12] [] t191154 = true := by
  decide +kernel
def t191153 : CertTree := (.conflictDup 3 5 6 8)
theorem t191153_ok : checkTreeNode 11 72 13 [1,6,0,4,11,9,12,3,2,8] [] [] t191153 = true := by
  decide +kernel
def t191152 : CertTree := (.advance 7 10 t211722)
theorem t191152_ok : checkTreeNode 11 72 13 [1,6,12,4,11,9,0,3,2,8] [] [] t191152 = true := by
  dsimp only [t191152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211722_ok]
  decide +kernel
def t191151 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t191151_ok : checkTreeNode 11 72 13 [1,6,0,4,11,9,0,3,2,8] [12] [] t191151 = true := by
  decide +kernel
def t191150 : CertTree := (.branch false t211719 [(2,t211720),(6,t211721)])
theorem t191150_ok : checkTreeNode 11 72 13 [1,6,0,4,8,10,0,3,2,9] [] [] t191150 = true := by
  dsimp only [t191150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211719_ok,t211720_ok,t211721_ok]
  decide +kernel
def t161619 : CertTree := (.branch false t191161 [(1,t191162),(6,t191163)])
theorem t161619_ok : checkTreeNode 11 72 12 [1,0,10,4,9,7,0,3,2,6] [] [] t161619 = true := by
  dsimp only [t161619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191161_ok,t191162_ok,t191163_ok]
  decide +kernel
def t161618 : CertTree := (.branch false t191158 [(1,t191159),(6,t191160)])
theorem t161618_ok : checkTreeNode 11 72 12 [1,0,9,4,10,7,0,3,2,6] [] [] t161618 = true := by
  dsimp only [t161618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191158_ok,t191159_ok,t191160_ok]
  decide +kernel
def t161617 : CertTree := (.branch false t191154 [(2,t191155),(4,t191156),(6,t191157)])
theorem t161617_ok : checkTreeNode 11 72 12 [1,9,0,4,0,7,0,3,2,6] [] [] t161617 = true := by
  dsimp only [t161617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191154_ok,t191155_ok,t191156_ok,t191157_ok]
  decide +kernel
def t161616 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t161616_ok : checkTreeNode 11 72 12 [1,6,0,4,0,9,11,3,2,8] [] [] t161616 = true := by
  decide +kernel
def t161615 : CertTree := (.branch false t191151 [(2,t191152),(6,t191153)])
theorem t161615_ok : checkTreeNode 11 72 12 [1,6,0,4,11,9,0,3,2,8] [] [] t161615 = true := by
  dsimp only [t161615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191151_ok,t191152_ok,t191153_ok]
  decide +kernel
def t161614 : CertTree := (.dual 4 [(1,p 0x131ce61a3148)] [])
theorem t161614_ok : checkTreeNode 11 72 12 [1,6,11,4,0,9,0,3,2,8] [] [] t161614 = true := by
  decide +kernel
def t161613 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t161613_ok : checkTreeNode 11 72 12 [1,6,0,4,0,9,0,3,2,8] [11] [] t161613 = true := by
  decide +kernel
def t161612 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t161612_ok : checkTreeNode 11 72 12 [1,6,0,4,9,8,11,3,2,10] [] [] t161612 = true := by
  decide +kernel
def t161611 : CertTree := (.conflictDup 2 4 7 10)
theorem t161611_ok : checkTreeNode 11 72 12 [1,6,11,4,9,8,0,3,2,10] [] [] t161611 = true := by
  decide +kernel
def t161610 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t161610_ok : checkTreeNode 11 72 12 [1,6,0,4,9,8,0,3,2,10] [11] [] t161610 = true := by
  decide +kernel
def t161609 : CertTree := (.advance 3 5 t191150)
theorem t161609_ok : checkTreeNode 11 72 12 [1,6,0,4,8,10,0,3,2,9] [] [] t161609 = true := by
  dsimp only [t161609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191150_ok]
  decide +kernel
def t125281 : CertTree := (.conflictDup 3 5 6 8)
theorem t125281_ok : checkTreeNode 11 72 11 [1,0,0,4,9,7,10,3,2,6] [] [] t125281 = true := by
  decide +kernel
def t125280 : CertTree := (.advance 7 10 t161619)
theorem t125280_ok : checkTreeNode 11 72 11 [1,0,10,4,9,7,0,3,2,6] [] [] t125280 = true := by
  dsimp only [t125280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161619_ok]
  decide +kernel
def t125279 : CertTree := (.conflictDup 0 2 7 10)
theorem t125279_ok : checkTreeNode 11 72 11 [1,10,0,4,9,7,0,3,2,6] [] [] t125279 = true := by
  decide +kernel
def t125278 : CertTree := (.dual 30 [(1,p 0x1528e61072873906962882),(2,p 0xa9073073945922082),(2,p 0x3c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t125278_ok : checkTreeNode 11 72 11 [1,0,0,4,9,7,0,3,2,6] [10] [] t125278 = true := by
  decide +kernel
def t125277 : CertTree := (.conflictDup 2 4 6 8)
theorem t125277_ok : checkTreeNode 11 72 11 [1,0,9,4,0,7,10,3,2,6] [] [] t125277 = true := by
  decide +kernel
def t125276 : CertTree := (.advance 7 10 t161618)
theorem t125276_ok : checkTreeNode 11 72 11 [1,0,9,4,10,7,0,3,2,6] [] [] t125276 = true := by
  dsimp only [t125276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161618_ok]
  decide +kernel
def t125275 : CertTree := (.conflictDup 0 2 7 10)
theorem t125275_ok : checkTreeNode 11 72 11 [1,10,9,4,0,7,0,3,2,6] [] [] t125275 = true := by
  decide +kernel
def t125274 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t125274_ok : checkTreeNode 11 72 11 [1,0,9,4,0,7,0,3,2,6] [10] [] t125274 = true := by
  decide +kernel
def t125273 : CertTree := (.advance 7 10 t161617)
theorem t125273_ok : checkTreeNode 11 72 11 [1,9,0,4,0,7,0,3,2,6] [] [] t125273 = true := by
  dsimp only [t125273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161617_ok]
  decide +kernel
def t125272 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t125272_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,10,3,2,9] [] [] t125272 = true := by
  decide +kernel
def t125271 : CertTree := (.conflictDup 3 5 7 10)
theorem t125271_ok : checkTreeNode 11 72 11 [1,7,0,4,10,6,0,3,2,9] [] [] t125271 = true := by
  decide +kernel
def t125270 : CertTree := (.conflictDup 2 4 7 10)
theorem t125270_ok : checkTreeNode 11 72 11 [1,7,10,4,0,6,0,3,2,9] [] [] t125270 = true := by
  decide +kernel
def t125269 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t125269_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,0,3,2,9] [10] [] t125269 = true := by
  decide +kernel
def t125268 : CertTree := (.conflictDup 4 6 7 10)
theorem t125268_ok : checkTreeNode 11 72 11 [1,7,0,4,9,6,0,3,2,10] [] [] t125268 = true := by
  decide +kernel
def t125267 : CertTree := (.conflictDup 4 6 6 9)
theorem t125267_ok : checkTreeNode 11 72 11 [1,7,0,4,9,6,10,3,2,0] [] [] t125267 = true := by
  decide +kernel
def t125266 : CertTree := (.dual 4 [(1,p 0x2a529229482639cc)] [])
theorem t125266_ok : checkTreeNode 11 72 11 [1,7,10,4,9,6,0,3,2,0] [] [] t125266 = true := by
  decide +kernel
def t125265 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t125265_ok : checkTreeNode 11 72 11 [1,7,0,4,9,6,0,3,2,0] [10] [] t125265 = true := by
  decide +kernel
def t125264 : CertTree := (.branch false t161613 [(2,t161614),(4,t161615),(6,t161616)])
theorem t125264_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,0,3,2,8] [] [] t125264 = true := by
  dsimp only [t125264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161613_ok,t161614_ok,t161615_ok,t161616_ok]
  decide +kernel
def t125263 : CertTree := (.dual 10000 [(571,p 0x1e31482c418820c2),(1429,p 0x1a314824318818c2),(286,p 0x34529018c6)] [])
theorem t125263_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,10,3,2,9] [] [] t125263 = true := by
  decide +kernel
def t125262 : CertTree := (.conflictDup 3 5 7 10)
theorem t125262_ok : checkTreeNode 11 72 11 [1,6,0,4,10,8,0,3,2,9] [] [] t125262 = true := by
  decide +kernel
def t125261 : CertTree := (.conflictDup 2 4 7 10)
theorem t125261_ok : checkTreeNode 11 72 11 [1,6,10,4,0,8,0,3,2,9] [] [] t125261 = true := by
  decide +kernel
def t125260 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t125260_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,0,3,2,9] [10] [] t125260 = true := by
  decide +kernel
def t125259 : CertTree := (.branch false t161610 [(2,t161611),(6,t161612)])
theorem t125259_ok : checkTreeNode 11 72 11 [1,6,0,4,9,8,0,3,2,10] [] [] t125259 = true := by
  dsimp only [t125259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161610_ok,t161611_ok,t161612_ok]
  decide +kernel
def t125258 : CertTree := (.conflictDup 3 5 6 8)
theorem t125258_ok : checkTreeNode 11 72 11 [1,6,0,4,9,8,10,3,2,0] [] [] t125258 = true := by
  decide +kernel
def t125257 : CertTree := (.conflictDup 0 3 4 6)
theorem t125257_ok : checkTreeNode 11 72 11 [1,6,10,4,9,8,0,3,2,0] [] [] t125257 = true := by
  decide +kernel
def t125256 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t125256_ok : checkTreeNode 11 72 11 [1,6,0,4,9,8,0,3,2,0] [10] [] t125256 = true := by
  decide +kernel
def t125255 : CertTree := (.dual 10000 [(3333,p 0x1a318a1c318818c2),(3334,p 0x318c)] [])
theorem t125255_ok : checkTreeNode 11 72 11 [1,6,0,4,8,0,10,3,2,9] [] [] t125255 = true := by
  decide +kernel
def t125254 : CertTree := (.advance 8 10 t161609)
theorem t125254_ok : checkTreeNode 11 72 11 [1,6,0,4,8,10,0,3,2,9] [] [] t125254 = true := by
  dsimp only [t125254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161609_ok]
  decide +kernel
def t125253 : CertTree := (.conflictDup 2 4 7 10)
theorem t125253_ok : checkTreeNode 11 72 11 [1,6,10,4,8,0,0,3,2,9] [] [] t125253 = true := by
  decide +kernel
def t125252 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t125252_ok : checkTreeNode 11 72 11 [1,6,0,4,8,0,0,3,2,9] [10] [] t125252 = true := by
  decide +kernel
def t125251 : CertTree := (.conflictDup 3 5 8 10)
theorem t125251_ok : checkTreeNode 11 72 11 [1,6,0,4,8,9,0,3,2,10] [] [] t125251 = true := by
  decide +kernel
def t125250 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t125250_ok : checkTreeNode 11 72 11 [1,6,0,4,8,9,10,3,2,0] [] [] t125250 = true := by
  decide +kernel
def t125249 : CertTree := (.conflictDup 0 3 4 6)
theorem t125249_ok : checkTreeNode 11 72 11 [1,6,10,4,8,9,0,3,2,0] [] [] t125249 = true := by
  decide +kernel
def t125248 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t125248_ok : checkTreeNode 11 72 11 [1,6,0,4,8,9,0,3,2,0] [10] [] t125248 = true := by
  decide +kernel
def t86355 : CertTree := (.dual 16 [(2,p 0x3c62905922082),(1,p 0x34629048a1082)] [])
theorem t86355_ok : checkTreeNode 11 72 10 [1,0,0,4,0,7,9,3,2,6] [] [] t86355 = true := by
  decide +kernel
def t86354 : CertTree := (.branch false t125278 [(1,t125279),(2,t125280),(6,t125281)])
theorem t86354_ok : checkTreeNode 11 72 10 [1,0,0,4,9,7,0,3,2,6] [] [] t86354 = true := by
  dsimp only [t86354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125278_ok,t125279_ok,t125280_ok,t125281_ok]
  decide +kernel
def t86353 : CertTree := (.branch false t125274 [(1,t125275),(4,t125276),(6,t125277)])
theorem t86353_ok : checkTreeNode 11 72 10 [1,0,9,4,0,7,0,3,2,6] [] [] t86353 = true := by
  dsimp only [t86353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125274_ok,t125275_ok,t125276_ok,t125277_ok]
  decide +kernel
def t86352 : CertTree := (.advance 0 2 t125273)
theorem t86352_ok : checkTreeNode 11 72 10 [1,9,0,4,0,7,0,3,2,6] [] [] t86352 = true := by
  dsimp only [t86352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125273_ok]
  decide +kernel
def t86351 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t86351_ok : checkTreeNode 11 72 10 [1,0,0,4,0,7,0,3,2,6] [9] [] t86351 = true := by
  decide +kernel
def t86350 : CertTree := (.branch false t125269 [(2,t125270),(4,t125271),(6,t125272)])
theorem t86350_ok : checkTreeNode 11 72 10 [1,7,0,4,0,6,0,3,2,9] [] [] t86350 = true := by
  dsimp only [t86350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125269_ok,t125270_ok,t125271_ok,t125272_ok]
  decide +kernel
def t86349 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t86349_ok : checkTreeNode 11 72 10 [1,7,0,4,0,6,9,3,2,0] [] [] t86349 = true := by
  decide +kernel
def t86348 : CertTree := (.branch false t125265 [(2,t125266),(6,t125267),(9,t125268)])
theorem t86348_ok : checkTreeNode 11 72 10 [1,7,0,4,9,6,0,3,2,0] [] [] t86348 = true := by
  dsimp only [t86348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125265_ok,t125266_ok,t125267_ok,t125268_ok]
  decide +kernel
def t86347 : CertTree := (.dual 10 [(1,p 0x15294914a41324e61a3148),(2,p 0x15294914a40f1ce61a2948)] [])
theorem t86347_ok : checkTreeNode 11 72 10 [1,7,9,4,0,6,0,3,2,0] [] [] t86347 = true := by
  decide +kernel
def t86346 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t86346_ok : checkTreeNode 11 72 10 [1,7,0,4,0,6,0,3,2,0] [9] [] t86346 = true := by
  decide +kernel
def t86345 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t86345_ok : checkTreeNode 11 72 10 [1,7,0,4,6,0,0,3,2,9] [] [] t86345 = true := by
  decide +kernel
def t86344 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c831431882c518828c2),(1,p 0xa94a48a520528e4c831431882c418820c2)] [])
theorem t86344_ok : checkTreeNode 11 72 10 [1,7,0,4,6,0,9,3,2,0] [] [] t86344 = true := by
  decide +kernel
def t86343 : CertTree := (.dual 9999 [(769,p 0xa94a48a520a94730939441c834618830c2),(769,p 0xa52818c6),(5385,p 0x5294)] [])
theorem t86343_ok : checkTreeNode 11 72 10 [1,7,0,4,6,9,0,3,2,0] [] [] t86343 = true := by
  decide +kernel
def t86342 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t86342_ok : checkTreeNode 11 72 10 [1,7,9,4,6,0,0,3,2,0] [] [] t86342 = true := by
  decide +kernel
def t86341 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t86341_ok : checkTreeNode 11 72 10 [1,7,0,4,6,0,0,3,2,0] [9] [] t86341 = true := by
  decide +kernel
def t86340 : CertTree := (.dual 10001 [(1667,p 0x796294824318818c2),(3333,p 0xf2c529018c6)] [])
theorem t86340_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,9,3,2,8] [] [] t86340 = true := by
  decide +kernel
def t86339 : CertTree := (.advance 8 10 t125264)
theorem t86339_ok : checkTreeNode 11 72 10 [1,6,0,4,0,9,0,3,2,8] [] [] t86339 = true := by
  dsimp only [t86339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125264_ok]
  decide +kernel
def t86338 : CertTree := (.conflictDup 3 5 7 10)
theorem t86338_ok : checkTreeNode 11 72 10 [1,6,0,4,9,0,0,3,2,8] [] [] t86338 = true := by
  decide +kernel
def t86337 : CertTree := (.conflictDup 2 4 7 10)
theorem t86337_ok : checkTreeNode 11 72 10 [1,6,9,4,0,0,0,3,2,8] [] [] t86337 = true := by
  decide +kernel
def t86336 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t86336_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,0,3,2,8] [9] [] t86336 = true := by
  decide +kernel
def t86335 : CertTree := (.branch false t125260 [(2,t125261),(4,t125262),(6,t125263)])
theorem t86335_ok : checkTreeNode 11 72 10 [1,6,0,4,0,8,0,3,2,9] [] [] t86335 = true := by
  dsimp only [t86335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125260_ok,t125261_ok,t125262_ok,t125263_ok]
  decide +kernel
def t86334 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t86334_ok : checkTreeNode 11 72 10 [1,6,0,4,0,8,9,3,2,0] [] [] t86334 = true := by
  decide +kernel
def t86333 : CertTree := (.branch false t125256 [(2,t125257),(6,t125258),(9,t125259)])
theorem t86333_ok : checkTreeNode 11 72 10 [1,6,0,4,9,8,0,3,2,0] [] [] t86333 = true := by
  dsimp only [t86333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125256_ok,t125257_ok,t125258_ok,t125259_ok]
  decide +kernel
def t86332 : CertTree := (.dual 10 [(1,p 0x15294914a41324e61a3148),(2,p 0x15294914a40f1ce61a2948)] [])
theorem t86332_ok : checkTreeNode 11 72 10 [1,6,9,4,0,8,0,3,2,0] [] [] t86332 = true := by
  decide +kernel
def t86331 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t86331_ok : checkTreeNode 11 72 10 [1,6,0,4,0,8,0,3,2,0] [9] [] t86331 = true := by
  decide +kernel
def t86330 : CertTree := (.branch false t125252 [(2,t125253),(5,t125254),(6,t125255)])
theorem t86330_ok : checkTreeNode 11 72 10 [1,6,0,4,8,0,0,3,2,9] [] [] t86330 = true := by
  dsimp only [t86330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125252_ok,t125253_ok,t125254_ok,t125255_ok]
  decide +kernel
def t86329 : CertTree := (.conflictDup 3 5 6 8)
theorem t86329_ok : checkTreeNode 11 72 10 [1,6,0,4,8,0,9,3,2,0] [] [] t86329 = true := by
  decide +kernel
def t86328 : CertTree := (.branch false t125248 [(2,t125249),(6,t125250),(9,t125251)])
theorem t86328_ok : checkTreeNode 11 72 10 [1,6,0,4,8,9,0,3,2,0] [] [] t86328 = true := by
  dsimp only [t86328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125248_ok,t125249_ok,t125250_ok,t125251_ok]
  decide +kernel
def t86327 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t86327_ok : checkTreeNode 11 72 10 [1,6,9,4,8,0,0,3,2,0] [] [] t86327 = true := by
  decide +kernel
def t86326 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t86326_ok : checkTreeNode 11 72 10 [1,6,0,4,8,0,0,3,2,0] [9] [] t86326 = true := by
  decide +kernel
def t51863 : CertTree := (.branch false t86351 [(1,t86352),(2,t86353),(4,t86354),(6,t86355)])
theorem t51863_ok : checkTreeNode 11 72 9 [1,0,0,4,0,7,0,3,2,6] [] [] t51863 = true := by
  dsimp only [t51863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86351_ok,t86352_ok,t86353_ok,t86354_ok,t86355_ok]
  decide +kernel
def t51862 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t51862_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,8,3,2,7] [] [] t51862 = true := by
  decide +kernel
def t51861 : CertTree := (.conflictDup 3 5 7 10)
theorem t51861_ok : checkTreeNode 11 72 9 [1,0,0,4,8,6,0,3,2,7] [] [] t51861 = true := by
  decide +kernel
def t51860 : CertTree := (.conflictDup 2 4 7 10)
theorem t51860_ok : checkTreeNode 11 72 9 [1,0,8,4,0,6,0,3,2,7] [] [] t51860 = true := by
  decide +kernel
def t51859 : CertTree := (.conflictDup 0 2 8 10)
theorem t51859_ok : checkTreeNode 11 72 9 [1,8,0,4,0,6,0,3,2,7] [] [] t51859 = true := by
  decide +kernel
def t51858 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51858_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,0,3,2,7] [8] [] t51858 = true := by
  decide +kernel
def t51857 : CertTree := (.branch false t86346 [(2,t86347),(4,t86348),(6,t86349),(9,t86350)])
theorem t51857_ok : checkTreeNode 11 72 9 [1,7,0,4,0,6,0,3,2,0] [] [] t51857 = true := by
  dsimp only [t51857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86346_ok,t86347_ok,t86348_ok,t86349_ok,t86350_ok]
  decide +kernel
def t51856 : CertTree := (.branch false t86341 [(2,t86342),(5,t86343),(6,t86344),(9,t86345)])
theorem t51856_ok : checkTreeNode 11 72 9 [1,7,0,4,6,0,0,3,2,0] [] [] t51856 = true := by
  dsimp only [t51856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86341_ok,t86342_ok,t86343_ok,t86344_ok,t86345_ok]
  decide +kernel
def t51855 : CertTree := (.branch false t86336 [(2,t86337),(4,t86338),(5,t86339),(6,t86340)])
theorem t51855_ok : checkTreeNode 11 72 9 [1,6,0,4,0,0,0,3,2,8] [] [] t51855 = true := by
  dsimp only [t51855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86336_ok,t86337_ok,t86338_ok,t86339_ok,t86340_ok]
  decide +kernel
def t51854 : CertTree := (.dual 6 [(1,p 0x15294914a40a51c99a314824418820c2)] [])
theorem t51854_ok : checkTreeNode 11 72 9 [1,6,0,4,0,0,8,3,2,0] [] [] t51854 = true := by
  decide +kernel
def t51853 : CertTree := (.branch false t86331 [(2,t86332),(4,t86333),(6,t86334),(9,t86335)])
theorem t51853_ok : checkTreeNode 11 72 9 [1,6,0,4,0,8,0,3,2,0] [] [] t51853 = true := by
  dsimp only [t51853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86331_ok,t86332_ok,t86333_ok,t86334_ok,t86335_ok]
  decide +kernel
def t51852 : CertTree := (.branch false t86326 [(2,t86327),(5,t86328),(6,t86329),(9,t86330)])
theorem t51852_ok : checkTreeNode 11 72 9 [1,6,0,4,8,0,0,3,2,0] [] [] t51852 = true := by
  dsimp only [t51852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86326_ok,t86327_ok,t86328_ok,t86329_ok,t86330_ok]
  decide +kernel
def t51851 : CertTree := (.dual 10001 [(833,p 0x54a52452905533462903146),(834,p 0x54a52452904d13462902946)] [])
theorem t51851_ok : checkTreeNode 11 72 9 [1,6,8,4,0,0,0,3,2,0] [] [] t51851 = true := by
  decide +kernel
def t51850 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t51850_ok : checkTreeNode 11 72 9 [1,6,0,4,0,0,0,3,2,0] [8] [] t51850 = true := by
  decide +kernel
def t26622 : CertTree := (.dual 9999 [(769,p 0x133c62905922082),(769,p 0x1134529048a1082),(1539,p 0xd2c529048a1082)] [])
theorem t26622_ok : checkTreeNode 11 72 8 [1,0,0,4,0,0,7,3,2,6] [] [] t26622 = true := by
  decide +kernel
def t26621 : CertTree := (.advance 8 10 t51863)
theorem t26621_ok : checkTreeNode 11 72 8 [1,0,0,4,0,7,0,3,2,6] [] [] t26621 = true := by
  dsimp only [t26621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51863_ok]
  decide +kernel
def t26620 : CertTree := (.conflictDup 3 5 7 10)
theorem t26620_ok : checkTreeNode 11 72 8 [1,0,0,4,7,0,0,3,2,6] [] [] t26620 = true := by
  decide +kernel
def t26619 : CertTree := (.conflictDup 2 4 7 10)
theorem t26619_ok : checkTreeNode 11 72 8 [1,0,7,4,0,0,0,3,2,6] [] [] t26619 = true := by
  decide +kernel
def t26618 : CertTree := (.conflictDup 0 2 8 10)
theorem t26618_ok : checkTreeNode 11 72 8 [1,7,0,4,0,0,0,3,2,6] [] [] t26618 = true := by
  decide +kernel
def t26617 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t26617_ok : checkTreeNode 11 72 8 [1,0,0,4,0,0,0,3,2,6] [7] [] t26617 = true := by
  decide +kernel
def t26616 : CertTree := (.branch false t51858 [(1,t51859),(2,t51860),(4,t51861),(6,t51862)])
theorem t26616_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,0,3,2,7] [] [] t26616 = true := by
  dsimp only [t26616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51858_ok,t51859_ok,t51860_ok,t51861_ok,t51862_ok]
  decide +kernel
def t26615 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t26615_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,7,3,2,0] [] [] t26615 = true := by
  decide +kernel
def t26614 : CertTree := (.dual 20 [(1,p 0x15294914a41528e612728939069a3082),(3,p 0x15294914a40839c48a1082),(2,p 0xa94a48a52038a1082)] [])
theorem t26614_ok : checkTreeNode 11 72 8 [1,0,0,4,7,6,0,3,2,0] [] [] t26614 = true := by
  decide +kernel
def t26613 : CertTree := (.dual 6 [(1,p 0x15294914a41324e61a314818a3122082)] [])
theorem t26613_ok : checkTreeNode 11 72 8 [1,0,7,4,0,6,0,3,2,0] [] [] t26613 = true := by
  decide +kernel
def t26612 : CertTree := (.advance 0 2 t51857)
theorem t26612_ok : checkTreeNode 11 72 8 [1,7,0,4,0,6,0,3,2,0] [] [] t26612 = true := by
  dsimp only [t26612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51857_ok]
  decide +kernel
def t26611 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t26611_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,0,3,2,0] [7] [] t26611 = true := by
  decide +kernel
def t26610 : CertTree := (.dual 10000 [(3333,p 0x1334631448a1082),(1667,p 0x34631448a1082)] [])
theorem t26610_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,0,3,2,7] [] [] t26610 = true := by
  decide +kernel
def t26609 : CertTree := (.conflictDup 3 5 6 8)
theorem t26609_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,7,3,2,0] [] [] t26609 = true := by
  decide +kernel
def t26608 : CertTree := (.dual 20 [(1,p 0x15294914a41528e612728939069a3082),(3,p 0x15294914a40839c48a1082),(2,p 0xa94a48a52038a1082)] [])
theorem t26608_ok : checkTreeNode 11 72 8 [1,0,0,4,6,7,0,3,2,0] [] [] t26608 = true := by
  decide +kernel
def t26607 : CertTree := (.dual 10002 [(833,p 0x15294914a4154c6314318818c3122082),(834,p 0xa94a48a5209a2318a18c4122082)] [])
theorem t26607_ok : checkTreeNode 11 72 8 [1,0,7,4,6,0,0,3,2,0] [] [] t26607 = true := by
  decide +kernel
def t26606 : CertTree := (.advance 0 2 t51856)
theorem t26606_ok : checkTreeNode 11 72 8 [1,7,0,4,6,0,0,3,2,0] [] [] t26606 = true := by
  dsimp only [t26606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51856_ok]
  decide +kernel
def t26605 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873106962882),(2,p 0x2a529229482a88e62863105922082),(2,p 0x15294914a40f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t26605_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,0,3,2,0] [7] [] t26605 = true := by
  decide +kernel
def t26604 : CertTree := (.branch false t51850 [(2,t51851),(4,t51852),(5,t51853),(6,t51854),(9,t51855)])
theorem t26604_ok : checkTreeNode 11 72 8 [1,6,0,4,0,0,0,3,2,0] [] [] t26604 = true := by
  dsimp only [t26604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51850_ok,t51851_ok,t51852_ok,t51853_ok,t51854_ok,t51855_ok]
  decide +kernel
def t10999 : CertTree := (.branch false t26617 [(1,t26618),(2,t26619),(4,t26620),(5,t26621),(6,t26622)])
theorem t10999_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,0,3,2,6] [] [] t10999 = true := by
  dsimp only [t10999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26617_ok,t26618_ok,t26619_ok,t26620_ok,t26621_ok,t26622_ok]
  decide +kernel
def t10998 : CertTree := (.dual 10004 [(78,p 0x2a5292294814a3954c929069a2882),(310,p 0x2a5292294814a3933c62905922082),(620,p 0x2a5292294814a3933462905922082),(310,p 0x2a5292294814a3913462905922082),(232,p 0x15294914a40d34629048a1082),(698,p 0x54a524529034b14a40a1082),(1861,p 0x5294)] [])
theorem t10998_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,6,3,2,0] [] [] t10998 = true := by
  decide +kernel
def t10997 : CertTree := (.branch false t26611 [(1,t26612),(2,t26613),(4,t26614),(6,t26615),(9,t26616)])
theorem t10997_ok : checkTreeNode 11 72 7 [1,0,0,4,0,6,0,3,2,0] [] [] t10997 = true := by
  dsimp only [t10997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26611_ok,t26612_ok,t26613_ok,t26614_ok,t26615_ok,t26616_ok]
  decide +kernel
def t10996 : CertTree := (.branch false t26605 [(1,t26606),(2,t26607),(5,t26608),(6,t26609),(9,t26610)])
theorem t10996_ok : checkTreeNode 11 72 7 [1,0,0,4,6,0,0,3,2,0] [] [] t10996 = true := by
  dsimp only [t10996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26605_ok,t26606_ok,t26607_ok,t26608_ok,t26609_ok,t26610_ok]
  decide +kernel
def t10995 : CertTree := (.dual 10002 [(833,p 0x2a529229482a99a314818a3122082),(834,p 0x2a529229482689a314814a3122082)] [])
theorem t10995_ok : checkTreeNode 11 72 7 [1,0,6,4,0,0,0,3,2,0] [] [] t10995 = true := by
  decide +kernel
def t10994 : CertTree := (.advance 0 2 t26604)
theorem t10994_ok : checkTreeNode 11 72 7 [1,6,0,4,0,0,0,3,2,0] [] [] t10994 = true := by
  dsimp only [t10994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26604_ok]
  decide +kernel
def t10993 : CertTree := (.dual 30 [(1,p 0x54a52452905554472906962882),(2,p 0x54a52452905513c62905922082),(2,p 0x54a52452903cf34529038e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t10993_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,0,3,2,0] [6] [] t10993 = true := by
  decide +kernel
def t3520 : CertTree := (.branch false t10993 [(1,t10994),(2,t10995),(4,t10996),(5,t10997),(6,t10998),(9,t10999)])
theorem t3520_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,0,3,2,0] [] [] t3520 = true := by
  dsimp only [t3520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10993_ok,t10994_ok,t10995_ok,t10996_ok,t10997_ok,t10998_ok,t10999_ok]
  decide +kernel
def t777 : CertTree := (.advance 7 9 t3520)
theorem t777_ok : checkTreeNode 11 72 5 [1,0,0,4,0,0,0,3,2,0] [] [] t777 = true := by
  dsimp only [t777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3520_ok]
  decide +kernel
end Pure11L72
