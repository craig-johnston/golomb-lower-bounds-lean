import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230549 : CertTree := (.conflictDup 1 4 6 9)
theorem t230549_ok : checkTreeNode 11 72 19 [5,3,4,18,1,13,10,6,9,2] [] [] t230549 = true := by
  decide +kernel
def t230548 : CertTree := (.dual 1 [] [])
theorem t230548_ok : checkTreeNode 11 72 19 [5,3,4,0,1,13,10,6,9,2] [18] [] t230548 = true := by
  decide +kernel
def t230309 : CertTree := (.branch false t230548 [(3,t230549)])
theorem t230309_ok : checkTreeNode 11 72 18 [5,3,4,0,1,13,10,6,9,2] [] [] t230309 = true := by
  dsimp only [t230309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230548_ok,t230549_ok]
  decide +kernel
def t229810 : CertTree := (.advance 7 10 t230309)
theorem t229810_ok : checkTreeNode 11 72 17 [5,3,4,0,1,13,10,6,9,2] [] [] t229810 = true := by
  dsimp only [t229810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230309_ok]
  decide +kernel
def t228422 : CertTree := (.conflictDup 1 4 7 9)
theorem t228422_ok : checkTreeNode 11 72 16 [6,3,4,15,1,11,5,14,8,2] [] [] t228422 = true := by
  decide +kernel
def t228421 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228421_ok : checkTreeNode 11 72 16 [6,3,4,0,1,11,5,14,8,2] [15] [] t228421 = true := by
  decide +kernel
def t228420 : CertTree := (.advance 6 8 t229810)
theorem t228420_ok : checkTreeNode 11 72 16 [5,3,4,0,1,13,10,6,9,2] [] [] t228420 = true := by
  dsimp only [t228420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229810_ok]
  decide +kernel
def t228419 : CertTree := (.conflictDup 2 4 7 10)
theorem t228419_ok : checkTreeNode 11 72 16 [5,3,4,15,1,9,14,6,11,2] [] [] t228419 = true := by
  decide +kernel
def t228418 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228418_ok : checkTreeNode 11 72 16 [5,3,4,0,1,9,14,6,11,2] [15] [] t228418 = true := by
  decide +kernel
def t225703 : CertTree := (.conflictDup 1 3 7 10)
theorem t225703_ok : checkTreeNode 11 72 15 [7,3,14,4,1,11,13,9,6,2] [] [] t225703 = true := by
  decide +kernel
def t225702 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225702_ok : checkTreeNode 11 72 15 [7,3,0,4,1,11,13,9,6,2] [14] [] t225702 = true := by
  decide +kernel
def t225701 : CertTree := (.conflictDup 1 3 7 10)
theorem t225701_ok : checkTreeNode 11 72 15 [6,3,14,4,1,11,13,7,8,2] [] [] t225701 = true := by
  decide +kernel
def t225700 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225700_ok : checkTreeNode 11 72 15 [6,3,0,4,1,11,13,7,8,2] [14] [] t225700 = true := by
  decide +kernel
def t225699 : CertTree := (.branch false t228421 [(3,t228422)])
theorem t225699_ok : checkTreeNode 11 72 15 [6,3,4,0,1,11,5,14,8,2] [] [] t225699 = true := by
  dsimp only [t225699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228421_ok,t228422_ok]
  decide +kernel
def t225698 : CertTree := (.dual 4 [(1,p 0x2a420e)] [])
theorem t225698_ok : checkTreeNode 11 72 15 [6,3,4,14,1,11,5,0,8,2] [] [] t225698 = true := by
  decide +kernel
def t225697 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t225697_ok : checkTreeNode 11 72 15 [6,3,4,0,1,11,5,0,8,2] [14] [] t225697 = true := by
  decide +kernel
def t225696 : CertTree := (.advance 7 9 t228420)
theorem t225696_ok : checkTreeNode 11 72 15 [5,3,4,0,1,13,10,6,9,2] [] [] t225696 = true := by
  dsimp only [t225696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228420_ok]
  decide +kernel
def t225695 : CertTree := (.branch false t228418 [(3,t228419)])
theorem t225695_ok : checkTreeNode 11 72 15 [5,3,4,0,1,9,14,6,11,2] [] [] t225695 = true := by
  dsimp only [t225695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228418_ok,t228419_ok]
  decide +kernel
def t225694 : CertTree := (.conflictDup 2 5 7 10)
theorem t225694_ok : checkTreeNode 11 72 15 [5,3,4,14,1,9,0,6,11,2] [] [] t225694 = true := by
  decide +kernel
def t225693 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t225693_ok : checkTreeNode 11 72 15 [5,3,4,0,1,9,0,6,11,2] [14] [] t225693 = true := by
  decide +kernel
def t220089 : CertTree := (.branch false t225702 [(2,t225703)])
theorem t220089_ok : checkTreeNode 11 72 14 [7,3,0,4,1,11,13,9,6,2] [] [] t220089 = true := by
  dsimp only [t220089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225702_ok,t225703_ok]
  decide +kernel
def t220088 : CertTree := (.conflictDup 2 4 7 10)
theorem t220088_ok : checkTreeNode 11 72 14 [7,3,13,4,1,11,0,9,6,2] [] [] t220088 = true := by
  decide +kernel
def t220087 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t220087_ok : checkTreeNode 11 72 14 [7,3,0,4,1,11,0,9,6,2] [13] [] t220087 = true := by
  decide +kernel
def t220086 : CertTree := (.branch false t225700 [(2,t225701)])
theorem t220086_ok : checkTreeNode 11 72 14 [6,3,0,4,1,11,13,7,8,2] [] [] t220086 = true := by
  dsimp only [t220086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225700_ok,t225701_ok]
  decide +kernel
def t220085 : CertTree := (.conflictDup 2 4 7 10)
theorem t220085_ok : checkTreeNode 11 72 14 [6,3,13,4,1,11,0,7,8,2] [] [] t220085 = true := by
  decide +kernel
def t220084 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t220084_ok : checkTreeNode 11 72 14 [6,3,0,4,1,11,0,7,8,2] [13] [] t220084 = true := by
  decide +kernel
def t220083 : CertTree := (.branch false t225697 [(3,t225698),(7,t225699)])
theorem t220083_ok : checkTreeNode 11 72 14 [6,3,4,0,1,11,5,0,8,2] [] [] t220083 = true := by
  dsimp only [t220083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225697_ok,t225698_ok,t225699_ok]
  decide +kernel
def t220082 : CertTree := (.advance 4 6 t225696)
theorem t220082_ok : checkTreeNode 11 72 14 [5,3,4,0,1,13,10,6,9,2] [] [] t220082 = true := by
  dsimp only [t220082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225696_ok]
  decide +kernel
def t220081 : CertTree := (.conflictDup 2 4 7 10)
theorem t220081_ok : checkTreeNode 11 72 14 [5,3,4,13,1,0,10,6,9,2] [] [] t220081 = true := by
  decide +kernel
def t220080 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t220080_ok : checkTreeNode 11 72 14 [5,3,4,0,1,0,10,6,9,2] [13] [] t220080 = true := by
  decide +kernel
def t220079 : CertTree := (.conflictDup 6 8 8 10)
theorem t220079_ok : checkTreeNode 11 72 14 [5,3,4,0,1,10,9,6,13,2] [] [] t220079 = true := by
  decide +kernel
def t220078 : CertTree := (.conflictDup 0 4 5 8)
theorem t220078_ok : checkTreeNode 11 72 14 [5,3,4,13,1,10,9,6,0,2] [] [] t220078 = true := by
  decide +kernel
def t220077 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t220077_ok : checkTreeNode 11 72 14 [5,3,4,0,1,10,9,6,0,2] [13] [] t220077 = true := by
  decide +kernel
def t220076 : CertTree := (.branch false t225693 [(3,t225694),(6,t225695)])
theorem t220076_ok : checkTreeNode 11 72 14 [5,3,4,0,1,9,0,6,11,2] [] [] t220076 = true := by
  dsimp only [t220076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225693_ok,t225694_ok,t225695_ok]
  decide +kernel
def t220075 : CertTree := (.conflictDup 4 7 7 10)
theorem t220075_ok : checkTreeNode 11 72 14 [5,3,4,0,1,9,11,6,13,2] [] [] t220075 = true := by
  decide +kernel
def t220074 : CertTree := (.conflictDup 2 4 6 8)
theorem t220074_ok : checkTreeNode 11 72 14 [5,3,4,13,1,9,11,6,0,2] [] [] t220074 = true := by
  decide +kernel
def t220073 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t220073_ok : checkTreeNode 11 72 14 [5,3,4,0,1,9,11,6,0,2] [13] [] t220073 = true := by
  decide +kernel
def t220072 : CertTree := (.conflictDup 5 7 7 9)
theorem t220072_ok : checkTreeNode 11 72 14 [5,3,4,0,1,13,6,10,9,2] [] [] t220072 = true := by
  decide +kernel
def t220071 : CertTree := (.conflictDup 1 5 7 10)
theorem t220071_ok : checkTreeNode 11 72 14 [5,3,4,13,1,0,6,10,9,2] [] [] t220071 = true := by
  decide +kernel
def t220070 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t220070_ok : checkTreeNode 11 72 14 [5,3,4,0,1,0,6,10,9,2] [13] [] t220070 = true := by
  decide +kernel
def t220069 : CertTree := (.conflictDup 6 8 8 10)
theorem t220069_ok : checkTreeNode 11 72 14 [5,3,4,0,1,10,6,9,13,2] [] [] t220069 = true := by
  decide +kernel
def t220068 : CertTree := (.conflictDup 0 4 5 8)
theorem t220068_ok : checkTreeNode 11 72 14 [5,3,4,13,1,10,6,9,0,2] [] [] t220068 = true := by
  decide +kernel
def t220067 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t220067_ok : checkTreeNode 11 72 14 [5,3,4,0,1,10,6,9,0,2] [13] [] t220067 = true := by
  decide +kernel
def t207261 : CertTree := (.conflictDup 3 6 7 10)
theorem t207261_ok : checkTreeNode 11 72 13 [7,3,0,4,1,12,11,9,6,2] [] [] t207261 = true := by
  decide +kernel
def t207260 : CertTree := (.conflictDup 2 5 7 10)
theorem t207260_ok : checkTreeNode 11 72 13 [7,3,12,4,1,0,11,9,6,2] [] [] t207260 = true := by
  decide +kernel
def t207259 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207259_ok : checkTreeNode 11 72 13 [7,3,0,4,1,0,11,9,6,2] [12] [] t207259 = true := by
  decide +kernel
def t207258 : CertTree := (.branch false t220087 [(2,t220088),(6,t220089)])
theorem t207258_ok : checkTreeNode 11 72 13 [7,3,0,4,1,11,0,9,6,2] [] [] t207258 = true := by
  dsimp only [t207258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220087_ok,t220088_ok,t220089_ok]
  decide +kernel
def t207257 : CertTree := (.conflictDup 3 6 7 9)
theorem t207257_ok : checkTreeNode 11 72 13 [7,3,0,4,1,12,9,11,6,2] [] [] t207257 = true := by
  decide +kernel
def t207256 : CertTree := (.conflictDup 1 4 7 10)
theorem t207256_ok : checkTreeNode 11 72 13 [7,3,12,4,1,0,9,11,6,2] [] [] t207256 = true := by
  decide +kernel
def t207255 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207255_ok : checkTreeNode 11 72 13 [7,3,0,4,1,0,9,11,6,2] [12] [] t207255 = true := by
  decide +kernel
def t207254 : CertTree := (.conflictDup 3 6 7 10)
theorem t207254_ok : checkTreeNode 11 72 13 [6,3,0,4,1,12,11,7,8,2] [] [] t207254 = true := by
  decide +kernel
def t207253 : CertTree := (.conflictDup 2 5 7 10)
theorem t207253_ok : checkTreeNode 11 72 13 [6,3,12,4,1,0,11,7,8,2] [] [] t207253 = true := by
  decide +kernel
def t207252 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207252_ok : checkTreeNode 11 72 13 [6,3,0,4,1,0,11,7,8,2] [12] [] t207252 = true := by
  decide +kernel
def t207251 : CertTree := (.branch false t220084 [(2,t220085),(6,t220086)])
theorem t207251_ok : checkTreeNode 11 72 13 [6,3,0,4,1,11,0,7,8,2] [] [] t207251 = true := by
  dsimp only [t207251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220084_ok,t220085_ok,t220086_ok]
  decide +kernel
def t207250 : CertTree := (.conflictDup 0 3 4 6)
theorem t207250_ok : checkTreeNode 11 72 13 [6,3,4,0,1,12,5,11,8,2] [] [] t207250 = true := by
  decide +kernel
def t207249 : CertTree := (.conflictDup 1 4 7 9)
theorem t207249_ok : checkTreeNode 11 72 13 [6,3,4,12,1,0,5,11,8,2] [] [] t207249 = true := by
  decide +kernel
def t207248 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207248_ok : checkTreeNode 11 72 13 [6,3,4,0,1,0,5,11,8,2] [12] [] t207248 = true := by
  decide +kernel
def t207247 : CertTree := (.advance 0 3 t220083)
theorem t207247_ok : checkTreeNode 11 72 13 [6,3,4,0,1,11,5,0,8,2] [] [] t207247 = true := by
  dsimp only [t207247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220083_ok]
  decide +kernel
def t207246 : CertTree := (.branch false t220080 [(3,t220081),(5,t220082)])
theorem t207246_ok : checkTreeNode 11 72 13 [5,3,4,0,1,0,10,6,9,2] [] [] t207246 = true := by
  dsimp only [t207246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220080_ok,t220081_ok,t220082_ok]
  decide +kernel
def t207245 : CertTree := (.branch false t220077 [(3,t220078),(8,t220079)])
theorem t207245_ok : checkTreeNode 11 72 13 [5,3,4,0,1,10,9,6,0,2] [] [] t207245 = true := by
  dsimp only [t207245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220077_ok,t220078_ok,t220079_ok]
  decide +kernel
def t207244 : CertTree := (.advance 8 10 t220076)
theorem t207244_ok : checkTreeNode 11 72 13 [5,3,4,0,1,9,0,6,11,2] [] [] t207244 = true := by
  dsimp only [t207244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220076_ok]
  decide +kernel
def t207243 : CertTree := (.branch false t220073 [(3,t220074),(8,t220075)])
theorem t207243_ok : checkTreeNode 11 72 13 [5,3,4,0,1,9,11,6,0,2] [] [] t207243 = true := by
  dsimp only [t207243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220073_ok,t220074_ok,t220075_ok]
  decide +kernel
def t207242 : CertTree := (.branch false t220070 [(3,t220071),(5,t220072)])
theorem t207242_ok : checkTreeNode 11 72 13 [5,3,4,0,1,0,6,10,9,2] [] [] t207242 = true := by
  dsimp only [t207242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220070_ok,t220071_ok,t220072_ok]
  decide +kernel
def t207241 : CertTree := (.branch false t220067 [(3,t220068),(8,t220069)])
theorem t207241_ok : checkTreeNode 11 72 13 [5,3,4,0,1,10,6,9,0,2] [] [] t207241 = true := by
  dsimp only [t207241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220067_ok,t220068_ok,t220069_ok]
  decide +kernel
def t182771 : CertTree := (.branch false t207259 [(2,t207260),(5,t207261)])
theorem t182771_ok : checkTreeNode 11 72 12 [7,3,0,4,1,0,11,9,6,2] [] [] t182771 = true := by
  dsimp only [t182771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207259_ok,t207260_ok,t207261_ok]
  decide +kernel
def t182770 : CertTree := (.advance 4 6 t207258)
theorem t182770_ok : checkTreeNode 11 72 12 [7,3,0,4,1,11,0,9,6,2] [] [] t182770 = true := by
  dsimp only [t182770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207258_ok]
  decide +kernel
def t182769 : CertTree := (.conflictDup 2 4 7 9)
theorem t182769_ok : checkTreeNode 11 72 12 [7,3,11,4,1,0,0,9,6,2] [] [] t182769 = true := by
  decide +kernel
def t182768 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t182768_ok : checkTreeNode 11 72 12 [7,3,0,4,1,0,0,9,6,2] [11] [] t182768 = true := by
  decide +kernel
def t182767 : CertTree := (.branch false t207255 [(2,t207256),(5,t207257)])
theorem t182767_ok : checkTreeNode 11 72 12 [7,3,0,4,1,0,9,11,6,2] [] [] t182767 = true := by
  dsimp only [t182767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207255_ok,t207256_ok,t207257_ok]
  decide +kernel
def t182766 : CertTree := (.dual 10000 [(1111,p 0x2a4a0e2c518828c2),(4445,p 0x4210)] [])
theorem t182766_ok : checkTreeNode 11 72 12 [7,3,0,4,1,11,9,0,6,2] [] [] t182766 = true := by
  decide +kernel
def t182765 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t182765_ok : checkTreeNode 11 72 12 [7,3,11,4,1,0,9,0,6,2] [] [] t182765 = true := by
  decide +kernel
def t182764 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t182764_ok : checkTreeNode 11 72 12 [7,3,0,4,1,0,9,0,6,2] [11] [] t182764 = true := by
  decide +kernel
def t182763 : CertTree := (.branch false t207252 [(2,t207253),(5,t207254)])
theorem t182763_ok : checkTreeNode 11 72 12 [6,3,0,4,1,0,11,7,8,2] [] [] t182763 = true := by
  dsimp only [t182763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207252_ok,t207253_ok,t207254_ok]
  decide +kernel
def t182762 : CertTree := (.advance 4 6 t207251)
theorem t182762_ok : checkTreeNode 11 72 12 [6,3,0,4,1,11,0,7,8,2] [] [] t182762 = true := by
  dsimp only [t182762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207251_ok]
  decide +kernel
def t182761 : CertTree := (.conflictDup 2 4 7 9)
theorem t182761_ok : checkTreeNode 11 72 12 [6,3,11,4,1,0,0,7,8,2] [] [] t182761 = true := by
  decide +kernel
def t182760 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t182760_ok : checkTreeNode 11 72 12 [6,3,0,4,1,0,0,7,8,2] [11] [] t182760 = true := by
  decide +kernel
def t182759 : CertTree := (.branch false t207248 [(3,t207249),(5,t207250)])
theorem t182759_ok : checkTreeNode 11 72 12 [6,3,4,0,1,0,5,11,8,2] [] [] t182759 = true := by
  dsimp only [t182759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207248_ok,t207249_ok,t207250_ok]
  decide +kernel
def t182758 : CertTree := (.advance 4 6 t207247)
theorem t182758_ok : checkTreeNode 11 72 12 [6,3,4,0,1,11,5,0,8,2] [] [] t182758 = true := by
  dsimp only [t182758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207247_ok]
  decide +kernel
def t182757 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t182757_ok : checkTreeNode 11 72 12 [6,3,4,11,1,0,5,0,8,2] [] [] t182757 = true := by
  decide +kernel
def t182756 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t182756_ok : checkTreeNode 11 72 12 [6,3,4,0,1,0,5,0,8,2] [11] [] t182756 = true := by
  decide +kernel
def t182755 : CertTree := (.advance 0 3 t207246)
theorem t182755_ok : checkTreeNode 11 72 12 [5,3,4,0,1,0,10,6,9,2] [] [] t182755 = true := by
  dsimp only [t182755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207246_ok]
  decide +kernel
def t182754 : CertTree := (.advance 0 3 t207245)
theorem t182754_ok : checkTreeNode 11 72 12 [5,3,4,0,1,10,9,6,0,2] [] [] t182754 = true := by
  dsimp only [t182754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207245_ok]
  decide +kernel
def t182753 : CertTree := (.advance 0 3 t207244)
theorem t182753_ok : checkTreeNode 11 72 12 [5,3,4,0,1,9,0,6,11,2] [] [] t182753 = true := by
  dsimp only [t182753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207244_ok]
  decide +kernel
def t182752 : CertTree := (.advance 0 3 t207243)
theorem t182752_ok : checkTreeNode 11 72 12 [5,3,4,0,1,9,11,6,0,2] [] [] t182752 = true := by
  dsimp only [t182752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207243_ok]
  decide +kernel
def t182751 : CertTree := (.conflictDup 0 3 3 5)
theorem t182751_ok : checkTreeNode 11 72 12 [5,3,4,11,1,9,0,6,0,2] [] [] t182751 = true := by
  decide +kernel
def t182750 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t182750_ok : checkTreeNode 11 72 12 [5,3,4,0,1,9,0,6,0,2] [11] [] t182750 = true := by
  decide +kernel
def t182749 : CertTree := (.advance 0 3 t207242)
theorem t182749_ok : checkTreeNode 11 72 12 [5,3,4,0,1,0,6,10,9,2] [] [] t182749 = true := by
  dsimp only [t182749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207242_ok]
  decide +kernel
def t182748 : CertTree := (.advance 0 3 t207241)
theorem t182748_ok : checkTreeNode 11 72 12 [5,3,4,0,1,10,6,9,0,2] [] [] t182748 = true := by
  dsimp only [t182748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207241_ok]
  decide +kernel
def t149781 : CertTree := (.branch false t182768 [(2,t182769),(5,t182770),(6,t182771)])
theorem t149781_ok : checkTreeNode 11 72 11 [7,3,0,4,1,0,0,9,6,2] [] [] t149781 = true := by
  dsimp only [t149781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182768_ok,t182769_ok,t182770_ok,t182771_ok]
  decide +kernel
def t149780 : CertTree := (.branch false t182764 [(2,t182765),(5,t182766),(7,t182767)])
theorem t149780_ok : checkTreeNode 11 72 11 [7,3,0,4,1,0,9,0,6,2] [] [] t149780 = true := by
  dsimp only [t149780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182764_ok,t182765_ok,t182766_ok,t182767_ok]
  decide +kernel
def t149779 : CertTree := (.branch false t182760 [(2,t182761),(5,t182762),(6,t182763)])
theorem t149779_ok : checkTreeNode 11 72 11 [6,3,0,4,1,0,0,7,8,2] [] [] t149779 = true := by
  dsimp only [t149779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182760_ok,t182761_ok,t182762_ok,t182763_ok]
  decide +kernel
def t149778 : CertTree := (.branch false t182756 [(3,t182757),(5,t182758),(7,t182759)])
theorem t149778_ok : checkTreeNode 11 72 11 [6,3,4,0,1,0,5,0,8,2] [] [] t149778 = true := by
  dsimp only [t149778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182756_ok,t182757_ok,t182758_ok,t182759_ok]
  decide +kernel
def t149777 : CertTree := (.advance 8 10 t182755)
theorem t149777_ok : checkTreeNode 11 72 11 [5,3,4,0,1,0,10,6,9,2] [] [] t149777 = true := by
  dsimp only [t149777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182755_ok]
  decide +kernel
def t149776 : CertTree := (.conflictDup 4 6 8 10)
theorem t149776_ok : checkTreeNode 11 72 11 [5,3,4,0,1,10,0,6,9,2] [] [] t149776 = true := by
  decide +kernel
def t149775 : CertTree := (.conflictDup 3 5 8 10)
theorem t149775_ok : checkTreeNode 11 72 11 [5,3,4,10,1,0,0,6,9,2] [] [] t149775 = true := by
  decide +kernel
def t149774 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t149774_ok : checkTreeNode 11 72 11 [5,3,4,0,1,0,0,6,9,2] [10] [] t149774 = true := by
  decide +kernel
def t149773 : CertTree := (.conflictDup 0 3 8 10)
theorem t149773_ok : checkTreeNode 11 72 11 [5,3,4,0,1,0,9,6,10,2] [] [] t149773 = true := by
  decide +kernel
def t149772 : CertTree := (.advance 4 6 t182754)
theorem t149772_ok : checkTreeNode 11 72 11 [5,3,4,0,1,10,9,6,0,2] [] [] t149772 = true := by
  dsimp only [t149772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182754_ok]
  decide +kernel
def t149771 : CertTree := (.conflictDup 2 5 6 8)
theorem t149771_ok : checkTreeNode 11 72 11 [5,3,4,10,1,0,9,6,0,2] [] [] t149771 = true := by
  decide +kernel
def t149770 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t149770_ok : checkTreeNode 11 72 11 [5,3,4,0,1,0,9,6,0,2] [10] [] t149770 = true := by
  decide +kernel
def t149769 : CertTree := (.branch false t182750 [(3,t182751),(6,t182752),(8,t182753)])
theorem t149769_ok : checkTreeNode 11 72 11 [5,3,4,0,1,9,0,6,0,2] [] [] t149769 = true := by
  dsimp only [t149769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182750_ok,t182751_ok,t182752_ok,t182753_ok]
  decide +kernel
def t149768 : CertTree := (.advance 8 10 t182749)
theorem t149768_ok : checkTreeNode 11 72 11 [5,3,4,0,1,0,6,10,9,2] [] [] t149768 = true := by
  dsimp only [t149768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182749_ok]
  decide +kernel
def t149767 : CertTree := (.conflictDup 4 6 8 10)
theorem t149767_ok : checkTreeNode 11 72 11 [5,3,4,0,1,10,6,0,9,2] [] [] t149767 = true := by
  decide +kernel
def t149766 : CertTree := (.conflictDup 3 5 8 10)
theorem t149766_ok : checkTreeNode 11 72 11 [5,3,4,10,1,0,6,0,9,2] [] [] t149766 = true := by
  decide +kernel
def t149765 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t149765_ok : checkTreeNode 11 72 11 [5,3,4,0,1,0,6,0,9,2] [10] [] t149765 = true := by
  decide +kernel
def t149764 : CertTree := (.conflictDup 0 3 8 10)
theorem t149764_ok : checkTreeNode 11 72 11 [5,3,4,0,1,0,6,9,10,2] [] [] t149764 = true := by
  decide +kernel
def t149763 : CertTree := (.advance 4 6 t182748)
theorem t149763_ok : checkTreeNode 11 72 11 [5,3,4,0,1,10,6,9,0,2] [] [] t149763 = true := by
  dsimp only [t149763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182748_ok]
  decide +kernel
def t149762 : CertTree := (.conflictDup 2 5 6 8)
theorem t149762_ok : checkTreeNode 11 72 11 [5,3,4,10,1,0,6,9,0,2] [] [] t149762 = true := by
  decide +kernel
def t149761 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t149761_ok : checkTreeNode 11 72 11 [5,3,4,0,1,0,6,9,0,2] [10] [] t149761 = true := by
  decide +kernel
def t110556 : CertTree := (.advance 0 2 t149781)
theorem t110556_ok : checkTreeNode 11 72 10 [7,3,0,4,1,0,0,9,6,2] [] [] t110556 = true := by
  dsimp only [t110556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149781_ok]
  decide +kernel
def t110555 : CertTree := (.advance 0 2 t149780)
theorem t110555_ok : checkTreeNode 11 72 10 [7,3,0,4,1,0,9,0,6,2] [] [] t110555 = true := by
  dsimp only [t110555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149780_ok]
  decide +kernel
def t110554 : CertTree := (.conflictDup 0 2 4 6)
theorem t110554_ok : checkTreeNode 11 72 10 [7,3,0,4,1,9,0,0,6,2] [] [] t110554 = true := by
  decide +kernel
def t110553 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t110553_ok : checkTreeNode 11 72 10 [7,3,9,4,1,0,0,0,6,2] [] [] t110553 = true := by
  decide +kernel
def t110552 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t110552_ok : checkTreeNode 11 72 10 [7,3,0,4,1,0,0,0,6,2] [9] [] t110552 = true := by
  decide +kernel
def t110551 : CertTree := (.advance 8 10 t149779)
theorem t110551_ok : checkTreeNode 11 72 10 [6,3,0,4,1,0,0,7,8,2] [] [] t110551 = true := by
  dsimp only [t110551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149779_ok]
  decide +kernel
def t110550 : CertTree := (.advance 8 10 t149778)
theorem t110550_ok : checkTreeNode 11 72 10 [6,3,4,0,1,0,5,0,8,2] [] [] t110550 = true := by
  dsimp only [t110550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149778_ok]
  decide +kernel
def t110549 : CertTree := (.branch false t149774 [(3,t149775),(5,t149776),(6,t149777)])
theorem t110549_ok : checkTreeNode 11 72 10 [5,3,4,0,1,0,0,6,9,2] [] [] t110549 = true := by
  dsimp only [t110549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149774_ok,t149775_ok,t149776_ok,t149777_ok]
  decide +kernel
def t110548 : CertTree := (.branch false t149770 [(3,t149771),(5,t149772),(8,t149773)])
theorem t110548_ok : checkTreeNode 11 72 10 [5,3,4,0,1,0,9,6,0,2] [] [] t110548 = true := by
  dsimp only [t110548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149770_ok,t149771_ok,t149772_ok,t149773_ok]
  decide +kernel
def t110547 : CertTree := (.advance 4 6 t149769)
theorem t110547_ok : checkTreeNode 11 72 10 [5,3,4,0,1,9,0,6,0,2] [] [] t110547 = true := by
  dsimp only [t110547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149769_ok]
  decide +kernel
def t110546 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t110546_ok : checkTreeNode 11 72 10 [5,3,4,9,1,0,0,6,0,2] [] [] t110546 = true := by
  decide +kernel
def t110545 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t110545_ok : checkTreeNode 11 72 10 [5,3,4,0,1,0,0,6,0,2] [9] [] t110545 = true := by
  decide +kernel
def t110544 : CertTree := (.branch false t149765 [(3,t149766),(5,t149767),(7,t149768)])
theorem t110544_ok : checkTreeNode 11 72 10 [5,3,4,0,1,0,6,0,9,2] [] [] t110544 = true := by
  dsimp only [t110544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149765_ok,t149766_ok,t149767_ok,t149768_ok]
  decide +kernel
def t110543 : CertTree := (.branch false t149761 [(3,t149762),(5,t149763),(8,t149764)])
theorem t110543_ok : checkTreeNode 11 72 10 [5,3,4,0,1,0,6,9,0,2] [] [] t110543 = true := by
  dsimp only [t110543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149761_ok,t149762_ok,t149763_ok,t149764_ok]
  decide +kernel
def t110542 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t110542_ok : checkTreeNode 11 72 10 [5,3,4,0,1,9,6,0,0,2] [] [] t110542 = true := by
  decide +kernel
def t110541 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t110541_ok : checkTreeNode 11 72 10 [5,3,4,9,1,0,6,0,0,2] [] [] t110541 = true := by
  decide +kernel
def t110540 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t110540_ok : checkTreeNode 11 72 10 [5,3,4,0,1,0,6,0,0,2] [9] [] t110540 = true := by
  decide +kernel
def t70824 : CertTree := (.branch false t110552 [(2,t110553),(5,t110554),(6,t110555),(7,t110556)])
theorem t70824_ok : checkTreeNode 11 72 9 [7,3,0,4,1,0,0,0,6,2] [] [] t70824 = true := by
  dsimp only [t70824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110552_ok,t110553_ok,t110554_ok,t110555_ok,t110556_ok]
  decide +kernel
def t70823 : CertTree := (.advance 0 2 t110551)
theorem t70823_ok : checkTreeNode 11 72 9 [6,3,0,4,1,0,0,7,8,2] [] [] t70823 = true := by
  dsimp only [t70823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110551_ok]
  decide +kernel
def t70822 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t70822_ok : checkTreeNode 11 72 9 [6,3,0,4,1,0,8,7,0,2] [] [] t70822 = true := by
  decide +kernel
def t70821 : CertTree := (.conflictDup 0 2 4 6)
theorem t70821_ok : checkTreeNode 11 72 9 [6,3,0,4,1,8,0,7,0,2] [] [] t70821 = true := by
  decide +kernel
def t70820 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t70820_ok : checkTreeNode 11 72 9 [6,3,8,4,1,0,0,7,0,2] [] [] t70820 = true := by
  decide +kernel
def t70819 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t70819_ok : checkTreeNode 11 72 9 [6,3,0,4,1,0,0,7,0,2] [8] [] t70819 = true := by
  decide +kernel
def t70818 : CertTree := (.conflictDup 0 3 7 9)
theorem t70818_ok : checkTreeNode 11 72 9 [6,3,4,0,1,0,0,5,8,2] [] [] t70818 = true := by
  decide +kernel
def t70817 : CertTree := (.conflictDup 0 3 6 8)
theorem t70817_ok : checkTreeNode 11 72 9 [6,3,4,0,1,0,8,5,0,2] [] [] t70817 = true := by
  decide +kernel
def t70816 : CertTree := (.conflictDup 0 2 4 6)
theorem t70816_ok : checkTreeNode 11 72 9 [6,3,4,0,1,8,0,5,0,2] [] [] t70816 = true := by
  decide +kernel
def t70815 : CertTree := (.conflictDup 0 2 3 5)
theorem t70815_ok : checkTreeNode 11 72 9 [6,3,4,8,1,0,0,5,0,2] [] [] t70815 = true := by
  decide +kernel
def t70814 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t70814_ok : checkTreeNode 11 72 9 [6,3,4,0,1,0,0,5,0,2] [8] [] t70814 = true := by
  decide +kernel
def t70813 : CertTree := (.advance 0 2 t110550)
theorem t70813_ok : checkTreeNode 11 72 9 [6,3,4,0,1,0,5,0,8,2] [] [] t70813 = true := by
  dsimp only [t70813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110550_ok]
  decide +kernel
def t70812 : CertTree := (.conflictDup 0 3 6 8)
theorem t70812_ok : checkTreeNode 11 72 9 [6,3,4,0,1,0,5,8,0,2] [] [] t70812 = true := by
  decide +kernel
def t70811 : CertTree := (.conflictDup 0 3 5 7)
theorem t70811_ok : checkTreeNode 11 72 9 [6,3,4,0,1,8,5,0,0,2] [] [] t70811 = true := by
  decide +kernel
def t70810 : CertTree := (.conflictDup 0 2 3 5)
theorem t70810_ok : checkTreeNode 11 72 9 [6,3,4,8,1,0,5,0,0,2] [] [] t70810 = true := by
  decide +kernel
def t70809 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t70809_ok : checkTreeNode 11 72 9 [6,3,4,0,1,0,5,0,0,2] [8] [] t70809 = true := by
  decide +kernel
def t70808 : CertTree := (.branch false t110545 [(3,t110546),(5,t110547),(6,t110548),(8,t110549)])
theorem t70808_ok : checkTreeNode 11 72 9 [5,3,4,0,1,0,0,6,0,2] [] [] t70808 = true := by
  dsimp only [t70808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110545_ok,t110546_ok,t110547_ok,t110548_ok,t110549_ok]
  decide +kernel
def t70807 : CertTree := (.branch false t110540 [(3,t110541),(5,t110542),(7,t110543),(8,t110544)])
theorem t70807_ok : checkTreeNode 11 72 9 [5,3,4,0,1,0,6,0,0,2] [] [] t70807 = true := by
  dsimp only [t70807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110540_ok,t110541_ok,t110542_ok,t110543_ok,t110544_ok]
  decide +kernel
def t38842 : CertTree := (.dual 50 [(2,p 0x2aa92628931068c310b),(1,p 0x2a88e628731068a310b),(2,p 0x2a78e628731058a310b),(25,p 0x3)] [])
theorem t38842_ok : checkTreeNode 11 72 8 [0,3,0,4,1,0,0,7,6,2] [] [] t38842 = true := by
  decide +kernel
def t38841 : CertTree := (.dual 9999 [(196,p 0x54a41ca94628831068a310b),(392,p 0x54a41ca90628731068a310b),(588,p 0x54a41c78e628631058a3107),(5295,p 0x3)] [])
theorem t38841_ok : checkTreeNode 11 72 8 [0,3,0,4,1,0,7,0,6,2] [] [] t38841 = true := by
  decide +kernel
def t38840 : CertTree := (.conflictDup 4 6 8 10)
theorem t38840_ok : checkTreeNode 11 72 8 [0,3,0,4,1,7,0,0,6,2] [] [] t38840 = true := by
  decide +kernel
def t38839 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t38839_ok : checkTreeNode 11 72 8 [0,3,7,4,1,0,0,0,6,2] [] [] t38839 = true := by
  decide +kernel
def t38838 : CertTree := (.advance 8 10 t70824)
theorem t38838_ok : checkTreeNode 11 72 8 [7,3,0,4,1,0,0,0,6,2] [] [] t38838 = true := by
  dsimp only [t38838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70824_ok]
  decide +kernel
def t38837 : CertTree := (.dual 30 [(1,p 0xaaaa90628731068a310b),(2,p 0xaaa88e62863105883109),(2,p 0x54f3c63143863107),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t38837_ok : checkTreeNode 11 72 8 [0,3,0,4,1,0,0,0,6,2] [7] [] t38837 = true := by
  decide +kernel
def t38836 : CertTree := (.conflictDup 0 2 8 10)
theorem t38836_ok : checkTreeNode 11 72 8 [6,3,0,4,1,0,0,0,7,2] [] [] t38836 = true := by
  decide +kernel
def t38835 : CertTree := (.branch false t70819 [(2,t70820),(5,t70821),(6,t70822),(8,t70823)])
theorem t38835_ok : checkTreeNode 11 72 8 [6,3,0,4,1,0,0,7,0,2] [] [] t38835 = true := by
  dsimp only [t38835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70819_ok,t70820_ok,t70821_ok,t70822_ok,t70823_ok]
  decide +kernel
def t38834 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44831439882c518828c2),(556,p 0x1521081a318a),(555,p 0x2a4210)] [])
theorem t38834_ok : checkTreeNode 11 72 8 [6,3,0,4,1,0,7,0,0,2] [] [] t38834 = true := by
  decide +kernel
def t38833 : CertTree := (.dual 10000 [(769,p 0xaaaa90730839441c834618830c2),(385,p 0x1544739c20c6),(1923,p 0xaa239ce),(385,p 0x2a4210)] [])
theorem t38833_ok : checkTreeNode 11 72 8 [6,3,0,4,1,7,0,0,0,2] [] [] t38833 = true := by
  decide +kernel
def t38832 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t38832_ok : checkTreeNode 11 72 8 [6,3,7,4,1,0,0,0,0,2] [] [] t38832 = true := by
  decide +kernel
def t38831 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t38831_ok : checkTreeNode 11 72 8 [6,3,0,4,1,0,0,0,0,2] [7] [] t38831 = true := by
  decide +kernel
def t38830 : CertTree := (.branch false t70814 [(3,t70815),(5,t70816),(6,t70817),(8,t70818)])
theorem t38830_ok : checkTreeNode 11 72 8 [6,3,4,0,1,0,0,5,0,2] [] [] t38830 = true := by
  dsimp only [t38830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70814_ok,t70815_ok,t70816_ok,t70817_ok,t70818_ok]
  decide +kernel
def t38829 : CertTree := (.branch false t70809 [(3,t70810),(5,t70811),(7,t70812),(8,t70813)])
theorem t38829_ok : checkTreeNode 11 72 8 [6,3,4,0,1,0,5,0,0,2] [] [] t38829 = true := by
  dsimp only [t38829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70809_ok,t70810_ok,t70811_ok,t70812_ok,t70813_ok]
  decide +kernel
def t38828 : CertTree := (.advance 0 2 t70808)
theorem t38828_ok : checkTreeNode 11 72 8 [5,3,4,0,1,0,0,6,0,2] [] [] t38828 = true := by
  dsimp only [t38828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70808_ok]
  decide +kernel
def t38827 : CertTree := (.advance 0 2 t70807)
theorem t38827_ok : checkTreeNode 11 72 8 [5,3,4,0,1,0,6,0,0,2] [] [] t38827 = true := by
  dsimp only [t38827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70807_ok]
  decide +kernel
def t18667 : CertTree := (.branch false t38837 [(0,t38838),(2,t38839),(5,t38840),(6,t38841),(7,t38842)])
theorem t18667_ok : checkTreeNode 11 72 7 [0,3,0,4,1,0,0,0,6,2] [] [] t18667 = true := by
  dsimp only [t18667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38837_ok,t38838_ok,t38839_ok,t38840_ok,t38841_ok,t38842_ok]
  decide +kernel
def t18666 : CertTree := (.dual 10 [(1,p 0x1529282a890628831068a310b),(4,p 0x129483)] [])
theorem t18666_ok : checkTreeNode 11 72 7 [0,3,0,4,1,0,0,6,0,2] [] [] t18666 = true := by
  decide +kernel
def t18665 : CertTree := (.dual 10000 [(217,p 0x1554a41ca90628731068a310b),(870,p 0x1554a41c890628731058a310b),(652,p 0x1521080c6305),(218,p 0xa908405),(652,p 0x149485)] [])
theorem t18665_ok : checkTreeNode 11 72 7 [0,3,0,4,1,0,6,0,0,2] [] [] t18665 = true := by
  decide +kernel
def t18664 : CertTree := (.dual 9999 [(571,p 0x1555528e614728739068c310d),(858,p 0xaaa78e73073943863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t18664_ok : checkTreeNode 11 72 7 [0,3,0,4,1,6,0,0,0,2] [] [] t18664 = true := by
  decide +kernel
def t18663 : CertTree := (.dual 30 [(1,p 0xaaaaaa418a1cc40c618b),(2,p 0x5555511cc50c6209),(2,p 0x2aa9e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t18663_ok : checkTreeNode 11 72 7 [0,3,6,4,1,0,0,0,0,2] [] [] t18663 = true := by
  decide +kernel
def t18662 : CertTree := (.branch false t38831 [(2,t38832),(5,t38833),(6,t38834),(7,t38835),(8,t38836)])
theorem t18662_ok : checkTreeNode 11 72 7 [6,3,0,4,1,0,0,0,0,2] [] [] t18662 = true := by
  dsimp only [t18662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38831_ok,t38832_ok,t38833_ok,t38834_ok,t38835_ok,t38836_ok]
  decide +kernel
def t18661 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628731068a310b),(2,p 0x2aaaa88e62863105883109),(2,p 0x1554f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t18661_ok : checkTreeNode 11 72 7 [0,3,0,4,1,0,0,0,0,2] [6] [] t18661 = true := by
  decide +kernel
def t18660 : CertTree := (.dual 10001 [(667,p 0x2a890628d14830a410b),(666,p 0x2678e628b14830a4107),(1334,p 0x1e68c6287),(666,p 0x3)] [])
theorem t18660_ok : checkTreeNode 11 72 7 [0,3,4,0,1,0,0,5,6,2] [] [] t18660 = true := by
  decide +kernel
def t18659 : CertTree := (.dual 10002 [(1667,p 0xa94940a49c890628b14830a4107),(5000,p 0x3)] [])
theorem t18659_ok : checkTreeNode 11 72 7 [0,3,4,0,1,0,6,5,0,2] [] [] t18659 = true := by
  decide +kernel
def t18658 : CertTree := (.conflictDup 1 3 4 6)
theorem t18658_ok : checkTreeNode 11 72 7 [0,3,4,0,1,6,0,5,0,2] [] [] t18658 = true := by
  decide +kernel
def t18657 : CertTree := (.conflictDup 1 3 3 5)
theorem t18657_ok : checkTreeNode 11 72 7 [0,3,4,6,1,0,0,5,0,2] [] [] t18657 = true := by
  decide +kernel
def t18656 : CertTree := (.advance 1 3 t38830)
theorem t18656_ok : checkTreeNode 11 72 7 [6,3,4,0,1,0,0,5,0,2] [] [] t18656 = true := by
  dsimp only [t18656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38830_ok]
  decide +kernel
def t18655 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t18655_ok : checkTreeNode 11 72 7 [0,3,4,0,1,0,0,5,0,2] [6] [] t18655 = true := by
  decide +kernel
def t18654 : CertTree := (.dual 10003 [(385,p 0x54a41ca94628f1c830c410b),(384,p 0x54a41c890628d14830a4107),(385,p 0x54a41c78e628b14830a4107),(5769,p 0x3)] [])
theorem t18654_ok : checkTreeNode 11 72 7 [0,3,4,0,1,0,5,0,6,2] [] [] t18654 = true := by
  decide +kernel
def t18653 : CertTree := (.dual 10002 [(1667,p 0xa94940a49c890628b14830a4107),(5000,p 0x3)] [])
theorem t18653_ok : checkTreeNode 11 72 7 [0,3,4,0,1,0,5,6,0,2] [] [] t18653 = true := by
  decide +kernel
def t18652 : CertTree := (.conflictDup 1 3 4 6)
theorem t18652_ok : checkTreeNode 11 72 7 [0,3,4,0,1,6,5,0,0,2] [] [] t18652 = true := by
  decide +kernel
def t18651 : CertTree := (.conflictDup 1 3 3 5)
theorem t18651_ok : checkTreeNode 11 72 7 [0,3,4,6,1,0,5,0,0,2] [] [] t18651 = true := by
  decide +kernel
def t18650 : CertTree := (.advance 1 3 t38829)
theorem t18650_ok : checkTreeNode 11 72 7 [6,3,4,0,1,0,5,0,0,2] [] [] t18650 = true := by
  dsimp only [t18650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38829_ok]
  decide +kernel
def t18649 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t18649_ok : checkTreeNode 11 72 7 [0,3,4,0,1,0,5,0,0,2] [6] [] t18649 = true := by
  decide +kernel
def t18648 : CertTree := (.conflictDup 0 2 8 10)
theorem t18648_ok : checkTreeNode 11 72 7 [5,3,4,0,1,0,0,0,6,2] [] [] t18648 = true := by
  decide +kernel
def t18647 : CertTree := (.advance 1 3 t38828)
theorem t18647_ok : checkTreeNode 11 72 7 [5,3,4,0,1,0,0,6,0,2] [] [] t18647 = true := by
  dsimp only [t18647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38828_ok]
  decide +kernel
def t18646 : CertTree := (.advance 1 3 t38827)
theorem t18646_ok : checkTreeNode 11 72 7 [5,3,4,0,1,0,6,0,0,2] [] [] t18646 = true := by
  dsimp only [t18646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38827_ok]
  decide +kernel
def t18645 : CertTree := (.conflictDup 1 3 4 6)
theorem t18645_ok : checkTreeNode 11 72 7 [5,3,4,0,1,6,0,0,0,2] [] [] t18645 = true := by
  decide +kernel
def t18644 : CertTree := (.conflictDup 1 3 3 5)
theorem t18644_ok : checkTreeNode 11 72 7 [5,3,4,6,1,0,0,0,0,2] [] [] t18644 = true := by
  decide +kernel
def t18643 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t18643_ok : checkTreeNode 11 72 7 [5,3,4,0,1,0,0,0,0,2] [6] [] t18643 = true := by
  decide +kernel
def t6792 : CertTree := (.branch false t18661 [(0,t18662),(2,t18663),(5,t18664),(6,t18665),(7,t18666),(8,t18667)])
theorem t6792_ok : checkTreeNode 11 72 6 [0,3,0,4,1,0,0,0,0,2] [] [] t6792 = true := by
  dsimp only [t6792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18661_ok,t18662_ok,t18663_ok,t18664_ok,t18665_ok,t18666_ok,t18667_ok]
  decide +kernel
def t6791 : CertTree := (.conflictDup 1 3 8 10)
theorem t6791_ok : checkTreeNode 11 72 6 [0,3,4,0,1,0,0,0,5,2] [] [] t6791 = true := by
  decide +kernel
def t6790 : CertTree := (.branch false t18655 [(0,t18656),(3,t18657),(5,t18658),(6,t18659),(8,t18660)])
theorem t6790_ok : checkTreeNode 11 72 6 [0,3,4,0,1,0,0,5,0,2] [] [] t6790 = true := by
  dsimp only [t6790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18655_ok,t18656_ok,t18657_ok,t18658_ok,t18659_ok,t18660_ok]
  decide +kernel
def t6789 : CertTree := (.branch false t18649 [(0,t18650),(3,t18651),(5,t18652),(7,t18653),(8,t18654)])
theorem t6789_ok : checkTreeNode 11 72 6 [0,3,4,0,1,0,5,0,0,2] [] [] t6789 = true := by
  dsimp only [t6789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18649_ok,t18650_ok,t18651_ok,t18652_ok,t18653_ok,t18654_ok]
  decide +kernel
def t6788 : CertTree := (.dual 9999 [(714,p 0x1555528e614728f1c830c410d),(1429,p 0xa908405),(2857,p 0x3)] [])
theorem t6788_ok : checkTreeNode 11 72 6 [0,3,4,0,1,5,0,0,0,2] [] [] t6788 = true := by
  decide +kernel
def t6787 : CertTree := (.dual 30 [(1,p 0xaaaaaa418a1cc40c618b),(2,p 0x5555511cc50c6209),(2,p 0x2aa9e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t6787_ok : checkTreeNode 11 72 6 [0,3,4,5,1,0,0,0,0,2] [] [] t6787 = true := by
  decide +kernel
def t6786 : CertTree := (.branch false t18643 [(3,t18644),(5,t18645),(6,t18646),(7,t18647),(8,t18648)])
theorem t6786_ok : checkTreeNode 11 72 6 [5,3,4,0,1,0,0,0,0,2] [] [] t6786 = true := by
  dsimp only [t6786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18643_ok,t18644_ok,t18645_ok,t18646_ok,t18647_ok,t18648_ok]
  decide +kernel
def t6785 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f18830a410b),(2,p 0x2aaaa88e628d1483084109),(2,p 0x5553cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t6785_ok : checkTreeNode 11 72 6 [0,3,4,0,1,0,0,0,0,2] [5] [] t6785 = true := by
  decide +kernel
def t1936 : CertTree := (.advance 3 5 t6792)
theorem t1936_ok : checkTreeNode 11 72 5 [0,3,0,4,1,0,0,0,0,2] [] [] t1936 = true := by
  dsimp only [t1936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6792_ok]
  decide +kernel
def t1935 : CertTree := (.branch false t6785 [(0,t6786),(3,t6787),(5,t6788),(6,t6789),(7,t6790),(8,t6791)])
theorem t1935_ok : checkTreeNode 11 72 5 [0,3,4,0,1,0,0,0,0,2] [] [] t1935 = true := by
  dsimp only [t1935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6785_ok,t6786_ok,t6787_ok,t6788_ok,t6789_ok,t6790_ok,t6791_ok]
  decide +kernel
end Pure11L72
