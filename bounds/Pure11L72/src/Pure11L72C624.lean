import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229837 : CertTree := (.conflictDup 0 3 6 9)
theorem t229837_ok : checkTreeNode 11 72 18 [1,2,17,10,8,6,9,4,7,5] [] [] t229837 = true := by
  decide +kernel
def t229836 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229836_ok : checkTreeNode 11 72 18 [1,2,0,10,8,6,9,4,7,5] [17] [] t229836 = true := by
  decide +kernel
def t228469 : CertTree := (.branch false t229836 [(2,t229837)])
theorem t228469_ok : checkTreeNode 11 72 17 [1,2,0,10,8,6,9,4,7,5] [] [] t228469 = true := by
  dsimp only [t228469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229836_ok,t229837_ok]
  decide +kernel
def t225843 : CertTree := (.advance 7 10 t228469)
theorem t225843_ok : checkTreeNode 11 72 16 [1,2,0,10,8,6,9,4,7,5] [] [] t225843 = true := by
  dsimp only [t225843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228469_ok]
  decide +kernel
def t220377 : CertTree := (.advance 5 7 t225843)
theorem t220377_ok : checkTreeNode 11 72 15 [1,2,0,10,8,6,9,4,7,5] [] [] t220377 = true := by
  dsimp only [t220377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225843_ok]
  decide +kernel
def t220376 : CertTree := (.conflictDup 3 5 7 10)
theorem t220376_ok : checkTreeNode 11 72 15 [1,2,7,14,6,13,8,4,11,5] [] [] t220376 = true := by
  decide +kernel
def t220375 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220375_ok : checkTreeNode 11 72 15 [1,2,7,0,6,13,8,4,11,5] [14] [] t220375 = true := by
  decide +kernel
def t207798 : CertTree := (.advance 4 6 t220377)
theorem t207798_ok : checkTreeNode 11 72 14 [1,2,0,10,8,6,9,4,7,5] [] [] t207798 = true := by
  dsimp only [t207798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220377_ok]
  decide +kernel
def t207797 : CertTree := (.branch false t220375 [(3,t220376)])
theorem t207797_ok : checkTreeNode 11 72 14 [1,2,7,0,6,13,8,4,11,5] [] [] t207797 = true := by
  dsimp only [t207797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220375_ok,t220376_ok]
  decide +kernel
def t207796 : CertTree := (.conflictDup 2 4 7 10)
theorem t207796_ok : checkTreeNode 11 72 14 [1,2,7,13,6,0,8,4,11,5] [] [] t207796 = true := by
  decide +kernel
def t207795 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207795_ok : checkTreeNode 11 72 14 [1,2,7,0,6,0,8,4,11,5] [13] [] t207795 = true := by
  decide +kernel
def t207794 : CertTree := (.conflictDup 4 6 7 9)
theorem t207794_ok : checkTreeNode 11 72 14 [1,2,7,0,6,11,8,4,13,5] [] [] t207794 = true := by
  decide +kernel
def t207793 : CertTree := (.conflictDup 0 4 5 8)
theorem t207793_ok : checkTreeNode 11 72 14 [1,2,7,13,6,11,8,4,0,5] [] [] t207793 = true := by
  decide +kernel
def t207792 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207792_ok : checkTreeNode 11 72 14 [1,2,7,0,6,11,8,4,0,5] [13] [] t207792 = true := by
  decide +kernel
def t207791 : CertTree := (.conflictDup 2 4 8 10)
theorem t207791_ok : checkTreeNode 11 72 14 [1,2,7,11,6,0,8,4,13,5] [] [] t207791 = true := by
  decide +kernel
def t207790 : CertTree := (.conflictDup 0 4 5 7)
theorem t207790_ok : checkTreeNode 11 72 14 [1,2,7,11,6,13,8,4,0,5] [] [] t207790 = true := by
  decide +kernel
def t207789 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t207789_ok : checkTreeNode 11 72 14 [1,2,7,11,6,0,8,4,0,5] [13] [] t207789 = true := by
  decide +kernel
def t207788 : CertTree := (.conflictDup 2 6 6 10)
theorem t207788_ok : checkTreeNode 11 72 14 [1,2,7,12,6,8,13,4,11,5] [] [] t207788 = true := by
  decide +kernel
def t207787 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t207787_ok : checkTreeNode 11 72 14 [1,2,7,12,6,8,0,4,11,5] [13] [] t207787 = true := by
  decide +kernel
def t207786 : CertTree := (.conflictDup 3 6 6 9)
theorem t207786_ok : checkTreeNode 11 72 14 [1,2,7,13,6,8,11,4,12,5] [] [] t207786 = true := by
  decide +kernel
def t207785 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207785_ok : checkTreeNode 11 72 14 [1,2,7,0,6,8,11,4,12,5] [13] [] t207785 = true := by
  decide +kernel
def t183719 : CertTree := (.advance 6 8 t207798)
theorem t183719_ok : checkTreeNode 11 72 13 [1,2,0,10,8,6,9,4,7,5] [] [] t183719 = true := by
  dsimp only [t183719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207798_ok]
  decide +kernel
def t183718 : CertTree := (.conflictDup 6 8 8 10)
theorem t183718_ok : checkTreeNode 11 72 13 [1,2,7,0,8,6,12,4,11,5] [] [] t183718 = true := by
  decide +kernel
def t183717 : CertTree := (.conflictDup 3 5 7 10)
theorem t183717_ok : checkTreeNode 11 72 13 [1,2,7,12,8,6,0,4,11,5] [] [] t183717 = true := by
  decide +kernel
def t183716 : CertTree := (.dual 8 [(1,p 0xa90730739468a41842082102),(1,p 0x739c2108)] [])
theorem t183716_ok : checkTreeNode 11 72 13 [1,2,7,0,8,6,0,4,11,5] [12] [] t183716 = true := by
  decide +kernel
def t183715 : CertTree := (.conflictDup 5 7 8 10)
theorem t183715_ok : checkTreeNode 11 72 13 [1,2,7,0,8,6,11,4,12,5] [] [] t183715 = true := by
  decide +kernel
def t183714 : CertTree := (.conflictDup 1 4 5 8)
theorem t183714_ok : checkTreeNode 11 72 13 [1,2,7,12,8,6,11,4,0,5] [] [] t183714 = true := by
  decide +kernel
def t183713 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183713_ok : checkTreeNode 11 72 13 [1,2,7,0,8,6,11,4,0,5] [12] [] t183713 = true := by
  decide +kernel
def t183712 : CertTree := (.conflictDup 0 4 7 10)
theorem t183712_ok : checkTreeNode 11 72 13 [1,2,7,11,8,6,0,4,12,5] [] [] t183712 = true := by
  decide +kernel
def t183711 : CertTree := (.conflictDup 2 4 5 7)
theorem t183711_ok : checkTreeNode 11 72 13 [1,2,7,11,8,6,12,4,0,5] [] [] t183711 = true := by
  decide +kernel
def t183710 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t183710_ok : checkTreeNode 11 72 13 [1,2,7,11,8,6,0,4,0,5] [12] [] t183710 = true := by
  decide +kernel
def t183709 : CertTree := (.branch false t207795 [(3,t207796),(5,t207797)])
theorem t183709_ok : checkTreeNode 11 72 13 [1,2,7,0,6,0,8,4,11,5] [] [] t183709 = true := by
  dsimp only [t183709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207795_ok,t207796_ok,t207797_ok]
  decide +kernel
def t183708 : CertTree := (.branch false t207792 [(3,t207793),(8,t207794)])
theorem t183708_ok : checkTreeNode 11 72 13 [1,2,7,0,6,11,8,4,0,5] [] [] t183708 = true := by
  dsimp only [t183708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207792_ok,t207793_ok,t207794_ok]
  decide +kernel
def t183707 : CertTree := (.branch false t207789 [(5,t207790),(8,t207791)])
theorem t183707_ok : checkTreeNode 11 72 13 [1,2,7,11,6,0,8,4,0,5] [] [] t183707 = true := by
  dsimp only [t183707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207789_ok,t207790_ok,t207791_ok]
  decide +kernel
def t183706 : CertTree := (.conflictDup 6 8 8 10)
theorem t183706_ok : checkTreeNode 11 72 13 [1,2,7,0,6,8,12,4,11,5] [] [] t183706 = true := by
  decide +kernel
def t183705 : CertTree := (.branch false t207787 [(6,t207788)])
theorem t183705_ok : checkTreeNode 11 72 13 [1,2,7,12,6,8,0,4,11,5] [] [] t183705 = true := by
  dsimp only [t183705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207787_ok,t207788_ok]
  decide +kernel
def t183704 : CertTree := (.dual 10000 [(667,p 0xa90730839468a41852082902),(666,p 0x4c739839ca2c520c2904),(1334,p 0x39ce)] [])
theorem t183704_ok : checkTreeNode 11 72 13 [1,2,7,0,6,8,0,4,11,5] [12] [] t183704 = true := by
  decide +kernel
def t183703 : CertTree := (.branch false t207785 [(3,t207786)])
theorem t183703_ok : checkTreeNode 11 72 13 [1,2,7,0,6,8,11,4,12,5] [] [] t183703 = true := by
  dsimp only [t183703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207785_ok,t207786_ok]
  decide +kernel
def t183702 : CertTree := (.conflictDup 2 4 5 7)
theorem t183702_ok : checkTreeNode 11 72 13 [1,2,7,12,6,8,11,4,0,5] [] [] t183702 = true := by
  decide +kernel
def t183701 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183701_ok : checkTreeNode 11 72 13 [1,2,7,0,6,8,11,4,0,5] [12] [] t183701 = true := by
  decide +kernel
def t183700 : CertTree := (.conflictDup 3 5 8 10)
theorem t183700_ok : checkTreeNode 11 72 13 [1,2,7,11,6,8,0,4,12,5] [] [] t183700 = true := by
  decide +kernel
def t183699 : CertTree := (.conflictDup 2 5 5 8)
theorem t183699_ok : checkTreeNode 11 72 13 [1,2,7,11,6,8,12,4,0,5] [] [] t183699 = true := by
  decide +kernel
def t183698 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t183698_ok : checkTreeNode 11 72 13 [1,2,7,11,6,8,0,4,0,5] [12] [] t183698 = true := by
  decide +kernel
def t151402 : CertTree := (.advance 8 10 t183719)
theorem t151402_ok : checkTreeNode 11 72 12 [1,2,0,10,8,6,9,4,7,5] [] [] t151402 = true := by
  dsimp only [t151402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183719_ok]
  decide +kernel
def t151401 : CertTree := (.branch false t183716 [(3,t183717),(6,t183718)])
theorem t151401_ok : checkTreeNode 11 72 12 [1,2,7,0,8,6,0,4,11,5] [] [] t151401 = true := by
  dsimp only [t151401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183716_ok,t183717_ok,t183718_ok]
  decide +kernel
def t151400 : CertTree := (.branch false t183713 [(3,t183714),(8,t183715)])
theorem t151400_ok : checkTreeNode 11 72 12 [1,2,7,0,8,6,11,4,0,5] [] [] t151400 = true := by
  dsimp only [t151400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183713_ok,t183714_ok,t183715_ok]
  decide +kernel
def t151399 : CertTree := (.branch false t183710 [(6,t183711),(8,t183712)])
theorem t151399_ok : checkTreeNode 11 72 12 [1,2,7,11,8,6,0,4,0,5] [] [] t151399 = true := by
  dsimp only [t151399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183710_ok,t183711_ok,t183712_ok]
  decide +kernel
def t151398 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t151398_ok : checkTreeNode 11 72 12 [1,2,7,0,8,6,0,4,0,5] [11] [] t151398 = true := by
  decide +kernel
def t151397 : CertTree := (.advance 6 8 t183709)
theorem t151397_ok : checkTreeNode 11 72 12 [1,2,7,0,6,0,8,4,11,5] [] [] t151397 = true := by
  dsimp only [t151397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183709_ok]
  decide +kernel
def t151396 : CertTree := (.advance 6 8 t183708)
theorem t151396_ok : checkTreeNode 11 72 12 [1,2,7,0,6,11,8,4,0,5] [] [] t151396 = true := by
  dsimp only [t151396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183708_ok]
  decide +kernel
def t151395 : CertTree := (.advance 6 8 t183707)
theorem t151395_ok : checkTreeNode 11 72 12 [1,2,7,11,6,0,8,4,0,5] [] [] t151395 = true := by
  dsimp only [t151395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183707_ok]
  decide +kernel
def t151394 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t151394_ok : checkTreeNode 11 72 12 [1,2,7,0,6,0,8,4,0,5] [11] [] t151394 = true := by
  decide +kernel
def t151393 : CertTree := (.branch false t183704 [(3,t183705),(6,t183706)])
theorem t151393_ok : checkTreeNode 11 72 12 [1,2,7,0,6,8,0,4,11,5] [] [] t151393 = true := by
  dsimp only [t151393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183704_ok,t183705_ok,t183706_ok]
  decide +kernel
def t151392 : CertTree := (.branch false t183701 [(3,t183702),(8,t183703)])
theorem t151392_ok : checkTreeNode 11 72 12 [1,2,7,0,6,8,11,4,0,5] [] [] t151392 = true := by
  dsimp only [t151392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183701_ok,t183702_ok,t183703_ok]
  decide +kernel
def t151391 : CertTree := (.branch false t183698 [(6,t183699),(8,t183700)])
theorem t151391_ok : checkTreeNode 11 72 12 [1,2,7,11,6,8,0,4,0,5] [] [] t151391 = true := by
  dsimp only [t151391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183698_ok,t183699_ok,t183700_ok]
  decide +kernel
def t151390 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t151390_ok : checkTreeNode 11 72 12 [1,2,7,0,6,8,0,4,0,5] [11] [] t151390 = true := by
  decide +kernel
def t113083 : CertTree := (.advance 7 9 t151402)
theorem t113083_ok : checkTreeNode 11 72 11 [1,2,0,10,8,6,9,4,7,5] [] [] t113083 = true := by
  dsimp only [t113083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151402_ok]
  decide +kernel
def t113082 : CertTree := (.conflictDup 1 3 8 10)
theorem t113082_ok : checkTreeNode 11 72 11 [1,2,10,0,8,6,9,4,7,5] [] [] t113082 = true := by
  decide +kernel
def t113081 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t113081_ok : checkTreeNode 11 72 11 [1,2,0,0,8,6,9,4,7,5] [10] [] t113081 = true := by
  decide +kernel
def t113080 : CertTree := (.conflictDup 5 7 7 10)
theorem t113080_ok : checkTreeNode 11 72 11 [1,2,0,9,8,6,10,4,7,5] [] [] t113080 = true := by
  decide +kernel
def t113079 : CertTree := (.conflictDup 1 3 8 10)
theorem t113079_ok : checkTreeNode 11 72 11 [1,2,10,9,8,6,0,4,7,5] [] [] t113079 = true := by
  decide +kernel
def t113078 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t113078_ok : checkTreeNode 11 72 11 [1,2,0,9,8,6,0,4,7,5] [10] [] t113078 = true := by
  decide +kernel
def t113077 : CertTree := (.conflictDup 4 6 7 10)
theorem t113077_ok : checkTreeNode 11 72 11 [1,2,0,8,10,6,9,4,7,5] [] [] t113077 = true := by
  decide +kernel
def t113076 : CertTree := (.conflictDup 1 3 8 10)
theorem t113076_ok : checkTreeNode 11 72 11 [1,2,10,8,0,6,9,4,7,5] [] [] t113076 = true := by
  decide +kernel
def t113075 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113075_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,9,4,7,5] [10] [] t113075 = true := by
  decide +kernel
def t113074 : CertTree := (.conflictDup 5 7 7 10)
theorem t113074_ok : checkTreeNode 11 72 11 [1,2,0,8,9,6,10,4,7,5] [] [] t113074 = true := by
  decide +kernel
def t113073 : CertTree := (.conflictDup 1 3 8 10)
theorem t113073_ok : checkTreeNode 11 72 11 [1,2,10,8,9,6,0,4,7,5] [] [] t113073 = true := by
  decide +kernel
def t113072 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t113072_ok : checkTreeNode 11 72 11 [1,2,0,8,9,6,0,4,7,5] [10] [] t113072 = true := by
  decide +kernel
def t113071 : CertTree := (.conflictDup 5 7 7 9)
theorem t113071_ok : checkTreeNode 11 72 11 [1,2,0,9,7,6,8,4,10,5] [] [] t113071 = true := by
  decide +kernel
def t113070 : CertTree := (.conflictDup 1 3 6 8)
theorem t113070_ok : checkTreeNode 11 72 11 [1,2,10,9,7,6,8,4,0,5] [] [] t113070 = true := by
  decide +kernel
def t113069 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113069_ok : checkTreeNode 11 72 11 [1,2,0,9,7,6,8,4,0,5] [10] [] t113069 = true := by
  decide +kernel
def t113068 : CertTree := (.conflictDup 3 6 6 9)
theorem t113068_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,10,4,8,5] [] [] t113068 = true := by
  decide +kernel
def t113067 : CertTree := (.conflictDup 0 3 8 10)
theorem t113067_ok : checkTreeNode 11 72 11 [1,2,10,7,9,6,0,4,8,5] [] [] t113067 = true := by
  decide +kernel
def t113066 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t113066_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,0,4,8,5] [10] [] t113066 = true := by
  decide +kernel
def t113065 : CertTree := (.conflictDup 4 6 8 10)
theorem t113065_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,8,4,10,5] [] [] t113065 = true := by
  decide +kernel
def t113064 : CertTree := (.conflictDup 1 3 6 8)
theorem t113064_ok : checkTreeNode 11 72 11 [1,2,10,7,9,6,8,4,0,5] [] [] t113064 = true := by
  decide +kernel
def t113063 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113063_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,8,4,0,5] [10] [] t113063 = true := by
  decide +kernel
def t113062 : CertTree := (.branch false t151398 [(3,t151399),(6,t151400),(8,t151401)])
theorem t113062_ok : checkTreeNode 11 72 11 [1,2,7,0,8,6,0,4,0,5] [] [] t113062 = true := by
  dsimp only [t113062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151398_ok,t151399_ok,t151400_ok,t151401_ok]
  decide +kernel
def t113061 : CertTree := (.conflictDup 3 5 7 10)
theorem t113061_ok : checkTreeNode 11 72 11 [1,2,0,10,6,8,9,4,7,5] [] [] t113061 = true := by
  decide +kernel
def t113060 : CertTree := (.conflictDup 1 3 8 10)
theorem t113060_ok : checkTreeNode 11 72 11 [1,2,10,0,6,8,9,4,7,5] [] [] t113060 = true := by
  decide +kernel
def t113059 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t113059_ok : checkTreeNode 11 72 11 [1,2,0,0,6,8,9,4,7,5] [10] [] t113059 = true := by
  decide +kernel
def t113058 : CertTree := (.conflictDup 4 6 6 8)
theorem t113058_ok : checkTreeNode 11 72 11 [1,2,0,9,6,8,10,4,7,5] [] [] t113058 = true := by
  decide +kernel
def t113057 : CertTree := (.conflictDup 1 3 8 10)
theorem t113057_ok : checkTreeNode 11 72 11 [1,2,10,9,6,8,0,4,7,5] [] [] t113057 = true := by
  decide +kernel
def t113056 : CertTree := (.dual 2 [(2,p 0x739c18c6)] [])
theorem t113056_ok : checkTreeNode 11 72 11 [1,2,0,9,6,8,0,4,7,5] [10] [] t113056 = true := by
  decide +kernel
def t113055 : CertTree := (.conflictDup 4 6 7 10)
theorem t113055_ok : checkTreeNode 11 72 11 [1,2,0,8,6,10,9,4,7,5] [] [] t113055 = true := by
  decide +kernel
def t113054 : CertTree := (.conflictDup 1 3 8 10)
theorem t113054_ok : checkTreeNode 11 72 11 [1,2,10,8,6,0,9,4,7,5] [] [] t113054 = true := by
  decide +kernel
def t113053 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t113053_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,9,4,7,5] [10] [] t113053 = true := by
  decide +kernel
def t113052 : CertTree := (.conflictDup 3 5 6 8)
theorem t113052_ok : checkTreeNode 11 72 11 [1,2,0,8,6,9,10,4,7,5] [] [] t113052 = true := by
  decide +kernel
def t113051 : CertTree := (.conflictDup 1 3 8 10)
theorem t113051_ok : checkTreeNode 11 72 11 [1,2,10,8,6,9,0,4,7,5] [] [] t113051 = true := by
  decide +kernel
def t113050 : CertTree := (.dual 2 [(2,p 0x739c18c6)] [])
theorem t113050_ok : checkTreeNode 11 72 11 [1,2,0,8,6,9,0,4,7,5] [10] [] t113050 = true := by
  decide +kernel
def t113049 : CertTree := (.conflictDup 3 5 5 7)
theorem t113049_ok : checkTreeNode 11 72 11 [1,2,0,10,6,9,7,4,8,5] [] [] t113049 = true := by
  decide +kernel
def t113048 : CertTree := (.conflictDup 0 3 8 10)
theorem t113048_ok : checkTreeNode 11 72 11 [1,2,10,0,6,9,7,4,8,5] [] [] t113048 = true := by
  decide +kernel
def t113047 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t113047_ok : checkTreeNode 11 72 11 [1,2,0,0,6,9,7,4,8,5] [10] [] t113047 = true := by
  decide +kernel
def t113046 : CertTree := (.conflictDup 5 7 7 10)
theorem t113046_ok : checkTreeNode 11 72 11 [1,2,0,9,6,10,7,4,8,5] [] [] t113046 = true := by
  decide +kernel
def t113045 : CertTree := (.conflictDup 0 3 8 10)
theorem t113045_ok : checkTreeNode 11 72 11 [1,2,10,9,6,0,7,4,8,5] [] [] t113045 = true := by
  decide +kernel
def t113044 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t113044_ok : checkTreeNode 11 72 11 [1,2,0,9,6,0,7,4,8,5] [10] [] t113044 = true := by
  decide +kernel
def t113043 : CertTree := (.conflictDup 4 6 8 10)
theorem t113043_ok : checkTreeNode 11 72 11 [1,2,0,8,6,9,7,4,10,5] [] [] t113043 = true := by
  decide +kernel
def t113042 : CertTree := (.conflictDup 1 4 5 8)
theorem t113042_ok : checkTreeNode 11 72 11 [1,2,10,8,6,9,7,4,0,5] [] [] t113042 = true := by
  decide +kernel
def t113041 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113041_ok : checkTreeNode 11 72 11 [1,2,0,8,6,9,7,4,0,5] [10] [] t113041 = true := by
  decide +kernel
def t113040 : CertTree := (.conflictDup 4 6 8 10)
theorem t113040_ok : checkTreeNode 11 72 11 [1,2,0,7,6,9,8,4,10,5] [] [] t113040 = true := by
  decide +kernel
def t113039 : CertTree := (.conflictDup 1 3 6 8)
theorem t113039_ok : checkTreeNode 11 72 11 [1,2,10,7,6,9,8,4,0,5] [] [] t113039 = true := by
  decide +kernel
def t113038 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113038_ok : checkTreeNode 11 72 11 [1,2,0,7,6,9,8,4,0,5] [10] [] t113038 = true := by
  decide +kernel
def t113037 : CertTree := (.branch false t151394 [(3,t151395),(5,t151396),(8,t151397)])
theorem t113037_ok : checkTreeNode 11 72 11 [1,2,7,0,6,0,8,4,0,5] [] [] t113037 = true := by
  dsimp only [t113037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151394_ok,t151395_ok,t151396_ok,t151397_ok]
  decide +kernel
def t113036 : CertTree := (.branch false t151390 [(3,t151391),(6,t151392),(8,t151393)])
theorem t113036_ok : checkTreeNode 11 72 11 [1,2,7,0,6,8,0,4,0,5] [] [] t113036 = true := by
  dsimp only [t113036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151390_ok,t151391_ok,t151392_ok,t151393_ok]
  decide +kernel
def t73974 : CertTree := (.branch false t113081 [(2,t113082),(3,t113083)])
theorem t73974_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,9,4,7,5] [] [] t73974 = true := by
  dsimp only [t73974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113081_ok,t113082_ok,t113083_ok]
  decide +kernel
def t73973 : CertTree := (.branch false t113078 [(2,t113079),(6,t113080)])
theorem t73973_ok : checkTreeNode 11 72 10 [1,2,0,9,8,6,0,4,7,5] [] [] t73973 = true := by
  dsimp only [t73973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113078_ok,t113079_ok,t113080_ok]
  decide +kernel
def t73972 : CertTree := (.conflictDup 0 3 8 10)
theorem t73972_ok : checkTreeNode 11 72 10 [1,2,9,0,8,6,0,4,7,5] [] [] t73972 = true := by
  decide +kernel
def t73971 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t73971_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,0,4,7,5] [9] [] t73971 = true := by
  decide +kernel
def t73970 : CertTree := (.branch false t113075 [(2,t113076),(4,t113077)])
theorem t73970_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,9,4,7,5] [] [] t73970 = true := by
  dsimp only [t73970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113075_ok,t113076_ok,t113077_ok]
  decide +kernel
def t73969 : CertTree := (.branch false t113072 [(2,t113073),(6,t113074)])
theorem t73969_ok : checkTreeNode 11 72 10 [1,2,0,8,9,6,0,4,7,5] [] [] t73969 = true := by
  dsimp only [t73969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113072_ok,t113073_ok,t113074_ok]
  decide +kernel
def t73968 : CertTree := (.conflictDup 0 3 8 10)
theorem t73968_ok : checkTreeNode 11 72 10 [1,2,9,8,0,6,0,4,7,5] [] [] t73968 = true := by
  decide +kernel
def t73967 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t73967_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,0,4,7,5] [9] [] t73967 = true := by
  decide +kernel
def t73966 : CertTree := (.conflictDup 4 6 8 10)
theorem t73966_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,7,4,9,5] [] [] t73966 = true := by
  decide +kernel
def t73965 : CertTree := (.conflictDup 3 5 5 8)
theorem t73965_ok : checkTreeNode 11 72 10 [1,2,0,9,8,6,7,4,0,5] [] [] t73965 = true := by
  decide +kernel
def t73964 : CertTree := (.conflictDup 1 3 6 8)
theorem t73964_ok : checkTreeNode 11 72 10 [1,2,9,0,8,6,7,4,0,5] [] [] t73964 = true := by
  decide +kernel
def t73963 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73963_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,7,4,0,5] [9] [] t73963 = true := by
  decide +kernel
def t73962 : CertTree := (.conflictDup 5 7 7 9)
theorem t73962_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,7,4,9,5] [] [] t73962 = true := by
  decide +kernel
def t73961 : CertTree := (.conflictDup 3 5 5 8)
theorem t73961_ok : checkTreeNode 11 72 10 [1,2,0,8,9,6,7,4,0,5] [] [] t73961 = true := by
  decide +kernel
def t73960 : CertTree := (.conflictDup 1 3 6 8)
theorem t73960_ok : checkTreeNode 11 72 10 [1,2,9,8,0,6,7,4,0,5] [] [] t73960 = true := by
  decide +kernel
def t73959 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73959_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,7,4,0,5] [9] [] t73959 = true := by
  decide +kernel
def t73958 : CertTree := (.conflictDup 5 7 8 10)
theorem t73958_ok : checkTreeNode 11 72 10 [1,2,0,0,7,6,8,4,9,5] [] [] t73958 = true := by
  decide +kernel
def t73957 : CertTree := (.branch false t113069 [(2,t113070),(8,t113071)])
theorem t73957_ok : checkTreeNode 11 72 10 [1,2,0,9,7,6,8,4,0,5] [] [] t73957 = true := by
  dsimp only [t73957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113069_ok,t113070_ok,t113071_ok]
  decide +kernel
def t73956 : CertTree := (.conflictDup 0 3 6 8)
theorem t73956_ok : checkTreeNode 11 72 10 [1,2,9,0,7,6,8,4,0,5] [] [] t73956 = true := by
  decide +kernel
def t73955 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73955_ok : checkTreeNode 11 72 10 [1,2,0,0,7,6,8,4,0,5] [9] [] t73955 = true := by
  decide +kernel
def t73954 : CertTree := (.conflictDup 4 6 7 9)
theorem t73954_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,0,4,9,5] [] [] t73954 = true := by
  decide +kernel
def t73953 : CertTree := (.conflictDup 4 6 6 8)
theorem t73953_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,9,4,0,5] [] [] t73953 = true := by
  decide +kernel
def t73952 : CertTree := (.dual 8 [(2,p 0x1529282241cc)] [])
theorem t73952_ok : checkTreeNode 11 72 10 [1,2,9,8,7,6,0,4,0,5] [] [] t73952 = true := by
  decide +kernel
def t73951 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t73951_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,0,4,0,5] [9] [] t73951 = true := by
  decide +kernel
def t73950 : CertTree := (.conflictDup 4 6 7 9)
theorem t73950_ok : checkTreeNode 11 72 10 [1,2,8,0,7,6,0,4,9,5] [] [] t73950 = true := by
  decide +kernel
def t73949 : CertTree := (.conflictDup 4 6 6 8)
theorem t73949_ok : checkTreeNode 11 72 10 [1,2,8,0,7,6,9,4,0,5] [] [] t73949 = true := by
  decide +kernel
def t73948 : CertTree := (.dual 8 [(2,p 0x1529282241cc)] [])
theorem t73948_ok : checkTreeNode 11 72 10 [1,2,8,9,7,6,0,4,0,5] [] [] t73948 = true := by
  decide +kernel
def t73947 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t73947_ok : checkTreeNode 11 72 10 [1,2,8,0,7,6,0,4,0,5] [9] [] t73947 = true := by
  decide +kernel
def t73946 : CertTree := (.conflictDup 6 8 8 10)
theorem t73946_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,9,4,8,5] [] [] t73946 = true := by
  decide +kernel
def t73945 : CertTree := (.branch false t113066 [(2,t113067),(6,t113068)])
theorem t73945_ok : checkTreeNode 11 72 10 [1,2,0,7,9,6,0,4,8,5] [] [] t73945 = true := by
  dsimp only [t73945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113066_ok,t113067_ok,t113068_ok]
  decide +kernel
def t73944 : CertTree := (.conflictDup 0 3 7 9)
theorem t73944_ok : checkTreeNode 11 72 10 [1,2,9,7,0,6,0,4,8,5] [] [] t73944 = true := by
  decide +kernel
def t73943 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t73943_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,0,4,8,5] [9] [] t73943 = true := by
  decide +kernel
def t73942 : CertTree := (.conflictDup 5 7 8 10)
theorem t73942_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,8,4,9,5] [] [] t73942 = true := by
  decide +kernel
def t73941 : CertTree := (.branch false t113063 [(2,t113064),(8,t113065)])
theorem t73941_ok : checkTreeNode 11 72 10 [1,2,0,7,9,6,8,4,0,5] [] [] t73941 = true := by
  dsimp only [t73941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113063_ok,t113064_ok,t113065_ok]
  decide +kernel
def t73940 : CertTree := (.conflictDup 0 3 6 8)
theorem t73940_ok : checkTreeNode 11 72 10 [1,2,9,7,0,6,8,4,0,5] [] [] t73940 = true := by
  decide +kernel
def t73939 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73939_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,8,4,0,5] [9] [] t73939 = true := by
  decide +kernel
def t73938 : CertTree := (.conflictDup 4 6 8 10)
theorem t73938_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,0,4,9,5] [] [] t73938 = true := by
  decide +kernel
def t73937 : CertTree := (.conflictDup 3 5 5 7)
theorem t73937_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,9,4,0,5] [] [] t73937 = true := by
  decide +kernel
def t73936 : CertTree := (.dual 8 [(2,p 0x1529282241cc)] [])
theorem t73936_ok : checkTreeNode 11 72 10 [1,2,9,7,8,6,0,4,0,5] [] [] t73936 = true := by
  decide +kernel
def t73935 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t73935_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,0,4,0,5] [9] [] t73935 = true := by
  decide +kernel
def t73934 : CertTree := (.advance 0 3 t113062)
theorem t73934_ok : checkTreeNode 11 72 10 [1,2,7,0,8,6,0,4,0,5] [] [] t73934 = true := by
  dsimp only [t73934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113062_ok]
  decide +kernel
def t73933 : CertTree := (.branch false t113059 [(2,t113060),(3,t113061)])
theorem t73933_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,9,4,7,5] [] [] t73933 = true := by
  dsimp only [t73933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113059_ok,t113060_ok,t113061_ok]
  decide +kernel
def t73932 : CertTree := (.branch false t113056 [(2,t113057),(6,t113058)])
theorem t73932_ok : checkTreeNode 11 72 10 [1,2,0,9,6,8,0,4,7,5] [] [] t73932 = true := by
  dsimp only [t73932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113056_ok,t113057_ok,t113058_ok]
  decide +kernel
def t73931 : CertTree := (.conflictDup 0 3 8 10)
theorem t73931_ok : checkTreeNode 11 72 10 [1,2,9,0,6,8,0,4,7,5] [] [] t73931 = true := by
  decide +kernel
def t73930 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t73930_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,0,4,7,5] [9] [] t73930 = true := by
  decide +kernel
def t73929 : CertTree := (.branch false t113053 [(2,t113054),(5,t113055)])
theorem t73929_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,9,4,7,5] [] [] t73929 = true := by
  dsimp only [t73929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113053_ok,t113054_ok,t113055_ok]
  decide +kernel
def t73928 : CertTree := (.branch false t113050 [(2,t113051),(6,t113052)])
theorem t73928_ok : checkTreeNode 11 72 10 [1,2,0,8,6,9,0,4,7,5] [] [] t73928 = true := by
  dsimp only [t73928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113050_ok,t113051_ok,t113052_ok]
  decide +kernel
def t73927 : CertTree := (.conflictDup 0 3 8 10)
theorem t73927_ok : checkTreeNode 11 72 10 [1,2,9,8,6,0,0,4,7,5] [] [] t73927 = true := by
  decide +kernel
def t73926 : CertTree := (.dual 10000 [(455,p 0x154c6314318824418820c2),(227,p 0x13446314318824418820c2),(454,p 0x13446314318824418818c2),(1591,p 0x44d18c50e18c4),(228,p 0x3cd18c50e18c4),(227,p 0x318c)] [])
theorem t73926_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,0,4,7,5] [9] [] t73926 = true := by
  decide +kernel
def t73925 : CertTree := (.branch false t113047 [(2,t113048),(3,t113049)])
theorem t73925_ok : checkTreeNode 11 72 10 [1,2,0,0,6,9,7,4,8,5] [] [] t73925 = true := by
  dsimp only [t73925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113047_ok,t113048_ok,t113049_ok]
  decide +kernel
def t73924 : CertTree := (.branch false t113044 [(2,t113045),(5,t113046)])
theorem t73924_ok : checkTreeNode 11 72 10 [1,2,0,9,6,0,7,4,8,5] [] [] t73924 = true := by
  dsimp only [t73924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113044_ok,t113045_ok,t113046_ok]
  decide +kernel
def t73923 : CertTree := (.conflictDup 0 3 7 9)
theorem t73923_ok : checkTreeNode 11 72 10 [1,2,9,0,6,0,7,4,8,5] [] [] t73923 = true := by
  decide +kernel
def t73922 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73922_ok : checkTreeNode 11 72 10 [1,2,0,0,6,0,7,4,8,5] [9] [] t73922 = true := by
  decide +kernel
def t73921 : CertTree := (.conflictDup 4 6 8 10)
theorem t73921_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,7,4,9,5] [] [] t73921 = true := by
  decide +kernel
def t73920 : CertTree := (.conflictDup 3 5 5 7)
theorem t73920_ok : checkTreeNode 11 72 10 [1,2,0,9,6,8,7,4,0,5] [] [] t73920 = true := by
  decide +kernel
def t73919 : CertTree := (.conflictDup 1 3 6 8)
theorem t73919_ok : checkTreeNode 11 72 10 [1,2,9,0,6,8,7,4,0,5] [] [] t73919 = true := by
  decide +kernel
def t73918 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73918_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,7,4,0,5] [9] [] t73918 = true := by
  decide +kernel
def t73917 : CertTree := (.conflictDup 3 5 8 10)
theorem t73917_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,7,4,9,5] [] [] t73917 = true := by
  decide +kernel
def t73916 : CertTree := (.branch false t113041 [(2,t113042),(8,t113043)])
theorem t73916_ok : checkTreeNode 11 72 10 [1,2,0,8,6,9,7,4,0,5] [] [] t73916 = true := by
  dsimp only [t73916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113041_ok,t113042_ok,t113043_ok]
  decide +kernel
def t73915 : CertTree := (.conflictDup 1 3 6 8)
theorem t73915_ok : checkTreeNode 11 72 10 [1,2,9,8,6,0,7,4,0,5] [] [] t73915 = true := by
  decide +kernel
def t73914 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73914_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,7,4,0,5] [9] [] t73914 = true := by
  decide +kernel
def t73913 : CertTree := (.conflictDup 4 6 7 9)
theorem t73913_ok : checkTreeNode 11 72 10 [1,2,0,0,6,7,8,4,9,5] [] [] t73913 = true := by
  decide +kernel
def t73912 : CertTree := (.conflictDup 3 5 5 7)
theorem t73912_ok : checkTreeNode 11 72 10 [1,2,0,9,6,7,8,4,0,5] [] [] t73912 = true := by
  decide +kernel
def t73911 : CertTree := (.conflictDup 0 3 6 8)
theorem t73911_ok : checkTreeNode 11 72 10 [1,2,9,0,6,7,8,4,0,5] [] [] t73911 = true := by
  decide +kernel
def t73910 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73910_ok : checkTreeNode 11 72 10 [1,2,0,0,6,7,8,4,0,5] [9] [] t73910 = true := by
  decide +kernel
def t73909 : CertTree := (.conflictDup 3 5 8 10)
theorem t73909_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,0,4,9,5] [] [] t73909 = true := by
  decide +kernel
def t73908 : CertTree := (.conflictDup 4 6 6 8)
theorem t73908_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,9,4,0,5] [] [] t73908 = true := by
  decide +kernel
def t73907 : CertTree := (.dual 8 [(2,p 0x1529282241cc)] [])
theorem t73907_ok : checkTreeNode 11 72 10 [1,2,9,8,6,7,0,4,0,5] [] [] t73907 = true := by
  decide +kernel
def t73906 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t73906_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,0,4,0,5] [9] [] t73906 = true := by
  decide +kernel
def t73905 : CertTree := (.conflictDup 4 6 7 9)
theorem t73905_ok : checkTreeNode 11 72 10 [1,2,8,0,6,7,0,4,9,5] [] [] t73905 = true := by
  decide +kernel
def t73904 : CertTree := (.conflictDup 4 6 6 8)
theorem t73904_ok : checkTreeNode 11 72 10 [1,2,8,0,6,7,9,4,0,5] [] [] t73904 = true := by
  decide +kernel
def t73903 : CertTree := (.dual 8 [(2,p 0x1529282241cc)] [])
theorem t73903_ok : checkTreeNode 11 72 10 [1,2,8,9,6,7,0,4,0,5] [] [] t73903 = true := by
  decide +kernel
def t73902 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t73902_ok : checkTreeNode 11 72 10 [1,2,8,0,6,7,0,4,0,5] [9] [] t73902 = true := by
  decide +kernel
def t73901 : CertTree := (.conflictDup 3 5 7 9)
theorem t73901_ok : checkTreeNode 11 72 10 [1,2,0,7,6,0,8,4,9,5] [] [] t73901 = true := by
  decide +kernel
def t73900 : CertTree := (.branch false t113038 [(2,t113039),(8,t113040)])
theorem t73900_ok : checkTreeNode 11 72 10 [1,2,0,7,6,9,8,4,0,5] [] [] t73900 = true := by
  dsimp only [t73900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113038_ok,t113039_ok,t113040_ok]
  decide +kernel
def t73899 : CertTree := (.conflictDup 0 3 6 8)
theorem t73899_ok : checkTreeNode 11 72 10 [1,2,9,7,6,0,8,4,0,5] [] [] t73899 = true := by
  decide +kernel
def t73898 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73898_ok : checkTreeNode 11 72 10 [1,2,0,7,6,0,8,4,0,5] [9] [] t73898 = true := by
  decide +kernel
def t73897 : CertTree := (.conflictDup 4 6 8 10)
theorem t73897_ok : checkTreeNode 11 72 10 [1,2,0,7,6,8,0,4,9,5] [] [] t73897 = true := by
  decide +kernel
def t73896 : CertTree := (.conflictDup 3 5 6 8)
theorem t73896_ok : checkTreeNode 11 72 10 [1,2,0,7,6,8,9,4,0,5] [] [] t73896 = true := by
  decide +kernel
def t73895 : CertTree := (.dual 8 [(2,p 0x1529282241cc)] [])
theorem t73895_ok : checkTreeNode 11 72 10 [1,2,9,7,6,8,0,4,0,5] [] [] t73895 = true := by
  decide +kernel
def t73894 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t73894_ok : checkTreeNode 11 72 10 [1,2,0,7,6,8,0,4,0,5] [9] [] t73894 = true := by
  decide +kernel
def t73893 : CertTree := (.advance 0 3 t113037)
theorem t73893_ok : checkTreeNode 11 72 10 [1,2,7,0,6,0,8,4,0,5] [] [] t73893 = true := by
  dsimp only [t73893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113037_ok]
  decide +kernel
def t73892 : CertTree := (.advance 0 3 t113036)
theorem t73892_ok : checkTreeNode 11 72 10 [1,2,7,0,6,8,0,4,0,5] [] [] t73892 = true := by
  dsimp only [t73892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113036_ok]
  decide +kernel
def t41453 : CertTree := (.conflictDup 6 8 8 10)
theorem t41453_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,8,4,7,5] [] [] t41453 = true := by
  decide +kernel
def t41452 : CertTree := (.branch false t73971 [(2,t73972),(3,t73973),(6,t73974)])
theorem t41452_ok : checkTreeNode 11 72 9 [1,2,0,0,8,6,0,4,7,5] [] [] t41452 = true := by
  dsimp only [t41452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73971_ok,t73972_ok,t73973_ok,t73974_ok]
  decide +kernel
def t41451 : CertTree := (.branch false t73967 [(2,t73968),(4,t73969),(6,t73970)])
theorem t41451_ok : checkTreeNode 11 72 9 [1,2,0,8,0,6,0,4,7,5] [] [] t41451 = true := by
  dsimp only [t41451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73967_ok,t73968_ok,t73969_ok,t73970_ok]
  decide +kernel
def t41450 : CertTree := (.conflictDup 0 3 7 9)
theorem t41450_ok : checkTreeNode 11 72 9 [1,2,8,0,0,6,0,4,7,5] [] [] t41450 = true := by
  decide +kernel
def t41449 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t41449_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,0,4,7,5] [8] [] t41449 = true := by
  decide +kernel
def t41448 : CertTree := (.conflictDup 5 7 8 10)
theorem t41448_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,7,4,8,5] [] [] t41448 = true := by
  decide +kernel
def t41447 : CertTree := (.branch false t73963 [(2,t73964),(3,t73965),(8,t73966)])
theorem t41447_ok : checkTreeNode 11 72 9 [1,2,0,0,8,6,7,4,0,5] [] [] t41447 = true := by
  dsimp only [t41447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73963_ok,t73964_ok,t73965_ok,t73966_ok]
  decide +kernel
def t41446 : CertTree := (.branch false t73959 [(2,t73960),(4,t73961),(8,t73962)])
theorem t41446_ok : checkTreeNode 11 72 9 [1,2,0,8,0,6,7,4,0,5] [] [] t41446 = true := by
  dsimp only [t41446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73959_ok,t73960_ok,t73961_ok,t73962_ok]
  decide +kernel
def t41445 : CertTree := (.conflictDup 0 3 6 8)
theorem t41445_ok : checkTreeNode 11 72 9 [1,2,8,0,0,6,7,4,0,5] [] [] t41445 = true := by
  decide +kernel
def t41444 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t41444_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,7,4,0,5] [8] [] t41444 = true := by
  decide +kernel
def t41443 : CertTree := (.conflictDup 4 6 8 10)
theorem t41443_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,0,4,8,5] [] [] t41443 = true := by
  decide +kernel
def t41442 : CertTree := (.branch false t73955 [(2,t73956),(3,t73957),(8,t73958)])
theorem t41442_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,8,4,0,5] [] [] t41442 = true := by
  dsimp only [t41442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73955_ok,t73956_ok,t73957_ok,t73958_ok]
  decide +kernel
def t41441 : CertTree := (.branch false t73951 [(2,t73952),(6,t73953),(8,t73954)])
theorem t41441_ok : checkTreeNode 11 72 9 [1,2,0,8,7,6,0,4,0,5] [] [] t41441 = true := by
  dsimp only [t41441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73951_ok,t73952_ok,t73953_ok,t73954_ok]
  decide +kernel
def t41440 : CertTree := (.branch false t73947 [(3,t73948),(6,t73949),(8,t73950)])
theorem t41440_ok : checkTreeNode 11 72 9 [1,2,8,0,7,6,0,4,0,5] [] [] t41440 = true := by
  dsimp only [t41440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73947_ok,t73948_ok,t73949_ok,t73950_ok]
  decide +kernel
def t41439 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t41439_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,0,4,0,5] [8] [] t41439 = true := by
  decide +kernel
def t41438 : CertTree := (.branch false t73943 [(2,t73944),(4,t73945),(6,t73946)])
theorem t41438_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,0,4,8,5] [] [] t41438 = true := by
  dsimp only [t41438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73943_ok,t73944_ok,t73945_ok,t73946_ok]
  decide +kernel
def t41437 : CertTree := (.branch false t73939 [(2,t73940),(4,t73941),(8,t73942)])
theorem t41437_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,8,4,0,5] [] [] t41437 = true := by
  dsimp only [t41437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73939_ok,t73940_ok,t73941_ok,t73942_ok]
  decide +kernel
def t41436 : CertTree := (.branch false t73935 [(2,t73936),(6,t73937),(8,t73938)])
theorem t41436_ok : checkTreeNode 11 72 9 [1,2,0,7,8,6,0,4,0,5] [] [] t41436 = true := by
  dsimp only [t41436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73935_ok,t73936_ok,t73937_ok,t73938_ok]
  decide +kernel
def t41435 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t41435_ok : checkTreeNode 11 72 9 [1,2,8,7,0,6,0,4,0,5] [] [] t41435 = true := by
  decide +kernel
def t41434 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t41434_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,0,4,0,5] [8] [] t41434 = true := by
  decide +kernel
def t41433 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t41433_ok : checkTreeNode 11 72 9 [1,2,7,0,0,6,0,4,8,5] [] [] t41433 = true := by
  decide +kernel
def t41432 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t41432_ok : checkTreeNode 11 72 9 [1,2,7,0,0,6,8,4,0,5] [] [] t41432 = true := by
  decide +kernel
def t41431 : CertTree := (.advance 1 3 t73934)
theorem t41431_ok : checkTreeNode 11 72 9 [1,2,7,0,8,6,0,4,0,5] [] [] t41431 = true := by
  dsimp only [t41431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73934_ok]
  decide +kernel
def t41430 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t41430_ok : checkTreeNode 11 72 9 [1,2,7,8,0,6,0,4,0,5] [] [] t41430 = true := by
  decide +kernel
def t41429 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t41429_ok : checkTreeNode 11 72 9 [1,2,7,0,0,6,0,4,0,5] [8] [] t41429 = true := by
  decide +kernel
def t41428 : CertTree := (.conflictDup 6 8 8 10)
theorem t41428_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,8,4,7,5] [] [] t41428 = true := by
  decide +kernel
def t41427 : CertTree := (.branch false t73930 [(2,t73931),(3,t73932),(6,t73933)])
theorem t41427_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,0,4,7,5] [] [] t41427 = true := by
  dsimp only [t41427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73930_ok,t73931_ok,t73932_ok,t73933_ok]
  decide +kernel
def t41426 : CertTree := (.branch false t73926 [(2,t73927),(5,t73928),(6,t73929)])
theorem t41426_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,0,4,7,5] [] [] t41426 = true := by
  dsimp only [t41426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73926_ok,t73927_ok,t73928_ok,t73929_ok]
  decide +kernel
def t41425 : CertTree := (.conflictDup 0 3 7 9)
theorem t41425_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,0,4,7,5] [] [] t41425 = true := by
  decide +kernel
def t41424 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t41424_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,0,4,7,5] [8] [] t41424 = true := by
  decide +kernel
def t41423 : CertTree := (.branch false t73922 [(2,t73923),(3,t73924),(5,t73925)])
theorem t41423_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,7,4,8,5] [] [] t41423 = true := by
  dsimp only [t41423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73922_ok,t73923_ok,t73924_ok,t73925_ok]
  decide +kernel
def t41422 : CertTree := (.branch false t73918 [(2,t73919),(3,t73920),(8,t73921)])
theorem t41422_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,7,4,0,5] [] [] t41422 = true := by
  dsimp only [t41422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73918_ok,t73919_ok,t73920_ok,t73921_ok]
  decide +kernel
def t41421 : CertTree := (.branch false t73914 [(2,t73915),(5,t73916),(8,t73917)])
theorem t41421_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,7,4,0,5] [] [] t41421 = true := by
  dsimp only [t41421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73914_ok,t73915_ok,t73916_ok,t73917_ok]
  decide +kernel
def t41420 : CertTree := (.conflictDup 0 3 6 8)
theorem t41420_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,7,4,0,5] [] [] t41420 = true := by
  decide +kernel
def t41419 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t41419_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,7,4,0,5] [8] [] t41419 = true := by
  decide +kernel
def t41418 : CertTree := (.conflictDup 4 6 8 10)
theorem t41418_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,0,4,8,5] [] [] t41418 = true := by
  decide +kernel
def t41417 : CertTree := (.branch false t73910 [(2,t73911),(3,t73912),(8,t73913)])
theorem t41417_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,8,4,0,5] [] [] t41417 = true := by
  dsimp only [t41417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73910_ok,t73911_ok,t73912_ok,t73913_ok]
  decide +kernel
def t41416 : CertTree := (.branch false t73906 [(2,t73907),(6,t73908),(8,t73909)])
theorem t41416_ok : checkTreeNode 11 72 9 [1,2,0,8,6,7,0,4,0,5] [] [] t41416 = true := by
  dsimp only [t41416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73906_ok,t73907_ok,t73908_ok,t73909_ok]
  decide +kernel
def t41415 : CertTree := (.branch false t73902 [(3,t73903),(6,t73904),(8,t73905)])
theorem t41415_ok : checkTreeNode 11 72 9 [1,2,8,0,6,7,0,4,0,5] [] [] t41415 = true := by
  dsimp only [t41415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73902_ok,t73903_ok,t73904_ok,t73905_ok]
  decide +kernel
def t41414 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t41414_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,0,4,0,5] [8] [] t41414 = true := by
  decide +kernel
def t41413 : CertTree := (.conflictDup 3 5 8 10)
theorem t41413_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,0,4,8,5] [] [] t41413 = true := by
  decide +kernel
def t41412 : CertTree := (.branch false t73898 [(2,t73899),(5,t73900),(8,t73901)])
theorem t41412_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,8,4,0,5] [] [] t41412 = true := by
  dsimp only [t41412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73898_ok,t73899_ok,t73900_ok,t73901_ok]
  decide +kernel
def t41411 : CertTree := (.branch false t73894 [(2,t73895),(6,t73896),(8,t73897)])
theorem t41411_ok : checkTreeNode 11 72 9 [1,2,0,7,6,8,0,4,0,5] [] [] t41411 = true := by
  dsimp only [t41411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73894_ok,t73895_ok,t73896_ok,t73897_ok]
  decide +kernel
def t41410 : CertTree := (.dual 10001 [(667,p 0x1529282a89062873103186),(333,p 0x1529282a78e62863103186),(1000,p 0x54a4a089a318a)] [])
theorem t41410_ok : checkTreeNode 11 72 9 [1,2,8,7,6,0,0,4,0,5] [] [] t41410 = true := by
  decide +kernel
def t41409 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t41409_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,0,4,0,5] [8] [] t41409 = true := by
  decide +kernel
def t41408 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t41408_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,0,4,8,5] [] [] t41408 = true := by
  decide +kernel
def t41407 : CertTree := (.advance 1 3 t73893)
theorem t41407_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,8,4,0,5] [] [] t41407 = true := by
  dsimp only [t41407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73893_ok]
  decide +kernel
def t41406 : CertTree := (.advance 1 3 t73892)
theorem t41406_ok : checkTreeNode 11 72 9 [1,2,7,0,6,8,0,4,0,5] [] [] t41406 = true := by
  dsimp only [t41406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73892_ok]
  decide +kernel
def t41405 : CertTree := (.dual 10001 [(667,p 0x1529282a89062873103186),(333,p 0x1529282a78e62863103186),(1000,p 0x54a4a089a318a)] [])
theorem t41405_ok : checkTreeNode 11 72 9 [1,2,7,8,6,0,0,4,0,5] [] [] t41405 = true := by
  decide +kernel
def t41404 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t41404_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,0,4,0,5] [8] [] t41404 = true := by
  decide +kernel
def t19853 : CertTree := (.branch false t41449 [(2,t41450),(3,t41451),(4,t41452),(6,t41453)])
theorem t19853_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,0,4,7,5] [] [] t19853 = true := by
  dsimp only [t19853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41449_ok,t41450_ok,t41451_ok,t41452_ok,t41453_ok]
  decide +kernel
def t19852 : CertTree := (.branch false t41444 [(2,t41445),(3,t41446),(4,t41447),(8,t41448)])
theorem t19852_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,7,4,0,5] [] [] t19852 = true := by
  dsimp only [t19852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41444_ok,t41445_ok,t41446_ok,t41447_ok,t41448_ok]
  decide +kernel
def t19851 : CertTree := (.branch false t41439 [(2,t41440),(3,t41441),(6,t41442),(8,t41443)])
theorem t19851_ok : checkTreeNode 11 72 8 [1,2,0,0,7,6,0,4,0,5] [] [] t19851 = true := by
  dsimp only [t19851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41439_ok,t41440_ok,t41441_ok,t41442_ok,t41443_ok]
  decide +kernel
def t19850 : CertTree := (.branch false t41434 [(2,t41435),(4,t41436),(6,t41437),(8,t41438)])
theorem t19850_ok : checkTreeNode 11 72 8 [1,2,0,7,0,6,0,4,0,5] [] [] t19850 = true := by
  dsimp only [t19850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41434_ok,t41435_ok,t41436_ok,t41437_ok,t41438_ok]
  decide +kernel
def t19849 : CertTree := (.branch false t41429 [(3,t41430),(4,t41431),(6,t41432),(8,t41433)])
theorem t19849_ok : checkTreeNode 11 72 8 [1,2,7,0,0,6,0,4,0,5] [] [] t19849 = true := by
  dsimp only [t19849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41429_ok,t41430_ok,t41431_ok,t41432_ok,t41433_ok]
  decide +kernel
def t19848 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t19848_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,0,4,0,5] [7] [] t19848 = true := by
  decide +kernel
def t19847 : CertTree := (.branch false t41424 [(2,t41425),(3,t41426),(5,t41427),(6,t41428)])
theorem t19847_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,0,4,7,5] [] [] t19847 = true := by
  dsimp only [t19847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41424_ok,t41425_ok,t41426_ok,t41427_ok,t41428_ok]
  decide +kernel
def t19846 : CertTree := (.branch false t41419 [(2,t41420),(3,t41421),(5,t41422),(8,t41423)])
theorem t19846_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,7,4,0,5] [] [] t19846 = true := by
  dsimp only [t19846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41419_ok,t41420_ok,t41421_ok,t41422_ok,t41423_ok]
  decide +kernel
def t19845 : CertTree := (.branch false t41414 [(2,t41415),(3,t41416),(6,t41417),(8,t41418)])
theorem t19845_ok : checkTreeNode 11 72 8 [1,2,0,0,6,7,0,4,0,5] [] [] t19845 = true := by
  dsimp only [t19845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41414_ok,t41415_ok,t41416_ok,t41417_ok,t41418_ok]
  decide +kernel
def t19844 : CertTree := (.branch false t41409 [(2,t41410),(5,t41411),(6,t41412),(8,t41413)])
theorem t19844_ok : checkTreeNode 11 72 8 [1,2,0,7,6,0,0,4,0,5] [] [] t19844 = true := by
  dsimp only [t19844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41409_ok,t41410_ok,t41411_ok,t41412_ok,t41413_ok]
  decide +kernel
def t19843 : CertTree := (.branch false t41404 [(3,t41405),(5,t41406),(6,t41407),(8,t41408)])
theorem t19843_ok : checkTreeNode 11 72 8 [1,2,7,0,6,0,0,4,0,5] [] [] t19843 = true := by
  dsimp only [t19843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41404_ok,t41405_ok,t41406_ok,t41407_ok,t41408_ok]
  decide +kernel
def t19842 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t19842_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,0,4,0,5] [7] [] t19842 = true := by
  decide +kernel
def t7126 : CertTree := (.branch false t19848 [(2,t19849),(3,t19850),(4,t19851),(6,t19852),(8,t19853)])
theorem t7126_ok : checkTreeNode 11 72 7 [1,2,0,0,0,6,0,4,0,5] [] [] t7126 = true := by
  dsimp only [t7126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19848_ok,t19849_ok,t19850_ok,t19851_ok,t19852_ok,t19853_ok]
  decide +kernel
def t7125 : CertTree := (.branch false t19842 [(2,t19843),(3,t19844),(5,t19845),(6,t19846),(8,t19847)])
theorem t7125_ok : checkTreeNode 11 72 7 [1,2,0,0,6,0,0,4,0,5] [] [] t7125 = true := by
  dsimp only [t7125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19842_ok,t19843_ok,t19844_ok,t19845_ok,t19846_ok,t19847_ok]
  decide +kernel
end Pure11L72
