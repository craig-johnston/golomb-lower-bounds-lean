import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209081 : CertTree := (.conflictDup 5 7 8 11)
theorem t209081_ok : checkTreeNode 12 85 16 [1,10,3,0,4,5,15,7,12,6,2] [] [] t209081 = true := by
  decide +kernel
def t209080 : CertTree := (.conflictDup 2 4 8 10)
theorem t209080_ok : checkTreeNode 12 85 16 [1,10,3,15,4,5,0,7,12,6,2] [] [] t209080 = true := by
  decide +kernel
def t209079 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209079_ok : checkTreeNode 12 85 16 [1,10,3,0,4,5,0,7,12,6,2] [15] [] t209079 = true := by
  decide +kernel
def t209078 : CertTree := (.conflictDup 4 7 8 10)
theorem t209078_ok : checkTreeNode 12 85 16 [1,10,3,0,4,5,12,7,15,6,2] [] [] t209078 = true := by
  decide +kernel
def t209077 : CertTree := (.conflictDup 3 5 6 8)
theorem t209077_ok : checkTreeNode 12 85 16 [1,10,3,15,4,5,12,7,0,6,2] [] [] t209077 = true := by
  decide +kernel
def t209076 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209076_ok : checkTreeNode 12 85 16 [1,10,3,0,4,5,12,7,0,6,2] [15] [] t209076 = true := by
  decide +kernel
def t204683 : CertTree := (.conflictDup 5 7 8 10)
theorem t204683_ok : checkTreeNode 12 85 15 [1,6,3,0,4,14,5,12,8,11,2] [] [] t204683 = true := by
  decide +kernel
def t204682 : CertTree := (.conflictDup 2 5 8 11)
theorem t204682_ok : checkTreeNode 12 85 15 [1,6,3,14,4,0,5,12,8,11,2] [] [] t204682 = true := by
  decide +kernel
def t204681 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t204681_ok : checkTreeNode 12 85 15 [1,6,3,0,4,0,5,12,8,11,2] [14] [] t204681 = true := by
  decide +kernel
def t204680 : CertTree := (.branch false t209079 [(3,t209080),(6,t209081)])
theorem t204680_ok : checkTreeNode 12 85 15 [1,10,3,0,4,5,0,7,12,6,2] [] [] t204680 = true := by
  dsimp only [t204680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209079_ok,t209080_ok,t209081_ok]
  decide +kernel
def t204679 : CertTree := (.branch false t209076 [(3,t209077),(8,t209078)])
theorem t204679_ok : checkTreeNode 12 85 15 [1,10,3,0,4,5,12,7,0,6,2] [] [] t204679 = true := by
  dsimp only [t204679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209076_ok,t209077_ok,t209078_ok]
  decide +kernel
def t193595 : CertTree := (.branch false t204681 [(3,t204682),(5,t204683)])
theorem t193595_ok : checkTreeNode 12 85 14 [1,6,3,0,4,0,5,12,8,11,2] [] [] t193595 = true := by
  dsimp only [t193595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204681_ok,t204682_ok,t204683_ok]
  decide +kernel
def t193594 : CertTree := (.conflictDup 4 7 8 11)
theorem t193594_ok : checkTreeNode 12 85 14 [1,6,3,0,4,13,5,11,8,12,2] [] [] t193594 = true := by
  decide +kernel
def t193593 : CertTree := (.conflictDup 1 4 8 11)
theorem t193593_ok : checkTreeNode 12 85 14 [1,6,3,13,4,0,5,11,8,12,2] [] [] t193593 = true := by
  decide +kernel
def t193592 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t193592_ok : checkTreeNode 12 85 14 [1,6,3,0,4,0,5,11,8,12,2] [13] [] t193592 = true := by
  decide +kernel
def t193591 : CertTree := (.conflictDup 5 7 8 11)
theorem t193591_ok : checkTreeNode 12 85 14 [1,11,3,0,4,5,13,7,10,6,2] [] [] t193591 = true := by
  decide +kernel
def t193590 : CertTree := (.conflictDup 2 4 8 10)
theorem t193590_ok : checkTreeNode 12 85 14 [1,11,3,13,4,5,0,7,10,6,2] [] [] t193590 = true := by
  decide +kernel
def t193589 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t193589_ok : checkTreeNode 12 85 14 [1,11,3,0,4,5,0,7,10,6,2] [13] [] t193589 = true := by
  decide +kernel
def t193588 : CertTree := (.advance 0 3 t204680)
theorem t193588_ok : checkTreeNode 12 85 14 [1,10,3,0,4,5,0,7,12,6,2] [] [] t193588 = true := by
  dsimp only [t193588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204680_ok]
  decide +kernel
def t193587 : CertTree := (.advance 0 3 t204679)
theorem t193587_ok : checkTreeNode 12 85 14 [1,10,3,0,4,5,12,7,0,6,2] [] [] t193587 = true := by
  dsimp only [t193587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204679_ok]
  decide +kernel
def t171428 : CertTree := (.advance 9 11 t193595)
theorem t171428_ok : checkTreeNode 12 85 13 [1,6,3,0,4,0,5,12,8,11,2] [] [] t171428 = true := by
  dsimp only [t171428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193595_ok]
  decide +kernel
def t171427 : CertTree := (.conflictDup 4 7 8 11)
theorem t171427_ok : checkTreeNode 12 85 13 [1,6,3,0,4,12,5,0,8,11,2] [] [] t171427 = true := by
  decide +kernel
def t171426 : CertTree := (.conflictDup 1 4 8 11)
theorem t171426_ok : checkTreeNode 12 85 13 [1,6,3,12,4,0,5,0,8,11,2] [] [] t171426 = true := by
  decide +kernel
def t171425 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t171425_ok : checkTreeNode 12 85 13 [1,6,3,0,4,0,5,0,8,11,2] [12] [] t171425 = true := by
  decide +kernel
def t171424 : CertTree := (.branch false t193592 [(3,t193593),(5,t193594)])
theorem t171424_ok : checkTreeNode 12 85 13 [1,6,3,0,4,0,5,11,8,12,2] [] [] t171424 = true := by
  dsimp only [t171424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193592_ok,t193593_ok,t193594_ok]
  decide +kernel
def t171423 : CertTree := (.conflictDup 4 6 6 8)
theorem t171423_ok : checkTreeNode 12 85 13 [1,6,3,0,4,12,5,11,8,0,2] [] [] t171423 = true := by
  decide +kernel
def t171422 : CertTree := (.conflictDup 2 5 7 9)
theorem t171422_ok : checkTreeNode 12 85 13 [1,6,3,12,4,0,5,11,8,0,2] [] [] t171422 = true := by
  decide +kernel
def t171421 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t171421_ok : checkTreeNode 12 85 13 [1,6,3,0,4,0,5,11,8,0,2] [12] [] t171421 = true := by
  decide +kernel
def t171420 : CertTree := (.conflictDup 4 7 8 10)
theorem t171420_ok : checkTreeNode 12 85 13 [1,6,3,0,4,11,5,0,8,12,2] [] [] t171420 = true := by
  decide +kernel
def t171419 : CertTree := (.conflictDup 4 7 7 9)
theorem t171419_ok : checkTreeNode 12 85 13 [1,6,3,0,4,11,5,12,8,0,2] [] [] t171419 = true := by
  decide +kernel
def t171418 : CertTree := (.conflictDup 3 5 5 7)
theorem t171418_ok : checkTreeNode 12 85 13 [1,6,3,12,4,11,5,0,8,0,2] [] [] t171418 = true := by
  decide +kernel
def t171417 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t171417_ok : checkTreeNode 12 85 13 [1,6,3,0,4,11,5,0,8,0,2] [12] [] t171417 = true := by
  decide +kernel
def t171416 : CertTree := (.dual 8 [(1,p 0x44831458a41852082902),(2,p 0x318c)] [])
theorem t171416_ok : checkTreeNode 12 85 13 [1,6,3,0,4,0,5,8,11,12,2] [] [] t171416 = true := by
  decide +kernel
def t171415 : CertTree := (.dual 11 [(1,p 0x172d4916a40b51c78c41852082902),(3,p 0x5294)] [])
theorem t171415_ok : checkTreeNode 12 85 13 [1,6,3,0,4,12,5,8,11,0,2] [] [] t171415 = true := by
  decide +kernel
def t171414 : CertTree := (.conflictDup 2 5 7 9)
theorem t171414_ok : checkTreeNode 12 85 13 [1,6,3,12,4,0,5,8,11,0,2] [] [] t171414 = true := by
  decide +kernel
def t171413 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t171413_ok : checkTreeNode 12 85 13 [1,6,3,0,4,0,5,8,11,0,2] [12] [] t171413 = true := by
  decide +kernel
def t171412 : CertTree := (.branch false t193589 [(3,t193590),(6,t193591)])
theorem t171412_ok : checkTreeNode 12 85 13 [1,11,3,0,4,5,0,7,10,6,2] [] [] t171412 = true := by
  dsimp only [t171412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193589_ok,t193590_ok,t193591_ok]
  decide +kernel
def t171411 : CertTree := (.advance 1 3 t193588)
theorem t171411_ok : checkTreeNode 12 85 13 [1,10,3,0,4,5,0,7,12,6,2] [] [] t171411 = true := by
  dsimp only [t171411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193588_ok]
  decide +kernel
def t171410 : CertTree := (.advance 1 3 t193587)
theorem t171410_ok : checkTreeNode 12 85 13 [1,10,3,0,4,5,12,7,0,6,2] [] [] t171410 = true := by
  dsimp only [t171410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193587_ok]
  decide +kernel
def t171409 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t171409_ok : checkTreeNode 12 85 13 [1,10,3,12,4,5,0,7,0,6,2] [] [] t171409 = true := by
  decide +kernel
def t171408 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t171408_ok : checkTreeNode 12 85 13 [1,10,3,0,4,5,0,7,0,6,2] [12] [] t171408 = true := by
  decide +kernel
def t136567 : CertTree := (.branch false t171425 [(3,t171426),(5,t171427),(7,t171428)])
theorem t136567_ok : checkTreeNode 12 85 12 [1,6,3,0,4,0,5,0,8,11,2] [] [] t136567 = true := by
  dsimp only [t136567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171425_ok,t171426_ok,t171427_ok,t171428_ok]
  decide +kernel
def t136566 : CertTree := (.branch false t171421 [(3,t171422),(5,t171423),(9,t171424)])
theorem t136566_ok : checkTreeNode 12 85 12 [1,6,3,0,4,0,5,11,8,0,2] [] [] t136566 = true := by
  dsimp only [t136566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171421_ok,t171422_ok,t171423_ok,t171424_ok]
  decide +kernel
def t136565 : CertTree := (.branch false t171417 [(3,t171418),(7,t171419),(9,t171420)])
theorem t136565_ok : checkTreeNode 12 85 12 [1,6,3,0,4,11,5,0,8,0,2] [] [] t136565 = true := by
  dsimp only [t136565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171417_ok,t171418_ok,t171419_ok,t171420_ok]
  decide +kernel
def t136564 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t136564_ok : checkTreeNode 12 85 12 [1,6,3,11,4,0,5,0,8,0,2] [] [] t136564 = true := by
  decide +kernel
def t136563 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t136563_ok : checkTreeNode 12 85 12 [1,6,3,0,4,0,5,0,8,0,2] [11] [] t136563 = true := by
  decide +kernel
def t136562 : CertTree := (.conflictDup 6 8 9 11)
theorem t136562_ok : checkTreeNode 12 85 12 [1,6,3,0,4,0,5,8,0,11,2] [] [] t136562 = true := by
  decide +kernel
def t136561 : CertTree := (.branch false t171413 [(3,t171414),(5,t171415),(9,t171416)])
theorem t136561_ok : checkTreeNode 12 85 12 [1,6,3,0,4,0,5,8,11,0,2] [] [] t136561 = true := by
  dsimp only [t136561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171413_ok,t171414_ok,t171415_ok,t171416_ok]
  decide +kernel
def t136560 : CertTree := (.dual 8 [(1,p 0x2eb92940949c58a41842082102),(2,p 0x5c94a42108)] [])
theorem t136560_ok : checkTreeNode 12 85 12 [1,6,3,0,4,11,5,8,0,0,2] [] [] t136560 = true := by
  decide +kernel
def t136559 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c99062873103186),(1,p 0x175cb4a04a4e4473143188),(2,p 0xbae5a504473143188),(3,p 0x172d291e318a),(1,p 0xb528318c)] [])
theorem t136559_ok : checkTreeNode 12 85 12 [1,6,3,11,4,0,5,8,0,0,2] [] [] t136559 = true := by
  decide +kernel
def t136558 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t136558_ok : checkTreeNode 12 85 12 [1,6,3,0,4,0,5,8,0,0,2] [11] [] t136558 = true := by
  decide +kernel
def t136557 : CertTree := (.dual 16 [(3,p 0xd14830e1882),(1,p 0x10840e1882)] [])
theorem t136557_ok : checkTreeNode 12 85 12 [1,0,3,0,4,5,11,10,7,6,2] [] [] t136557 = true := by
  decide +kernel
def t136556 : CertTree := (.conflictDup 3 5 8 11)
theorem t136556_ok : checkTreeNode 12 85 12 [1,0,3,11,4,5,0,10,7,6,2] [] [] t136556 = true := by
  decide +kernel
def t136555 : CertTree := (.conflictDup 0 3 8 11)
theorem t136555_ok : checkTreeNode 12 85 12 [1,11,3,0,4,5,0,10,7,6,2] [] [] t136555 = true := by
  decide +kernel
def t136554 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t136554_ok : checkTreeNode 12 85 12 [1,0,3,0,4,5,0,10,7,6,2] [11] [] t136554 = true := by
  decide +kernel
def t136553 : CertTree := (.conflictDup 6 8 8 11)
theorem t136553_ok : checkTreeNode 12 85 12 [1,0,3,0,4,5,11,7,10,6,2] [] [] t136553 = true := by
  decide +kernel
def t136552 : CertTree := (.conflictDup 2 5 8 11)
theorem t136552_ok : checkTreeNode 12 85 12 [1,0,3,11,4,5,0,7,10,6,2] [] [] t136552 = true := by
  decide +kernel
def t136551 : CertTree := (.advance 0 2 t171412)
theorem t136551_ok : checkTreeNode 12 85 12 [1,11,3,0,4,5,0,7,10,6,2] [] [] t136551 = true := by
  dsimp only [t136551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171412_ok]
  decide +kernel
def t136550 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t136550_ok : checkTreeNode 12 85 12 [1,0,3,0,4,5,0,7,10,6,2] [11] [] t136550 = true := by
  decide +kernel
def t136549 : CertTree := (.conflictDup 4 7 8 11)
theorem t136549_ok : checkTreeNode 12 85 12 [1,0,3,0,4,5,10,7,11,6,2] [] [] t136549 = true := by
  decide +kernel
def t136548 : CertTree := (.conflictDup 3 5 5 7)
theorem t136548_ok : checkTreeNode 12 85 12 [1,0,3,11,4,5,10,7,0,6,2] [] [] t136548 = true := by
  decide +kernel
def t136547 : CertTree := (.conflictDup 0 3 5 7)
theorem t136547_ok : checkTreeNode 12 85 12 [1,11,3,0,4,5,10,7,0,6,2] [] [] t136547 = true := by
  decide +kernel
def t136546 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t136546_ok : checkTreeNode 12 85 12 [1,0,3,0,4,5,10,7,0,6,2] [11] [] t136546 = true := by
  decide +kernel
def t136545 : CertTree := (.branch false t171408 [(3,t171409),(6,t171410),(8,t171411)])
theorem t136545_ok : checkTreeNode 12 85 12 [1,10,3,0,4,5,0,7,0,6,2] [] [] t136545 = true := by
  dsimp only [t136545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171408_ok,t171409_ok,t171410_ok,t171411_ok]
  decide +kernel
def t97983 : CertTree := (.conflictDup 4 7 8 11)
theorem t97983_ok : checkTreeNode 12 85 11 [1,0,3,0,4,9,5,7,10,6,2] [] [] t97983 = true := by
  decide +kernel
def t97982 : CertTree := (.conflictDup 3 5 5 7)
theorem t97982_ok : checkTreeNode 12 85 11 [1,0,3,10,4,9,5,7,0,6,2] [] [] t97982 = true := by
  decide +kernel
def t97981 : CertTree := (.conflictDup 0 3 5 7)
theorem t97981_ok : checkTreeNode 12 85 11 [1,10,3,0,4,9,5,7,0,6,2] [] [] t97981 = true := by
  decide +kernel
def t97980 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t97980_ok : checkTreeNode 12 85 11 [1,0,3,0,4,9,5,7,0,6,2] [10] [] t97980 = true := by
  decide +kernel
def t97979 : CertTree := (.conflictDup 6 8 8 10)
theorem t97979_ok : checkTreeNode 12 85 11 [1,0,3,0,4,7,5,10,9,6,2] [] [] t97979 = true := by
  decide +kernel
def t97978 : CertTree := (.conflictDup 2 5 8 11)
theorem t97978_ok : checkTreeNode 12 85 11 [1,0,3,10,4,7,5,0,9,6,2] [] [] t97978 = true := by
  decide +kernel
def t97977 : CertTree := (.conflictDup 0 2 4 6)
theorem t97977_ok : checkTreeNode 12 85 11 [1,10,3,0,4,7,5,0,9,6,2] [] [] t97977 = true := by
  decide +kernel
def t97976 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t97976_ok : checkTreeNode 12 85 11 [1,0,3,0,4,7,5,0,9,6,2] [10] [] t97976 = true := by
  decide +kernel
def t97975 : CertTree := (.branch false t136563 [(3,t136564),(5,t136565),(7,t136566),(9,t136567)])
theorem t97975_ok : checkTreeNode 12 85 11 [1,6,3,0,4,0,5,0,8,0,2] [] [] t97975 = true := by
  dsimp only [t97975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136563_ok,t136564_ok,t136565_ok,t136566_ok,t136567_ok]
  decide +kernel
def t97974 : CertTree := (.branch false t136558 [(3,t136559),(5,t136560),(8,t136561),(9,t136562)])
theorem t97974_ok : checkTreeNode 12 85 11 [1,6,3,0,4,0,5,8,0,0,2] [] [] t97974 = true := by
  dsimp only [t97974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136558_ok,t136559_ok,t136560_ok,t136561_ok,t136562_ok]
  decide +kernel
def t97973 : CertTree := (.branch false t136554 [(1,t136555),(3,t136556),(6,t136557)])
theorem t97973_ok : checkTreeNode 12 85 11 [1,0,3,0,4,5,0,10,7,6,2] [] [] t97973 = true := by
  dsimp only [t97973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136554_ok,t136555_ok,t136556_ok,t136557_ok]
  decide +kernel
def t97972 : CertTree := (.conflictDup 5 7 8 11)
theorem t97972_ok : checkTreeNode 12 85 11 [1,0,3,0,4,5,10,0,7,6,2] [] [] t97972 = true := by
  decide +kernel
def t97971 : CertTree := (.conflictDup 2 4 8 10)
theorem t97971_ok : checkTreeNode 12 85 11 [1,0,3,10,4,5,0,0,7,6,2] [] [] t97971 = true := by
  decide +kernel
def t97970 : CertTree := (.conflictDup 1 3 8 10)
theorem t97970_ok : checkTreeNode 12 85 11 [1,10,3,0,4,5,0,0,7,6,2] [] [] t97970 = true := by
  decide +kernel
def t97969 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t97969_ok : checkTreeNode 12 85 11 [1,0,3,0,4,5,0,0,7,6,2] [10] [] t97969 = true := by
  decide +kernel
def t97968 : CertTree := (.branch false t136550 [(1,t136551),(3,t136552),(6,t136553)])
theorem t97968_ok : checkTreeNode 12 85 11 [1,0,3,0,4,5,0,7,10,6,2] [] [] t97968 = true := by
  dsimp only [t97968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136550_ok,t136551_ok,t136552_ok,t136553_ok]
  decide +kernel
def t97967 : CertTree := (.branch false t136546 [(1,t136547),(3,t136548),(8,t136549)])
theorem t97967_ok : checkTreeNode 12 85 11 [1,0,3,0,4,5,10,7,0,6,2] [] [] t97967 = true := by
  dsimp only [t97967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136546_ok,t136547_ok,t136548_ok,t136549_ok]
  decide +kernel
def t97966 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t97966_ok : checkTreeNode 12 85 11 [1,0,3,10,4,5,0,7,0,6,2] [] [] t97966 = true := by
  decide +kernel
def t97965 : CertTree := (.advance 0 2 t136545)
theorem t97965_ok : checkTreeNode 12 85 11 [1,10,3,0,4,5,0,7,0,6,2] [] [] t97965 = true := by
  dsimp only [t97965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136545_ok]
  decide +kernel
def t97964 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t97964_ok : checkTreeNode 12 85 11 [1,0,3,0,4,5,0,7,0,6,2] [10] [] t97964 = true := by
  decide +kernel
def t97963 : CertTree := (.conflictDup 4 7 8 10)
theorem t97963_ok : checkTreeNode 12 85 11 [1,0,3,0,4,5,7,0,10,6,2] [] [] t97963 = true := by
  decide +kernel
def t97962 : CertTree := (.dual 10008 [(556,p 0x5cb4a05a4e2d2616929120831e3882),(833,p 0x29290e1882)] [])
theorem t97962_ok : checkTreeNode 12 85 11 [1,0,3,0,4,5,7,10,0,6,2] [] [] t97962 = true := by
  decide +kernel
def t97961 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t97961_ok : checkTreeNode 12 85 11 [1,0,3,10,4,5,7,0,0,6,2] [] [] t97961 = true := by
  decide +kernel
def t97960 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t97960_ok : checkTreeNode 12 85 11 [1,10,3,0,4,5,7,0,0,6,2] [] [] t97960 = true := by
  decide +kernel
def t97959 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t97959_ok : checkTreeNode 12 85 11 [1,0,3,0,4,5,7,0,0,6,2] [10] [] t97959 = true := by
  decide +kernel
def t60056 : CertTree := (.dual 9998 [(1129,p 0x88e628d1483122082),(161,p 0x88e628d14830e1882),(645,p 0x1e318a14840e1882)] [])
theorem t60056_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,5,9,7,6,2] [] [] t60056 = true := by
  decide +kernel
def t60055 : CertTree := (.conflictDup 4 6 8 10)
theorem t60055_ok : checkTreeNode 12 85 10 [1,0,3,0,4,9,5,0,7,6,2] [] [] t60055 = true := by
  decide +kernel
def t60054 : CertTree := (.conflictDup 3 5 8 10)
theorem t60054_ok : checkTreeNode 12 85 10 [1,0,3,9,4,0,5,0,7,6,2] [] [] t60054 = true := by
  decide +kernel
def t60053 : CertTree := (.conflictDup 0 3 8 10)
theorem t60053_ok : checkTreeNode 12 85 10 [1,9,3,0,4,0,5,0,7,6,2] [] [] t60053 = true := by
  decide +kernel
def t60052 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t60052_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,5,0,7,6,2] [9] [] t60052 = true := by
  decide +kernel
def t60051 : CertTree := (.dual 9998 [(1129,p 0x88e628d1483122082),(161,p 0x88e628d14830e1882),(645,p 0x1e318a14840e1882)] [])
theorem t60051_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,5,7,9,6,2] [] [] t60051 = true := by
  decide +kernel
def t60050 : CertTree := (.branch false t97980 [(1,t97981),(3,t97982),(8,t97983)])
theorem t60050_ok : checkTreeNode 12 85 10 [1,0,3,0,4,9,5,7,0,6,2] [] [] t60050 = true := by
  dsimp only [t60050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97980_ok,t97981_ok,t97982_ok,t97983_ok]
  decide +kernel
def t60049 : CertTree := (.conflictDup 2 4 6 8)
theorem t60049_ok : checkTreeNode 12 85 10 [1,0,3,9,4,0,5,7,0,6,2] [] [] t60049 = true := by
  decide +kernel
def t60048 : CertTree := (.conflictDup 1 3 6 8)
theorem t60048_ok : checkTreeNode 12 85 10 [1,9,3,0,4,0,5,7,0,6,2] [] [] t60048 = true := by
  decide +kernel
def t60047 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60047_ok : checkTreeNode 12 85 10 [1,0,3,0,4,0,5,7,0,6,2] [9] [] t60047 = true := by
  decide +kernel
def t60046 : CertTree := (.branch false t97976 [(1,t97977),(3,t97978),(7,t97979)])
theorem t60046_ok : checkTreeNode 12 85 10 [1,0,3,0,4,7,5,0,9,6,2] [] [] t60046 = true := by
  dsimp only [t60046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97976_ok,t97977_ok,t97978_ok,t97979_ok]
  decide +kernel
def t60045 : CertTree := (.dual 100 [(3,p 0x5cb4a05a4e2d2616929120831e3882),(3,p 0x5cb4a05a4e2d2616928f1c83162882),(10,p 0x4a5210840e1882)] [])
theorem t60045_ok : checkTreeNode 12 85 10 [1,0,3,0,4,7,5,9,0,6,2] [] [] t60045 = true := by
  decide +kernel
def t60044 : CertTree := (.conflictDup 2 4 5 7)
theorem t60044_ok : checkTreeNode 12 85 10 [1,0,3,9,4,7,5,0,0,6,2] [] [] t60044 = true := by
  decide +kernel
def t60043 : CertTree := (.conflictDup 1 3 5 7)
theorem t60043_ok : checkTreeNode 12 85 10 [1,9,3,0,4,7,5,0,0,6,2] [] [] t60043 = true := by
  decide +kernel
def t60042 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t60042_ok : checkTreeNode 12 85 10 [1,0,3,0,4,7,5,0,0,6,2] [9] [] t60042 = true := by
  decide +kernel
def t60041 : CertTree := (.conflictDup 0 3 9 11)
theorem t60041_ok : checkTreeNode 12 85 10 [1,7,3,0,4,0,5,0,6,9,2] [] [] t60041 = true := by
  decide +kernel
def t60040 : CertTree := (.dual 10000 [(357,p 0xb96a48b5205a8e4c931468a41852082902),(714,p 0xb96a48b5205a8e4c831468a41852082902),(358,p 0x2e5a923c63142108)] [])
theorem t60040_ok : checkTreeNode 12 85 10 [1,7,3,0,4,0,5,9,6,0,2] [] [] t60040 = true := by
  decide +kernel
def t60039 : CertTree := (.dual 5000 [(156,p 0xb96a4972d0712830941478e41862083102),(313,p 0xb96a4932507162106),(625,p 0xb96a4932107162106)] [])
theorem t60039_ok : checkTreeNode 12 85 10 [1,7,3,0,4,9,5,0,6,0,2] [] [] t60039 = true := by
  decide +kernel
def t60038 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t60038_ok : checkTreeNode 12 85 10 [1,7,3,9,4,0,5,0,6,0,2] [] [] t60038 = true := by
  decide +kernel
def t60037 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t60037_ok : checkTreeNode 12 85 10 [1,7,3,0,4,0,5,0,6,0,2] [9] [] t60037 = true := by
  decide +kernel
def t60036 : CertTree := (.advance 0 3 t97975)
theorem t60036_ok : checkTreeNode 12 85 10 [1,6,3,0,4,0,5,0,8,0,2] [] [] t60036 = true := by
  dsimp only [t60036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97975_ok]
  decide +kernel
def t60035 : CertTree := (.advance 0 3 t97974)
theorem t60035_ok : checkTreeNode 12 85 10 [1,6,3,0,4,0,5,8,0,0,2] [] [] t60035 = true := by
  dsimp only [t60035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97974_ok]
  decide +kernel
def t60034 : CertTree := (.branch false t97969 [(1,t97970),(3,t97971),(6,t97972),(7,t97973)])
theorem t60034_ok : checkTreeNode 12 85 10 [1,0,3,0,4,5,0,0,7,6,2] [] [] t60034 = true := by
  dsimp only [t60034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97969_ok,t97970_ok,t97971_ok,t97972_ok,t97973_ok]
  decide +kernel
def t60033 : CertTree := (.branch false t97964 [(1,t97965),(3,t97966),(6,t97967),(8,t97968)])
theorem t60033_ok : checkTreeNode 12 85 10 [1,0,3,0,4,5,0,7,0,6,2] [] [] t60033 = true := by
  dsimp only [t60033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97964_ok,t97965_ok,t97966_ok,t97967_ok,t97968_ok]
  decide +kernel
def t60032 : CertTree := (.branch false t97959 [(1,t97960),(3,t97961),(7,t97962),(8,t97963)])
theorem t60032_ok : checkTreeNode 12 85 10 [1,0,3,0,4,5,7,0,0,6,2] [] [] t60032 = true := by
  dsimp only [t60032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97959_ok,t97960_ok,t97961_ok,t97962_ok,t97963_ok]
  decide +kernel
def t31738 : CertTree := (.branch false t60052 [(1,t60053),(3,t60054),(5,t60055),(7,t60056)])
theorem t31738_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,5,0,7,6,2] [] [] t31738 = true := by
  dsimp only [t31738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60052_ok,t60053_ok,t60054_ok,t60055_ok,t60056_ok]
  decide +kernel
def t31737 : CertTree := (.branch false t60047 [(1,t60048),(3,t60049),(5,t60050),(8,t60051)])
theorem t31737_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,5,7,0,6,2] [] [] t31737 = true := by
  dsimp only [t31737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60047_ok,t60048_ok,t60049_ok,t60050_ok,t60051_ok]
  decide +kernel
def t31736 : CertTree := (.branch false t60042 [(1,t60043),(3,t60044),(7,t60045),(8,t60046)])
theorem t31736_ok : checkTreeNode 12 85 9 [1,0,3,0,4,7,5,0,0,6,2] [] [] t31736 = true := by
  dsimp only [t31736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60042_ok,t60043_ok,t60044_ok,t60045_ok,t60046_ok]
  decide +kernel
def t31735 : CertTree := (.conflictDup 6 8 8 10)
theorem t31735_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,5,8,6,7,2] [] [] t31735 = true := by
  decide +kernel
def t31734 : CertTree := (.conflictDup 5 7 8 10)
theorem t31734_ok : checkTreeNode 12 85 9 [1,0,3,0,4,8,5,0,6,7,2] [] [] t31734 = true := by
  decide +kernel
def t31733 : CertTree := (.conflictDup 2 5 8 11)
theorem t31733_ok : checkTreeNode 12 85 9 [1,0,3,8,4,0,5,0,6,7,2] [] [] t31733 = true := by
  decide +kernel
def t31732 : CertTree := (.conflictDup 0 2 9 11)
theorem t31732_ok : checkTreeNode 12 85 9 [1,8,3,0,4,0,5,0,6,7,2] [] [] t31732 = true := by
  decide +kernel
def t31731 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t31731_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,5,0,6,7,2] [8] [] t31731 = true := by
  decide +kernel
def t31730 : CertTree := (.branch false t60037 [(3,t60038),(5,t60039),(7,t60040),(9,t60041)])
theorem t31730_ok : checkTreeNode 12 85 9 [1,7,3,0,4,0,5,0,6,0,2] [] [] t31730 = true := by
  dsimp only [t31730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60037_ok,t60038_ok,t60039_ok,t60040_ok,t60041_ok]
  decide +kernel
def t31729 : CertTree := (.dual 10000 [(2500,p 0x78e628b14830e1882)] [])
theorem t31729_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,5,6,8,7,2] [] [] t31729 = true := by
  decide +kernel
def t31728 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1666,p 0xa1082)] [])
theorem t31728_ok : checkTreeNode 12 85 9 [1,0,3,0,4,8,5,6,0,7,2] [] [] t31728 = true := by
  decide +kernel
def t31727 : CertTree := (.conflictDup 2 4 6 8)
theorem t31727_ok : checkTreeNode 12 85 9 [1,0,3,8,4,0,5,6,0,7,2] [] [] t31727 = true := by
  decide +kernel
def t31726 : CertTree := (.conflictDup 0 2 9 11)
theorem t31726_ok : checkTreeNode 12 85 9 [1,8,3,0,4,0,5,6,0,7,2] [] [] t31726 = true := by
  decide +kernel
def t31725 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t31725_ok : checkTreeNode 12 85 9 [1,0,3,0,4,0,5,6,0,7,2] [8] [] t31725 = true := by
  decide +kernel
def t31724 : CertTree := (.conflictDup 0 3 9 11)
theorem t31724_ok : checkTreeNode 12 85 9 [1,6,3,0,4,0,5,0,0,8,2] [] [] t31724 = true := by
  decide +kernel
def t31723 : CertTree := (.advance 1 3 t60036)
theorem t31723_ok : checkTreeNode 12 85 9 [1,6,3,0,4,0,5,0,8,0,2] [] [] t31723 = true := by
  dsimp only [t31723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60036_ok]
  decide +kernel
def t31722 : CertTree := (.advance 1 3 t60035)
theorem t31722_ok : checkTreeNode 12 85 9 [1,6,3,0,4,0,5,8,0,0,2] [] [] t31722 = true := by
  dsimp only [t31722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60035_ok]
  decide +kernel
def t31721 : CertTree := (.dual 10006 [(385,p 0x175d72d0712830941488e41872083902),(1538,p 0x5d344841c2108),(1923,p 0x174c84202108)] [])
theorem t31721_ok : checkTreeNode 12 85 9 [1,6,3,0,4,8,5,0,0,0,2] [] [] t31721 = true := by
  decide +kernel
def t31720 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t31720_ok : checkTreeNode 12 85 9 [1,6,3,8,4,0,5,0,0,0,2] [] [] t31720 = true := by
  decide +kernel
def t31719 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t31719_ok : checkTreeNode 12 85 9 [1,6,3,0,4,0,5,0,0,0,2] [8] [] t31719 = true := by
  decide +kernel
def t31718 : CertTree := (.advance 4 6 t60034)
theorem t31718_ok : checkTreeNode 12 85 9 [1,0,3,0,4,5,0,0,7,6,2] [] [] t31718 = true := by
  dsimp only [t31718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60034_ok]
  decide +kernel
def t31717 : CertTree := (.advance 4 6 t60033)
theorem t31717_ok : checkTreeNode 12 85 9 [1,0,3,0,4,5,0,7,0,6,2] [] [] t31717 = true := by
  dsimp only [t31717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60033_ok]
  decide +kernel
def t31716 : CertTree := (.advance 4 6 t60032)
theorem t31716_ok : checkTreeNode 12 85 9 [1,0,3,0,4,5,7,0,0,6,2] [] [] t31716 = true := by
  dsimp only [t31716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60032_ok]
  decide +kernel
def t31715 : CertTree := (.dual 16 [(3,p 0x1120e60e728d14830e1882),(1,p 0x39ce10840e1882)] [])
theorem t31715_ok : checkTreeNode 12 85 9 [1,0,3,0,4,5,0,7,6,8,2] [] [] t31715 = true := by
  decide +kernel
def t31714 : CertTree := (.conflictDup 5 7 7 9)
theorem t31714_ok : checkTreeNode 12 85 9 [1,0,3,0,4,5,8,7,6,0,2] [] [] t31714 = true := by
  decide +kernel
def t31713 : CertTree := (.dual 48 [(2,p 0x5cb5245a905c939841ca1ce4162882),(1,p 0x2e5a922d482641cc1ce5122082),(2,p 0x2e5a922d482241cc1ce5122082),(3,p 0xb96a4911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t31713_ok : checkTreeNode 12 85 9 [1,0,3,8,4,5,0,7,6,0,2] [] [] t31713 = true := by
  decide +kernel
def t31712 : CertTree := (.conflictDup 0 2 4 6)
theorem t31712_ok : checkTreeNode 12 85 9 [1,8,3,0,4,5,0,7,6,0,2] [] [] t31712 = true := by
  decide +kernel
def t31711 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t31711_ok : checkTreeNode 12 85 9 [1,0,3,0,4,5,0,7,6,0,2] [8] [] t31711 = true := by
  decide +kernel
def t31710 : CertTree := (.dual 16 [(3,p 0x1120e60e728d14830e1882),(1,p 0x39ce10840e1882)] [])
theorem t31710_ok : checkTreeNode 12 85 9 [1,0,3,0,4,5,0,6,7,8,2] [] [] t31710 = true := by
  decide +kernel
def t31709 : CertTree := (.conflictDup 5 7 7 9)
theorem t31709_ok : checkTreeNode 12 85 9 [1,0,3,0,4,5,8,6,7,0,2] [] [] t31709 = true := by
  decide +kernel
def t31708 : CertTree := (.dual 48 [(2,p 0x5cb5245a905c939841ca1ce4162882),(1,p 0x2e5a922d482641cc1ce5122082),(2,p 0x2e5a922d482241cc1ce5122082),(3,p 0xb96a4911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t31708_ok : checkTreeNode 12 85 9 [1,0,3,8,4,5,0,6,7,0,2] [] [] t31708 = true := by
  decide +kernel
def t31707 : CertTree := (.conflictDup 0 2 4 6)
theorem t31707_ok : checkTreeNode 12 85 9 [1,8,3,0,4,5,0,6,7,0,2] [] [] t31707 = true := by
  decide +kernel
def t31706 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t31706_ok : checkTreeNode 12 85 9 [1,0,3,0,4,5,0,6,7,0,2] [8] [] t31706 = true := by
  decide +kernel
def t15763 : CertTree := (.advance 9 11 t31738)
theorem t15763_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,5,0,7,6,2] [] [] t15763 = true := by
  dsimp only [t15763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31738_ok]
  decide +kernel
def t15762 : CertTree := (.advance 9 11 t31737)
theorem t15762_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,5,7,0,6,2] [] [] t15762 = true := by
  dsimp only [t15762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31737_ok]
  decide +kernel
def t15761 : CertTree := (.advance 9 11 t31736)
theorem t15761_ok : checkTreeNode 12 85 8 [1,0,3,0,4,7,5,0,0,6,2] [] [] t15761 = true := by
  dsimp only [t15761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31736_ok]
  decide +kernel
def t15760 : CertTree := (.dual 10001 [(156,p 0xbae5a0e44831439881cc3162882),(313,p 0xbae5a0e44731439881cc3162882),(312,p 0xbae520e447314398818c3162882),(157,p 0xbae520e447314318818c3162882),(156,p 0xbae4a0e447314318818c3162882),(156,p 0xbae420e3c7314318818c3162882)] [])
theorem t15760_ok : checkTreeNode 12 85 8 [1,0,3,7,4,0,5,0,0,6,2] [] [] t15760 = true := by
  decide +kernel
def t15759 : CertTree := (.conflictDup 0 2 9 11)
theorem t15759_ok : checkTreeNode 12 85 8 [1,7,3,0,4,0,5,0,0,6,2] [] [] t15759 = true := by
  decide +kernel
def t15758 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t15758_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,5,0,0,6,2] [7] [] t15758 = true := by
  decide +kernel
def t15757 : CertTree := (.branch false t31731 [(1,t31732),(3,t31733),(5,t31734),(7,t31735)])
theorem t15757_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,5,0,6,7,2] [] [] t15757 = true := by
  dsimp only [t15757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31731_ok,t31732_ok,t31733_ok,t31734_ok,t31735_ok]
  decide +kernel
def t15756 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t15756_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,5,7,6,0,2] [] [] t15756 = true := by
  decide +kernel
def t15755 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t15755_ok : checkTreeNode 12 85 8 [1,0,3,0,4,7,5,0,6,0,2] [] [] t15755 = true := by
  decide +kernel
def t15754 : CertTree := (.dual 10000 [(117,p 0x172d492e5a0e4c831439881cc3162882),(430,p 0x172d492e5a0e4c8314398818c3162882),(117,p 0x172d492e5a0e448314398818c3162882),(78,p 0x5cb524b9683911cc5122082),(860,p 0x5cb524890838f18c50e1882),(195,p 0x2d4a22420e1cc60e1882),(234,p 0x5294)] [])
theorem t15754_ok : checkTreeNode 12 85 8 [1,0,3,7,4,0,5,0,6,0,2] [] [] t15754 = true := by
  decide +kernel
def t15753 : CertTree := (.advance 0 2 t31730)
theorem t15753_ok : checkTreeNode 12 85 8 [1,7,3,0,4,0,5,0,6,0,2] [] [] t15753 = true := by
  dsimp only [t15753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31730_ok]
  decide +kernel
def t15752 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t15752_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,5,0,6,0,2] [7] [] t15752 = true := by
  decide +kernel
def t15751 : CertTree := (.branch false t31725 [(1,t31726),(3,t31727),(5,t31728),(8,t31729)])
theorem t15751_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,5,6,0,7,2] [] [] t15751 = true := by
  dsimp only [t15751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31725_ok,t31726_ok,t31727_ok,t31728_ok,t31729_ok]
  decide +kernel
def t15750 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t15750_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,5,6,7,0,2] [] [] t15750 = true := by
  decide +kernel
def t15749 : CertTree := (.conflictDup 4 6 6 8)
theorem t15749_ok : checkTreeNode 12 85 8 [1,0,3,0,4,7,5,6,0,0,2] [] [] t15749 = true := by
  decide +kernel
def t15748 : CertTree := (.conflictDup 3 5 6 8)
theorem t15748_ok : checkTreeNode 12 85 8 [1,0,3,7,4,0,5,6,0,0,2] [] [] t15748 = true := by
  decide +kernel
def t15747 : CertTree := (.conflictDup 0 3 6 8)
theorem t15747_ok : checkTreeNode 12 85 8 [1,7,3,0,4,0,5,6,0,0,2] [] [] t15747 = true := by
  decide +kernel
def t15746 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t15746_ok : checkTreeNode 12 85 8 [1,0,3,0,4,0,5,6,0,0,2] [7] [] t15746 = true := by
  decide +kernel
def t15745 : CertTree := (.branch false t31719 [(3,t31720),(5,t31721),(7,t31722),(8,t31723),(9,t31724)])
theorem t15745_ok : checkTreeNode 12 85 8 [1,6,3,0,4,0,5,0,0,0,2] [] [] t15745 = true := by
  dsimp only [t15745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31719_ok,t31720_ok,t31721_ok,t31722_ok,t31723_ok,t31724_ok]
  decide +kernel
def t15744 : CertTree := (.advance 9 11 t31718)
theorem t15744_ok : checkTreeNode 12 85 8 [1,0,3,0,4,5,0,0,7,6,2] [] [] t15744 = true := by
  dsimp only [t15744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31718_ok]
  decide +kernel
def t15743 : CertTree := (.advance 9 11 t31717)
theorem t15743_ok : checkTreeNode 12 85 8 [1,0,3,0,4,5,0,7,0,6,2] [] [] t15743 = true := by
  dsimp only [t15743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31717_ok]
  decide +kernel
def t15742 : CertTree := (.advance 9 11 t31716)
theorem t15742_ok : checkTreeNode 12 85 8 [1,0,3,0,4,5,7,0,0,6,2] [] [] t15742 = true := by
  dsimp only [t15742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31716_ok]
  decide +kernel
def t15741 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t15741_ok : checkTreeNode 12 85 8 [1,0,3,7,4,5,0,0,0,6,2] [] [] t15741 = true := by
  decide +kernel
def t15740 : CertTree := (.conflictDup 0 2 9 11)
theorem t15740_ok : checkTreeNode 12 85 8 [1,7,3,0,4,5,0,0,0,6,2] [] [] t15740 = true := by
  decide +kernel
def t15739 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t15739_ok : checkTreeNode 12 85 8 [1,0,3,0,4,5,0,0,0,6,2] [7] [] t15739 = true := by
  decide +kernel
def t15738 : CertTree := (.conflictDup 4 6 9 11)
theorem t15738_ok : checkTreeNode 12 85 8 [1,0,3,0,4,5,0,0,6,7,2] [] [] t15738 = true := by
  decide +kernel
def t15737 : CertTree := (.branch false t31711 [(1,t31712),(3,t31713),(6,t31714),(9,t31715)])
theorem t15737_ok : checkTreeNode 12 85 8 [1,0,3,0,4,5,0,7,6,0,2] [] [] t15737 = true := by
  dsimp only [t15737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31711_ok,t31712_ok,t31713_ok,t31714_ok,t31715_ok]
  decide +kernel
def t15736 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t15736_ok : checkTreeNode 12 85 8 [1,0,3,0,4,5,7,0,6,0,2] [] [] t15736 = true := by
  decide +kernel
def t15735 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t15735_ok : checkTreeNode 12 85 8 [1,0,3,7,4,5,0,0,6,0,2] [] [] t15735 = true := by
  decide +kernel
def t15734 : CertTree := (.dual 9999 [(588,p 0x172d492e992730939478c41862083102),(2353,p 0x5a9444739c2108),(1765,p 0x294a2239ce)] [])
theorem t15734_ok : checkTreeNode 12 85 8 [1,7,3,0,4,5,0,0,6,0,2] [] [] t15734 = true := by
  decide +kernel
def t15733 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t15733_ok : checkTreeNode 12 85 8 [1,0,3,0,4,5,0,0,6,0,2] [7] [] t15733 = true := by
  decide +kernel
def t15732 : CertTree := (.conflictDup 4 6 9 11)
theorem t15732_ok : checkTreeNode 12 85 8 [1,0,3,0,4,5,0,6,0,7,2] [] [] t15732 = true := by
  decide +kernel
def t15731 : CertTree := (.branch false t31706 [(1,t31707),(3,t31708),(6,t31709),(9,t31710)])
theorem t15731_ok : checkTreeNode 12 85 8 [1,0,3,0,4,5,0,6,7,0,2] [] [] t15731 = true := by
  dsimp only [t15731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31706_ok,t31707_ok,t31708_ok,t31709_ok,t31710_ok]
  decide +kernel
def t15730 : CertTree := (.dual 10006 [(417,p 0x175cb4a05a4e2d2616929120831e3882),(1250,p 0x2e5a5214840e1882)] [])
theorem t15730_ok : checkTreeNode 12 85 8 [1,0,3,0,4,5,7,6,0,0,2] [] [] t15730 = true := by
  decide +kernel
def t15729 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t15729_ok : checkTreeNode 12 85 8 [1,0,3,7,4,5,0,6,0,0,2] [] [] t15729 = true := by
  decide +kernel
def t15728 : CertTree := (.dual 10 [(1,p 0x175cb4a0990730839468a41852082902),(1,p 0xb92948739c2108),(2,p 0x5494a439ce)] [])
theorem t15728_ok : checkTreeNode 12 85 8 [1,7,3,0,4,5,0,6,0,0,2] [] [] t15728 = true := by
  decide +kernel
def t15727 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t15727_ok : checkTreeNode 12 85 8 [1,0,3,0,4,5,0,6,0,0,2] [7] [] t15727 = true := by
  decide +kernel
def t7270 : CertTree := (.branch false t15758 [(1,t15759),(3,t15760),(5,t15761),(7,t15762),(8,t15763)])
theorem t7270_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,5,0,0,6,2] [] [] t7270 = true := by
  dsimp only [t7270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15758_ok,t15759_ok,t15760_ok,t15761_ok,t15762_ok,t15763_ok]
  decide +kernel
def t7269 : CertTree := (.branch false t15752 [(1,t15753),(3,t15754),(5,t15755),(7,t15756),(9,t15757)])
theorem t7269_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,5,0,6,0,2] [] [] t7269 = true := by
  dsimp only [t7269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15752_ok,t15753_ok,t15754_ok,t15755_ok,t15756_ok,t15757_ok]
  decide +kernel
def t7268 : CertTree := (.branch false t15746 [(1,t15747),(3,t15748),(5,t15749),(8,t15750),(9,t15751)])
theorem t7268_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,5,6,0,0,2] [] [] t7268 = true := by
  dsimp only [t7268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15746_ok,t15747_ok,t15748_ok,t15749_ok,t15750_ok,t15751_ok]
  decide +kernel
def t7267 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t7267_ok : checkTreeNode 12 85 7 [1,0,3,0,4,6,5,0,0,0,2] [] [] t7267 = true := by
  decide +kernel
def t7266 : CertTree := (.dual 10000 [(106,p 0x2ebae5a0e5cb314418820c31e3882),(639,p 0x175d72d0722418a1cc4162882),(851,p 0xbae890838f18c50e1882),(106,p 0x1725290a1082)] [])
theorem t7266_ok : checkTreeNode 12 85 7 [1,0,3,6,4,0,5,0,0,0,2] [] [] t7266 = true := by
  decide +kernel
def t7265 : CertTree := (.advance 0 2 t15745)
theorem t7265_ok : checkTreeNode 12 85 7 [1,6,3,0,4,0,5,0,0,0,2] [] [] t7265 = true := by
  dsimp only [t7265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15745_ok]
  decide +kernel
def t7264 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t7264_ok : checkTreeNode 12 85 7 [1,0,3,0,4,0,5,0,0,0,2] [6] [] t7264 = true := by
  decide +kernel
def t7263 : CertTree := (.branch false t15739 [(1,t15740),(3,t15741),(6,t15742),(7,t15743),(8,t15744)])
theorem t7263_ok : checkTreeNode 12 85 7 [1,0,3,0,4,5,0,0,0,6,2] [] [] t7263 = true := by
  dsimp only [t7263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15739_ok,t15740_ok,t15741_ok,t15742_ok,t15743_ok,t15744_ok]
  decide +kernel
def t7262 : CertTree := (.branch false t15733 [(1,t15734),(3,t15735),(6,t15736),(7,t15737),(9,t15738)])
theorem t7262_ok : checkTreeNode 12 85 7 [1,0,3,0,4,5,0,0,6,0,2] [] [] t7262 = true := by
  dsimp only [t7262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15733_ok,t15734_ok,t15735_ok,t15736_ok,t15737_ok,t15738_ok]
  decide +kernel
def t7261 : CertTree := (.branch false t15727 [(1,t15728),(3,t15729),(6,t15730),(8,t15731),(9,t15732)])
theorem t7261_ok : checkTreeNode 12 85 7 [1,0,3,0,4,5,0,6,0,0,2] [] [] t7261 = true := by
  dsimp only [t7261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15727_ok,t15728_ok,t15729_ok,t15730_ok,t15731_ok,t15732_ok]
  decide +kernel
def t7260 : CertTree := (.dual 10003 [(52,p 0x2ebae5a0e2d0616829120831e3882),(365,p 0x2ebae5a0e2d061682911c831e3882),(52,p 0x2ebae5a0e2d061282911c831e3882),(989,p 0x2eba2420e14840e1882),(104,p 0x5d321080e1882)] [])
theorem t7260_ok : checkTreeNode 12 85 7 [1,0,3,0,4,5,6,0,0,0,2] [] [] t7260 = true := by
  decide +kernel
def t7259 : CertTree := (.conflictDup 2 4 4 6)
theorem t7259_ok : checkTreeNode 12 85 7 [1,0,3,6,4,5,0,0,0,0,2] [] [] t7259 = true := by
  decide +kernel
def t7258 : CertTree := (.conflictDup 1 3 4 6)
theorem t7258_ok : checkTreeNode 12 85 7 [1,6,3,0,4,5,0,0,0,0,2] [] [] t7258 = true := by
  decide +kernel
def t7257 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t7257_ok : checkTreeNode 12 85 7 [1,0,3,0,4,5,0,0,0,0,2] [6] [] t7257 = true := by
  decide +kernel
def t2852 : CertTree := (.branch false t7264 [(1,t7265),(3,t7266),(5,t7267),(7,t7268),(8,t7269),(9,t7270)])
theorem t2852_ok : checkTreeNode 12 85 6 [1,0,3,0,4,0,5,0,0,0,2] [] [] t2852 = true := by
  dsimp only [t2852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7264_ok,t7265_ok,t7266_ok,t7267_ok,t7268_ok,t7269_ok,t7270_ok]
  decide +kernel
def t2851 : CertTree := (.branch false t7257 [(1,t7258),(3,t7259),(6,t7260),(7,t7261),(8,t7262),(9,t7263)])
theorem t2851_ok : checkTreeNode 12 85 6 [1,0,3,0,4,5,0,0,0,0,2] [] [] t2851 = true := by
  dsimp only [t2851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7257_ok,t7258_ok,t7259_ok,t7260_ok,t7261_ok,t7262_ok,t7263_ok]
  decide +kernel
end Pure12L85
