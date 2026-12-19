import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211005 : CertTree := (.conflictDup 1 5 7 11)
theorem t211005_ok : checkTreeNode 12 85 18 [1,6,3,17,8,4,11,13,5,14,2] [] [] t211005 = true := by
  decide +kernel
def t211004 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211004_ok : checkTreeNode 12 85 18 [1,6,3,0,8,4,11,13,5,14,2] [17] [] t211004 = true := by
  decide +kernel
def t210512 : CertTree := (.branch false t211004 [(3,t211005)])
theorem t210512_ok : checkTreeNode 12 85 17 [1,6,3,0,8,4,11,13,5,14,2] [] [] t210512 = true := by
  dsimp only [t210512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211004_ok,t211005_ok]
  decide +kernel
def t209113 : CertTree := (.advance 9 11 t210512)
theorem t209113_ok : checkTreeNode 12 85 16 [1,6,3,0,8,4,11,13,5,14,2] [] [] t209113 = true := by
  dsimp only [t209113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210512_ok]
  decide +kernel
def t204735 : CertTree := (.conflictDup 6 8 8 11)
theorem t204735_ok : checkTreeNode 12 85 15 [1,6,3,0,11,4,8,13,5,14,2] [] [] t204735 = true := by
  decide +kernel
def t204734 : CertTree := (.conflictDup 3 5 5 8)
theorem t204734_ok : checkTreeNode 12 85 15 [1,6,3,14,11,4,8,13,5,0,2] [] [] t204734 = true := by
  decide +kernel
def t204733 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204733_ok : checkTreeNode 12 85 15 [1,6,3,0,11,4,8,13,5,0,2] [14] [] t204733 = true := by
  decide +kernel
def t204732 : CertTree := (.conflictDup 7 9 9 11)
theorem t204732_ok : checkTreeNode 12 85 15 [1,6,3,0,8,4,13,11,5,14,2] [] [] t204732 = true := by
  decide +kernel
def t204731 : CertTree := (.conflictDup 2 6 6 9)
theorem t204731_ok : checkTreeNode 12 85 15 [1,6,3,14,8,4,13,11,5,0,2] [] [] t204731 = true := by
  decide +kernel
def t204730 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204730_ok : checkTreeNode 12 85 15 [1,6,3,0,8,4,13,11,5,0,2] [14] [] t204730 = true := by
  decide +kernel
def t204729 : CertTree := (.advance 5 7 t209113)
theorem t204729_ok : checkTreeNode 12 85 15 [1,6,3,0,8,4,11,13,5,14,2] [] [] t204729 = true := by
  dsimp only [t204729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209113_ok]
  decide +kernel
def t204728 : CertTree := (.conflictDup 2 6 6 9)
theorem t204728_ok : checkTreeNode 12 85 15 [1,6,3,14,8,4,11,13,5,0,2] [] [] t204728 = true := by
  decide +kernel
def t204727 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204727_ok : checkTreeNode 12 85 15 [1,6,3,0,8,4,11,13,5,0,2] [14] [] t204727 = true := by
  decide +kernel
def t193648 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t193648_ok : checkTreeNode 12 85 14 [1,0,3,8,0,4,6,13,5,7,2] [] [] t193648 = true := by
  decide +kernel
def t193647 : CertTree := (.dual 16 [(2,p 0x2e4a0e2106122082),(1,p 0x25080e1882)] [])
theorem t193647_ok : checkTreeNode 12 85 14 [1,0,3,8,13,4,6,0,5,7,2] [] [] t193647 = true := by
  decide +kernel
def t193646 : CertTree := (.conflictDup 0 2 8 11)
theorem t193646_ok : checkTreeNode 12 85 14 [1,13,3,8,0,4,6,0,5,7,2] [] [] t193646 = true := by
  decide +kernel
def t193645 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t193645_ok : checkTreeNode 12 85 14 [1,0,3,8,0,4,6,0,5,7,2] [13] [] t193645 = true := by
  decide +kernel
def t193644 : CertTree := (.conflictDup 4 6 9 11)
theorem t193644_ok : checkTreeNode 12 85 14 [1,6,3,0,11,4,8,0,5,13,2] [] [] t193644 = true := by
  decide +kernel
def t193643 : CertTree := (.branch false t204733 [(3,t204734),(9,t204735)])
theorem t193643_ok : checkTreeNode 12 85 14 [1,6,3,0,11,4,8,13,5,0,2] [] [] t193643 = true := by
  dsimp only [t193643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204733_ok,t204734_ok,t204735_ok]
  decide +kernel
def t193642 : CertTree := (.conflictDup 0 4 4 7)
theorem t193642_ok : checkTreeNode 12 85 14 [1,6,3,13,11,4,8,0,5,0,2] [] [] t193642 = true := by
  decide +kernel
def t193641 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t193641_ok : checkTreeNode 12 85 14 [1,6,3,0,11,4,8,0,5,0,2] [13] [] t193641 = true := by
  decide +kernel
def t193640 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t193640_ok : checkTreeNode 12 85 14 [1,6,3,0,8,4,0,11,5,13,2] [] [] t193640 = true := by
  decide +kernel
def t193639 : CertTree := (.branch false t204730 [(3,t204731),(9,t204732)])
theorem t193639_ok : checkTreeNode 12 85 14 [1,6,3,0,8,4,13,11,5,0,2] [] [] t193639 = true := by
  dsimp only [t193639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204730_ok,t204731_ok,t204732_ok]
  decide +kernel
def t193638 : CertTree := (.conflictDup 2 4 7 9)
theorem t193638_ok : checkTreeNode 12 85 14 [1,6,3,13,8,4,0,11,5,0,2] [] [] t193638 = true := by
  decide +kernel
def t193637 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t193637_ok : checkTreeNode 12 85 14 [1,6,3,0,8,4,0,11,5,0,2] [13] [] t193637 = true := by
  decide +kernel
def t193636 : CertTree := (.conflictDup 5 7 9 11)
theorem t193636_ok : checkTreeNode 12 85 14 [1,6,3,0,8,4,11,0,5,13,2] [] [] t193636 = true := by
  decide +kernel
def t193635 : CertTree := (.branch false t204727 [(3,t204728),(9,t204729)])
theorem t193635_ok : checkTreeNode 12 85 14 [1,6,3,0,8,4,11,13,5,0,2] [] [] t193635 = true := by
  dsimp only [t193635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204727_ok,t204728_ok,t204729_ok]
  decide +kernel
def t193634 : CertTree := (.conflictDup 0 4 4 7)
theorem t193634_ok : checkTreeNode 12 85 14 [1,6,3,13,8,4,11,0,5,0,2] [] [] t193634 = true := by
  decide +kernel
def t193633 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t193633_ok : checkTreeNode 12 85 14 [1,6,3,0,8,4,11,0,5,0,2] [13] [] t193633 = true := by
  decide +kernel
def t171492 : CertTree := (.branch false t193645 [(1,t193646),(4,t193647),(7,t193648)])
theorem t171492_ok : checkTreeNode 12 85 13 [1,0,3,8,0,4,6,0,5,7,2] [] [] t171492 = true := by
  dsimp only [t171492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193645_ok,t193646_ok,t193647_ok,t193648_ok]
  decide +kernel
def t171491 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t171491_ok : checkTreeNode 12 85 13 [1,6,3,0,11,4,0,8,5,12,2] [] [] t171491 = true := by
  decide +kernel
def t171490 : CertTree := (.dual 8 [(1,p 0xb96a48b52068a41842082102),(1,p 0xb5282108)] [])
theorem t171490_ok : checkTreeNode 12 85 13 [1,6,3,0,11,4,12,8,5,0,2] [] [] t171490 = true := by
  decide +kernel
def t171489 : CertTree := (.conflictDup 2 4 4 6)
theorem t171489_ok : checkTreeNode 12 85 13 [1,6,3,12,11,4,0,8,5,0,2] [] [] t171489 = true := by
  decide +kernel
def t171488 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t171488_ok : checkTreeNode 12 85 13 [1,6,3,0,11,4,0,8,5,0,2] [12] [] t171488 = true := by
  decide +kernel
def t171487 : CertTree := (.branch false t193641 [(3,t193642),(7,t193643),(9,t193644)])
theorem t171487_ok : checkTreeNode 12 85 13 [1,6,3,0,11,4,8,0,5,0,2] [] [] t171487 = true := by
  dsimp only [t171487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193641_ok,t193642_ok,t193643_ok,t193644_ok]
  decide +kernel
def t171486 : CertTree := (.branch false t193637 [(3,t193638),(6,t193639),(9,t193640)])
theorem t171486_ok : checkTreeNode 12 85 13 [1,6,3,0,8,4,0,11,5,0,2] [] [] t171486 = true := by
  dsimp only [t171486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193637_ok,t193638_ok,t193639_ok,t193640_ok]
  decide +kernel
def t171485 : CertTree := (.branch false t193633 [(3,t193634),(7,t193635),(9,t193636)])
theorem t171485_ok : checkTreeNode 12 85 13 [1,6,3,0,8,4,11,0,5,0,2] [] [] t171485 = true := by
  dsimp only [t171485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193633_ok,t193634_ok,t193635_ok,t193636_ok]
  decide +kernel
def t136666 : CertTree := (.advance 8 10 t171492)
theorem t136666_ok : checkTreeNode 12 85 12 [1,0,3,8,0,4,6,0,5,7,2] [] [] t136666 = true := by
  dsimp only [t136666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171492_ok]
  decide +kernel
def t136665 : CertTree := (.conflictDup 7 9 9 11)
theorem t136665_ok : checkTreeNode 12 85 12 [1,6,3,0,0,4,0,8,5,11,2] [] [] t136665 = true := by
  decide +kernel
def t136664 : CertTree := (.dual 5 [(1,p 0x2e5a9229481e58841842082102)] [])
theorem t136664_ok : checkTreeNode 12 85 12 [1,6,3,0,0,4,11,8,5,0,2] [] [] t136664 = true := by
  decide +kernel
def t136663 : CertTree := (.branch false t171488 [(3,t171489),(6,t171490),(9,t171491)])
theorem t136663_ok : checkTreeNode 12 85 12 [1,6,3,0,11,4,0,8,5,0,2] [] [] t136663 = true := by
  dsimp only [t136663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171488_ok,t171489_ok,t171490_ok,t171491_ok]
  decide +kernel
def t136662 : CertTree := (.dual 10003 [(556,p 0xb96a48b520992730f18a40a51852882942),(1111,p 0x2e5a922d482641cc3462902946)] [])
theorem t136662_ok : checkTreeNode 12 85 12 [1,6,3,11,0,4,0,8,5,0,2] [] [] t136662 = true := by
  decide +kernel
def t136661 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t136661_ok : checkTreeNode 12 85 12 [1,6,3,0,0,4,0,8,5,0,2] [11] [] t136661 = true := by
  decide +kernel
def t136660 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t136660_ok : checkTreeNode 12 85 12 [1,6,3,0,0,4,8,0,5,11,2] [] [] t136660 = true := by
  decide +kernel
def t136659 : CertTree := (.dual 5 [(1,p 0x2e5a9229481e58841842082102)] [])
theorem t136659_ok : checkTreeNode 12 85 12 [1,6,3,0,0,4,8,11,5,0,2] [] [] t136659 = true := by
  decide +kernel
def t136658 : CertTree := (.advance 5 7 t171487)
theorem t136658_ok : checkTreeNode 12 85 12 [1,6,3,0,11,4,8,0,5,0,2] [] [] t136658 = true := by
  dsimp only [t136658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171487_ok]
  decide +kernel
def t136657 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c420c3c62902946),(1,p 0x2e5a924c841c314a)] [])
theorem t136657_ok : checkTreeNode 12 85 12 [1,6,3,11,0,4,8,0,5,0,2] [] [] t136657 = true := by
  decide +kernel
def t136656 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t136656_ok : checkTreeNode 12 85 12 [1,6,3,0,0,4,8,0,5,0,2] [11] [] t136656 = true := by
  decide +kernel
def t136655 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t136655_ok : checkTreeNode 12 85 12 [1,6,3,0,8,4,0,0,5,11,2] [] [] t136655 = true := by
  decide +kernel
def t136654 : CertTree := (.advance 4 6 t171486)
theorem t136654_ok : checkTreeNode 12 85 12 [1,6,3,0,8,4,0,11,5,0,2] [] [] t136654 = true := by
  dsimp only [t136654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171486_ok]
  decide +kernel
def t136653 : CertTree := (.advance 4 6 t171485)
theorem t136653_ok : checkTreeNode 12 85 12 [1,6,3,0,8,4,11,0,5,0,2] [] [] t136653 = true := by
  dsimp only [t136653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171485_ok]
  decide +kernel
def t136652 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t136652_ok : checkTreeNode 12 85 12 [1,6,3,11,8,4,0,0,5,0,2] [] [] t136652 = true := by
  decide +kernel
def t136651 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t136651_ok : checkTreeNode 12 85 12 [1,6,3,0,8,4,0,0,5,0,2] [11] [] t136651 = true := by
  decide +kernel
def t98064 : CertTree := (.advance 2 4 t136666)
theorem t98064_ok : checkTreeNode 12 85 11 [1,0,3,8,0,4,6,0,5,7,2] [] [] t98064 = true := by
  dsimp only [t98064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136666_ok]
  decide +kernel
def t98063 : CertTree := (.branch false t136661 [(3,t136662),(4,t136663),(6,t136664),(9,t136665)])
theorem t98063_ok : checkTreeNode 12 85 11 [1,6,3,0,0,4,0,8,5,0,2] [] [] t98063 = true := by
  dsimp only [t98063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136661_ok,t136662_ok,t136663_ok,t136664_ok,t136665_ok]
  decide +kernel
def t98062 : CertTree := (.branch false t136656 [(3,t136657),(4,t136658),(7,t136659),(9,t136660)])
theorem t98062_ok : checkTreeNode 12 85 11 [1,6,3,0,0,4,8,0,5,0,2] [] [] t98062 = true := by
  dsimp only [t98062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136656_ok,t136657_ok,t136658_ok,t136659_ok,t136660_ok]
  decide +kernel
def t98061 : CertTree := (.branch false t136651 [(3,t136652),(6,t136653),(7,t136654),(9,t136655)])
theorem t98061_ok : checkTreeNode 12 85 11 [1,6,3,0,8,4,0,0,5,0,2] [] [] t98061 = true := by
  dsimp only [t98061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136651_ok,t136652_ok,t136653_ok,t136654_ok,t136655_ok]
  decide +kernel
def t60157 : CertTree := (.advance 5 7 t98064)
theorem t60157_ok : checkTreeNode 12 85 10 [1,0,3,8,0,4,6,0,5,7,2] [] [] t60157 = true := by
  dsimp only [t60157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98064_ok]
  decide +kernel
def t60156 : CertTree := (.advance 0 3 t98063)
theorem t60156_ok : checkTreeNode 12 85 10 [1,6,3,0,0,4,0,8,5,0,2] [] [] t60156 = true := by
  dsimp only [t60156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98063_ok]
  decide +kernel
def t60155 : CertTree := (.advance 0 3 t98062)
theorem t60155_ok : checkTreeNode 12 85 10 [1,6,3,0,0,4,8,0,5,0,2] [] [] t60155 = true := by
  dsimp only [t60155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98062_ok]
  decide +kernel
def t60154 : CertTree := (.advance 0 3 t98061)
theorem t60154_ok : checkTreeNode 12 85 10 [1,6,3,0,8,4,0,0,5,0,2] [] [] t60154 = true := by
  dsimp only [t60154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98061_ok]
  decide +kernel
def t31859 : CertTree := (.conflictDup 6 8 8 11)
theorem t31859_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,6,8,5,7,2] [] [] t31859 = true := by
  decide +kernel
def t31858 : CertTree := (.conflictDup 4 6 8 10)
theorem t31858_ok : checkTreeNode 12 85 9 [1,0,3,0,8,4,6,0,5,7,2] [] [] t31858 = true := by
  decide +kernel
def t31857 : CertTree := (.advance 9 11 t60157)
theorem t31857_ok : checkTreeNode 12 85 9 [1,0,3,8,0,4,6,0,5,7,2] [] [] t31857 = true := by
  dsimp only [t31857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60157_ok]
  decide +kernel
def t31856 : CertTree := (.conflictDup 0 2 9 11)
theorem t31856_ok : checkTreeNode 12 85 9 [1,8,3,0,0,4,6,0,5,7,2] [] [] t31856 = true := by
  decide +kernel
def t31855 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t31855_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,6,0,5,7,2] [8] [] t31855 = true := by
  decide +kernel
def t31854 : CertTree := (.dual 16 [(3,p 0x1120e60e728d14830e1882),(1,p 0x39ce10840e1882)] [])
theorem t31854_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,0,8,5,7,2] [] [] t31854 = true := by
  decide +kernel
def t31853 : CertTree := (.conflictDup 5 7 8 10)
theorem t31853_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,8,0,5,7,2] [] [] t31853 = true := by
  decide +kernel
def t31852 : CertTree := (.conflictDup 3 5 8 11)
theorem t31852_ok : checkTreeNode 12 85 9 [1,0,3,8,6,4,0,0,5,7,2] [] [] t31852 = true := by
  decide +kernel
def t31851 : CertTree := (.conflictDup 0 2 9 11)
theorem t31851_ok : checkTreeNode 12 85 9 [1,8,3,0,6,4,0,0,5,7,2] [] [] t31851 = true := by
  decide +kernel
def t31850 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t31850_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,0,0,5,7,2] [8] [] t31850 = true := by
  decide +kernel
def t31849 : CertTree := (.conflictDup 0 3 9 11)
theorem t31849_ok : checkTreeNode 12 85 9 [1,6,3,0,0,4,0,0,5,8,2] [] [] t31849 = true := by
  decide +kernel
def t31848 : CertTree := (.advance 1 3 t60156)
theorem t31848_ok : checkTreeNode 12 85 9 [1,6,3,0,0,4,0,8,5,0,2] [] [] t31848 = true := by
  dsimp only [t31848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60156_ok]
  decide +kernel
def t31847 : CertTree := (.advance 1 3 t60155)
theorem t31847_ok : checkTreeNode 12 85 9 [1,6,3,0,0,4,8,0,5,0,2] [] [] t31847 = true := by
  dsimp only [t31847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60155_ok]
  decide +kernel
def t31846 : CertTree := (.advance 1 3 t60154)
theorem t31846_ok : checkTreeNode 12 85 9 [1,6,3,0,8,4,0,0,5,0,2] [] [] t31846 = true := by
  dsimp only [t31846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60154_ok]
  decide +kernel
def t31845 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t31845_ok : checkTreeNode 12 85 9 [1,6,3,8,0,4,0,0,5,0,2] [] [] t31845 = true := by
  decide +kernel
def t31844 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t31844_ok : checkTreeNode 12 85 9 [1,6,3,0,0,4,0,0,5,0,2] [8] [] t31844 = true := by
  decide +kernel
def t15897 : CertTree := (.dual 10000 [(556,p 0x2641cc3cd1483122082),(555,p 0x2641cc3cd14830e1882),(1111,p 0x2239cc34b10830e1882)] [])
theorem t15897_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,0,7,5,6,2] [] [] t15897 = true := by
  decide +kernel
def t15896 : CertTree := (.conflictDup 5 7 8 10)
theorem t15896_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,7,0,5,6,2] [] [] t15896 = true := by
  decide +kernel
def t15895 : CertTree := (.conflictDup 4 6 8 10)
theorem t15895_ok : checkTreeNode 12 85 8 [1,0,3,0,7,4,0,0,5,6,2] [] [] t15895 = true := by
  decide +kernel
def t15894 : CertTree := (.dual 10002 [(909,p 0x5d320e61e314818a3122082),(455,p 0x5d320e61e314814a3122082),(454,p 0x89e39cc18a50e1882),(909,p 0x39ce)] [])
theorem t15894_ok : checkTreeNode 12 85 8 [1,0,3,7,0,4,0,0,5,6,2] [] [] t15894 = true := by
  decide +kernel
def t15893 : CertTree := (.conflictDup 0 2 9 11)
theorem t15893_ok : checkTreeNode 12 85 8 [1,7,3,0,0,4,0,0,5,6,2] [] [] t15893 = true := by
  decide +kernel
def t15892 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t15892_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,0,0,5,6,2] [7] [] t15892 = true := by
  decide +kernel
def t15891 : CertTree := (.dual 10000 [(556,p 0x2641cc3cd1483122082),(555,p 0x2641cc3cd14830e1882),(1111,p 0x2239cc34b10830e1882)] [])
theorem t15891_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,0,6,5,7,2] [] [] t15891 = true := by
  decide +kernel
def t15890 : CertTree := (.conflictDup 5 7 7 9)
theorem t15890_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,7,6,5,0,2] [] [] t15890 = true := by
  decide +kernel
def t15889 : CertTree := (.conflictDup 4 6 7 9)
theorem t15889_ok : checkTreeNode 12 85 8 [1,0,3,0,7,4,0,6,5,0,2] [] [] t15889 = true := by
  decide +kernel
def t15888 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314814a3122082)] [])
theorem t15888_ok : checkTreeNode 12 85 8 [1,0,3,7,0,4,0,6,5,0,2] [] [] t15888 = true := by
  decide +kernel
def t15887 : CertTree := (.conflictDup 0 3 7 9)
theorem t15887_ok : checkTreeNode 12 85 8 [1,7,3,0,0,4,0,6,5,0,2] [] [] t15887 = true := by
  decide +kernel
def t15886 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f1883162882),(1,p 0x2e5a922d482641cc3cd1483122082),(2,p 0x2e5a922d482241cc3cd1083122082),(3,p 0x5cb52488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t15886_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,0,6,5,0,2] [7] [] t15886 = true := by
  decide +kernel
def t15885 : CertTree := (.branch false t31855 [(1,t31856),(3,t31857),(4,t31858),(7,t31859)])
theorem t15885_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,6,0,5,7,2] [] [] t15885 = true := by
  dsimp only [t15885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31855_ok,t31856_ok,t31857_ok,t31858_ok,t31859_ok]
  decide +kernel
def t15884 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t15884_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,6,7,5,0,2] [] [] t15884 = true := by
  decide +kernel
def t15883 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t15883_ok : checkTreeNode 12 85 8 [1,0,3,0,7,4,6,0,5,0,2] [] [] t15883 = true := by
  decide +kernel
def t15882 : CertTree := (.conflictDup 2 4 5 7)
theorem t15882_ok : checkTreeNode 12 85 8 [1,0,3,7,0,4,6,0,5,0,2] [] [] t15882 = true := by
  decide +kernel
def t15881 : CertTree := (.conflictDup 1 3 5 7)
theorem t15881_ok : checkTreeNode 12 85 8 [1,7,3,0,0,4,6,0,5,0,2] [] [] t15881 = true := by
  decide +kernel
def t15880 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t15880_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,6,0,5,0,2] [7] [] t15880 = true := by
  decide +kernel
def t15879 : CertTree := (.branch false t31850 [(1,t31851),(3,t31852),(6,t31853),(7,t31854)])
theorem t15879_ok : checkTreeNode 12 85 8 [1,0,3,0,6,4,0,0,5,7,2] [] [] t15879 = true := by
  dsimp only [t15879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31850_ok,t31851_ok,t31852_ok,t31853_ok,t31854_ok]
  decide +kernel
def t15878 : CertTree := (.dual 10001 [(1154,p 0x172d4916a41324e610728d1883122082),(769,p 0x5cb52439ce10840e1882)] [])
theorem t15878_ok : checkTreeNode 12 85 8 [1,0,3,0,6,4,0,7,5,0,2] [] [] t15878 = true := by
  decide +kernel
def t15877 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t15877_ok : checkTreeNode 12 85 8 [1,0,3,0,6,4,7,0,5,0,2] [] [] t15877 = true := by
  decide +kernel
def t15876 : CertTree := (.conflictDup 2 4 4 6)
theorem t15876_ok : checkTreeNode 12 85 8 [1,0,3,7,6,4,0,0,5,0,2] [] [] t15876 = true := by
  decide +kernel
def t15875 : CertTree := (.conflictDup 1 3 4 6)
theorem t15875_ok : checkTreeNode 12 85 8 [1,7,3,0,6,4,0,0,5,0,2] [] [] t15875 = true := by
  decide +kernel
def t15874 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t15874_ok : checkTreeNode 12 85 8 [1,0,3,0,6,4,0,0,5,0,2] [7] [] t15874 = true := by
  decide +kernel
def t15873 : CertTree := (.branch false t31844 [(3,t31845),(4,t31846),(6,t31847),(7,t31848),(9,t31849)])
theorem t15873_ok : checkTreeNode 12 85 8 [1,6,3,0,0,4,0,0,5,0,2] [] [] t15873 = true := by
  dsimp only [t15873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31844_ok,t31845_ok,t31846_ok,t31847_ok,t31848_ok,t31849_ok]
  decide +kernel
def t7326 : CertTree := (.branch false t15892 [(1,t15893),(3,t15894),(4,t15895),(6,t15896),(7,t15897)])
theorem t7326_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,0,0,5,6,2] [] [] t7326 = true := by
  dsimp only [t7326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15892_ok,t15893_ok,t15894_ok,t15895_ok,t15896_ok,t15897_ok]
  decide +kernel
def t7325 : CertTree := (.branch false t15886 [(1,t15887),(3,t15888),(4,t15889),(6,t15890),(9,t15891)])
theorem t7325_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,0,6,5,0,2] [] [] t7325 = true := by
  dsimp only [t7325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15886_ok,t15887_ok,t15888_ok,t15889_ok,t15890_ok,t15891_ok]
  decide +kernel
def t7324 : CertTree := (.branch false t15880 [(1,t15881),(3,t15882),(4,t15883),(7,t15884),(9,t15885)])
theorem t7324_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,6,0,5,0,2] [] [] t7324 = true := by
  dsimp only [t7324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15880_ok,t15881_ok,t15882_ok,t15883_ok,t15884_ok,t15885_ok]
  decide +kernel
def t7323 : CertTree := (.branch false t15874 [(1,t15875),(3,t15876),(6,t15877),(7,t15878),(9,t15879)])
theorem t7323_ok : checkTreeNode 12 85 7 [1,0,3,0,6,4,0,0,5,0,2] [] [] t7323 = true := by
  dsimp only [t7323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15874_ok,t15875_ok,t15876_ok,t15877_ok,t15878_ok,t15879_ok]
  decide +kernel
def t7322 : CertTree := (.dual 10002 [(682,p 0x2e5a925d324e61e314818a3122082),(682,p 0x2e5a9255320e61e314818a3122082),(454,p 0x5cb52489e39cc14a50e1882),(227,p 0xb52839ce)] [])
theorem t7322_ok : checkTreeNode 12 85 7 [1,0,3,6,0,4,0,0,5,0,2] [] [] t7322 = true := by
  decide +kernel
def t7321 : CertTree := (.advance 0 2 t15873)
theorem t7321_ok : checkTreeNode 12 85 7 [1,6,3,0,0,4,0,0,5,0,2] [] [] t7321 = true := by
  dsimp only [t7321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15873_ok]
  decide +kernel
def t7320 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f1883162882),(1,p 0x5cb524ba641cc3cd1483122082),(2,p 0x5cb524ba241cc3cd1083122082),(3,p 0x172d492288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t7320_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,0,0,5,0,2] [6] [] t7320 = true := by
  decide +kernel
def t2862 : CertTree := (.branch false t7320 [(1,t7321),(3,t7322),(4,t7323),(6,t7324),(7,t7325),(9,t7326)])
theorem t2862_ok : checkTreeNode 12 85 6 [1,0,3,0,0,4,0,0,5,0,2] [] [] t2862 = true := by
  dsimp only [t2862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7320_ok,t7321_ok,t7322_ok,t7323_ok,t7324_ok,t7325_ok,t7326_ok]
  decide +kernel
end Pure12L85
