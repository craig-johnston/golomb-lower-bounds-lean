import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224958 : CertTree := (.conflictDup 4 6 7 9)
theorem t224958_ok : checkTreeNode 11 72 15 [5,6,1,0,3,14,4,9,8,2] [] [] t224958 = true := by
  decide +kernel
def t224957 : CertTree := (.conflictDup 3 5 7 9)
theorem t224957_ok : checkTreeNode 11 72 15 [5,6,1,14,3,0,4,9,8,2] [] [] t224957 = true := by
  decide +kernel
def t224956 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t224956_ok : checkTreeNode 11 72 15 [5,6,1,0,3,0,4,9,8,2] [14] [] t224956 = true := by
  decide +kernel
def t218107 : CertTree := (.branch false t224956 [(3,t224957),(5,t224958)])
theorem t218107_ok : checkTreeNode 11 72 14 [5,6,1,0,3,0,4,9,8,2] [] [] t218107 = true := by
  dsimp only [t218107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224956_ok,t224957_ok,t224958_ok]
  decide +kernel
def t203778 : CertTree := (.advance 6 8 t218107)
theorem t203778_ok : checkTreeNode 11 72 13 [5,6,1,0,3,0,4,9,8,2] [] [] t203778 = true := by
  dsimp only [t203778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218107_ok]
  decide +kernel
def t203777 : CertTree := (.conflictDup 4 7 7 10)
theorem t203777_ok : checkTreeNode 11 72 13 [5,9,1,0,3,4,12,11,6,2] [] [] t203777 = true := by
  decide +kernel
def t203776 : CertTree := (.conflictDup 3 6 7 10)
theorem t203776_ok : checkTreeNode 11 72 13 [5,9,1,12,3,4,0,11,6,2] [] [] t203776 = true := by
  decide +kernel
def t203775 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t203775_ok : checkTreeNode 11 72 13 [5,9,1,0,3,4,0,11,6,2] [12] [] t203775 = true := by
  decide +kernel
def t177884 : CertTree := (.advance 0 3 t203778)
theorem t177884_ok : checkTreeNode 11 72 12 [5,6,1,0,3,0,4,9,8,2] [] [] t177884 = true := by
  dsimp only [t177884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203778_ok]
  decide +kernel
def t177883 : CertTree := (.branch false t203775 [(3,t203776),(6,t203777)])
theorem t177883_ok : checkTreeNode 11 72 12 [5,9,1,0,3,4,0,11,6,2] [] [] t177883 = true := by
  dsimp only [t177883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203775_ok,t203776_ok,t203777_ok]
  decide +kernel
def t177882 : CertTree := (.conflictDup 0 3 5 7)
theorem t177882_ok : checkTreeNode 11 72 12 [5,9,1,0,3,4,11,0,6,2] [] [] t177882 = true := by
  decide +kernel
def t177881 : CertTree := (.conflictDup 0 2 3 5)
theorem t177881_ok : checkTreeNode 11 72 12 [5,9,1,11,3,4,0,0,6,2] [] [] t177881 = true := by
  decide +kernel
def t177880 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t177880_ok : checkTreeNode 11 72 12 [5,9,1,0,3,4,0,0,6,2] [11] [] t177880 = true := by
  decide +kernel
def t177879 : CertTree := (.conflictDup 4 7 7 10)
theorem t177879_ok : checkTreeNode 11 72 12 [5,8,1,0,3,4,11,6,10,2] [] [] t177879 = true := by
  decide +kernel
def t177878 : CertTree := (.conflictDup 2 4 8 10)
theorem t177878_ok : checkTreeNode 11 72 12 [5,8,1,11,3,4,0,6,10,2] [] [] t177878 = true := by
  decide +kernel
def t177877 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t177877_ok : checkTreeNode 11 72 12 [5,8,1,0,3,4,0,6,10,2] [11] [] t177877 = true := by
  decide +kernel
def t143788 : CertTree := (.conflictDup 0 3 7 9)
theorem t143788_ok : checkTreeNode 11 72 11 [6,8,1,0,3,0,4,10,5,2] [] [] t143788 = true := by
  decide +kernel
def t143787 : CertTree := (.conflictDup 0 2 5 7)
theorem t143787_ok : checkTreeNode 11 72 11 [6,8,1,0,3,10,4,0,5,2] [] [] t143787 = true := by
  decide +kernel
def t143786 : CertTree := (.conflictDup 0 2 2 5)
theorem t143786_ok : checkTreeNode 11 72 11 [6,8,1,10,3,0,4,0,5,2] [] [] t143786 = true := by
  decide +kernel
def t143785 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143785_ok : checkTreeNode 11 72 11 [6,8,1,0,3,0,4,0,5,2] [10] [] t143785 = true := by
  decide +kernel
def t143784 : CertTree := (.conflictDup 0 3 6 8)
theorem t143784_ok : checkTreeNode 11 72 11 [8,5,1,0,3,0,4,10,7,2] [] [] t143784 = true := by
  decide +kernel
def t143783 : CertTree := (.conflictDup 0 3 5 7)
theorem t143783_ok : checkTreeNode 11 72 11 [8,5,1,0,3,10,4,0,7,2] [] [] t143783 = true := by
  decide +kernel
def t143782 : CertTree := (.conflictDup 0 2 3 5)
theorem t143782_ok : checkTreeNode 11 72 11 [8,5,1,10,3,0,4,0,7,2] [] [] t143782 = true := by
  decide +kernel
def t143781 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143781_ok : checkTreeNode 11 72 11 [8,5,1,0,3,0,4,0,7,2] [10] [] t143781 = true := by
  decide +kernel
def t143780 : CertTree := (.advance 0 2 t177884)
theorem t143780_ok : checkTreeNode 11 72 11 [5,6,1,0,3,0,4,9,8,2] [] [] t143780 = true := by
  dsimp only [t143780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177884_ok]
  decide +kernel
def t143779 : CertTree := (.conflictDup 0 3 7 9)
theorem t143779_ok : checkTreeNode 11 72 11 [6,8,1,0,3,4,0,5,10,2] [] [] t143779 = true := by
  decide +kernel
def t143778 : CertTree := (.conflictDup 0 3 6 8)
theorem t143778_ok : checkTreeNode 11 72 11 [6,8,1,0,3,4,10,5,0,2] [] [] t143778 = true := by
  decide +kernel
def t143777 : CertTree := (.conflictDup 0 2 2 5)
theorem t143777_ok : checkTreeNode 11 72 11 [6,8,1,10,3,4,0,5,0,2] [] [] t143777 = true := by
  decide +kernel
def t143776 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t143776_ok : checkTreeNode 11 72 11 [6,8,1,0,3,4,0,5,0,2] [10] [] t143776 = true := by
  decide +kernel
def t143775 : CertTree := (.conflictDup 4 7 7 10)
theorem t143775_ok : checkTreeNode 11 72 11 [5,0,1,0,3,4,10,9,6,2] [] [] t143775 = true := by
  decide +kernel
def t143774 : CertTree := (.conflictDup 3 6 7 10)
theorem t143774_ok : checkTreeNode 11 72 11 [5,0,1,10,3,4,0,9,6,2] [] [] t143774 = true := by
  decide +kernel
def t143773 : CertTree := (.conflictDup 0 2 7 9)
theorem t143773_ok : checkTreeNode 11 72 11 [5,10,1,0,3,4,0,9,6,2] [] [] t143773 = true := by
  decide +kernel
def t143772 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143772_ok : checkTreeNode 11 72 11 [5,0,1,0,3,4,0,9,6,2] [10] [] t143772 = true := by
  decide +kernel
def t143771 : CertTree := (.conflictDup 4 7 7 9)
theorem t143771_ok : checkTreeNode 11 72 11 [5,0,1,0,3,4,9,10,6,2] [] [] t143771 = true := by
  decide +kernel
def t143770 : CertTree := (.conflictDup 3 5 5 7)
theorem t143770_ok : checkTreeNode 11 72 11 [5,0,1,10,3,4,9,0,6,2] [] [] t143770 = true := by
  decide +kernel
def t143769 : CertTree := (.conflictDup 0 3 4 7)
theorem t143769_ok : checkTreeNode 11 72 11 [5,10,1,0,3,4,9,0,6,2] [] [] t143769 = true := by
  decide +kernel
def t143768 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143768_ok : checkTreeNode 11 72 11 [5,0,1,0,3,4,9,0,6,2] [10] [] t143768 = true := by
  decide +kernel
def t143767 : CertTree := (.branch false t177880 [(3,t177881),(6,t177882),(7,t177883)])
theorem t143767_ok : checkTreeNode 11 72 11 [5,9,1,0,3,4,0,0,6,2] [] [] t143767 = true := by
  dsimp only [t143767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177880_ok,t177881_ok,t177882_ok,t177883_ok]
  decide +kernel
def t143766 : CertTree := (.branch false t177877 [(3,t177878),(6,t177879)])
theorem t143766_ok : checkTreeNode 11 72 11 [5,8,1,0,3,4,0,6,10,2] [] [] t143766 = true := by
  dsimp only [t143766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177877_ok,t177878_ok,t177879_ok]
  decide +kernel
def t143765 : CertTree := (.conflictDup 0 3 5 7)
theorem t143765_ok : checkTreeNode 11 72 11 [5,8,1,0,3,4,10,6,0,2] [] [] t143765 = true := by
  decide +kernel
def t143764 : CertTree := (.conflictDup 0 2 3 5)
theorem t143764_ok : checkTreeNode 11 72 11 [5,8,1,10,3,4,0,6,0,2] [] [] t143764 = true := by
  decide +kernel
def t143763 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t143763_ok : checkTreeNode 11 72 11 [5,8,1,0,3,4,0,6,0,2] [10] [] t143763 = true := by
  decide +kernel
def t143762 : CertTree := (.dual 10 [(2,p 0x1e398a2c520c2104),(1,p 0x1a318a)] [])
theorem t143762_ok : checkTreeNode 11 72 11 [8,4,1,0,3,0,6,10,7,2] [] [] t143762 = true := by
  decide +kernel
def t143761 : CertTree := (.conflictDup 0 3 4 6)
theorem t143761_ok : checkTreeNode 11 72 11 [8,4,1,0,3,10,6,0,7,2] [] [] t143761 = true := by
  decide +kernel
def t143760 : CertTree := (.conflictDup 0 3 3 5)
theorem t143760_ok : checkTreeNode 11 72 11 [8,4,1,10,3,0,6,0,7,2] [] [] t143760 = true := by
  decide +kernel
def t143759 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143759_ok : checkTreeNode 11 72 11 [8,4,1,0,3,0,6,0,7,2] [10] [] t143759 = true := by
  decide +kernel
def t104395 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t104395_ok : checkTreeNode 11 72 10 [6,0,1,0,3,8,4,9,5,2] [] [] t104395 = true := by
  decide +kernel
def t104394 : CertTree := (.conflictDup 3 5 5 7)
theorem t104394_ok : checkTreeNode 11 72 10 [6,0,1,9,3,8,4,0,5,2] [] [] t104394 = true := by
  decide +kernel
def t104393 : CertTree := (.conflictDup 0 2 4 7)
theorem t104393_ok : checkTreeNode 11 72 10 [6,9,1,0,3,8,4,0,5,2] [] [] t104393 = true := by
  decide +kernel
def t104392 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104392_ok : checkTreeNode 11 72 10 [6,0,1,0,3,8,4,0,5,2] [9] [] t104392 = true := by
  decide +kernel
def t104391 : CertTree := (.branch false t143785 [(3,t143786),(5,t143787),(7,t143788)])
theorem t104391_ok : checkTreeNode 11 72 10 [6,8,1,0,3,0,4,0,5,2] [] [] t104391 = true := by
  dsimp only [t104391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143785_ok,t143786_ok,t143787_ok,t143788_ok]
  decide +kernel
def t104390 : CertTree := (.branch false t143781 [(3,t143782),(5,t143783),(7,t143784)])
theorem t104390_ok : checkTreeNode 11 72 10 [8,5,1,0,3,0,4,0,7,2] [] [] t104390 = true := by
  dsimp only [t104390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143781_ok,t143782_ok,t143783_ok,t143784_ok]
  decide +kernel
def t104389 : CertTree := (.conflictDup 0 3 6 8)
theorem t104389_ok : checkTreeNode 11 72 10 [7,5,1,0,3,0,4,9,8,2] [] [] t104389 = true := by
  decide +kernel
def t104388 : CertTree := (.conflictDup 0 3 5 7)
theorem t104388_ok : checkTreeNode 11 72 10 [7,5,1,0,3,9,4,0,8,2] [] [] t104388 = true := by
  decide +kernel
def t104387 : CertTree := (.conflictDup 2 4 8 10)
theorem t104387_ok : checkTreeNode 11 72 10 [7,5,1,9,3,0,4,0,8,2] [] [] t104387 = true := by
  decide +kernel
def t104386 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t104386_ok : checkTreeNode 11 72 10 [7,5,1,0,3,0,4,0,8,2] [9] [] t104386 = true := by
  decide +kernel
def t104385 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t104385_ok : checkTreeNode 11 72 10 [5,0,1,0,3,7,4,9,6,2] [] [] t104385 = true := by
  decide +kernel
def t104384 : CertTree := (.conflictDup 2 4 4 6)
theorem t104384_ok : checkTreeNode 11 72 10 [5,0,1,9,3,7,4,0,6,2] [] [] t104384 = true := by
  decide +kernel
def t104383 : CertTree := (.conflictDup 0 2 4 7)
theorem t104383_ok : checkTreeNode 11 72 10 [5,9,1,0,3,7,4,0,6,2] [] [] t104383 = true := by
  decide +kernel
def t104382 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104382_ok : checkTreeNode 11 72 10 [5,0,1,0,3,7,4,0,6,2] [9] [] t104382 = true := by
  decide +kernel
def t104381 : CertTree := (.advance 8 10 t143780)
theorem t104381_ok : checkTreeNode 11 72 10 [5,6,1,0,3,0,4,9,8,2] [] [] t104381 = true := by
  dsimp only [t104381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143780_ok]
  decide +kernel
def t104380 : CertTree := (.conflictDup 0 3 4 6)
theorem t104380_ok : checkTreeNode 11 72 10 [5,6,1,0,3,9,4,0,8,2] [] [] t104380 = true := by
  decide +kernel
def t104379 : CertTree := (.conflictDup 2 4 8 10)
theorem t104379_ok : checkTreeNode 11 72 10 [5,6,1,9,3,0,4,0,8,2] [] [] t104379 = true := by
  decide +kernel
def t104378 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t104378_ok : checkTreeNode 11 72 10 [5,6,1,0,3,0,4,0,8,2] [9] [] t104378 = true := by
  decide +kernel
def t104377 : CertTree := (.conflictDup 5 7 7 9)
theorem t104377_ok : checkTreeNode 11 72 10 [6,0,1,0,3,4,9,5,8,2] [] [] t104377 = true := by
  decide +kernel
def t104376 : CertTree := (.conflictDup 2 4 8 10)
theorem t104376_ok : checkTreeNode 11 72 10 [6,0,1,9,3,4,0,5,8,2] [] [] t104376 = true := by
  decide +kernel
def t104375 : CertTree := (.conflictDup 1 3 8 10)
theorem t104375_ok : checkTreeNode 11 72 10 [6,9,1,0,3,4,0,5,8,2] [] [] t104375 = true := by
  decide +kernel
def t104374 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104374_ok : checkTreeNode 11 72 10 [6,0,1,0,3,4,0,5,8,2] [9] [] t104374 = true := by
  decide +kernel
def t104373 : CertTree := (.branch false t143776 [(3,t143777),(6,t143778),(8,t143779)])
theorem t104373_ok : checkTreeNode 11 72 10 [6,8,1,0,3,4,0,5,0,2] [] [] t104373 = true := by
  dsimp only [t104373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143776_ok,t143777_ok,t143778_ok,t143779_ok]
  decide +kernel
def t104372 : CertTree := (.branch false t143772 [(1,t143773),(3,t143774),(6,t143775)])
theorem t104372_ok : checkTreeNode 11 72 10 [5,0,1,0,3,4,0,9,6,2] [] [] t104372 = true := by
  dsimp only [t104372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143772_ok,t143773_ok,t143774_ok,t143775_ok]
  decide +kernel
def t104371 : CertTree := (.branch false t143768 [(1,t143769),(3,t143770),(7,t143771)])
theorem t104371_ok : checkTreeNode 11 72 10 [5,0,1,0,3,4,9,0,6,2] [] [] t104371 = true := by
  dsimp only [t104371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143768_ok,t143769_ok,t143770_ok,t143771_ok]
  decide +kernel
def t104370 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t104370_ok : checkTreeNode 11 72 10 [5,0,1,9,3,4,0,0,6,2] [] [] t104370 = true := by
  decide +kernel
def t104369 : CertTree := (.advance 1 3 t143767)
theorem t104369_ok : checkTreeNode 11 72 10 [5,9,1,0,3,4,0,0,6,2] [] [] t104369 = true := by
  dsimp only [t104369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143767_ok]
  decide +kernel
def t104368 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104368_ok : checkTreeNode 11 72 10 [5,0,1,0,3,4,0,0,6,2] [9] [] t104368 = true := by
  decide +kernel
def t104367 : CertTree := (.conflictDup 4 7 7 10)
theorem t104367_ok : checkTreeNode 11 72 10 [5,0,1,0,3,4,9,6,8,2] [] [] t104367 = true := by
  decide +kernel
def t104366 : CertTree := (.conflictDup 2 4 8 10)
theorem t104366_ok : checkTreeNode 11 72 10 [5,0,1,9,3,4,0,6,8,2] [] [] t104366 = true := by
  decide +kernel
def t104365 : CertTree := (.conflictDup 1 3 8 10)
theorem t104365_ok : checkTreeNode 11 72 10 [5,9,1,0,3,4,0,6,8,2] [] [] t104365 = true := by
  decide +kernel
def t104364 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104364_ok : checkTreeNode 11 72 10 [5,0,1,0,3,4,0,6,8,2] [9] [] t104364 = true := by
  decide +kernel
def t104363 : CertTree := (.branch false t143763 [(3,t143764),(6,t143765),(8,t143766)])
theorem t104363_ok : checkTreeNode 11 72 10 [5,8,1,0,3,4,0,6,0,2] [] [] t104363 = true := by
  dsimp only [t104363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143763_ok,t143764_ok,t143765_ok,t143766_ok]
  decide +kernel
def t104362 : CertTree := (.branch false t143759 [(3,t143760),(5,t143761),(7,t143762)])
theorem t104362_ok : checkTreeNode 11 72 10 [8,4,1,0,3,0,6,0,7,2] [] [] t104362 = true := by
  dsimp only [t104362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143759_ok,t143760_ok,t143761_ok,t143762_ok]
  decide +kernel
def t104361 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(3333,p 0x318c)] [])
theorem t104361_ok : checkTreeNode 11 72 10 [7,4,1,0,3,0,6,9,8,2] [] [] t104361 = true := by
  decide +kernel
def t104360 : CertTree := (.conflictDup 0 3 4 6)
theorem t104360_ok : checkTreeNode 11 72 10 [7,4,1,0,3,9,6,0,8,2] [] [] t104360 = true := by
  decide +kernel
def t104359 : CertTree := (.conflictDup 2 4 8 10)
theorem t104359_ok : checkTreeNode 11 72 10 [7,4,1,9,3,0,6,0,8,2] [] [] t104359 = true := by
  decide +kernel
def t104358 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t104358_ok : checkTreeNode 11 72 10 [7,4,1,0,3,0,6,0,8,2] [9] [] t104358 = true := by
  decide +kernel
def t104357 : CertTree := (.conflictDup 0 3 8 10)
theorem t104357_ok : checkTreeNode 11 72 10 [6,4,1,0,3,0,8,7,9,2] [] [] t104357 = true := by
  decide +kernel
def t104356 : CertTree := (.dual 10 [(1,p 0xa94940a49c68c41852082902),(4,p 0x4a52)] [])
theorem t104356_ok : checkTreeNode 11 72 10 [6,4,1,0,3,9,8,7,0,2] [] [] t104356 = true := by
  decide +kernel
def t104355 : CertTree := (.conflictDup 0 2 2 4)
theorem t104355_ok : checkTreeNode 11 72 10 [6,4,1,9,3,0,8,7,0,2] [] [] t104355 = true := by
  decide +kernel
def t104354 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t104354_ok : checkTreeNode 11 72 10 [6,4,1,0,3,0,8,7,0,2] [9] [] t104354 = true := by
  decide +kernel
def t104353 : CertTree := (.conflictDup 0 3 8 10)
theorem t104353_ok : checkTreeNode 11 72 10 [6,4,1,0,3,0,7,8,9,2] [] [] t104353 = true := by
  decide +kernel
def t104352 : CertTree := (.dual 10 [(1,p 0xa94940a49c68c41852082902),(4,p 0x4a52)] [])
theorem t104352_ok : checkTreeNode 11 72 10 [6,4,1,0,3,9,7,8,0,2] [] [] t104352 = true := by
  decide +kernel
def t104351 : CertTree := (.conflictDup 0 2 2 4)
theorem t104351_ok : checkTreeNode 11 72 10 [6,4,1,9,3,0,7,8,0,2] [] [] t104351 = true := by
  decide +kernel
def t104350 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t104350_ok : checkTreeNode 11 72 10 [6,4,1,0,3,0,7,8,0,2] [9] [] t104350 = true := by
  decide +kernel
def t65454 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65454_ok : checkTreeNode 11 72 9 [6,0,1,0,3,0,4,8,5,2] [] [] t65454 = true := by
  decide +kernel
def t65453 : CertTree := (.branch false t104392 [(1,t104393),(3,t104394),(7,t104395)])
theorem t65453_ok : checkTreeNode 11 72 9 [6,0,1,0,3,8,4,0,5,2] [] [] t65453 = true := by
  dsimp only [t65453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104392_ok,t104393_ok,t104394_ok,t104395_ok]
  decide +kernel
def t65452 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t65452_ok : checkTreeNode 11 72 9 [6,0,1,8,3,0,4,0,5,2] [] [] t65452 = true := by
  decide +kernel
def t65451 : CertTree := (.advance 1 3 t104391)
theorem t65451_ok : checkTreeNode 11 72 9 [6,8,1,0,3,0,4,0,5,2] [] [] t65451 = true := by
  dsimp only [t65451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104391_ok]
  decide +kernel
def t65450 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65450_ok : checkTreeNode 11 72 9 [6,0,1,0,3,0,4,0,5,2] [8] [] t65450 = true := by
  decide +kernel
def t65449 : CertTree := (.dual 10002 [(1667,p 0x78e628b14830a4107),(3333,p 0xc6303)] [])
theorem t65449_ok : checkTreeNode 11 72 9 [0,5,1,0,3,0,4,8,7,2] [] [] t65449 = true := by
  decide +kernel
def t65448 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830e410b),(1429,p 0x108407),(2143,p 0x3)] [])
theorem t65448_ok : checkTreeNode 11 72 9 [0,5,1,0,3,8,4,0,7,2] [] [] t65448 = true := by
  decide +kernel
def t65447 : CertTree := (.conflictDup 2 4 8 10)
theorem t65447_ok : checkTreeNode 11 72 9 [0,5,1,8,3,0,4,0,7,2] [] [] t65447 = true := by
  decide +kernel
def t65446 : CertTree := (.advance 8 10 t104390)
theorem t65446_ok : checkTreeNode 11 72 9 [8,5,1,0,3,0,4,0,7,2] [] [] t65446 = true := by
  dsimp only [t65446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104390_ok]
  decide +kernel
def t65445 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t65445_ok : checkTreeNode 11 72 9 [0,5,1,0,3,0,4,0,7,2] [8] [] t65445 = true := by
  decide +kernel
def t65444 : CertTree := (.branch false t104386 [(3,t104387),(5,t104388),(7,t104389)])
theorem t65444_ok : checkTreeNode 11 72 9 [7,5,1,0,3,0,4,0,8,2] [] [] t65444 = true := by
  dsimp only [t65444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104386_ok,t104387_ok,t104388_ok,t104389_ok]
  decide +kernel
def t65443 : CertTree := (.conflictDup 0 2 6 8)
theorem t65443_ok : checkTreeNode 11 72 9 [7,5,1,0,3,0,4,8,0,2] [] [] t65443 = true := by
  decide +kernel
def t65442 : CertTree := (.conflictDup 0 2 5 7)
theorem t65442_ok : checkTreeNode 11 72 9 [7,5,1,0,3,8,4,0,0,2] [] [] t65442 = true := by
  decide +kernel
def t65441 : CertTree := (.conflictDup 0 2 2 5)
theorem t65441_ok : checkTreeNode 11 72 9 [7,5,1,8,3,0,4,0,0,2] [] [] t65441 = true := by
  decide +kernel
def t65440 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65440_ok : checkTreeNode 11 72 9 [7,5,1,0,3,0,4,0,0,2] [8] [] t65440 = true := by
  decide +kernel
def t65439 : CertTree := (.branch false t104382 [(1,t104383),(3,t104384),(7,t104385)])
theorem t65439_ok : checkTreeNode 11 72 9 [5,0,1,0,3,7,4,0,6,2] [] [] t65439 = true := by
  dsimp only [t65439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104382_ok,t104383_ok,t104384_ok,t104385_ok]
  decide +kernel
def t65438 : CertTree := (.branch false t104378 [(3,t104379),(5,t104380),(7,t104381)])
theorem t65438_ok : checkTreeNode 11 72 9 [5,6,1,0,3,0,4,0,8,2] [] [] t65438 = true := by
  dsimp only [t65438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104378_ok,t104379_ok,t104380_ok,t104381_ok]
  decide +kernel
def t65437 : CertTree := (.conflictDup 0 3 6 8)
theorem t65437_ok : checkTreeNode 11 72 9 [5,6,1,0,3,0,4,8,0,2] [] [] t65437 = true := by
  decide +kernel
def t65436 : CertTree := (.conflictDup 0 3 5 7)
theorem t65436_ok : checkTreeNode 11 72 9 [5,6,1,0,3,8,4,0,0,2] [] [] t65436 = true := by
  decide +kernel
def t65435 : CertTree := (.conflictDup 0 2 3 5)
theorem t65435_ok : checkTreeNode 11 72 9 [5,6,1,8,3,0,4,0,0,2] [] [] t65435 = true := by
  decide +kernel
def t65434 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65434_ok : checkTreeNode 11 72 9 [5,6,1,0,3,0,4,0,0,2] [8] [] t65434 = true := by
  decide +kernel
def t65433 : CertTree := (.branch false t104374 [(1,t104375),(3,t104376),(6,t104377)])
theorem t65433_ok : checkTreeNode 11 72 9 [6,0,1,0,3,4,0,5,8,2] [] [] t65433 = true := by
  dsimp only [t65433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104374_ok,t104375_ok,t104376_ok,t104377_ok]
  decide +kernel
def t65432 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t65432_ok : checkTreeNode 11 72 9 [6,0,1,0,3,4,8,5,0,2] [] [] t65432 = true := by
  decide +kernel
def t65431 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t65431_ok : checkTreeNode 11 72 9 [6,0,1,8,3,4,0,5,0,2] [] [] t65431 = true := by
  decide +kernel
def t65430 : CertTree := (.advance 1 3 t104373)
theorem t65430_ok : checkTreeNode 11 72 9 [6,8,1,0,3,4,0,5,0,2] [] [] t65430 = true := by
  dsimp only [t65430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104373_ok]
  decide +kernel
def t65429 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t65429_ok : checkTreeNode 11 72 9 [6,0,1,0,3,4,0,5,0,2] [8] [] t65429 = true := by
  decide +kernel
def t65428 : CertTree := (.branch false t104368 [(1,t104369),(3,t104370),(6,t104371),(7,t104372)])
theorem t65428_ok : checkTreeNode 11 72 9 [5,0,1,0,3,4,0,0,6,2] [] [] t65428 = true := by
  dsimp only [t65428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104368_ok,t104369_ok,t104370_ok,t104371_ok,t104372_ok]
  decide +kernel
def t65427 : CertTree := (.branch false t104364 [(1,t104365),(3,t104366),(6,t104367)])
theorem t65427_ok : checkTreeNode 11 72 9 [5,0,1,0,3,4,0,6,8,2] [] [] t65427 = true := by
  dsimp only [t65427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104364_ok,t104365_ok,t104366_ok,t104367_ok]
  decide +kernel
def t65426 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t65426_ok : checkTreeNode 11 72 9 [5,0,1,0,3,4,8,6,0,2] [] [] t65426 = true := by
  decide +kernel
def t65425 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t65425_ok : checkTreeNode 11 72 9 [5,0,1,8,3,4,0,6,0,2] [] [] t65425 = true := by
  decide +kernel
def t65424 : CertTree := (.advance 1 3 t104363)
theorem t65424_ok : checkTreeNode 11 72 9 [5,8,1,0,3,4,0,6,0,2] [] [] t65424 = true := by
  dsimp only [t65424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104363_ok]
  decide +kernel
def t65423 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t65423_ok : checkTreeNode 11 72 9 [5,0,1,0,3,4,0,6,0,2] [8] [] t65423 = true := by
  decide +kernel
def t65422 : CertTree := (.dual 2 [(1,p 0x44d18c5122106)] [])
theorem t65422_ok : checkTreeNode 11 72 9 [7,4,1,0,3,0,0,6,8,2] [] [] t65422 = true := by
  decide +kernel
def t65421 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e44831458a41852082102),(714,p 0x29291a318a)] [])
theorem t65421_ok : checkTreeNode 11 72 9 [7,4,1,0,3,0,8,6,0,2] [] [] t65421 = true := by
  decide +kernel
def t65420 : CertTree := (.conflictDup 0 2 4 6)
theorem t65420_ok : checkTreeNode 11 72 9 [7,4,1,0,3,8,0,6,0,2] [] [] t65420 = true := by
  decide +kernel
def t65419 : CertTree := (.conflictDup 0 2 3 5)
theorem t65419_ok : checkTreeNode 11 72 9 [7,4,1,8,3,0,0,6,0,2] [] [] t65419 = true := by
  decide +kernel
def t65418 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65418_ok : checkTreeNode 11 72 9 [7,4,1,0,3,0,0,6,0,2] [8] [] t65418 = true := by
  decide +kernel
def t65417 : CertTree := (.dual 10002 [(1667,p 0x78e628b14830a4107),(3333,p 0xc6303)] [])
theorem t65417_ok : checkTreeNode 11 72 9 [0,4,1,0,3,0,6,8,7,2] [] [] t65417 = true := by
  decide +kernel
def t65416 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830e410b),(1429,p 0x108407),(2143,p 0x3)] [])
theorem t65416_ok : checkTreeNode 11 72 9 [0,4,1,0,3,8,6,0,7,2] [] [] t65416 = true := by
  decide +kernel
def t65415 : CertTree := (.conflictDup 2 4 8 10)
theorem t65415_ok : checkTreeNode 11 72 9 [0,4,1,8,3,0,6,0,7,2] [] [] t65415 = true := by
  decide +kernel
def t65414 : CertTree := (.advance 8 10 t104362)
theorem t65414_ok : checkTreeNode 11 72 9 [8,4,1,0,3,0,6,0,7,2] [] [] t65414 = true := by
  dsimp only [t65414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104362_ok]
  decide +kernel
def t65413 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t65413_ok : checkTreeNode 11 72 9 [0,4,1,0,3,0,6,0,7,2] [8] [] t65413 = true := by
  decide +kernel
def t65412 : CertTree := (.branch false t104358 [(3,t104359),(5,t104360),(7,t104361)])
theorem t65412_ok : checkTreeNode 11 72 9 [7,4,1,0,3,0,6,0,8,2] [] [] t65412 = true := by
  dsimp only [t65412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104358_ok,t104359_ok,t104360_ok,t104361_ok]
  decide +kernel
def t65411 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e44831458a41852082102),(714,p 0x29291a318a)] [])
theorem t65411_ok : checkTreeNode 11 72 9 [7,4,1,0,3,0,6,8,0,2] [] [] t65411 = true := by
  decide +kernel
def t65410 : CertTree := (.conflictDup 0 2 4 6)
theorem t65410_ok : checkTreeNode 11 72 9 [7,4,1,0,3,8,6,0,0,2] [] [] t65410 = true := by
  decide +kernel
def t65409 : CertTree := (.conflictDup 0 2 3 5)
theorem t65409_ok : checkTreeNode 11 72 9 [7,4,1,8,3,0,6,0,0,2] [] [] t65409 = true := by
  decide +kernel
def t65408 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65408_ok : checkTreeNode 11 72 9 [7,4,1,0,3,0,6,0,0,2] [8] [] t65408 = true := by
  decide +kernel
def t65407 : CertTree := (.conflictDup 0 2 8 10)
theorem t65407_ok : checkTreeNode 11 72 9 [6,4,1,0,3,0,0,7,8,2] [] [] t65407 = true := by
  decide +kernel
def t65406 : CertTree := (.branch false t104354 [(3,t104355),(5,t104356),(8,t104357)])
theorem t65406_ok : checkTreeNode 11 72 9 [6,4,1,0,3,0,8,7,0,2] [] [] t65406 = true := by
  dsimp only [t65406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104354_ok,t104355_ok,t104356_ok,t104357_ok]
  decide +kernel
def t65405 : CertTree := (.conflictDup 0 3 4 6)
theorem t65405_ok : checkTreeNode 11 72 9 [6,4,1,0,3,8,0,7,0,2] [] [] t65405 = true := by
  decide +kernel
def t65404 : CertTree := (.conflictDup 0 3 3 5)
theorem t65404_ok : checkTreeNode 11 72 9 [6,4,1,8,3,0,0,7,0,2] [] [] t65404 = true := by
  decide +kernel
def t65403 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65403_ok : checkTreeNode 11 72 9 [6,4,1,0,3,0,0,7,0,2] [8] [] t65403 = true := by
  decide +kernel
def t65402 : CertTree := (.conflictDup 0 2 8 10)
theorem t65402_ok : checkTreeNode 11 72 9 [6,4,1,0,3,0,7,0,8,2] [] [] t65402 = true := by
  decide +kernel
def t65401 : CertTree := (.branch false t104350 [(3,t104351),(5,t104352),(8,t104353)])
theorem t65401_ok : checkTreeNode 11 72 9 [6,4,1,0,3,0,7,8,0,2] [] [] t65401 = true := by
  dsimp only [t65401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104350_ok,t104351_ok,t104352_ok,t104353_ok]
  decide +kernel
def t65400 : CertTree := (.conflictDup 0 3 4 6)
theorem t65400_ok : checkTreeNode 11 72 9 [6,4,1,0,3,8,7,0,0,2] [] [] t65400 = true := by
  decide +kernel
def t65399 : CertTree := (.conflictDup 0 3 3 5)
theorem t65399_ok : checkTreeNode 11 72 9 [6,4,1,8,3,0,7,0,0,2] [] [] t65399 = true := by
  decide +kernel
def t65398 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65398_ok : checkTreeNode 11 72 9 [6,4,1,0,3,0,7,0,0,2] [8] [] t65398 = true := by
  decide +kernel
def t34479 : CertTree := (.branch false t65450 [(1,t65451),(3,t65452),(5,t65453),(7,t65454)])
theorem t34479_ok : checkTreeNode 11 72 8 [6,0,1,0,3,0,4,0,5,2] [] [] t34479 = true := by
  dsimp only [t34479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65450_ok,t65451_ok,t65452_ok,t65453_ok,t65454_ok]
  decide +kernel
def t34478 : CertTree := (.branch false t65445 [(0,t65446),(3,t65447),(5,t65448),(7,t65449)])
theorem t34478_ok : checkTreeNode 11 72 8 [0,5,1,0,3,0,4,0,7,2] [] [] t34478 = true := by
  dsimp only [t34478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65445_ok,t65446_ok,t65447_ok,t65448_ok,t65449_ok]
  decide +kernel
def t34477 : CertTree := (.dual 10003 [(1429,p 0xa94940a49c88e628b14830a4109),(714,p 0xa4a478c6287)] [])
theorem t34477_ok : checkTreeNode 11 72 8 [0,5,1,0,3,0,4,7,0,2] [] [] t34477 = true := by
  decide +kernel
def t34476 : CertTree := (.dual 9999 [(154,p 0xaaa520e290614828f1c830e410d),(308,p 0xaaa520e290612828f1c830e410d),(153,p 0xaaa520e290612828f18830c410b),(923,p 0x5512107084207),(308,p 0x152108084207),(923,p 0xa908407)] [])
theorem t34476_ok : checkTreeNode 11 72 8 [0,5,1,0,3,7,4,0,0,2] [] [] t34476 = true := by
  decide +kernel
def t34475 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t34475_ok : checkTreeNode 11 72 8 [0,5,1,7,3,0,4,0,0,2] [] [] t34475 = true := by
  decide +kernel
def t34474 : CertTree := (.branch false t65440 [(3,t65441),(5,t65442),(7,t65443),(8,t65444)])
theorem t34474_ok : checkTreeNode 11 72 8 [7,5,1,0,3,0,4,0,0,2] [] [] t34474 = true := by
  dsimp only [t34474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65440_ok,t65441_ok,t65442_ok,t65443_ok,t65444_ok]
  decide +kernel
def t34473 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t34473_ok : checkTreeNode 11 72 8 [0,5,1,0,3,0,4,0,0,2] [7] [] t34473 = true := by
  decide +kernel
def t34472 : CertTree := (.dual 9 [(1,p 0x98e628b1483121882),(1,p 0x78c628b14830e1882)] [])
theorem t34472_ok : checkTreeNode 11 72 8 [5,0,1,0,3,0,4,7,6,2] [] [] t34472 = true := by
  decide +kernel
def t34471 : CertTree := (.advance 8 10 t65439)
theorem t34471_ok : checkTreeNode 11 72 8 [5,0,1,0,3,7,4,0,6,2] [] [] t34471 = true := by
  dsimp only [t34471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65439_ok]
  decide +kernel
def t34470 : CertTree := (.conflictDup 2 4 8 10)
theorem t34470_ok : checkTreeNode 11 72 8 [5,0,1,7,3,0,4,0,6,2] [] [] t34470 = true := by
  decide +kernel
def t34469 : CertTree := (.conflictDup 1 3 8 10)
theorem t34469_ok : checkTreeNode 11 72 8 [5,7,1,0,3,0,4,0,6,2] [] [] t34469 = true := by
  decide +kernel
def t34468 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t34468_ok : checkTreeNode 11 72 8 [5,0,1,0,3,0,4,0,6,2] [7] [] t34468 = true := by
  decide +kernel
def t34467 : CertTree := (.branch false t65434 [(3,t65435),(5,t65436),(7,t65437),(8,t65438)])
theorem t34467_ok : checkTreeNode 11 72 8 [5,6,1,0,3,0,4,0,0,2] [] [] t34467 = true := by
  dsimp only [t34467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65434_ok,t65435_ok,t65436_ok,t65437_ok,t65438_ok]
  decide +kernel
def t34466 : CertTree := (.branch false t65429 [(1,t65430),(3,t65431),(6,t65432),(8,t65433)])
theorem t34466_ok : checkTreeNode 11 72 8 [6,0,1,0,3,4,0,5,0,2] [] [] t34466 = true := by
  dsimp only [t34466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65429_ok,t65430_ok,t65431_ok,t65432_ok,t65433_ok]
  decide +kernel
def t34465 : CertTree := (.advance 8 10 t65428)
theorem t34465_ok : checkTreeNode 11 72 8 [5,0,1,0,3,4,0,0,6,2] [] [] t34465 = true := by
  dsimp only [t34465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65428_ok]
  decide +kernel
def t34464 : CertTree := (.branch false t65423 [(1,t65424),(3,t65425),(6,t65426),(8,t65427)])
theorem t34464_ok : checkTreeNode 11 72 8 [5,0,1,0,3,4,0,6,0,2] [] [] t34464 = true := by
  dsimp only [t34464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65423_ok,t65424_ok,t65425_ok,t65426_ok,t65427_ok]
  decide +kernel
def t34463 : CertTree := (.dual 10001 [(741,p 0x2a88e628b14830a4107),(1111,p 0x2278c628b1483084107),(1481,p 0x1e68c6287)] [])
theorem t34463_ok : checkTreeNode 11 72 8 [0,4,1,0,3,0,0,7,6,2] [] [] t34463 = true := by
  decide +kernel
def t34462 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b14830a4107),(3333,p 0xc6303),(1667,p 0x3)] [])
theorem t34462_ok : checkTreeNode 11 72 8 [0,4,1,0,3,0,7,0,6,2] [] [] t34462 = true := by
  decide +kernel
def t34461 : CertTree := (.dual 10004 [(286,p 0x55528e610728d18830c410b),(1143,p 0x5511ce60e728b14830a4107),(2571,p 0x88e7385)] [])
theorem t34461_ok : checkTreeNode 11 72 8 [0,4,1,0,3,7,0,0,6,2] [] [] t34461 = true := by
  decide +kernel
def t34460 : CertTree := (.conflictDup 2 4 8 10)
theorem t34460_ok : checkTreeNode 11 72 8 [0,4,1,7,3,0,0,0,6,2] [] [] t34460 = true := by
  decide +kernel
def t34459 : CertTree := (.dual 10002 [(1667,p 0x2a89e398a2c520c2904),(3333,p 0x89e318c)] [])
theorem t34459_ok : checkTreeNode 11 72 8 [7,4,1,0,3,0,0,0,6,2] [] [] t34459 = true := by
  decide +kernel
def t34458 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t34458_ok : checkTreeNode 11 72 8 [0,4,1,0,3,0,0,0,6,2] [7] [] t34458 = true := by
  decide +kernel
def t34457 : CertTree := (.dual 10001 [(741,p 0x2a88e628b14830a4107),(1111,p 0x2278c628b1483084107),(1481,p 0x1e68c6287)] [])
theorem t34457_ok : checkTreeNode 11 72 8 [0,4,1,0,3,0,0,6,7,2] [] [] t34457 = true := by
  decide +kernel
def t34456 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b14830a4107)] [])
theorem t34456_ok : checkTreeNode 11 72 8 [0,4,1,0,3,0,7,6,0,2] [] [] t34456 = true := by
  decide +kernel
def t34455 : CertTree := (.dual 10001 [(690,p 0xa94941520e610728d18830c410b),(344,p 0xa94941520e610728d14830a4107),(1725,p 0x29290e7387),(172,p 0x149485)] [])
theorem t34455_ok : checkTreeNode 11 72 8 [0,4,1,0,3,7,0,6,0,2] [] [] t34455 = true := by
  decide +kernel
def t34454 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t34454_ok : checkTreeNode 11 72 8 [0,4,1,7,3,0,0,6,0,2] [] [] t34454 = true := by
  decide +kernel
def t34453 : CertTree := (.branch false t65418 [(3,t65419),(5,t65420),(6,t65421),(8,t65422)])
theorem t34453_ok : checkTreeNode 11 72 8 [7,4,1,0,3,0,0,6,0,2] [] [] t34453 = true := by
  dsimp only [t34453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65418_ok,t65419_ok,t65420_ok,t65421_ok,t65422_ok]
  decide +kernel
def t34452 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t34452_ok : checkTreeNode 11 72 8 [0,4,1,0,3,0,0,6,0,2] [7] [] t34452 = true := by
  decide +kernel
def t34451 : CertTree := (.branch false t65413 [(0,t65414),(3,t65415),(5,t65416),(7,t65417)])
theorem t34451_ok : checkTreeNode 11 72 8 [0,4,1,0,3,0,6,0,7,2] [] [] t34451 = true := by
  dsimp only [t34451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65413_ok,t65414_ok,t65415_ok,t65416_ok,t65417_ok]
  decide +kernel
def t34450 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b14830a4107)] [])
theorem t34450_ok : checkTreeNode 11 72 8 [0,4,1,0,3,0,6,7,0,2] [] [] t34450 = true := by
  decide +kernel
def t34449 : CertTree := (.dual 9999 [(154,p 0xaaa520e290614828f1c830e410d),(308,p 0xaaa520e290612828f1c830e410d),(153,p 0xaaa520e290612828f18830c410b),(923,p 0x5512107084207),(308,p 0x152108084207),(923,p 0xa908407)] [])
theorem t34449_ok : checkTreeNode 11 72 8 [0,4,1,0,3,7,6,0,0,2] [] [] t34449 = true := by
  decide +kernel
def t34448 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t34448_ok : checkTreeNode 11 72 8 [0,4,1,7,3,0,6,0,0,2] [] [] t34448 = true := by
  decide +kernel
def t34447 : CertTree := (.branch false t65408 [(3,t65409),(5,t65410),(7,t65411),(8,t65412)])
theorem t34447_ok : checkTreeNode 11 72 8 [7,4,1,0,3,0,6,0,0,2] [] [] t34447 = true := by
  dsimp only [t34447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65408_ok,t65409_ok,t65410_ok,t65411_ok,t65412_ok]
  decide +kernel
def t34446 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t34446_ok : checkTreeNode 11 72 8 [0,4,1,0,3,0,6,0,0,2] [7] [] t34446 = true := by
  decide +kernel
def t34445 : CertTree := (.dual 10002 [(1667,p 0x2a89e398a2c520c2904),(3333,p 0x89e318c)] [])
theorem t34445_ok : checkTreeNode 11 72 8 [6,4,1,0,3,0,0,0,7,2] [] [] t34445 = true := by
  decide +kernel
def t34444 : CertTree := (.branch false t65403 [(3,t65404),(5,t65405),(6,t65406),(8,t65407)])
theorem t34444_ok : checkTreeNode 11 72 8 [6,4,1,0,3,0,0,7,0,2] [] [] t34444 = true := by
  dsimp only [t34444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65403_ok,t65404_ok,t65405_ok,t65406_ok,t65407_ok]
  decide +kernel
def t34443 : CertTree := (.branch false t65398 [(3,t65399),(5,t65400),(7,t65401),(8,t65402)])
theorem t34443_ok : checkTreeNode 11 72 8 [6,4,1,0,3,0,7,0,0,2] [] [] t34443 = true := by
  dsimp only [t34443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65398_ok,t65399_ok,t65400_ok,t65401_ok,t65402_ok]
  decide +kernel
def t34442 : CertTree := (.conflictDup 0 2 4 6)
theorem t34442_ok : checkTreeNode 11 72 8 [6,4,1,0,3,7,0,0,0,2] [] [] t34442 = true := by
  decide +kernel
def t34441 : CertTree := (.conflictDup 0 2 3 5)
theorem t34441_ok : checkTreeNode 11 72 8 [6,4,1,7,3,0,0,0,0,2] [] [] t34441 = true := by
  decide +kernel
def t34440 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t34440_ok : checkTreeNode 11 72 8 [6,4,1,0,3,0,0,0,0,2] [7] [] t34440 = true := by
  decide +kernel
def t15291 : CertTree := (.dual 4 [(1,p 0xf18c51629061c7),(1,p 0xc6303)] [])
theorem t15291_ok : checkTreeNode 11 72 7 [0,0,1,0,3,0,4,6,5,2] [] [] t15291 = true := by
  decide +kernel
def t15290 : CertTree := (.dual 10000 [(714,p 0x54a41c520c29051e390634d),(715,p 0x4a101c7),(3571,p 0x3)] [])
theorem t15290_ok : checkTreeNode 11 72 7 [0,0,1,0,3,6,4,0,5,2] [] [] t15290 = true := by
  decide +kernel
def t15289 : CertTree := (.conflictDup 2 4 8 10)
theorem t15289_ok : checkTreeNode 11 72 7 [0,0,1,6,3,0,4,0,5,2] [] [] t15289 = true := by
  decide +kernel
def t15288 : CertTree := (.conflictDup 1 3 8 10)
theorem t15288_ok : checkTreeNode 11 72 7 [0,6,1,0,3,0,4,0,5,2] [] [] t15288 = true := by
  decide +kernel
def t15287 : CertTree := (.advance 8 10 t34479)
theorem t15287_ok : checkTreeNode 11 72 7 [6,0,1,0,3,0,4,0,5,2] [] [] t15287 = true := by
  dsimp only [t15287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34479_ok]
  decide +kernel
def t15286 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t15286_ok : checkTreeNode 11 72 7 [0,0,1,0,3,0,4,0,5,2] [6] [] t15286 = true := by
  decide +kernel
def t15285 : CertTree := (.branch false t34473 [(0,t34474),(3,t34475),(5,t34476),(7,t34477),(8,t34478)])
theorem t15285_ok : checkTreeNode 11 72 7 [0,5,1,0,3,0,4,0,0,2] [] [] t15285 = true := by
  dsimp only [t15285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34473_ok,t34474_ok,t34475_ok,t34476_ok,t34477_ok,t34478_ok]
  decide +kernel
def t15284 : CertTree := (.branch false t34468 [(1,t34469),(3,t34470),(5,t34471),(7,t34472)])
theorem t15284_ok : checkTreeNode 11 72 7 [5,0,1,0,3,0,4,0,6,2] [] [] t15284 = true := by
  dsimp only [t15284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34468_ok,t34469_ok,t34470_ok,t34471_ok,t34472_ok]
  decide +kernel
def t15283 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t15283_ok : checkTreeNode 11 72 7 [5,0,1,0,3,0,4,6,0,2] [] [] t15283 = true := by
  decide +kernel
def t15282 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t15282_ok : checkTreeNode 11 72 7 [5,0,1,0,3,6,4,0,0,2] [] [] t15282 = true := by
  decide +kernel
def t15281 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882),(1,p 0xaa2420e)] [])
theorem t15281_ok : checkTreeNode 11 72 7 [5,0,1,6,3,0,4,0,0,2] [] [] t15281 = true := by
  decide +kernel
def t15280 : CertTree := (.advance 1 3 t34467)
theorem t15280_ok : checkTreeNode 11 72 7 [5,6,1,0,3,0,4,0,0,2] [] [] t15280 = true := by
  dsimp only [t15280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34467_ok]
  decide +kernel
def t15279 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t15279_ok : checkTreeNode 11 72 7 [5,0,1,0,3,0,4,0,0,2] [6] [] t15279 = true := by
  decide +kernel
def t15278 : CertTree := (.dual 10000 [(714,p 0x2a51cc28e51e390634d),(715,p 0x1c7),(3571,p 0x3)] [])
theorem t15278_ok : checkTreeNode 11 72 7 [0,0,1,0,3,4,0,5,6,2] [] [] t15278 = true := by
  decide +kernel
def t15277 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e31062cb),(2,p 0x2a525029271a2906249),(2,p 0x54a4a029081c7),(1,p 0xa4a42108145),(9,p 0x3)] [])
theorem t15277_ok : checkTreeNode 11 72 7 [0,0,1,0,3,4,6,5,0,2] [] [] t15277 = true := by
  decide +kernel
def t15276 : CertTree := (.conflictDup 2 4 4 6)
theorem t15276_ok : checkTreeNode 11 72 7 [0,0,1,6,3,4,0,5,0,2] [] [] t15276 = true := by
  decide +kernel
def t15275 : CertTree := (.conflictDup 1 3 4 6)
theorem t15275_ok : checkTreeNode 11 72 7 [0,6,1,0,3,4,0,5,0,2] [] [] t15275 = true := by
  decide +kernel
def t15274 : CertTree := (.advance 4 6 t34466)
theorem t15274_ok : checkTreeNode 11 72 7 [6,0,1,0,3,4,0,5,0,2] [] [] t15274 = true := by
  dsimp only [t15274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34466_ok]
  decide +kernel
def t15273 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e31062cb),(2,p 0x1529282a41cc1ce51a2906249),(2,p 0x2a52503c739829081c7),(1,p 0x14948739c2108145),(9,p 0x3)] [])
theorem t15273_ok : checkTreeNode 11 72 7 [0,0,1,0,3,4,0,5,0,2] [6] [] t15273 = true := by
  decide +kernel
def t15272 : CertTree := (.advance 4 6 t34465)
theorem t15272_ok : checkTreeNode 11 72 7 [5,0,1,0,3,4,0,0,6,2] [] [] t15272 = true := by
  dsimp only [t15272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34465_ok]
  decide +kernel
def t15271 : CertTree := (.advance 4 6 t34464)
theorem t15271_ok : checkTreeNode 11 72 7 [5,0,1,0,3,4,0,6,0,2] [] [] t15271 = true := by
  dsimp only [t15271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34464_ok]
  decide +kernel
def t15270 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t15270_ok : checkTreeNode 11 72 7 [5,0,1,0,3,4,6,0,0,2] [] [] t15270 = true := by
  decide +kernel
def t15269 : CertTree := (.conflictDup 2 4 4 6)
theorem t15269_ok : checkTreeNode 11 72 7 [5,0,1,6,3,4,0,0,0,2] [] [] t15269 = true := by
  decide +kernel
def t15268 : CertTree := (.conflictDup 1 3 4 6)
theorem t15268_ok : checkTreeNode 11 72 7 [5,6,1,0,3,4,0,0,0,2] [] [] t15268 = true := by
  decide +kernel
def t15267 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t15267_ok : checkTreeNode 11 72 7 [5,0,1,0,3,4,0,0,0,2] [6] [] t15267 = true := by
  decide +kernel
def t15266 : CertTree := (.branch false t34458 [(0,t34459),(3,t34460),(5,t34461),(6,t34462),(7,t34463)])
theorem t15266_ok : checkTreeNode 11 72 7 [0,4,1,0,3,0,0,0,6,2] [] [] t15266 = true := by
  dsimp only [t15266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34458_ok,t34459_ok,t34460_ok,t34461_ok,t34462_ok,t34463_ok]
  decide +kernel
def t15265 : CertTree := (.branch false t34452 [(0,t34453),(3,t34454),(5,t34455),(6,t34456),(8,t34457)])
theorem t15265_ok : checkTreeNode 11 72 7 [0,4,1,0,3,0,0,6,0,2] [] [] t15265 = true := by
  dsimp only [t15265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34452_ok,t34453_ok,t34454_ok,t34455_ok,t34456_ok,t34457_ok]
  decide +kernel
def t15264 : CertTree := (.branch false t34446 [(0,t34447),(3,t34448),(5,t34449),(7,t34450),(8,t34451)])
theorem t15264_ok : checkTreeNode 11 72 7 [0,4,1,0,3,0,6,0,0,2] [] [] t15264 = true := by
  dsimp only [t15264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34446_ok,t34447_ok,t34448_ok,t34449_ok,t34450_ok,t34451_ok]
  decide +kernel
def t15263 : CertTree := (.dual 11 [(1,p 0x1555524e610728d18830c410b),(2,p 0x2a88e7387)] [])
theorem t15263_ok : checkTreeNode 11 72 7 [0,4,1,0,3,6,0,0,0,2] [] [] t15263 = true := by
  decide +kernel
def t15262 : CertTree := (.dual 30 [(1,p 0xaaaaaa418a1cc40c618b),(2,p 0x5555511cc50c6209),(2,p 0x2aa9e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t15262_ok : checkTreeNode 11 72 7 [0,4,1,6,3,0,0,0,0,2] [] [] t15262 = true := by
  decide +kernel
def t15261 : CertTree := (.branch false t34440 [(3,t34441),(5,t34442),(6,t34443),(7,t34444),(8,t34445)])
theorem t15261_ok : checkTreeNode 11 72 7 [6,4,1,0,3,0,0,0,0,2] [] [] t15261 = true := by
  dsimp only [t15261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34440_ok,t34441_ok,t34442_ok,t34443_ok,t34444_ok,t34445_ok]
  decide +kernel
def t15260 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f18830a410b),(2,p 0x2aaaa88e628d1483084109),(2,p 0x5553cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t15260_ok : checkTreeNode 11 72 7 [0,4,1,0,3,0,0,0,0,2] [6] [] t15260 = true := by
  decide +kernel
def t5201 : CertTree := (.branch false t15286 [(0,t15287),(1,t15288),(3,t15289),(5,t15290),(7,t15291)])
theorem t5201_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,4,0,5,2] [] [] t5201 = true := by
  dsimp only [t5201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15286_ok,t15287_ok,t15288_ok,t15289_ok,t15290_ok,t15291_ok]
  decide +kernel
def t5200 : CertTree := (.dual 10002 [(833,p 0x15292814939120c51a2906249),(834,p 0x1529281493911cc5162906247)] [])
theorem t5200_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,4,5,0,2] [] [] t5200 = true := by
  decide +kernel
def t5199 : CertTree := (.dual 10000 [(714,p 0x1554a41c520c29051e390634d),(715,p 0x2a4a101c7),(3571,p 0x3)] [])
theorem t5199_ok : checkTreeNode 11 72 6 [0,0,1,0,3,5,4,0,0,2] [] [] t5199 = true := by
  decide +kernel
def t5198 : CertTree := (.dual 9999 [(833,p 0x1554a41c98e628631031862c9),(417,p 0x1554941c88c62863103186249),(208,p 0x55521071e318a249),(209,p 0xa4a4318c1c3),(416,p 0x149483),(3542,p 0x3)] [])
theorem t5198_ok : checkTreeNode 11 72 6 [0,0,1,5,3,0,4,0,0,2] [] [] t5198 = true := by
  decide +kernel
def t5197 : CertTree := (.advance 1 3 t15285)
theorem t5197_ok : checkTreeNode 11 72 6 [0,5,1,0,3,0,4,0,0,2] [] [] t5197 = true := by
  dsimp only [t5197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15285_ok]
  decide +kernel
def t5196 : CertTree := (.branch false t15279 [(1,t15280),(3,t15281),(5,t15282),(7,t15283),(8,t15284)])
theorem t5196_ok : checkTreeNode 11 72 6 [5,0,1,0,3,0,4,0,0,2] [] [] t5196 = true := by
  dsimp only [t5196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15279_ok,t15280_ok,t15281_ok,t15282_ok,t15283_ok,t15284_ok]
  decide +kernel
def t5195 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e31062cb),(2,p 0x2aa9483911cc51a2906249),(2,p 0x2a52103c631429081c7),(1,p 0x1494863182108145),(9,p 0x3)] [])
theorem t5195_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,4,0,0,2] [5] [] t5195 = true := by
  decide +kernel
def t5194 : CertTree := (.conflictDup 4 6 8 10)
theorem t5194_ok : checkTreeNode 11 72 6 [0,0,1,0,3,4,0,0,5,2] [] [] t5194 = true := by
  decide +kernel
def t5193 : CertTree := (.branch false t15273 [(0,t15274),(1,t15275),(3,t15276),(6,t15277),(8,t15278)])
theorem t5193_ok : checkTreeNode 11 72 6 [0,0,1,0,3,4,0,5,0,2] [] [] t5193 = true := by
  dsimp only [t5193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15273_ok,t15274_ok,t15275_ok,t15276_ok,t15277_ok,t15278_ok]
  decide +kernel
def t5192 : CertTree := (.dual 10000 [(714,p 0x1554a41c520c29051e390634d),(715,p 0x2a4a101c7),(3571,p 0x3)] [])
theorem t5192_ok : checkTreeNode 11 72 6 [0,0,1,0,3,4,5,0,0,2] [] [] t5192 = true := by
  decide +kernel
def t5191 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c82cb),(2,p 0x55554839839ca249),(2,p 0x2aa9e39cc1c7),(1,p 0xa4a439ce145),(9,p 0x3)] [])
theorem t5191_ok : checkTreeNode 11 72 6 [0,0,1,5,3,4,0,0,0,2] [] [] t5191 = true := by
  decide +kernel
def t5190 : CertTree := (.dual 9999 [(714,p 0x1555528e612728f1c830c410d),(1786,p 0xa908403),(3929,p 0x3)] [])
theorem t5190_ok : checkTreeNode 11 72 6 [0,5,1,0,3,4,0,0,0,2] [] [] t5190 = true := by
  decide +kernel
def t5189 : CertTree := (.branch false t15267 [(1,t15268),(3,t15269),(6,t15270),(7,t15271),(8,t15272)])
theorem t5189_ok : checkTreeNode 11 72 6 [5,0,1,0,3,4,0,0,0,2] [] [] t5189 = true := by
  dsimp only [t5189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15267_ok,t15268_ok,t15269_ok,t15270_ok,t15271_ok,t15272_ok]
  decide +kernel
def t5188 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e31062cb),(2,p 0x2aaaa41cc1ce51a2906249),(2,p 0x5553c739829081c7),(1,p 0x14948739c2108145),(9,p 0x3)] [])
theorem t5188_ok : checkTreeNode 11 72 6 [0,0,1,0,3,4,0,0,0,2] [5] [] t5188 = true := by
  decide +kernel
def t5187 : CertTree := (.branch false t15260 [(0,t15261),(3,t15262),(5,t15263),(6,t15264),(7,t15265),(8,t15266)])
theorem t5187_ok : checkTreeNode 11 72 6 [0,4,1,0,3,0,0,0,0,2] [] [] t5187 = true := by
  dsimp only [t5187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15260_ok,t15261_ok,t15262_ok,t15263_ok,t15264_ok,t15265_ok,t15266_ok]
  decide +kernel
def t1374 : CertTree := (.branch false t5195 [(0,t5196),(1,t5197),(3,t5198),(5,t5199),(7,t5200),(8,t5201)])
theorem t1374_ok : checkTreeNode 11 72 5 [0,0,1,0,3,0,4,0,0,2] [] [] t1374 = true := by
  dsimp only [t1374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5195_ok,t5196_ok,t5197_ok,t5198_ok,t5199_ok,t5200_ok,t5201_ok]
  decide +kernel
def t1373 : CertTree := (.branch false t5188 [(0,t5189),(1,t5190),(3,t5191),(6,t5192),(7,t5193),(8,t5194)])
theorem t1373_ok : checkTreeNode 11 72 5 [0,0,1,0,3,4,0,0,0,2] [] [] t1373 = true := by
  dsimp only [t1373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5188_ok,t5189_ok,t5190_ok,t5191_ok,t5192_ok,t5193_ok,t5194_ok]
  decide +kernel
def t1372 : CertTree := (.dual 9999 [(833,p 0x2aaaa98e628631031862c9),(417,p 0x2aaa688c62863103186249),(208,p 0xaaa89e318a249),(209,p 0x29291e318c1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t1372_ok : checkTreeNode 11 72 5 [0,0,1,4,3,0,0,0,0,2] [] [] t1372 = true := by
  decide +kernel
def t1371 : CertTree := (.advance 1 3 t5187)
theorem t1371_ok : checkTreeNode 11 72 5 [0,4,1,0,3,0,0,0,0,2] [] [] t1371 = true := by
  dsimp only [t1371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5187_ok]
  decide +kernel
end Pure11L72
