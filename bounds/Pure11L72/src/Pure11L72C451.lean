import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228801 : CertTree := (.conflictDup 2 5 7 10)
theorem t228801_ok : checkTreeNode 11 72 17 [1,10,4,8,13,5,2,16,6,3] [] [] t228801 = true := by
  decide +kernel
def t228800 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t228800_ok : checkTreeNode 11 72 17 [1,10,4,8,13,5,2,0,6,3] [16] [] t228800 = true := by
  decide +kernel
def t228799 : CertTree := (.conflictDup 3 7 7 10)
theorem t228799_ok : checkTreeNode 11 72 17 [1,8,4,6,16,5,2,15,11,3] [] [] t228799 = true := by
  decide +kernel
def t228798 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t228798_ok : checkTreeNode 11 72 17 [1,8,4,6,0,5,2,15,11,3] [16] [] t228798 = true := by
  decide +kernel
def t228797 : CertTree := (.conflictDup 2 6 7 10)
theorem t228797_ok : checkTreeNode 11 72 17 [1,8,4,6,15,5,2,16,11,3] [] [] t228797 = true := by
  decide +kernel
def t228796 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228796_ok : checkTreeNode 11 72 17 [1,8,4,6,15,5,2,0,11,3] [16] [] t228796 = true := by
  decide +kernel
def t226374 : CertTree := (.conflictDup 0 4 7 9)
theorem t226374_ok : checkTreeNode 11 72 16 [1,6,4,9,12,14,2,15,5,3] [] [] t226374 = true := by
  decide +kernel
def t226373 : CertTree := (.dual 1 [] [])
theorem t226373_ok : checkTreeNode 11 72 16 [1,6,4,9,12,14,2,0,5,3] [15] [] t226373 = true := by
  decide +kernel
def t226372 : CertTree := (.branch false t228800 [(7,t228801)])
theorem t226372_ok : checkTreeNode 11 72 16 [1,10,4,8,13,5,2,0,6,3] [] [] t226372 = true := by
  dsimp only [t226372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228800_ok,t228801_ok]
  decide +kernel
def t226371 : CertTree := (.branch false t228798 [(4,t228799)])
theorem t226371_ok : checkTreeNode 11 72 16 [1,8,4,6,0,5,2,15,11,3] [] [] t226371 = true := by
  dsimp only [t226371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228798_ok,t228799_ok]
  decide +kernel
def t226370 : CertTree := (.branch false t228796 [(7,t228797)])
theorem t226370_ok : checkTreeNode 11 72 16 [1,8,4,6,15,5,2,0,11,3] [] [] t226370 = true := by
  dsimp only [t226370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228796_ok,t228797_ok]
  decide +kernel
def t226369 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t226369_ok : checkTreeNode 11 72 16 [1,8,4,6,0,5,2,0,11,3] [15] [] t226369 = true := by
  decide +kernel
def t221521 : CertTree := (.conflictDup 1 4 7 9)
theorem t221521_ok : checkTreeNode 11 72 15 [1,6,4,9,12,0,2,14,5,3] [] [] t221521 = true := by
  decide +kernel
def t221520 : CertTree := (.branch false t226373 [(7,t226374)])
theorem t221520_ok : checkTreeNode 11 72 15 [1,6,4,9,12,14,2,0,5,3] [] [] t221520 = true := by
  dsimp only [t221520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226373_ok,t226374_ok]
  decide +kernel
def t221519 : CertTree := (.dual 1 [] [])
theorem t221519_ok : checkTreeNode 11 72 15 [1,6,4,9,12,0,2,0,5,3] [14] [] t221519 = true := by
  decide +kernel
def t221518 : CertTree := (.advance 0 3 t226372)
theorem t221518_ok : checkTreeNode 11 72 15 [1,10,4,8,13,5,2,0,6,3] [] [] t221518 = true := by
  dsimp only [t221518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226372_ok]
  decide +kernel
def t221517 : CertTree := (.branch false t226369 [(4,t226370),(7,t226371)])
theorem t221517_ok : checkTreeNode 11 72 15 [1,8,4,6,0,5,2,0,11,3] [] [] t221517 = true := by
  dsimp only [t221517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226369_ok,t226370_ok,t226371_ok]
  decide +kernel
def t210391 : CertTree := (.conflictDup 1 4 7 10)
theorem t210391_ok : checkTreeNode 11 72 14 [1,11,4,6,0,7,2,13,5,3] [] [] t210391 = true := by
  decide +kernel
def t210390 : CertTree := (.conflictDup 0 4 4 7)
theorem t210390_ok : checkTreeNode 11 72 14 [1,11,4,6,13,7,2,0,5,3] [] [] t210390 = true := by
  decide +kernel
def t210389 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t210389_ok : checkTreeNode 11 72 14 [1,11,4,6,0,7,2,0,5,3] [13] [] t210389 = true := by
  decide +kernel
def t210388 : CertTree := (.conflictDup 4 6 6 10)
theorem t210388_ok : checkTreeNode 11 72 14 [1,6,4,0,9,13,2,12,5,3] [] [] t210388 = true := by
  decide +kernel
def t210387 : CertTree := (.conflictDup 2 4 7 9)
theorem t210387_ok : checkTreeNode 11 72 14 [1,6,4,13,9,0,2,12,5,3] [] [] t210387 = true := by
  decide +kernel
def t210386 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t210386_ok : checkTreeNode 11 72 14 [1,6,4,0,9,0,2,12,5,3] [13] [] t210386 = true := by
  decide +kernel
def t210385 : CertTree := (.conflictDup 4 6 7 10)
theorem t210385_ok : checkTreeNode 11 72 14 [1,6,4,0,9,12,2,13,5,3] [] [] t210385 = true := by
  decide +kernel
def t210384 : CertTree := (.conflictDup 1 4 4 7)
theorem t210384_ok : checkTreeNode 11 72 14 [1,6,4,13,9,12,2,0,5,3] [] [] t210384 = true := by
  decide +kernel
def t210383 : CertTree := (.dual 8 [(1,p 0xa94838841868a41842082102),(1,p 0x84202108)] [])
theorem t210383_ok : checkTreeNode 11 72 14 [1,6,4,0,9,12,2,0,5,3] [13] [] t210383 = true := by
  decide +kernel
def t210382 : CertTree := (.conflictDup 3 5 7 10)
theorem t210382_ok : checkTreeNode 11 72 14 [1,6,4,12,9,0,2,13,5,3] [] [] t210382 = true := by
  decide +kernel
def t210381 : CertTree := (.conflictDup 1 4 4 6)
theorem t210381_ok : checkTreeNode 11 72 14 [1,6,4,12,9,13,2,0,5,3] [] [] t210381 = true := by
  decide +kernel
def t210380 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t210380_ok : checkTreeNode 11 72 14 [1,6,4,12,9,0,2,0,5,3] [13] [] t210380 = true := by
  decide +kernel
def t210379 : CertTree := (.branch false t221519 [(5,t221520),(7,t221521)])
theorem t210379_ok : checkTreeNode 11 72 14 [1,6,4,9,12,0,2,0,5,3] [] [] t210379 = true := by
  dsimp only [t210379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221519_ok,t221520_ok,t221521_ok]
  decide +kernel
def t210378 : CertTree := (.conflictDup 1 4 7 10)
theorem t210378_ok : checkTreeNode 11 72 14 [1,10,4,8,0,5,2,13,6,3] [] [] t210378 = true := by
  decide +kernel
def t210377 : CertTree := (.advance 1 3 t221518)
theorem t210377_ok : checkTreeNode 11 72 14 [1,10,4,8,13,5,2,0,6,3] [] [] t210377 = true := by
  dsimp only [t210377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221518_ok]
  decide +kernel
def t210376 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t210376_ok : checkTreeNode 11 72 14 [1,10,4,8,0,5,2,0,6,3] [13] [] t210376 = true := by
  decide +kernel
def t210375 : CertTree := (.advance 8 10 t221517)
theorem t210375_ok : checkTreeNode 11 72 14 [1,8,4,6,0,5,2,0,11,3] [] [] t210375 = true := by
  dsimp only [t210375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221517_ok]
  decide +kernel
def t210374 : CertTree := (.conflictDup 0 4 7 10)
theorem t210374_ok : checkTreeNode 11 72 14 [1,7,4,10,5,0,2,13,6,3] [] [] t210374 = true := by
  decide +kernel
def t210373 : CertTree := (.conflictDup 3 5 5 7)
theorem t210373_ok : checkTreeNode 11 72 14 [1,7,4,10,5,13,2,0,6,3] [] [] t210373 = true := by
  decide +kernel
def t210372 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t210372_ok : checkTreeNode 11 72 14 [1,7,4,10,5,0,2,0,6,3] [13] [] t210372 = true := by
  decide +kernel
def t210371 : CertTree := (.conflictDup 1 4 7 9)
theorem t210371_ok : checkTreeNode 11 72 14 [1,11,4,5,0,6,2,13,7,3] [] [] t210371 = true := by
  decide +kernel
def t210370 : CertTree := (.conflictDup 0 4 4 7)
theorem t210370_ok : checkTreeNode 11 72 14 [1,11,4,5,13,6,2,0,7,3] [] [] t210370 = true := by
  decide +kernel
def t210369 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t210369_ok : checkTreeNode 11 72 14 [1,11,4,5,0,6,2,0,7,3] [13] [] t210369 = true := by
  decide +kernel
def t188700 : CertTree := (.conflictDup 4 7 7 10)
theorem t188700_ok : checkTreeNode 11 72 13 [1,0,4,6,11,7,2,12,5,3] [] [] t188700 = true := by
  decide +kernel
def t188699 : CertTree := (.conflictDup 0 3 3 5)
theorem t188699_ok : checkTreeNode 11 72 13 [1,12,4,6,11,7,2,0,5,3] [] [] t188699 = true := by
  decide +kernel
def t188698 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t188698_ok : checkTreeNode 11 72 13 [1,0,4,6,11,7,2,0,5,3] [12] [] t188698 = true := by
  decide +kernel
def t188697 : CertTree := (.branch false t210389 [(4,t210390),(7,t210391)])
theorem t188697_ok : checkTreeNode 11 72 13 [1,11,4,6,0,7,2,0,5,3] [] [] t188697 = true := by
  dsimp only [t188697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210389_ok,t210390_ok,t210391_ok]
  decide +kernel
def t188696 : CertTree := (.branch false t210386 [(3,t210387),(5,t210388)])
theorem t188696_ok : checkTreeNode 11 72 13 [1,6,4,0,9,0,2,12,5,3] [] [] t188696 = true := by
  dsimp only [t188696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210386_ok,t210387_ok,t210388_ok]
  decide +kernel
def t188695 : CertTree := (.branch false t210383 [(3,t210384),(7,t210385)])
theorem t188695_ok : checkTreeNode 11 72 13 [1,6,4,0,9,12,2,0,5,3] [] [] t188695 = true := by
  dsimp only [t188695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210383_ok,t210384_ok,t210385_ok]
  decide +kernel
def t188694 : CertTree := (.branch false t210380 [(5,t210381),(7,t210382)])
theorem t188694_ok : checkTreeNode 11 72 13 [1,6,4,12,9,0,2,0,5,3] [] [] t188694 = true := by
  dsimp only [t188694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210380_ok,t210381_ok,t210382_ok]
  decide +kernel
def t188693 : CertTree := (.dual 7 [(1,p 0x2a520e44731468a41842082102)] [])
theorem t188693_ok : checkTreeNode 11 72 13 [1,6,4,0,9,0,2,0,5,3] [12] [] t188693 = true := by
  decide +kernel
def t188692 : CertTree := (.conflictDup 0 4 7 10)
theorem t188692_ok : checkTreeNode 11 72 13 [1,6,4,9,0,0,2,12,5,3] [] [] t188692 = true := by
  decide +kernel
def t188691 : CertTree := (.dual 10000 [(3333,p 0x4c841c294a),(6667,p 0x294a)] [])
theorem t188691_ok : checkTreeNode 11 72 13 [1,6,4,9,0,12,2,0,5,3] [] [] t188691 = true := by
  decide +kernel
def t188690 : CertTree := (.advance 2 4 t210379)
theorem t188690_ok : checkTreeNode 11 72 13 [1,6,4,9,12,0,2,0,5,3] [] [] t188690 = true := by
  dsimp only [t188690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210379_ok]
  decide +kernel
def t188689 : CertTree := (.dual 5 [(1,p 0x54941c398c),(3,p 0x318c)] [])
theorem t188689_ok : checkTreeNode 11 72 13 [1,6,4,9,0,0,2,0,5,3] [12] [] t188689 = true := by
  decide +kernel
def t188688 : CertTree := (.branch false t210376 [(4,t210377),(7,t210378)])
theorem t188688_ok : checkTreeNode 11 72 13 [1,10,4,8,0,5,2,0,6,3] [] [] t188688 = true := by
  dsimp only [t188688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210376_ok,t210377_ok,t210378_ok]
  decide +kernel
def t188687 : CertTree := (.advance 0 3 t210375)
theorem t188687_ok : checkTreeNode 11 72 13 [1,8,4,6,0,5,2,0,11,3] [] [] t188687 = true := by
  dsimp only [t188687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210375_ok]
  decide +kernel
def t188686 : CertTree := (.branch false t210372 [(5,t210373),(7,t210374)])
theorem t188686_ok : checkTreeNode 11 72 13 [1,7,4,10,5,0,2,0,6,3] [] [] t188686 = true := by
  dsimp only [t188686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210372_ok,t210373_ok,t210374_ok]
  decide +kernel
def t188685 : CertTree := (.branch false t210369 [(4,t210370),(7,t210371)])
theorem t188685_ok : checkTreeNode 11 72 13 [1,11,4,5,0,6,2,0,7,3] [] [] t188685 = true := by
  dsimp only [t188685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210369_ok,t210370_ok,t210371_ok]
  decide +kernel
def t158293 : CertTree := (.conflictDup 3 5 7 9)
theorem t158293_ok : checkTreeNode 11 72 12 [1,0,4,10,6,7,2,11,5,3] [] [] t158293 = true := by
  decide +kernel
def t158292 : CertTree := (.conflictDup 1 3 4 7)
theorem t158292_ok : checkTreeNode 11 72 12 [1,11,4,10,6,7,2,0,5,3] [] [] t158292 = true := by
  decide +kernel
def t158291 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t158291_ok : checkTreeNode 11 72 12 [1,0,4,10,6,7,2,0,5,3] [11] [] t158291 = true := by
  decide +kernel
def t158290 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t158290_ok : checkTreeNode 11 72 12 [1,0,4,6,0,7,2,11,5,3] [] [] t158290 = true := by
  decide +kernel
def t158289 : CertTree := (.branch false t188698 [(1,t188699),(7,t188700)])
theorem t158289_ok : checkTreeNode 11 72 12 [1,0,4,6,11,7,2,0,5,3] [] [] t158289 = true := by
  dsimp only [t158289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188698_ok,t188699_ok,t188700_ok]
  decide +kernel
def t158288 : CertTree := (.advance 0 2 t188697)
theorem t158288_ok : checkTreeNode 11 72 12 [1,11,4,6,0,7,2,0,5,3] [] [] t158288 = true := by
  dsimp only [t158288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188697_ok]
  decide +kernel
def t158287 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t158287_ok : checkTreeNode 11 72 12 [1,0,4,6,0,7,2,0,5,3] [11] [] t158287 = true := by
  decide +kernel
def t158286 : CertTree := (.branch false t188693 [(3,t188694),(5,t188695),(7,t188696)])
theorem t158286_ok : checkTreeNode 11 72 12 [1,6,4,0,9,0,2,0,5,3] [] [] t158286 = true := by
  dsimp only [t158286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188693_ok,t188694_ok,t188695_ok,t188696_ok]
  decide +kernel
def t158285 : CertTree := (.branch false t188689 [(4,t188690),(5,t188691),(7,t188692)])
theorem t158285_ok : checkTreeNode 11 72 12 [1,6,4,9,0,0,2,0,5,3] [] [] t158285 = true := by
  dsimp only [t158285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188689_ok,t188690_ok,t188691_ok,t188692_ok]
  decide +kernel
def t158284 : CertTree := (.conflictDup 2 5 6 10)
theorem t158284_ok : checkTreeNode 11 72 12 [1,0,4,10,8,5,2,11,6,3] [] [] t158284 = true := by
  decide +kernel
def t158283 : CertTree := (.conflictDup 1 3 4 7)
theorem t158283_ok : checkTreeNode 11 72 12 [1,11,4,10,8,5,2,0,6,3] [] [] t158283 = true := by
  decide +kernel
def t158282 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t158282_ok : checkTreeNode 11 72 12 [1,0,4,10,8,5,2,0,6,3] [11] [] t158282 = true := by
  decide +kernel
def t158281 : CertTree := (.conflictDup 4 7 7 9)
theorem t158281_ok : checkTreeNode 11 72 12 [1,0,4,8,10,5,2,11,6,3] [] [] t158281 = true := by
  decide +kernel
def t158280 : CertTree := (.conflictDup 1 3 4 6)
theorem t158280_ok : checkTreeNode 11 72 12 [1,11,4,8,10,5,2,0,6,3] [] [] t158280 = true := by
  decide +kernel
def t158279 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t158279_ok : checkTreeNode 11 72 12 [1,0,4,8,10,5,2,0,6,3] [11] [] t158279 = true := by
  decide +kernel
def t158278 : CertTree := (.advance 2 4 t188688)
theorem t158278_ok : checkTreeNode 11 72 12 [1,10,4,8,0,5,2,0,6,3] [] [] t158278 = true := by
  dsimp only [t158278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188688_ok]
  decide +kernel
def t158277 : CertTree := (.advance 1 3 t188687)
theorem t158277_ok : checkTreeNode 11 72 12 [1,8,4,6,0,5,2,0,11,3] [] [] t158277 = true := by
  dsimp only [t158277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188687_ok]
  decide +kernel
def t158276 : CertTree := (.conflictDup 0 3 6 8)
theorem t158276_ok : checkTreeNode 11 72 12 [1,8,4,6,0,5,2,11,0,3] [] [] t158276 = true := by
  decide +kernel
def t158275 : CertTree := (.conflictDup 1 4 4 7)
theorem t158275_ok : checkTreeNode 11 72 12 [1,8,4,6,11,5,2,0,0,3] [] [] t158275 = true := by
  decide +kernel
def t158274 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t158274_ok : checkTreeNode 11 72 12 [1,8,4,6,0,5,2,0,0,3] [11] [] t158274 = true := by
  decide +kernel
def t158273 : CertTree := (.advance 0 3 t188686)
theorem t158273_ok : checkTreeNode 11 72 12 [1,7,4,10,5,0,2,0,6,3] [] [] t158273 = true := by
  dsimp only [t158273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188686_ok]
  decide +kernel
def t158272 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t158272_ok : checkTreeNode 11 72 12 [1,0,4,5,0,6,2,11,7,3] [] [] t158272 = true := by
  decide +kernel
def t158271 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t158271_ok : checkTreeNode 11 72 12 [1,0,4,5,11,6,2,0,7,3] [] [] t158271 = true := by
  decide +kernel
def t158270 : CertTree := (.advance 0 2 t188685)
theorem t158270_ok : checkTreeNode 11 72 12 [1,11,4,5,0,6,2,0,7,3] [] [] t158270 = true := by
  dsimp only [t158270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188685_ok]
  decide +kernel
def t158269 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t158269_ok : checkTreeNode 11 72 12 [1,0,4,5,0,6,2,0,7,3] [11] [] t158269 = true := by
  decide +kernel
def t121352 : CertTree := (.conflictDup 4 7 7 9)
theorem t121352_ok : checkTreeNode 11 72 11 [1,0,4,0,6,7,2,10,5,3] [] [] t121352 = true := by
  decide +kernel
def t121351 : CertTree := (.branch false t158291 [(1,t158292),(7,t158293)])
theorem t121351_ok : checkTreeNode 11 72 11 [1,0,4,10,6,7,2,0,5,3] [] [] t121351 = true := by
  dsimp only [t121351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158291_ok,t158292_ok,t158293_ok]
  decide +kernel
def t121350 : CertTree := (.conflictDup 0 3 4 7)
theorem t121350_ok : checkTreeNode 11 72 11 [1,10,4,0,6,7,2,0,5,3] [] [] t121350 = true := by
  decide +kernel
def t121349 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t121349_ok : checkTreeNode 11 72 11 [1,0,4,0,6,7,2,0,5,3] [10] [] t121349 = true := by
  decide +kernel
def t121348 : CertTree := (.branch false t158287 [(1,t158288),(4,t158289),(7,t158290)])
theorem t121348_ok : checkTreeNode 11 72 11 [1,0,4,6,0,7,2,0,5,3] [] [] t121348 = true := by
  dsimp only [t121348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158287_ok,t158288_ok,t158289_ok,t158290_ok]
  decide +kernel
def t121347 : CertTree := (.advance 0 3 t158286)
theorem t121347_ok : checkTreeNode 11 72 11 [1,6,4,0,9,0,2,0,5,3] [] [] t121347 = true := by
  dsimp only [t121347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158286_ok]
  decide +kernel
def t121346 : CertTree := (.advance 0 3 t158285)
theorem t121346_ok : checkTreeNode 11 72 11 [1,6,4,9,0,0,2,0,5,3] [] [] t121346 = true := by
  dsimp only [t121346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158285_ok]
  decide +kernel
def t121345 : CertTree := (.conflictDup 0 3 8 10)
theorem t121345_ok : checkTreeNode 11 72 11 [1,8,4,0,6,0,2,5,10,3] [] [] t121345 = true := by
  decide +kernel
def t121344 : CertTree := (.conflictDup 1 3 5 7)
theorem t121344_ok : checkTreeNode 11 72 11 [1,8,4,0,6,10,2,5,0,3] [] [] t121344 = true := by
  decide +kernel
def t121343 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t121343_ok : checkTreeNode 11 72 11 [1,8,4,10,6,0,2,5,0,3] [] [] t121343 = true := by
  decide +kernel
def t121342 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t121342_ok : checkTreeNode 11 72 11 [1,8,4,0,6,0,2,5,0,3] [10] [] t121342 = true := by
  decide +kernel
def t121341 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t121341_ok : checkTreeNode 11 72 11 [1,0,4,0,8,5,2,10,6,3] [] [] t121341 = true := by
  decide +kernel
def t121340 : CertTree := (.branch false t158282 [(1,t158283),(7,t158284)])
theorem t121340_ok : checkTreeNode 11 72 11 [1,0,4,10,8,5,2,0,6,3] [] [] t121340 = true := by
  dsimp only [t121340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158282_ok,t158283_ok,t158284_ok]
  decide +kernel
def t121339 : CertTree := (.conflictDup 0 3 4 7)
theorem t121339_ok : checkTreeNode 11 72 11 [1,10,4,0,8,5,2,0,6,3] [] [] t121339 = true := by
  decide +kernel
def t121338 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t121338_ok : checkTreeNode 11 72 11 [1,0,4,0,8,5,2,0,6,3] [10] [] t121338 = true := by
  decide +kernel
def t121337 : CertTree := (.conflictDup 2 4 6 8)
theorem t121337_ok : checkTreeNode 11 72 11 [1,0,4,8,0,5,2,10,6,3] [] [] t121337 = true := by
  decide +kernel
def t121336 : CertTree := (.branch false t158279 [(1,t158280),(7,t158281)])
theorem t121336_ok : checkTreeNode 11 72 11 [1,0,4,8,10,5,2,0,6,3] [] [] t121336 = true := by
  dsimp only [t121336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158279_ok,t158280_ok,t158281_ok]
  decide +kernel
def t121335 : CertTree := (.advance 0 2 t158278)
theorem t121335_ok : checkTreeNode 11 72 11 [1,10,4,8,0,5,2,0,6,3] [] [] t121335 = true := by
  dsimp only [t121335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158278_ok]
  decide +kernel
def t121334 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t121334_ok : checkTreeNode 11 72 11 [1,0,4,8,0,5,2,0,6,3] [10] [] t121334 = true := by
  decide +kernel
def t121333 : CertTree := (.branch false t158274 [(4,t158275),(7,t158276),(8,t158277)])
theorem t121333_ok : checkTreeNode 11 72 11 [1,8,4,6,0,5,2,0,0,3] [] [] t121333 = true := by
  dsimp only [t121333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158274_ok,t158275_ok,t158276_ok,t158277_ok]
  decide +kernel
def t121332 : CertTree := (.conflictDup 0 3 6 8)
theorem t121332_ok : checkTreeNode 11 72 11 [1,7,4,0,5,0,2,10,6,3] [] [] t121332 = true := by
  decide +kernel
def t121331 : CertTree := (.conflictDup 0 3 5 7)
theorem t121331_ok : checkTreeNode 11 72 11 [1,7,4,0,5,10,2,0,6,3] [] [] t121331 = true := by
  decide +kernel
def t121330 : CertTree := (.advance 1 3 t158273)
theorem t121330_ok : checkTreeNode 11 72 11 [1,7,4,10,5,0,2,0,6,3] [] [] t121330 = true := by
  dsimp only [t121330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158273_ok]
  decide +kernel
def t121329 : CertTree := (.dual 4 [(1,p 0xa90838f1cc5162906)] [])
theorem t121329_ok : checkTreeNode 11 72 11 [1,7,4,0,5,0,2,0,6,3] [10] [] t121329 = true := by
  decide +kernel
def t121328 : CertTree := (.conflictDup 2 5 7 9)
theorem t121328_ok : checkTreeNode 11 72 11 [1,0,4,5,7,0,2,6,10,3] [] [] t121328 = true := by
  decide +kernel
def t121327 : CertTree := (.conflictDup 3 5 5 7)
theorem t121327_ok : checkTreeNode 11 72 11 [1,0,4,5,7,10,2,6,0,3] [] [] t121327 = true := by
  decide +kernel
def t121326 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t121326_ok : checkTreeNode 11 72 11 [1,10,4,5,7,0,2,6,0,3] [] [] t121326 = true := by
  decide +kernel
def t121325 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t121325_ok : checkTreeNode 11 72 11 [1,0,4,5,7,0,2,6,0,3] [10] [] t121325 = true := by
  decide +kernel
def t121324 : CertTree := (.branch false t158269 [(1,t158270),(4,t158271),(7,t158272)])
theorem t121324_ok : checkTreeNode 11 72 11 [1,0,4,5,0,6,2,0,7,3] [] [] t121324 = true := by
  dsimp only [t121324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158269_ok,t158270_ok,t158271_ok,t158272_ok]
  decide +kernel
def t82729 : CertTree := (.branch false t121349 [(1,t121350),(3,t121351),(7,t121352)])
theorem t82729_ok : checkTreeNode 11 72 10 [1,0,4,0,6,7,2,0,5,3] [] [] t82729 = true := by
  dsimp only [t82729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121349_ok,t121350_ok,t121351_ok,t121352_ok]
  decide +kernel
def t82728 : CertTree := (.conflictDup 2 5 7 10)
theorem t82728_ok : checkTreeNode 11 72 10 [1,0,4,7,6,0,2,9,5,3] [] [] t82728 = true := by
  decide +kernel
def t82727 : CertTree := (.conflictDup 2 4 5 7)
theorem t82727_ok : checkTreeNode 11 72 10 [1,0,4,7,6,9,2,0,5,3] [] [] t82727 = true := by
  decide +kernel
def t82726 : CertTree := (.conflictDup 1 3 3 5)
theorem t82726_ok : checkTreeNode 11 72 10 [1,9,4,7,6,0,2,0,5,3] [] [] t82726 = true := by
  decide +kernel
def t82725 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82725_ok : checkTreeNode 11 72 10 [1,0,4,7,6,0,2,0,5,3] [9] [] t82725 = true := by
  decide +kernel
def t82724 : CertTree := (.advance 2 4 t121348)
theorem t82724_ok : checkTreeNode 11 72 10 [1,0,4,6,0,7,2,0,5,3] [] [] t82724 = true := by
  dsimp only [t82724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121348_ok]
  decide +kernel
def t82723 : CertTree := (.conflictDup 2 5 7 10)
theorem t82723_ok : checkTreeNode 11 72 10 [1,0,4,6,7,0,2,9,5,3] [] [] t82723 = true := by
  decide +kernel
def t82722 : CertTree := (.dual 10002 [(714,p 0x2a520e2506162882),(715,p 0x152907122082)] [])
theorem t82722_ok : checkTreeNode 11 72 10 [1,0,4,6,7,9,2,0,5,3] [] [] t82722 = true := by
  decide +kernel
def t82721 : CertTree := (.conflictDup 1 3 3 5)
theorem t82721_ok : checkTreeNode 11 72 10 [1,9,4,6,7,0,2,0,5,3] [] [] t82721 = true := by
  decide +kernel
def t82720 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82720_ok : checkTreeNode 11 72 10 [1,0,4,6,7,0,2,0,5,3] [9] [] t82720 = true := by
  decide +kernel
def t82719 : CertTree := (.conflictDup 0 3 6 8)
theorem t82719_ok : checkTreeNode 11 72 10 [1,6,4,0,0,0,2,9,5,3] [] [] t82719 = true := by
  decide +kernel
def t82718 : CertTree := (.conflictDup 0 3 5 7)
theorem t82718_ok : checkTreeNode 11 72 10 [1,6,4,0,0,9,2,0,5,3] [] [] t82718 = true := by
  decide +kernel
def t82717 : CertTree := (.advance 1 3 t121347)
theorem t82717_ok : checkTreeNode 11 72 10 [1,6,4,0,9,0,2,0,5,3] [] [] t82717 = true := by
  dsimp only [t82717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121347_ok]
  decide +kernel
def t82716 : CertTree := (.advance 1 3 t121346)
theorem t82716_ok : checkTreeNode 11 72 10 [1,6,4,9,0,0,2,0,5,3] [] [] t82716 = true := by
  dsimp only [t82716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121346_ok]
  decide +kernel
def t82715 : CertTree := (.dual 7 [(1,p 0x54a41c89e68a41842082102)] [])
theorem t82715_ok : checkTreeNode 11 72 10 [1,6,4,0,0,0,2,0,5,3] [9] [] t82715 = true := by
  decide +kernel
def t82714 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t82714_ok : checkTreeNode 11 72 10 [1,0,4,0,0,6,2,5,9,3] [] [] t82714 = true := by
  decide +kernel
def t82713 : CertTree := (.dual 8 [(1,p 0x2a5250292714930f1483122082)] [])
theorem t82713_ok : checkTreeNode 11 72 10 [1,0,4,0,9,6,2,5,0,3] [] [] t82713 = true := by
  decide +kernel
def t82712 : CertTree := (.conflictDup 2 4 5 8)
theorem t82712_ok : checkTreeNode 11 72 10 [1,0,4,9,0,6,2,5,0,3] [] [] t82712 = true := by
  decide +kernel
def t82711 : CertTree := (.conflictDup 1 3 5 8)
theorem t82711_ok : checkTreeNode 11 72 10 [1,9,4,0,0,6,2,5,0,3] [] [] t82711 = true := by
  decide +kernel
def t82710 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t82710_ok : checkTreeNode 11 72 10 [1,0,4,0,0,6,2,5,0,3] [9] [] t82710 = true := by
  decide +kernel
def t82709 : CertTree := (.conflictDup 2 4 8 10)
theorem t82709_ok : checkTreeNode 11 72 10 [1,0,4,8,6,0,2,5,9,3] [] [] t82709 = true := by
  decide +kernel
def t82708 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t82708_ok : checkTreeNode 11 72 10 [1,0,4,8,6,9,2,5,0,3] [] [] t82708 = true := by
  decide +kernel
def t82707 : CertTree := (.conflictDup 0 3 3 5)
theorem t82707_ok : checkTreeNode 11 72 10 [1,9,4,8,6,0,2,5,0,3] [] [] t82707 = true := by
  decide +kernel
def t82706 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t82706_ok : checkTreeNode 11 72 10 [1,0,4,8,6,0,2,5,0,3] [9] [] t82706 = true := by
  decide +kernel
def t82705 : CertTree := (.branch false t121342 [(3,t121343),(5,t121344),(8,t121345)])
theorem t82705_ok : checkTreeNode 11 72 10 [1,8,4,0,6,0,2,5,0,3] [] [] t82705 = true := by
  dsimp only [t82705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121342_ok,t121343_ok,t121344_ok,t121345_ok]
  decide +kernel
def t82704 : CertTree := (.branch false t121338 [(1,t121339),(3,t121340),(7,t121341)])
theorem t82704_ok : checkTreeNode 11 72 10 [1,0,4,0,8,5,2,0,6,3] [] [] t82704 = true := by
  dsimp only [t82704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121338_ok,t121339_ok,t121340_ok,t121341_ok]
  decide +kernel
def t82703 : CertTree := (.branch false t121334 [(1,t121335),(4,t121336),(7,t121337)])
theorem t82703_ok : checkTreeNode 11 72 10 [1,0,4,8,0,5,2,0,6,3] [] [] t82703 = true := by
  dsimp only [t82703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121334_ok,t121335_ok,t121336_ok,t121337_ok]
  decide +kernel
def t82702 : CertTree := (.conflictDup 6 8 8 10)
theorem t82702_ok : checkTreeNode 11 72 10 [1,0,4,6,0,5,2,9,8,3] [] [] t82702 = true := by
  decide +kernel
def t82701 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882),(1,p 0xa1082)] [])
theorem t82701_ok : checkTreeNode 11 72 10 [1,0,4,6,9,5,2,0,8,3] [] [] t82701 = true := by
  decide +kernel
def t82700 : CertTree := (.conflictDup 0 2 2 4)
theorem t82700_ok : checkTreeNode 11 72 10 [1,9,4,6,0,5,2,0,8,3] [] [] t82700 = true := by
  decide +kernel
def t82699 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82699_ok : checkTreeNode 11 72 10 [1,0,4,6,0,5,2,0,8,3] [9] [] t82699 = true := by
  decide +kernel
def t82698 : CertTree := (.advance 2 4 t121333)
theorem t82698_ok : checkTreeNode 11 72 10 [1,8,4,6,0,5,2,0,0,3] [] [] t82698 = true := by
  dsimp only [t82698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121333_ok]
  decide +kernel
def t82697 : CertTree := (.branch false t121329 [(3,t121330),(5,t121331),(7,t121332)])
theorem t82697_ok : checkTreeNode 11 72 10 [1,7,4,0,5,0,2,0,6,3] [] [] t82697 = true := by
  dsimp only [t82697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121329_ok,t121330_ok,t121331_ok,t121332_ok]
  decide +kernel
def t82696 : CertTree := (.conflictDup 3 5 8 10)
theorem t82696_ok : checkTreeNode 11 72 10 [1,0,4,7,5,0,2,6,9,3] [] [] t82696 = true := by
  decide +kernel
def t82695 : CertTree := (.conflictDup 2 4 5 7)
theorem t82695_ok : checkTreeNode 11 72 10 [1,0,4,7,5,9,2,6,0,3] [] [] t82695 = true := by
  decide +kernel
def t82694 : CertTree := (.dual 10003 [(417,p 0x54a4a0524e4c83143988),(833,p 0x2a5250292722398a),(417,p 0x2a5250252722398a)] [])
theorem t82694_ok : checkTreeNode 11 72 10 [1,9,4,7,5,0,2,6,0,3] [] [] t82694 = true := by
  decide +kernel
def t82693 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t82693_ok : checkTreeNode 11 72 10 [1,0,4,7,5,0,2,6,0,3] [9] [] t82693 = true := by
  decide +kernel
def t82692 : CertTree := (.conflictDup 4 6 6 8)
theorem t82692_ok : checkTreeNode 11 72 10 [1,0,4,0,5,6,2,9,7,3] [] [] t82692 = true := by
  decide +kernel
def t82691 : CertTree := (.conflictDup 2 4 4 7)
theorem t82691_ok : checkTreeNode 11 72 10 [1,0,4,9,5,6,2,0,7,3] [] [] t82691 = true := by
  decide +kernel
def t82690 : CertTree := (.conflictDup 0 2 8 10)
theorem t82690_ok : checkTreeNode 11 72 10 [1,9,4,0,5,6,2,0,7,3] [] [] t82690 = true := by
  decide +kernel
def t82689 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t82689_ok : checkTreeNode 11 72 10 [1,0,4,0,5,6,2,0,7,3] [9] [] t82689 = true := by
  decide +kernel
def t82688 : CertTree := (.branch false t121325 [(1,t121326),(5,t121327),(8,t121328)])
theorem t82688_ok : checkTreeNode 11 72 10 [1,0,4,5,7,0,2,6,0,3] [] [] t82688 = true := by
  dsimp only [t82688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121325_ok,t121326_ok,t121327_ok,t121328_ok]
  decide +kernel
def t82687 : CertTree := (.advance 8 10 t121324)
theorem t82687_ok : checkTreeNode 11 72 10 [1,0,4,5,0,6,2,0,7,3] [] [] t82687 = true := by
  dsimp only [t82687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121324_ok]
  decide +kernel
def t48808 : CertTree := (.advance 5 7 t82729)
theorem t48808_ok : checkTreeNode 11 72 9 [1,0,4,0,6,7,2,0,5,3] [] [] t48808 = true := by
  dsimp only [t48808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82729_ok]
  decide +kernel
def t48807 : CertTree := (.branch false t82725 [(1,t82726),(5,t82727),(7,t82728)])
theorem t48807_ok : checkTreeNode 11 72 9 [1,0,4,7,6,0,2,0,5,3] [] [] t48807 = true := by
  dsimp only [t48807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82725_ok,t82726_ok,t82727_ok,t82728_ok]
  decide +kernel
def t48806 : CertTree := (.advance 5 7 t82724)
theorem t48806_ok : checkTreeNode 11 72 9 [1,0,4,6,0,7,2,0,5,3] [] [] t48806 = true := by
  dsimp only [t48806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82724_ok]
  decide +kernel
def t48805 : CertTree := (.branch false t82720 [(1,t82721),(5,t82722),(7,t82723)])
theorem t48805_ok : checkTreeNode 11 72 9 [1,0,4,6,7,0,2,0,5,3] [] [] t48805 = true := by
  dsimp only [t48805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82720_ok,t82721_ok,t82722_ok,t82723_ok]
  decide +kernel
def t48804 : CertTree := (.branch false t82715 [(3,t82716),(4,t82717),(5,t82718),(7,t82719)])
theorem t48804_ok : checkTreeNode 11 72 9 [1,6,4,0,0,0,2,0,5,3] [] [] t48804 = true := by
  dsimp only [t48804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82715_ok,t82716_ok,t82717_ok,t82718_ok,t82719_ok]
  decide +kernel
def t48803 : CertTree := (.branch false t82710 [(1,t82711),(3,t82712),(4,t82713),(8,t82714)])
theorem t48803_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,2,5,0,3] [] [] t48803 = true := by
  dsimp only [t48803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82710_ok,t82711_ok,t82712_ok,t82713_ok,t82714_ok]
  decide +kernel
def t48802 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t48802_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,2,5,8,3] [] [] t48802 = true := by
  decide +kernel
def t48801 : CertTree := (.dual 10002 [(476,p 0x54a4a0524e29261292911c83162882),(953,p 0x15292814938b14830e1882),(1190,p 0xa1082)] [])
theorem t48801_ok : checkTreeNode 11 72 9 [1,0,4,0,6,8,2,5,0,3] [] [] t48801 = true := by
  decide +kernel
def t48800 : CertTree := (.branch false t82706 [(1,t82707),(5,t82708),(8,t82709)])
theorem t48800_ok : checkTreeNode 11 72 9 [1,0,4,8,6,0,2,5,0,3] [] [] t48800 = true := by
  dsimp only [t48800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82706_ok,t82707_ok,t82708_ok,t82709_ok]
  decide +kernel
def t48799 : CertTree := (.advance 0 2 t82705)
theorem t48799_ok : checkTreeNode 11 72 9 [1,8,4,0,6,0,2,5,0,3] [] [] t48799 = true := by
  dsimp only [t48799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82705_ok]
  decide +kernel
def t48798 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t48798_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,2,5,0,3] [8] [] t48798 = true := by
  decide +kernel
def t48797 : CertTree := (.dual 9998 [(247,p 0x44d1483162882),(185,p 0x44b1483162882),(864,p 0x44b1483122082),(185,p 0x3cb1483122082),(62,p 0x14a50e1882)] [])
theorem t48797_ok : checkTreeNode 11 72 9 [1,0,4,0,0,5,2,8,6,3] [] [] t48797 = true := by
  decide +kernel
def t48796 : CertTree := (.advance 8 10 t82704)
theorem t48796_ok : checkTreeNode 11 72 9 [1,0,4,0,8,5,2,0,6,3] [] [] t48796 = true := by
  dsimp only [t48796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82704_ok]
  decide +kernel
def t48795 : CertTree := (.advance 8 10 t82703)
theorem t48795_ok : checkTreeNode 11 72 9 [1,0,4,8,0,5,2,0,6,3] [] [] t48795 = true := by
  dsimp only [t48795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82703_ok]
  decide +kernel
def t48794 : CertTree := (.conflictDup 0 2 8 10)
theorem t48794_ok : checkTreeNode 11 72 9 [1,8,4,0,0,5,2,0,6,3] [] [] t48794 = true := by
  decide +kernel
def t48793 : CertTree := (.dual 10005 [(556,p 0x54a41c520c44f1c831a2082),(1111,p 0x4c841c420c3c91083121882)] [])
theorem t48793_ok : checkTreeNode 11 72 9 [1,0,4,0,0,5,2,0,6,3] [8] [] t48793 = true := by
  decide +kernel
def t48792 : CertTree := (.conflictDup 4 6 8 10)
theorem t48792_ok : checkTreeNode 11 72 9 [1,0,4,0,6,5,2,0,8,3] [] [] t48792 = true := by
  decide +kernel
def t48791 : CertTree := (.dual 40 [(1,p 0x54a4a0524e29261492911c83162882),(2,p 0x54a4a0524e29261492911c83122082),(5,p 0x525210840e1882)] [])
theorem t48791_ok : checkTreeNode 11 72 9 [1,0,4,0,6,5,2,8,0,3] [] [] t48791 = true := by
  decide +kernel
def t48790 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t48790_ok : checkTreeNode 11 72 9 [1,0,4,8,6,5,2,0,0,3] [] [] t48790 = true := by
  decide +kernel
def t48789 : CertTree := (.conflictDup 0 3 4 7)
theorem t48789_ok : checkTreeNode 11 72 9 [1,8,4,0,6,5,2,0,0,3] [] [] t48789 = true := by
  decide +kernel
def t48788 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t48788_ok : checkTreeNode 11 72 9 [1,0,4,0,6,5,2,0,0,3] [8] [] t48788 = true := by
  decide +kernel
def t48787 : CertTree := (.branch false t82699 [(1,t82700),(4,t82701),(7,t82702)])
theorem t48787_ok : checkTreeNode 11 72 9 [1,0,4,6,0,5,2,0,8,3] [] [] t48787 = true := by
  dsimp only [t48787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82699_ok,t82700_ok,t82701_ok,t82702_ok]
  decide +kernel
def t48786 : CertTree := (.conflictDup 2 4 6 8)
theorem t48786_ok : checkTreeNode 11 72 9 [1,0,4,6,0,5,2,8,0,3] [] [] t48786 = true := by
  decide +kernel
def t48785 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t48785_ok : checkTreeNode 11 72 9 [1,0,4,6,8,5,2,0,0,3] [] [] t48785 = true := by
  decide +kernel
def t48784 : CertTree := (.advance 0 2 t82698)
theorem t48784_ok : checkTreeNode 11 72 9 [1,8,4,6,0,5,2,0,0,3] [] [] t48784 = true := by
  dsimp only [t48784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82698_ok]
  decide +kernel
def t48783 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t48783_ok : checkTreeNode 11 72 9 [1,0,4,6,0,5,2,0,0,3] [8] [] t48783 = true := by
  decide +kernel
def t48782 : CertTree := (.conflictDup 2 5 6 9)
theorem t48782_ok : checkTreeNode 11 72 9 [1,0,4,7,5,0,2,8,6,3] [] [] t48782 = true := by
  decide +kernel
def t48781 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t48781_ok : checkTreeNode 11 72 9 [1,0,4,7,5,8,2,0,6,3] [] [] t48781 = true := by
  decide +kernel
def t48780 : CertTree := (.conflictDup 0 2 8 10)
theorem t48780_ok : checkTreeNode 11 72 9 [1,8,4,7,5,0,2,0,6,3] [] [] t48780 = true := by
  decide +kernel
def t48779 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t48779_ok : checkTreeNode 11 72 9 [1,0,4,7,5,0,2,0,6,3] [8] [] t48779 = true := by
  decide +kernel
def t48778 : CertTree := (.advance 8 10 t82697)
theorem t48778_ok : checkTreeNode 11 72 9 [1,7,4,0,5,0,2,0,6,3] [] [] t48778 = true := by
  dsimp only [t48778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82697_ok]
  decide +kernel
def t48777 : CertTree := (.branch false t82693 [(1,t82694),(5,t82695),(8,t82696)])
theorem t48777_ok : checkTreeNode 11 72 9 [1,0,4,7,5,0,2,6,0,3] [] [] t48777 = true := by
  dsimp only [t48777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82693_ok,t82694_ok,t82695_ok,t82696_ok]
  decide +kernel
def t48776 : CertTree := (.branch false t82689 [(1,t82690),(3,t82691),(7,t82692)])
theorem t48776_ok : checkTreeNode 11 72 9 [1,0,4,0,5,6,2,0,7,3] [] [] t48776 = true := by
  dsimp only [t48776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82689_ok,t82690_ok,t82691_ok,t82692_ok]
  decide +kernel
def t48775 : CertTree := (.conflictDup 3 5 8 10)
theorem t48775_ok : checkTreeNode 11 72 9 [1,0,4,6,5,0,2,7,8,3] [] [] t48775 = true := by
  decide +kernel
def t48774 : CertTree := (.conflictDup 2 4 5 7)
theorem t48774_ok : checkTreeNode 11 72 9 [1,0,4,6,5,8,2,7,0,3] [] [] t48774 = true := by
  decide +kernel
def t48773 : CertTree := (.conflictDup 0 2 6 8)
theorem t48773_ok : checkTreeNode 11 72 9 [1,8,4,6,5,0,2,7,0,3] [] [] t48773 = true := by
  decide +kernel
def t48772 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t48772_ok : checkTreeNode 11 72 9 [1,0,4,6,5,0,2,7,0,3] [8] [] t48772 = true := by
  decide +kernel
def t48771 : CertTree := (.conflictDup 0 3 8 10)
theorem t48771_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,2,0,8,3] [] [] t48771 = true := by
  decide +kernel
def t48770 : CertTree := (.conflictDup 1 3 6 8)
theorem t48770_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,2,8,0,3] [] [] t48770 = true := by
  decide +kernel
def t48769 : CertTree := (.conflictDup 1 3 5 7)
theorem t48769_ok : checkTreeNode 11 72 9 [1,6,4,0,5,8,2,0,0,3] [] [] t48769 = true := by
  decide +kernel
def t48768 : CertTree := (.dual 10 [(1,p 0xaaa520e4473143188),(1,p 0x55321071e398a)] [])
theorem t48768_ok : checkTreeNode 11 72 9 [1,6,4,8,5,0,2,0,0,3] [] [] t48768 = true := by
  decide +kernel
def t48767 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t48767_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,2,0,0,3] [8] [] t48767 = true := by
  decide +kernel
def t48766 : CertTree := (.advance 2 4 t82688)
theorem t48766_ok : checkTreeNode 11 72 9 [1,0,4,5,7,0,2,6,0,3] [] [] t48766 = true := by
  dsimp only [t48766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82688_ok]
  decide +kernel
def t48765 : CertTree := (.advance 2 4 t82687)
theorem t48765_ok : checkTreeNode 11 72 9 [1,0,4,5,0,6,2,0,7,3] [] [] t48765 = true := by
  dsimp only [t48765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82687_ok]
  decide +kernel
def t48764 : CertTree := (.conflictDup 6 8 8 10)
theorem t48764_ok : checkTreeNode 11 72 9 [1,0,4,5,6,0,2,8,7,3] [] [] t48764 = true := by
  decide +kernel
def t48763 : CertTree := (.conflictDup 5 7 8 10)
theorem t48763_ok : checkTreeNode 11 72 9 [1,0,4,5,6,8,2,0,7,3] [] [] t48763 = true := by
  decide +kernel
def t48762 : CertTree := (.conflictDup 0 2 2 4)
theorem t48762_ok : checkTreeNode 11 72 9 [1,8,4,5,6,0,2,0,7,3] [] [] t48762 = true := by
  decide +kernel
def t48761 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t48761_ok : checkTreeNode 11 72 9 [1,0,4,5,6,0,2,0,7,3] [8] [] t48761 = true := by
  decide +kernel
def t24691 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t24691_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,2,7,5,3] [] [] t24691 = true := by
  decide +kernel
def t24690 : CertTree := (.advance 8 10 t48808)
theorem t24690_ok : checkTreeNode 11 72 8 [1,0,4,0,6,7,2,0,5,3] [] [] t24690 = true := by
  dsimp only [t24690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48808_ok]
  decide +kernel
def t24689 : CertTree := (.advance 8 10 t48807)
theorem t24689_ok : checkTreeNode 11 72 8 [1,0,4,7,6,0,2,0,5,3] [] [] t24689 = true := by
  dsimp only [t24689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48807_ok]
  decide +kernel
def t24688 : CertTree := (.conflictDup 0 2 8 10)
theorem t24688_ok : checkTreeNode 11 72 8 [1,7,4,0,6,0,2,0,5,3] [] [] t24688 = true := by
  decide +kernel
def t24687 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t24687_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,2,0,5,3] [7] [] t24687 = true := by
  decide +kernel
def t24686 : CertTree := (.dual 4 [(1,p 0x89a294814a30e1882)] [])
theorem t24686_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,2,7,5,3] [] [] t24686 = true := by
  decide +kernel
def t24685 : CertTree := (.advance 8 10 t48806)
theorem t24685_ok : checkTreeNode 11 72 8 [1,0,4,6,0,7,2,0,5,3] [] [] t24685 = true := by
  dsimp only [t24685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48806_ok]
  decide +kernel
def t24684 : CertTree := (.advance 8 10 t48805)
theorem t24684_ok : checkTreeNode 11 72 8 [1,0,4,6,7,0,2,0,5,3] [] [] t24684 = true := by
  dsimp only [t24684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48805_ok]
  decide +kernel
def t24683 : CertTree := (.conflictDup 0 2 8 10)
theorem t24683_ok : checkTreeNode 11 72 8 [1,7,4,6,0,0,2,0,5,3] [] [] t24683 = true := by
  decide +kernel
def t24682 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t24682_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,2,0,5,3] [7] [] t24682 = true := by
  decide +kernel
def t24681 : CertTree := (.advance 8 10 t48804)
theorem t24681_ok : checkTreeNode 11 72 8 [1,6,4,0,0,0,2,0,5,3] [] [] t24681 = true := by
  dsimp only [t24681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48804_ok]
  decide +kernel
def t24680 : CertTree := (.advance 5 7 t48803)
theorem t24680_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,2,5,0,3] [] [] t24680 = true := by
  dsimp only [t24680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48803_ok]
  decide +kernel
def t24679 : CertTree := (.branch false t48798 [(1,t48799),(3,t48800),(5,t48801),(8,t48802)])
theorem t24679_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,2,5,0,3] [] [] t24679 = true := by
  dsimp only [t24679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48798_ok,t48799_ok,t48800_ok,t48801_ok,t48802_ok]
  decide +kernel
def t24678 : CertTree := (.branch false t48793 [(1,t48794),(3,t48795),(4,t48796),(7,t48797)])
theorem t24678_ok : checkTreeNode 11 72 8 [1,0,4,0,0,5,2,0,6,3] [] [] t24678 = true := by
  dsimp only [t24678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48793_ok,t48794_ok,t48795_ok,t48796_ok,t48797_ok]
  decide +kernel
def t24677 : CertTree := (.branch false t48788 [(1,t48789),(3,t48790),(7,t48791),(8,t48792)])
theorem t24677_ok : checkTreeNode 11 72 8 [1,0,4,0,6,5,2,0,0,3] [] [] t24677 = true := by
  dsimp only [t24677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48788_ok,t48789_ok,t48790_ok,t48791_ok,t48792_ok]
  decide +kernel
def t24676 : CertTree := (.branch false t48783 [(1,t48784),(4,t48785),(7,t48786),(8,t48787)])
theorem t24676_ok : checkTreeNode 11 72 8 [1,0,4,6,0,5,2,0,0,3] [] [] t24676 = true := by
  dsimp only [t24676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48783_ok,t48784_ok,t48785_ok,t48786_ok,t48787_ok]
  decide +kernel
def t24675 : CertTree := (.conflictDup 6 8 8 10)
theorem t24675_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,2,7,6,3] [] [] t24675 = true := by
  decide +kernel
def t24674 : CertTree := (.conflictDup 5 7 8 10)
theorem t24674_ok : checkTreeNode 11 72 8 [1,0,4,0,5,7,2,0,6,3] [] [] t24674 = true := by
  decide +kernel
def t24673 : CertTree := (.branch false t48779 [(1,t48780),(5,t48781),(7,t48782)])
theorem t24673_ok : checkTreeNode 11 72 8 [1,0,4,7,5,0,2,0,6,3] [] [] t24673 = true := by
  dsimp only [t24673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48779_ok,t48780_ok,t48781_ok,t48782_ok]
  decide +kernel
def t24672 : CertTree := (.advance 0 2 t48778)
theorem t24672_ok : checkTreeNode 11 72 8 [1,7,4,0,5,0,2,0,6,3] [] [] t24672 = true := by
  dsimp only [t24672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48778_ok]
  decide +kernel
def t24671 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t24671_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,2,0,6,3] [7] [] t24671 = true := by
  decide +kernel
def t24670 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t24670_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,2,6,7,3] [] [] t24670 = true := by
  decide +kernel
def t24669 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t24669_ok : checkTreeNode 11 72 8 [1,0,4,0,5,7,2,6,0,3] [] [] t24669 = true := by
  decide +kernel
def t24668 : CertTree := (.advance 6 8 t48777)
theorem t24668_ok : checkTreeNode 11 72 8 [1,0,4,7,5,0,2,6,0,3] [] [] t24668 = true := by
  dsimp only [t24668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48777_ok]
  decide +kernel
def t24667 : CertTree := (.conflictDup 0 2 6 8)
theorem t24667_ok : checkTreeNode 11 72 8 [1,7,4,0,5,0,2,6,0,3] [] [] t24667 = true := by
  decide +kernel
def t24666 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t24666_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,2,6,0,3] [7] [] t24666 = true := by
  decide +kernel
def t24665 : CertTree := (.advance 5 7 t48776)
theorem t24665_ok : checkTreeNode 11 72 8 [1,0,4,0,5,6,2,0,7,3] [] [] t24665 = true := by
  dsimp only [t24665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48776_ok]
  decide +kernel
def t24664 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t24664_ok : checkTreeNode 11 72 8 [1,0,4,0,5,6,2,7,0,3] [] [] t24664 = true := by
  decide +kernel
def t24663 : CertTree := (.conflictDup 2 4 4 6)
theorem t24663_ok : checkTreeNode 11 72 8 [1,0,4,7,5,6,2,0,0,3] [] [] t24663 = true := by
  decide +kernel
def t24662 : CertTree := (.conflictDup 0 2 5 7)
theorem t24662_ok : checkTreeNode 11 72 8 [1,7,4,0,5,6,2,0,0,3] [] [] t24662 = true := by
  decide +kernel
def t24661 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t24661_ok : checkTreeNode 11 72 8 [1,0,4,0,5,6,2,0,0,3] [7] [] t24661 = true := by
  decide +kernel
def t24660 : CertTree := (.conflictDup 2 4 8 10)
theorem t24660_ok : checkTreeNode 11 72 8 [1,0,4,6,5,0,2,0,7,3] [] [] t24660 = true := by
  decide +kernel
def t24659 : CertTree := (.branch false t48772 [(1,t48773),(5,t48774),(8,t48775)])
theorem t24659_ok : checkTreeNode 11 72 8 [1,0,4,6,5,0,2,7,0,3] [] [] t24659 = true := by
  dsimp only [t24659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48772_ok,t48773_ok,t48774_ok,t48775_ok]
  decide +kernel
def t24658 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t24658_ok : checkTreeNode 11 72 8 [1,0,4,6,5,7,2,0,0,3] [] [] t24658 = true := by
  decide +kernel
def t24657 : CertTree := (.conflictDup 1 3 3 5)
theorem t24657_ok : checkTreeNode 11 72 8 [1,7,4,6,5,0,2,0,0,3] [] [] t24657 = true := by
  decide +kernel
def t24656 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t24656_ok : checkTreeNode 11 72 8 [1,0,4,6,5,0,2,0,0,3] [7] [] t24656 = true := by
  decide +kernel
def t24655 : CertTree := (.branch false t48767 [(3,t48768),(5,t48769),(7,t48770),(8,t48771)])
theorem t24655_ok : checkTreeNode 11 72 8 [1,6,4,0,5,0,2,0,0,3] [] [] t24655 = true := by
  dsimp only [t24655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48767_ok,t48768_ok,t48769_ok,t48770_ok,t48771_ok]
  decide +kernel
def t24654 : CertTree := (.dual 4 [(1,p 0x89a294814a30e1882)] [])
theorem t24654_ok : checkTreeNode 11 72 8 [1,0,4,5,0,0,2,6,7,3] [] [] t24654 = true := by
  decide +kernel
def t24653 : CertTree := (.conflictDup 2 4 5 7)
theorem t24653_ok : checkTreeNode 11 72 8 [1,0,4,5,0,7,2,6,0,3] [] [] t24653 = true := by
  decide +kernel
def t24652 : CertTree := (.advance 6 8 t48766)
theorem t24652_ok : checkTreeNode 11 72 8 [1,0,4,5,7,0,2,6,0,3] [] [] t24652 = true := by
  dsimp only [t24652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48766_ok]
  decide +kernel
def t24651 : CertTree := (.conflictDup 0 2 6 8)
theorem t24651_ok : checkTreeNode 11 72 8 [1,7,4,5,0,0,2,6,0,3] [] [] t24651 = true := by
  decide +kernel
def t24650 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t24650_ok : checkTreeNode 11 72 8 [1,0,4,5,0,0,2,6,0,3] [7] [] t24650 = true := by
  decide +kernel
def t24649 : CertTree := (.advance 5 7 t48765)
theorem t24649_ok : checkTreeNode 11 72 8 [1,0,4,5,0,6,2,0,7,3] [] [] t24649 = true := by
  dsimp only [t24649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48765_ok]
  decide +kernel
def t24648 : CertTree := (.conflictDup 2 4 6 8)
theorem t24648_ok : checkTreeNode 11 72 8 [1,0,4,5,0,6,2,7,0,3] [] [] t24648 = true := by
  decide +kernel
def t24647 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t24647_ok : checkTreeNode 11 72 8 [1,0,4,5,7,6,2,0,0,3] [] [] t24647 = true := by
  decide +kernel
def t24646 : CertTree := (.conflictDup 0 2 5 7)
theorem t24646_ok : checkTreeNode 11 72 8 [1,7,4,5,0,6,2,0,0,3] [] [] t24646 = true := by
  decide +kernel
def t24645 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t24645_ok : checkTreeNode 11 72 8 [1,0,4,5,0,6,2,0,0,3] [7] [] t24645 = true := by
  decide +kernel
def t24644 : CertTree := (.branch false t48761 [(1,t48762),(5,t48763),(7,t48764)])
theorem t24644_ok : checkTreeNode 11 72 8 [1,0,4,5,6,0,2,0,7,3] [] [] t24644 = true := by
  dsimp only [t24644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48761_ok,t48762_ok,t48763_ok,t48764_ok]
  decide +kernel
def t24643 : CertTree := (.conflictDup 2 4 6 8)
theorem t24643_ok : checkTreeNode 11 72 8 [1,0,4,5,6,0,2,7,0,3] [] [] t24643 = true := by
  decide +kernel
def t24642 : CertTree := (.conflictDup 2 4 5 7)
theorem t24642_ok : checkTreeNode 11 72 8 [1,0,4,5,6,7,2,0,0,3] [] [] t24642 = true := by
  decide +kernel
def t24641 : CertTree := (.conflictDup 1 3 3 5)
theorem t24641_ok : checkTreeNode 11 72 8 [1,7,4,5,6,0,2,0,0,3] [] [] t24641 = true := by
  decide +kernel
def t24640 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t24640_ok : checkTreeNode 11 72 8 [1,0,4,5,6,0,2,0,0,3] [7] [] t24640 = true := by
  decide +kernel
def t9922 : CertTree := (.conflictDup 6 8 8 10)
theorem t9922_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,2,6,5,3] [] [] t9922 = true := by
  decide +kernel
def t9921 : CertTree := (.conflictDup 5 7 8 10)
theorem t9921_ok : checkTreeNode 11 72 7 [1,0,4,0,0,6,2,0,5,3] [] [] t9921 = true := by
  decide +kernel
def t9920 : CertTree := (.branch false t24687 [(1,t24688),(3,t24689),(5,t24690),(7,t24691)])
theorem t9920_ok : checkTreeNode 11 72 7 [1,0,4,0,6,0,2,0,5,3] [] [] t9920 = true := by
  dsimp only [t9920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24687_ok,t24688_ok,t24689_ok,t24690_ok,t24691_ok]
  decide +kernel
def t9919 : CertTree := (.branch false t24682 [(1,t24683),(4,t24684),(5,t24685),(7,t24686)])
theorem t9919_ok : checkTreeNode 11 72 7 [1,0,4,6,0,0,2,0,5,3] [] [] t9919 = true := by
  dsimp only [t9919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24682_ok,t24683_ok,t24684_ok,t24685_ok,t24686_ok]
  decide +kernel
def t9918 : CertTree := (.advance 0 2 t24681)
theorem t9918_ok : checkTreeNode 11 72 7 [1,6,4,0,0,0,2,0,5,3] [] [] t9918 = true := by
  dsimp only [t9918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24681_ok]
  decide +kernel
def t9917 : CertTree := (.dual 10001 [(1250,p 0xa9483913cd1483122082),(417,p 0x52103cd14840e1882),(416,p 0x34b10840a1082)] [])
theorem t9917_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,2,0,5,3] [6] [] t9917 = true := by
  decide +kernel
def t9916 : CertTree := (.dual 10000 [(833,p 0x113cb14830e1882),(834,p 0xf34b10830e1882),(833,p 0xf2cb10830a1082),(833,p 0x3cb14840a1082)] [])
theorem t9916_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,2,5,6,3] [] [] t9916 = true := by
  decide +kernel
def t9915 : CertTree := (.advance 6 8 t24680)
theorem t9915_ok : checkTreeNode 11 72 7 [1,0,4,0,0,6,2,5,0,3] [] [] t9915 = true := by
  dsimp only [t9915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24680_ok]
  decide +kernel
def t9914 : CertTree := (.advance 6 8 t24679)
theorem t9914_ok : checkTreeNode 11 72 7 [1,0,4,0,6,0,2,5,0,3] [] [] t9914 = true := by
  dsimp only [t9914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24679_ok]
  decide +kernel
def t9913 : CertTree := (.dual 10000 [(263,p 0xa94940a49caa241481ca3162882),(1316,p 0xa94940a49c89e294814a3122082)] [])
theorem t9913_ok : checkTreeNode 11 72 7 [1,0,4,6,0,0,2,5,0,3] [] [] t9913 = true := by
  decide +kernel
def t9912 : CertTree := (.conflictDup 0 2 6 8)
theorem t9912_ok : checkTreeNode 11 72 7 [1,6,4,0,0,0,2,5,0,3] [] [] t9912 = true := by
  decide +kernel
def t9911 : CertTree := (.dual 30 [(1,p 0x15292814939544f1883162882),(2,p 0x1529281493913cd1483122082),(2,p 0x2a52503cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t9911_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,2,5,0,3] [6] [] t9911 = true := by
  decide +kernel
def t9910 : CertTree := (.advance 5 7 t24678)
theorem t9910_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,2,0,6,3] [] [] t9910 = true := by
  dsimp only [t9910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24678_ok]
  decide +kernel
def t9909 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c44f1483122082),(1,p 0x525234910830e1882)] [])
theorem t9909_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,2,6,0,3] [] [] t9909 = true := by
  decide +kernel
def t9908 : CertTree := (.advance 5 7 t24677)
theorem t9908_ok : checkTreeNode 11 72 7 [1,0,4,0,6,5,2,0,0,3] [] [] t9908 = true := by
  dsimp only [t9908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24677_ok]
  decide +kernel
def t9907 : CertTree := (.advance 5 7 t24676)
theorem t9907_ok : checkTreeNode 11 72 7 [1,0,4,6,0,5,2,0,0,3] [] [] t9907 = true := by
  dsimp only [t9907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24676_ok]
  decide +kernel
def t9906 : CertTree := (.conflictDup 0 2 5 7)
theorem t9906_ok : checkTreeNode 11 72 7 [1,6,4,0,0,5,2,0,0,3] [] [] t9906 = true := by
  decide +kernel
def t9905 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t9905_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,2,0,0,3] [6] [] t9905 = true := by
  decide +kernel
def t9904 : CertTree := (.branch false t24671 [(1,t24672),(3,t24673),(5,t24674),(7,t24675)])
theorem t9904_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,2,0,6,3] [] [] t9904 = true := by
  dsimp only [t9904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24671_ok,t24672_ok,t24673_ok,t24674_ok,t24675_ok]
  decide +kernel
def t9903 : CertTree := (.branch false t24666 [(1,t24667),(3,t24668),(5,t24669),(8,t24670)])
theorem t9903_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,2,6,0,3] [] [] t9903 = true := by
  dsimp only [t9903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24666_ok,t24667_ok,t24668_ok,t24669_ok,t24670_ok]
  decide +kernel
def t9902 : CertTree := (.branch false t24661 [(1,t24662),(3,t24663),(7,t24664),(8,t24665)])
theorem t9902_ok : checkTreeNode 11 72 7 [1,0,4,0,5,6,2,0,0,3] [] [] t9902 = true := by
  dsimp only [t9902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24661_ok,t24662_ok,t24663_ok,t24664_ok,t24665_ok]
  decide +kernel
def t9901 : CertTree := (.branch false t24656 [(1,t24657),(5,t24658),(7,t24659),(8,t24660)])
theorem t9901_ok : checkTreeNode 11 72 7 [1,0,4,6,5,0,2,0,0,3] [] [] t9901 = true := by
  dsimp only [t9901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24656_ok,t24657_ok,t24658_ok,t24659_ok,t24660_ok]
  decide +kernel
def t9900 : CertTree := (.advance 0 2 t24655)
theorem t9900_ok : checkTreeNode 11 72 7 [1,6,4,0,5,0,2,0,0,3] [] [] t9900 = true := by
  dsimp only [t9900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24655_ok]
  decide +kernel
def t9899 : CertTree := (.dual 9998 [(217,p 0x1554a41c990628f1883162882),(1087,p 0x1554a41c88e628d1483122082),(435,p 0xa90840f18c50e1882)] [])
theorem t9899_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,2,0,0,3] [6] [] t9899 = true := by
  decide +kernel
def t9898 : CertTree := (.conflictDup 2 4 8 10)
theorem t9898_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,2,0,6,3] [] [] t9898 = true := by
  decide +kernel
def t9897 : CertTree := (.branch false t24650 [(1,t24651),(4,t24652),(5,t24653),(8,t24654)])
theorem t9897_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,2,6,0,3] [] [] t9897 = true := by
  dsimp only [t9897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24650_ok,t24651_ok,t24652_ok,t24653_ok,t24654_ok]
  decide +kernel
def t9896 : CertTree := (.branch false t24645 [(1,t24646),(4,t24647),(7,t24648),(8,t24649)])
theorem t9896_ok : checkTreeNode 11 72 7 [1,0,4,5,0,6,2,0,0,3] [] [] t9896 = true := by
  dsimp only [t9896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24645_ok,t24646_ok,t24647_ok,t24648_ok,t24649_ok]
  decide +kernel
def t9895 : CertTree := (.branch false t24640 [(1,t24641),(5,t24642),(7,t24643),(8,t24644)])
theorem t9895_ok : checkTreeNode 11 72 7 [1,0,4,5,6,0,2,0,0,3] [] [] t9895 = true := by
  dsimp only [t9895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24640_ok,t24641_ok,t24642_ok,t24643_ok,t24644_ok]
  decide +kernel
def t9894 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t9894_ok : checkTreeNode 11 72 7 [1,6,4,5,0,0,2,0,0,3] [] [] t9894 = true := by
  decide +kernel
def t9893 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t9893_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,2,0,0,3] [6] [] t9893 = true := by
  decide +kernel
def t3069 : CertTree := (.dual 10002 [(1364,p 0x2aa9483913c62905922082),(454,p 0x2a42103c629438a1082),(455,p 0x14948d14a50a1082)] [])
theorem t3069_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,2,0,0,3] [5] [] t3069 = true := by
  decide +kernel
def t3068 : CertTree := (.branch false t9917 [(1,t9918),(3,t9919),(4,t9920),(5,t9921),(7,t9922)])
theorem t3068_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,2,0,5,3] [] [] t3068 = true := by
  dsimp only [t3068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9917_ok,t9918_ok,t9919_ok,t9920_ok,t9921_ok,t9922_ok]
  decide +kernel
def t3067 : CertTree := (.branch false t9911 [(1,t9912),(3,t9913),(4,t9914),(5,t9915),(8,t9916)])
theorem t3067_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,2,5,0,3] [] [] t3067 = true := by
  dsimp only [t3067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9911_ok,t9912_ok,t9913_ok,t9914_ok,t9915_ok,t9916_ok]
  decide +kernel
def t3066 : CertTree := (.branch false t9905 [(1,t9906),(3,t9907),(4,t9908),(7,t9909),(8,t9910)])
theorem t3066_ok : checkTreeNode 11 72 6 [1,0,4,0,0,5,2,0,0,3] [] [] t3066 = true := by
  dsimp only [t3066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9905_ok,t9906_ok,t9907_ok,t9908_ok,t9909_ok,t9910_ok]
  decide +kernel
def t3065 : CertTree := (.branch false t9899 [(1,t9900),(3,t9901),(5,t9902),(7,t9903),(8,t9904)])
theorem t3065_ok : checkTreeNode 11 72 6 [1,0,4,0,5,0,2,0,0,3] [] [] t3065 = true := by
  dsimp only [t3065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9899_ok,t9900_ok,t9901_ok,t9902_ok,t9903_ok,t9904_ok]
  decide +kernel
def t3064 : CertTree := (.branch false t9893 [(1,t9894),(4,t9895),(5,t9896),(7,t9897),(8,t9898)])
theorem t3064_ok : checkTreeNode 11 72 6 [1,0,4,5,0,0,2,0,0,3] [] [] t3064 = true := by
  dsimp only [t3064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9893_ok,t9894_ok,t9895_ok,t9896_ok,t9897_ok,t9898_ok]
  decide +kernel
end Pure11L72
