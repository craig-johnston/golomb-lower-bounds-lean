import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230223 : CertTree := (.conflictDup 0 4 6 10)
theorem t230223_ok : checkTreeNode 11 72 18 [3,10,1,17,2,6,15,7,5,4] [] [] t230223 = true := by
  decide +kernel
def t230222 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t230222_ok : checkTreeNode 11 72 18 [3,10,1,0,2,6,15,7,5,4] [17] [] t230222 = true := by
  decide +kernel
def t229591 : CertTree := (.branch false t230222 [(3,t230223)])
theorem t229591_ok : checkTreeNode 11 72 17 [3,10,1,0,2,6,15,7,5,4] [] [] t229591 = true := by
  dsimp only [t229591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230222_ok,t230223_ok]
  decide +kernel
def t227974 : CertTree := (.advance 7 10 t229591)
theorem t227974_ok : checkTreeNode 11 72 16 [3,10,1,0,2,6,15,7,5,4] [] [] t227974 = true := by
  dsimp only [t227974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229591_ok]
  decide +kernel
def t227973 : CertTree := (.conflictDup 2 4 7 10)
theorem t227973_ok : checkTreeNode 11 72 16 [3,10,1,15,2,6,0,7,5,4] [] [] t227973 = true := by
  decide +kernel
def t227972 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t227972_ok : checkTreeNode 11 72 16 [3,10,1,0,2,6,0,7,5,4] [15] [] t227972 = true := by
  decide +kernel
def t227971 : CertTree := (.conflictDup 1 4 7 9)
theorem t227971_ok : checkTreeNode 11 72 16 [3,6,1,15,2,11,5,14,8,4] [] [] t227971 = true := by
  decide +kernel
def t227970 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227970_ok : checkTreeNode 11 72 16 [3,6,1,0,2,11,5,14,8,4] [15] [] t227970 = true := by
  decide +kernel
def t227969 : CertTree := (.conflictDup 1 4 7 10)
theorem t227969_ok : checkTreeNode 11 72 16 [3,5,1,15,2,11,12,7,10,4] [] [] t227969 = true := by
  decide +kernel
def t227968 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227968_ok : checkTreeNode 11 72 16 [3,5,1,0,2,11,12,7,10,4] [15] [] t227968 = true := by
  decide +kernel
def t227967 : CertTree := (.conflictDup 0 5 7 10)
theorem t227967_ok : checkTreeNode 11 72 16 [3,5,1,15,2,11,7,12,10,4] [] [] t227967 = true := by
  decide +kernel
def t227966 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227966_ok : checkTreeNode 11 72 16 [3,5,1,0,2,11,7,12,10,4] [15] [] t227966 = true := by
  decide +kernel
def t224826 : CertTree := (.branch false t227972 [(3,t227973),(6,t227974)])
theorem t224826_ok : checkTreeNode 11 72 15 [3,10,1,0,2,6,0,7,5,4] [] [] t224826 = true := by
  dsimp only [t224826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227972_ok,t227973_ok,t227974_ok]
  decide +kernel
def t224825 : CertTree := (.conflictDup 1 5 7 10)
theorem t224825_ok : checkTreeNode 11 72 15 [3,6,1,14,2,13,5,11,8,4] [] [] t224825 = true := by
  decide +kernel
def t224824 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224824_ok : checkTreeNode 11 72 15 [3,6,1,0,2,13,5,11,8,4] [14] [] t224824 = true := by
  decide +kernel
def t224823 : CertTree := (.branch false t227970 [(3,t227971)])
theorem t224823_ok : checkTreeNode 11 72 15 [3,6,1,0,2,11,5,14,8,4] [] [] t224823 = true := by
  dsimp only [t224823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227970_ok,t227971_ok]
  decide +kernel
def t224822 : CertTree := (.conflictDup 3 5 5 7)
theorem t224822_ok : checkTreeNode 11 72 15 [3,6,1,14,2,11,5,0,8,4] [] [] t224822 = true := by
  decide +kernel
def t224821 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t224821_ok : checkTreeNode 11 72 15 [3,6,1,0,2,11,5,0,8,4] [14] [] t224821 = true := by
  decide +kernel
def t224820 : CertTree := (.branch false t227968 [(3,t227969)])
theorem t224820_ok : checkTreeNode 11 72 15 [3,5,1,0,2,11,12,7,10,4] [] [] t224820 = true := by
  dsimp only [t224820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227968_ok,t227969_ok]
  decide +kernel
def t224819 : CertTree := (.branch false t227966 [(3,t227967)])
theorem t224819_ok : checkTreeNode 11 72 15 [3,5,1,0,2,11,7,12,10,4] [] [] t224819 = true := by
  dsimp only [t224819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227966_ok,t227967_ok]
  decide +kernel
def t217797 : CertTree := (.conflictDup 4 7 7 10)
theorem t217797_ok : checkTreeNode 11 72 14 [3,7,1,0,2,13,6,12,5,4] [] [] t217797 = true := by
  decide +kernel
def t217796 : CertTree := (.conflictDup 1 4 7 10)
theorem t217796_ok : checkTreeNode 11 72 14 [3,7,1,13,2,0,6,12,5,4] [] [] t217796 = true := by
  decide +kernel
def t217795 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217795_ok : checkTreeNode 11 72 14 [3,7,1,0,2,0,6,12,5,4] [13] [] t217795 = true := by
  decide +kernel
def t217794 : CertTree := (.conflictDup 5 7 7 9)
theorem t217794_ok : checkTreeNode 11 72 14 [3,7,1,0,2,12,6,13,5,4] [] [] t217794 = true := by
  decide +kernel
def t217793 : CertTree := (.conflictDup 2 4 4 6)
theorem t217793_ok : checkTreeNode 11 72 14 [3,7,1,13,2,12,6,0,5,4] [] [] t217793 = true := by
  decide +kernel
def t217792 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t217792_ok : checkTreeNode 11 72 14 [3,7,1,0,2,12,6,0,5,4] [13] [] t217792 = true := by
  decide +kernel
def t217791 : CertTree := (.advance 0 3 t224826)
theorem t217791_ok : checkTreeNode 11 72 14 [3,10,1,0,2,6,0,7,5,4] [] [] t217791 = true := by
  dsimp only [t217791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224826_ok]
  decide +kernel
def t217790 : CertTree := (.branch false t224824 [(3,t224825)])
theorem t217790_ok : checkTreeNode 11 72 14 [3,6,1,0,2,13,5,11,8,4] [] [] t217790 = true := by
  dsimp only [t217790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224824_ok,t224825_ok]
  decide +kernel
def t217789 : CertTree := (.conflictDup 0 4 7 10)
theorem t217789_ok : checkTreeNode 11 72 14 [3,6,1,13,2,0,5,11,8,4] [] [] t217789 = true := by
  decide +kernel
def t217788 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217788_ok : checkTreeNode 11 72 14 [3,6,1,0,2,0,5,11,8,4] [13] [] t217788 = true := by
  decide +kernel
def t217787 : CertTree := (.branch false t224821 [(3,t224822),(7,t224823)])
theorem t217787_ok : checkTreeNode 11 72 14 [3,6,1,0,2,11,5,0,8,4] [] [] t217787 = true := by
  dsimp only [t217787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224821_ok,t224822_ok,t224823_ok]
  decide +kernel
def t217786 : CertTree := (.conflictDup 4 7 7 10)
theorem t217786_ok : checkTreeNode 11 72 14 [3,8,1,0,2,5,13,6,10,4] [] [] t217786 = true := by
  decide +kernel
def t217785 : CertTree := (.conflictDup 2 4 8 10)
theorem t217785_ok : checkTreeNode 11 72 14 [3,8,1,13,2,5,0,6,10,4] [] [] t217785 = true := by
  decide +kernel
def t217784 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t217784_ok : checkTreeNode 11 72 14 [3,8,1,0,2,5,0,6,10,4] [13] [] t217784 = true := by
  decide +kernel
def t217783 : CertTree := (.advance 8 10 t224820)
theorem t217783_ok : checkTreeNode 11 72 14 [3,5,1,0,2,11,12,7,10,4] [] [] t217783 = true := by
  dsimp only [t217783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224820_ok]
  decide +kernel
def t217782 : CertTree := (.advance 8 10 t224819)
theorem t217782_ok : checkTreeNode 11 72 14 [3,5,1,0,2,11,7,12,10,4] [] [] t217782 = true := by
  dsimp only [t217782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224819_ok]
  decide +kernel
def t203400 : CertTree := (.branch false t217795 [(3,t217796),(5,t217797)])
theorem t203400_ok : checkTreeNode 11 72 13 [3,7,1,0,2,0,6,12,5,4] [] [] t203400 = true := by
  dsimp only [t203400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217795_ok,t217796_ok,t217797_ok]
  decide +kernel
def t203399 : CertTree := (.branch false t217792 [(3,t217793),(7,t217794)])
theorem t203399_ok : checkTreeNode 11 72 13 [3,7,1,0,2,12,6,0,5,4] [] [] t203399 = true := by
  dsimp only [t203399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217792_ok,t217793_ok,t217794_ok]
  decide +kernel
def t203398 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t203398_ok : checkTreeNode 11 72 13 [3,7,1,12,2,0,6,0,5,4] [] [] t203398 = true := by
  decide +kernel
def t203397 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t203397_ok : checkTreeNode 11 72 13 [3,7,1,0,2,0,6,0,5,4] [12] [] t203397 = true := by
  decide +kernel
def t203396 : CertTree := (.advance 0 2 t217791)
theorem t203396_ok : checkTreeNode 11 72 13 [3,10,1,0,2,6,0,7,5,4] [] [] t203396 = true := by
  dsimp only [t203396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217791_ok]
  decide +kernel
def t203395 : CertTree := (.conflictDup 5 7 7 10)
theorem t203395_ok : checkTreeNode 11 72 13 [3,6,1,0,2,12,8,5,11,4] [] [] t203395 = true := by
  decide +kernel
def t203394 : CertTree := (.conflictDup 2 5 8 10)
theorem t203394_ok : checkTreeNode 11 72 13 [3,6,1,12,2,0,8,5,11,4] [] [] t203394 = true := by
  decide +kernel
def t203393 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203393_ok : checkTreeNode 11 72 13 [3,6,1,0,2,0,8,5,11,4] [12] [] t203393 = true := by
  decide +kernel
def t203392 : CertTree := (.branch false t217788 [(3,t217789),(5,t217790)])
theorem t203392_ok : checkTreeNode 11 72 13 [3,6,1,0,2,0,5,11,8,4] [] [] t203392 = true := by
  dsimp only [t203392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217788_ok,t217789_ok,t217790_ok]
  decide +kernel
def t203391 : CertTree := (.advance 4 6 t217787)
theorem t203391_ok : checkTreeNode 11 72 13 [3,6,1,0,2,11,5,0,8,4] [] [] t203391 = true := by
  dsimp only [t203391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217787_ok]
  decide +kernel
def t203390 : CertTree := (.conflictDup 4 7 7 9)
theorem t203390_ok : checkTreeNode 11 72 13 [3,6,1,0,2,12,5,8,11,4] [] [] t203390 = true := by
  decide +kernel
def t203389 : CertTree := (.conflictDup 2 5 8 10)
theorem t203389_ok : checkTreeNode 11 72 13 [3,6,1,12,2,0,5,8,11,4] [] [] t203389 = true := by
  decide +kernel
def t203388 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203388_ok : checkTreeNode 11 72 13 [3,6,1,0,2,0,5,8,11,4] [12] [] t203388 = true := by
  decide +kernel
def t203387 : CertTree := (.branch false t217784 [(3,t217785),(6,t217786)])
theorem t203387_ok : checkTreeNode 11 72 13 [3,8,1,0,2,5,0,6,10,4] [] [] t203387 = true := by
  dsimp only [t203387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217784_ok,t217785_ok,t217786_ok]
  decide +kernel
def t203386 : CertTree := (.conflictDup 4 6 8 10)
theorem t203386_ok : checkTreeNode 11 72 13 [3,5,1,0,2,12,11,7,10,4] [] [] t203386 = true := by
  decide +kernel
def t203385 : CertTree := (.conflictDup 3 5 8 10)
theorem t203385_ok : checkTreeNode 11 72 13 [3,5,1,12,2,0,11,7,10,4] [] [] t203385 = true := by
  decide +kernel
def t203384 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203384_ok : checkTreeNode 11 72 13 [3,5,1,0,2,0,11,7,10,4] [12] [] t203384 = true := by
  decide +kernel
def t203383 : CertTree := (.advance 4 6 t217783)
theorem t203383_ok : checkTreeNode 11 72 13 [3,5,1,0,2,11,12,7,10,4] [] [] t203383 = true := by
  dsimp only [t203383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217783_ok]
  decide +kernel
def t203382 : CertTree := (.conflictDup 3 5 8 10)
theorem t203382_ok : checkTreeNode 11 72 13 [3,5,1,12,2,11,0,7,10,4] [] [] t203382 = true := by
  decide +kernel
def t203381 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t203381_ok : checkTreeNode 11 72 13 [3,5,1,0,2,11,0,7,10,4] [12] [] t203381 = true := by
  decide +kernel
def t203380 : CertTree := (.conflictDup 4 6 8 10)
theorem t203380_ok : checkTreeNode 11 72 13 [3,5,1,0,2,12,7,11,10,4] [] [] t203380 = true := by
  decide +kernel
def t203379 : CertTree := (.conflictDup 3 5 8 10)
theorem t203379_ok : checkTreeNode 11 72 13 [3,5,1,12,2,0,7,11,10,4] [] [] t203379 = true := by
  decide +kernel
def t203378 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203378_ok : checkTreeNode 11 72 13 [3,5,1,0,2,0,7,11,10,4] [12] [] t203378 = true := by
  decide +kernel
def t203377 : CertTree := (.advance 4 6 t217782)
theorem t203377_ok : checkTreeNode 11 72 13 [3,5,1,0,2,11,7,12,10,4] [] [] t203377 = true := by
  dsimp only [t203377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217782_ok]
  decide +kernel
def t203376 : CertTree := (.conflictDup 3 5 8 10)
theorem t203376_ok : checkTreeNode 11 72 13 [3,5,1,12,2,11,7,0,10,4] [] [] t203376 = true := by
  decide +kernel
def t203375 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203375_ok : checkTreeNode 11 72 13 [3,5,1,0,2,11,7,0,10,4] [12] [] t203375 = true := by
  decide +kernel
def t177334 : CertTree := (.branch false t203397 [(3,t203398),(5,t203399),(7,t203400)])
theorem t177334_ok : checkTreeNode 11 72 12 [3,7,1,0,2,0,6,0,5,4] [] [] t177334 = true := by
  dsimp only [t177334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203397_ok,t203398_ok,t203399_ok,t203400_ok]
  decide +kernel
def t177333 : CertTree := (.advance 7 9 t203396)
theorem t177333_ok : checkTreeNode 11 72 12 [3,10,1,0,2,6,0,7,5,4] [] [] t177333 = true := by
  dsimp only [t177333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203396_ok]
  decide +kernel
def t177332 : CertTree := (.branch false t203393 [(3,t203394),(5,t203395)])
theorem t177332_ok : checkTreeNode 11 72 12 [3,6,1,0,2,0,8,5,11,4] [] [] t177332 = true := by
  dsimp only [t177332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203393_ok,t203394_ok,t203395_ok]
  decide +kernel
def t177331 : CertTree := (.conflictDup 4 6 6 8)
theorem t177331_ok : checkTreeNode 11 72 12 [3,6,1,0,2,11,8,5,0,4] [] [] t177331 = true := by
  decide +kernel
def t177330 : CertTree := (.conflictDup 3 5 6 8)
theorem t177330_ok : checkTreeNode 11 72 12 [3,6,1,11,2,0,8,5,0,4] [] [] t177330 = true := by
  decide +kernel
def t177329 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177329_ok : checkTreeNode 11 72 12 [3,6,1,0,2,0,8,5,0,4] [11] [] t177329 = true := by
  decide +kernel
def t177328 : CertTree := (.advance 8 10 t203392)
theorem t177328_ok : checkTreeNode 11 72 12 [3,6,1,0,2,0,5,11,8,4] [] [] t177328 = true := by
  dsimp only [t177328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203392_ok]
  decide +kernel
def t177327 : CertTree := (.advance 8 10 t203391)
theorem t177327_ok : checkTreeNode 11 72 12 [3,6,1,0,2,11,5,0,8,4] [] [] t177327 = true := by
  dsimp only [t177327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203391_ok]
  decide +kernel
def t177326 : CertTree := (.conflictDup 2 4 8 10)
theorem t177326_ok : checkTreeNode 11 72 12 [3,6,1,11,2,0,5,0,8,4] [] [] t177326 = true := by
  decide +kernel
def t177325 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t177325_ok : checkTreeNode 11 72 12 [3,6,1,0,2,0,5,0,8,4] [11] [] t177325 = true := by
  decide +kernel
def t177324 : CertTree := (.branch false t203388 [(3,t203389),(5,t203390)])
theorem t177324_ok : checkTreeNode 11 72 12 [3,6,1,0,2,0,5,8,11,4] [] [] t177324 = true := by
  dsimp only [t177324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203388_ok,t203389_ok,t203390_ok]
  decide +kernel
def t177323 : CertTree := (.conflictDup 4 6 6 8)
theorem t177323_ok : checkTreeNode 11 72 12 [3,6,1,0,2,11,5,8,0,4] [] [] t177323 = true := by
  decide +kernel
def t177322 : CertTree := (.conflictDup 3 5 6 8)
theorem t177322_ok : checkTreeNode 11 72 12 [3,6,1,11,2,0,5,8,0,4] [] [] t177322 = true := by
  decide +kernel
def t177321 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177321_ok : checkTreeNode 11 72 12 [3,6,1,0,2,0,5,8,0,4] [11] [] t177321 = true := by
  decide +kernel
def t177320 : CertTree := (.advance 0 3 t203387)
theorem t177320_ok : checkTreeNode 11 72 12 [3,8,1,0,2,5,0,6,10,4] [] [] t177320 = true := by
  dsimp only [t177320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203387_ok]
  decide +kernel
def t177319 : CertTree := (.branch false t203384 [(3,t203385),(5,t203386)])
theorem t177319_ok : checkTreeNode 11 72 12 [3,5,1,0,2,0,11,7,10,4] [] [] t177319 = true := by
  dsimp only [t177319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203384_ok,t203385_ok,t203386_ok]
  decide +kernel
def t177318 : CertTree := (.branch false t203381 [(3,t203382),(6,t203383)])
theorem t177318_ok : checkTreeNode 11 72 12 [3,5,1,0,2,11,0,7,10,4] [] [] t177318 = true := by
  dsimp only [t177318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203381_ok,t203382_ok,t203383_ok]
  decide +kernel
def t177317 : CertTree := (.conflictDup 2 5 8 10)
theorem t177317_ok : checkTreeNode 11 72 12 [3,5,1,11,2,0,0,7,10,4] [] [] t177317 = true := by
  decide +kernel
def t177316 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t177316_ok : checkTreeNode 11 72 12 [3,5,1,0,2,0,0,7,10,4] [11] [] t177316 = true := by
  decide +kernel
def t177315 : CertTree := (.branch false t203378 [(3,t203379),(5,t203380)])
theorem t177315_ok : checkTreeNode 11 72 12 [3,5,1,0,2,0,7,11,10,4] [] [] t177315 = true := by
  dsimp only [t177315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203378_ok,t203379_ok,t203380_ok]
  decide +kernel
def t177314 : CertTree := (.branch false t203375 [(3,t203376),(7,t203377)])
theorem t177314_ok : checkTreeNode 11 72 12 [3,5,1,0,2,11,7,0,10,4] [] [] t177314 = true := by
  dsimp only [t177314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203375_ok,t203376_ok,t203377_ok]
  decide +kernel
def t177313 : CertTree := (.conflictDup 2 5 8 10)
theorem t177313_ok : checkTreeNode 11 72 12 [3,5,1,11,2,0,7,0,10,4] [] [] t177313 = true := by
  decide +kernel
def t177312 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t177312_ok : checkTreeNode 11 72 12 [3,5,1,0,2,0,7,0,10,4] [11] [] t177312 = true := by
  decide +kernel
def t142974 : CertTree := (.advance 0 3 t177334)
theorem t142974_ok : checkTreeNode 11 72 11 [3,7,1,0,2,0,6,0,5,4] [] [] t142974 = true := by
  dsimp only [t142974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177334_ok]
  decide +kernel
def t142973 : CertTree := (.conflictDup 5 7 7 10)
theorem t142973_ok : checkTreeNode 11 72 11 [3,0,1,0,2,6,10,7,5,4] [] [] t142973 = true := by
  decide +kernel
def t142972 : CertTree := (.conflictDup 3 5 7 9)
theorem t142972_ok : checkTreeNode 11 72 11 [3,0,1,10,2,6,0,7,5,4] [] [] t142972 = true := by
  decide +kernel
def t142971 : CertTree := (.advance 1 3 t177333)
theorem t142971_ok : checkTreeNode 11 72 11 [3,10,1,0,2,6,0,7,5,4] [] [] t142971 = true := by
  dsimp only [t142971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177333_ok]
  decide +kernel
def t142970 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142970_ok : checkTreeNode 11 72 11 [3,0,1,0,2,6,0,7,5,4] [10] [] t142970 = true := by
  decide +kernel
def t142969 : CertTree := (.conflictDup 4 7 7 9)
theorem t142969_ok : checkTreeNode 11 72 11 [3,0,1,0,2,6,7,10,5,4] [] [] t142969 = true := by
  decide +kernel
def t142968 : CertTree := (.conflictDup 2 5 5 7)
theorem t142968_ok : checkTreeNode 11 72 11 [3,0,1,10,2,6,7,0,5,4] [] [] t142968 = true := by
  decide +kernel
def t142967 : CertTree := (.conflictDup 0 2 5 7)
theorem t142967_ok : checkTreeNode 11 72 11 [3,10,1,0,2,6,7,0,5,4] [] [] t142967 = true := by
  decide +kernel
def t142966 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t142966_ok : checkTreeNode 11 72 11 [3,0,1,0,2,6,7,0,5,4] [10] [] t142966 = true := by
  decide +kernel
def t142965 : CertTree := (.branch false t177329 [(3,t177330),(5,t177331),(8,t177332)])
theorem t142965_ok : checkTreeNode 11 72 11 [3,6,1,0,2,0,8,5,0,4] [] [] t142965 = true := by
  dsimp only [t142965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177329_ok,t177330_ok,t177331_ok,t177332_ok]
  decide +kernel
def t142964 : CertTree := (.branch false t177325 [(3,t177326),(5,t177327),(7,t177328)])
theorem t142964_ok : checkTreeNode 11 72 11 [3,6,1,0,2,0,5,0,8,4] [] [] t142964 = true := by
  dsimp only [t142964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177325_ok,t177326_ok,t177327_ok,t177328_ok]
  decide +kernel
def t142963 : CertTree := (.branch false t177321 [(3,t177322),(5,t177323),(8,t177324)])
theorem t142963_ok : checkTreeNode 11 72 11 [3,6,1,0,2,0,5,8,0,4] [] [] t142963 = true := by
  dsimp only [t142963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177321_ok,t177322_ok,t177323_ok,t177324_ok]
  decide +kernel
def t142962 : CertTree := (.advance 0 2 t177320)
theorem t142962_ok : checkTreeNode 11 72 11 [3,8,1,0,2,5,0,6,10,4] [] [] t142962 = true := by
  dsimp only [t142962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177320_ok]
  decide +kernel
def t142961 : CertTree := (.dual 9996 [(714,p 0x2a5250292714930a49478e41862083102),(715,p 0x2a4a50)] [])
theorem t142961_ok : checkTreeNode 11 72 11 [3,8,1,0,2,5,10,6,0,4] [] [] t142961 = true := by
  decide +kernel
def t142960 : CertTree := (.conflictDup 0 3 3 5)
theorem t142960_ok : checkTreeNode 11 72 11 [3,8,1,10,2,5,0,6,0,4] [] [] t142960 = true := by
  decide +kernel
def t142959 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t142959_ok : checkTreeNode 11 72 11 [3,8,1,0,2,5,0,6,0,4] [10] [] t142959 = true := by
  decide +kernel
def t142958 : CertTree := (.branch false t177316 [(3,t177317),(5,t177318),(6,t177319)])
theorem t142958_ok : checkTreeNode 11 72 11 [3,5,1,0,2,0,0,7,10,4] [] [] t142958 = true := by
  dsimp only [t142958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177316_ok,t177317_ok,t177318_ok,t177319_ok]
  decide +kernel
def t142957 : CertTree := (.dual 10 [(1,p 0x54a4a0524e44831468c41852082902),(2,p 0x94a4318c)] [])
theorem t142957_ok : checkTreeNode 11 72 11 [3,5,1,0,2,0,10,7,0,4] [] [] t142957 = true := by
  decide +kernel
def t142956 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t142956_ok : checkTreeNode 11 72 11 [3,5,1,0,2,10,0,7,0,4] [] [] t142956 = true := by
  decide +kernel
def t142955 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t142955_ok : checkTreeNode 11 72 11 [3,5,1,10,2,0,0,7,0,4] [] [] t142955 = true := by
  decide +kernel
def t142954 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t142954_ok : checkTreeNode 11 72 11 [3,5,1,0,2,0,0,7,0,4] [10] [] t142954 = true := by
  decide +kernel
def t142953 : CertTree := (.branch false t177312 [(3,t177313),(5,t177314),(7,t177315)])
theorem t142953_ok : checkTreeNode 11 72 11 [3,5,1,0,2,0,7,0,10,4] [] [] t142953 = true := by
  dsimp only [t142953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177312_ok,t177313_ok,t177314_ok,t177315_ok]
  decide +kernel
def t142952 : CertTree := (.dual 10 [(1,p 0x54a4a0524e44831468c41852082902),(2,p 0x94a4318c)] [])
theorem t142952_ok : checkTreeNode 11 72 11 [3,5,1,0,2,0,7,10,0,4] [] [] t142952 = true := by
  decide +kernel
def t142951 : CertTree := (.dual 10003 [(1429,p 0x154c841c58a41852082102),(5714,p 0x264210)] [])
theorem t142951_ok : checkTreeNode 11 72 11 [3,5,1,0,2,10,7,0,0,4] [] [] t142951 = true := by
  decide +kernel
def t142950 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t142950_ok : checkTreeNode 11 72 11 [3,5,1,10,2,0,7,0,0,4] [] [] t142950 = true := by
  decide +kernel
def t142949 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t142949_ok : checkTreeNode 11 72 11 [3,5,1,0,2,0,7,0,0,4] [10] [] t142949 = true := by
  decide +kernel
def t103515 : CertTree := (.advance 0 2 t142974)
theorem t103515_ok : checkTreeNode 11 72 10 [3,7,1,0,2,0,6,0,5,4] [] [] t103515 = true := by
  dsimp only [t103515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142974_ok]
  decide +kernel
def t103514 : CertTree := (.branch false t142970 [(1,t142971),(3,t142972),(6,t142973)])
theorem t103514_ok : checkTreeNode 11 72 10 [3,0,1,0,2,6,0,7,5,4] [] [] t103514 = true := by
  dsimp only [t103514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142970_ok,t142971_ok,t142972_ok,t142973_ok]
  decide +kernel
def t103513 : CertTree := (.branch false t142966 [(1,t142967),(3,t142968),(7,t142969)])
theorem t103513_ok : checkTreeNode 11 72 10 [3,0,1,0,2,6,7,0,5,4] [] [] t103513 = true := by
  dsimp only [t103513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142966_ok,t142967_ok,t142968_ok,t142969_ok]
  decide +kernel
def t103512 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t103512_ok : checkTreeNode 11 72 10 [3,0,1,0,2,6,9,5,7,4] [] [] t103512 = true := by
  decide +kernel
def t103511 : CertTree := (.conflictDup 3 5 8 10)
theorem t103511_ok : checkTreeNode 11 72 10 [3,0,1,9,2,6,0,5,7,4] [] [] t103511 = true := by
  decide +kernel
def t103510 : CertTree := (.conflictDup 0 2 7 9)
theorem t103510_ok : checkTreeNode 11 72 10 [3,9,1,0,2,6,0,5,7,4] [] [] t103510 = true := by
  decide +kernel
def t103509 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103509_ok : checkTreeNode 11 72 10 [3,0,1,0,2,6,0,5,7,4] [9] [] t103509 = true := by
  decide +kernel
def t103508 : CertTree := (.advance 0 3 t142965)
theorem t103508_ok : checkTreeNode 11 72 10 [3,6,1,0,2,0,8,5,0,4] [] [] t103508 = true := by
  dsimp only [t103508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142965_ok]
  decide +kernel
def t103507 : CertTree := (.advance 0 3 t142964)
theorem t103507_ok : checkTreeNode 11 72 10 [3,6,1,0,2,0,5,0,8,4] [] [] t103507 = true := by
  dsimp only [t103507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142964_ok]
  decide +kernel
def t103506 : CertTree := (.advance 0 3 t142963)
theorem t103506_ok : checkTreeNode 11 72 10 [3,6,1,0,2,0,5,8,0,4] [] [] t103506 = true := by
  dsimp only [t103506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142963_ok]
  decide +kernel
def t103505 : CertTree := (.conflictDup 5 7 7 9)
theorem t103505_ok : checkTreeNode 11 72 10 [3,0,1,0,2,5,9,8,6,4] [] [] t103505 = true := by
  decide +kernel
def t103504 : CertTree := (.conflictDup 2 4 8 10)
theorem t103504_ok : checkTreeNode 11 72 10 [3,0,1,9,2,5,0,8,6,4] [] [] t103504 = true := by
  decide +kernel
def t103503 : CertTree := (.conflictDup 1 3 8 10)
theorem t103503_ok : checkTreeNode 11 72 10 [3,9,1,0,2,5,0,8,6,4] [] [] t103503 = true := by
  decide +kernel
def t103502 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103502_ok : checkTreeNode 11 72 10 [3,0,1,0,2,5,0,8,6,4] [9] [] t103502 = true := by
  decide +kernel
def t103501 : CertTree := (.conflictDup 4 7 7 9)
theorem t103501_ok : checkTreeNode 11 72 10 [3,0,1,0,2,5,8,9,6,4] [] [] t103501 = true := by
  decide +kernel
def t103500 : CertTree := (.conflictDup 2 4 8 10)
theorem t103500_ok : checkTreeNode 11 72 10 [3,0,1,9,2,5,8,0,6,4] [] [] t103500 = true := by
  decide +kernel
def t103499 : CertTree := (.conflictDup 1 3 8 10)
theorem t103499_ok : checkTreeNode 11 72 10 [3,9,1,0,2,5,8,0,6,4] [] [] t103499 = true := by
  decide +kernel
def t103498 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103498_ok : checkTreeNode 11 72 10 [3,0,1,0,2,5,8,0,6,4] [9] [] t103498 = true := by
  decide +kernel
def t103497 : CertTree := (.conflictDup 5 7 7 9)
theorem t103497_ok : checkTreeNode 11 72 10 [3,0,1,0,2,5,9,6,8,4] [] [] t103497 = true := by
  decide +kernel
def t103496 : CertTree := (.conflictDup 2 5 8 10)
theorem t103496_ok : checkTreeNode 11 72 10 [3,0,1,9,2,5,0,6,8,4] [] [] t103496 = true := by
  decide +kernel
def t103495 : CertTree := (.conflictDup 0 2 8 10)
theorem t103495_ok : checkTreeNode 11 72 10 [3,9,1,0,2,5,0,6,8,4] [] [] t103495 = true := by
  decide +kernel
def t103494 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103494_ok : checkTreeNode 11 72 10 [3,0,1,0,2,5,0,6,8,4] [9] [] t103494 = true := by
  decide +kernel
def t103493 : CertTree := (.branch false t142959 [(3,t142960),(6,t142961),(8,t142962)])
theorem t103493_ok : checkTreeNode 11 72 10 [3,8,1,0,2,5,0,6,0,4] [] [] t103493 = true := by
  dsimp only [t103493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142959_ok,t142960_ok,t142961_ok,t142962_ok]
  decide +kernel
def t103492 : CertTree := (.branch false t142954 [(3,t142955),(5,t142956),(6,t142957),(8,t142958)])
theorem t103492_ok : checkTreeNode 11 72 10 [3,5,1,0,2,0,0,7,0,4] [] [] t103492 = true := by
  dsimp only [t103492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142954_ok,t142955_ok,t142956_ok,t142957_ok,t142958_ok]
  decide +kernel
def t103491 : CertTree := (.branch false t142949 [(3,t142950),(5,t142951),(7,t142952),(8,t142953)])
theorem t103491_ok : checkTreeNode 11 72 10 [3,5,1,0,2,0,7,0,0,4] [] [] t103491 = true := by
  dsimp only [t103491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142949_ok,t142950_ok,t142951_ok,t142952_ok,t142953_ok]
  decide +kernel
def t64350 : CertTree := (.advance 8 10 t103515)
theorem t64350_ok : checkTreeNode 11 72 9 [3,7,1,0,2,0,6,0,5,4] [] [] t64350 = true := by
  dsimp only [t64350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103515_ok]
  decide +kernel
def t64349 : CertTree := (.advance 8 10 t103514)
theorem t64349_ok : checkTreeNode 11 72 9 [3,0,1,0,2,6,0,7,5,4] [] [] t64349 = true := by
  dsimp only [t64349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103514_ok]
  decide +kernel
def t64348 : CertTree := (.advance 8 10 t103513)
theorem t64348_ok : checkTreeNode 11 72 9 [3,0,1,0,2,6,7,0,5,4] [] [] t64348 = true := by
  dsimp only [t64348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103513_ok]
  decide +kernel
def t64347 : CertTree := (.conflictDup 5 7 7 10)
theorem t64347_ok : checkTreeNode 11 72 9 [3,0,1,0,2,7,8,5,6,4] [] [] t64347 = true := by
  decide +kernel
def t64346 : CertTree := (.conflictDup 3 5 8 10)
theorem t64346_ok : checkTreeNode 11 72 9 [3,0,1,8,2,7,0,5,6,4] [] [] t64346 = true := by
  decide +kernel
def t64345 : CertTree := (.conflictDup 0 2 7 9)
theorem t64345_ok : checkTreeNode 11 72 9 [3,8,1,0,2,7,0,5,6,4] [] [] t64345 = true := by
  decide +kernel
def t64344 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64344_ok : checkTreeNode 11 72 9 [3,0,1,0,2,7,0,5,6,4] [8] [] t64344 = true := by
  decide +kernel
def t64343 : CertTree := (.branch false t103509 [(1,t103510),(3,t103511),(6,t103512)])
theorem t64343_ok : checkTreeNode 11 72 9 [3,0,1,0,2,6,0,5,7,4] [] [] t64343 = true := by
  dsimp only [t64343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103509_ok,t103510_ok,t103511_ok,t103512_ok]
  decide +kernel
def t64342 : CertTree := (.dual 4 [(1,p 0x44d18c5162906),(1,p 0x89a318a)] [])
theorem t64342_ok : checkTreeNode 11 72 9 [3,6,1,0,2,0,0,5,8,4] [] [] t64342 = true := by
  decide +kernel
def t64341 : CertTree := (.advance 0 2 t103508)
theorem t64341_ok : checkTreeNode 11 72 9 [3,6,1,0,2,0,8,5,0,4] [] [] t64341 = true := by
  dsimp only [t64341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103508_ok]
  decide +kernel
def t64340 : CertTree := (.conflictDup 0 3 4 6)
theorem t64340_ok : checkTreeNode 11 72 9 [3,6,1,0,2,8,0,5,0,4] [] [] t64340 = true := by
  decide +kernel
def t64339 : CertTree := (.conflictDup 0 3 3 5)
theorem t64339_ok : checkTreeNode 11 72 9 [3,6,1,8,2,0,0,5,0,4] [] [] t64339 = true := by
  decide +kernel
def t64338 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t64338_ok : checkTreeNode 11 72 9 [3,6,1,0,2,0,0,5,0,4] [8] [] t64338 = true := by
  decide +kernel
def t64337 : CertTree := (.conflictDup 4 7 7 9)
theorem t64337_ok : checkTreeNode 11 72 9 [3,0,1,0,2,7,5,8,6,4] [] [] t64337 = true := by
  decide +kernel
def t64336 : CertTree := (.conflictDup 3 5 8 10)
theorem t64336_ok : checkTreeNode 11 72 9 [3,0,1,8,2,7,5,0,6,4] [] [] t64336 = true := by
  decide +kernel
def t64335 : CertTree := (.conflictDup 0 3 5 7)
theorem t64335_ok : checkTreeNode 11 72 9 [3,8,1,0,2,7,5,0,6,4] [] [] t64335 = true := by
  decide +kernel
def t64334 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t64334_ok : checkTreeNode 11 72 9 [3,0,1,0,2,7,5,0,6,4] [8] [] t64334 = true := by
  decide +kernel
def t64333 : CertTree := (.advance 0 2 t103507)
theorem t64333_ok : checkTreeNode 11 72 9 [3,6,1,0,2,0,5,0,8,4] [] [] t64333 = true := by
  dsimp only [t64333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103507_ok]
  decide +kernel
def t64332 : CertTree := (.advance 0 2 t103506)
theorem t64332_ok : checkTreeNode 11 72 9 [3,6,1,0,2,0,5,8,0,4] [] [] t64332 = true := by
  dsimp only [t64332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103506_ok]
  decide +kernel
def t64331 : CertTree := (.conflictDup 0 3 4 6)
theorem t64331_ok : checkTreeNode 11 72 9 [3,6,1,0,2,8,5,0,0,4] [] [] t64331 = true := by
  decide +kernel
def t64330 : CertTree := (.conflictDup 0 3 3 5)
theorem t64330_ok : checkTreeNode 11 72 9 [3,6,1,8,2,0,5,0,0,4] [] [] t64330 = true := by
  decide +kernel
def t64329 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t64329_ok : checkTreeNode 11 72 9 [3,6,1,0,2,0,5,0,0,4] [8] [] t64329 = true := by
  decide +kernel
def t64328 : CertTree := (.branch false t103502 [(1,t103503),(3,t103504),(6,t103505)])
theorem t64328_ok : checkTreeNode 11 72 9 [3,0,1,0,2,5,0,8,6,4] [] [] t64328 = true := by
  dsimp only [t64328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103502_ok,t103503_ok,t103504_ok,t103505_ok]
  decide +kernel
def t64327 : CertTree := (.branch false t103498 [(1,t103499),(3,t103500),(7,t103501)])
theorem t64327_ok : checkTreeNode 11 72 9 [3,0,1,0,2,5,8,0,6,4] [] [] t64327 = true := by
  dsimp only [t64327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103498_ok,t103499_ok,t103500_ok,t103501_ok]
  decide +kernel
def t64326 : CertTree := (.conflictDup 3 5 8 10)
theorem t64326_ok : checkTreeNode 11 72 9 [3,0,1,8,2,5,0,0,6,4] [] [] t64326 = true := by
  decide +kernel
def t64325 : CertTree := (.dual 10000 [(1111,p 0x2a88e730739468c41852082102),(5556,p 0x2239ce)] [])
theorem t64325_ok : checkTreeNode 11 72 9 [3,8,1,0,2,5,0,0,6,4] [] [] t64325 = true := by
  decide +kernel
def t64324 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64324_ok : checkTreeNode 11 72 9 [3,0,1,0,2,5,0,0,6,4] [8] [] t64324 = true := by
  decide +kernel
def t64323 : CertTree := (.branch false t103494 [(1,t103495),(3,t103496),(6,t103497)])
theorem t64323_ok : checkTreeNode 11 72 9 [3,0,1,0,2,5,0,6,8,4] [] [] t64323 = true := by
  dsimp only [t64323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103494_ok,t103495_ok,t103496_ok,t103497_ok]
  decide +kernel
def t64322 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t64322_ok : checkTreeNode 11 72 9 [3,0,1,0,2,5,8,6,0,4] [] [] t64322 = true := by
  decide +kernel
def t64321 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t64321_ok : checkTreeNode 11 72 9 [3,0,1,8,2,5,0,6,0,4] [] [] t64321 = true := by
  decide +kernel
def t64320 : CertTree := (.advance 1 3 t103493)
theorem t64320_ok : checkTreeNode 11 72 9 [3,8,1,0,2,5,0,6,0,4] [] [] t64320 = true := by
  dsimp only [t64320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103493_ok]
  decide +kernel
def t64319 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t64319_ok : checkTreeNode 11 72 9 [3,0,1,0,2,5,0,6,0,4] [8] [] t64319 = true := by
  decide +kernel
def t64318 : CertTree := (.advance 0 3 t103492)
theorem t64318_ok : checkTreeNode 11 72 9 [3,5,1,0,2,0,0,7,0,4] [] [] t64318 = true := by
  dsimp only [t64318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103492_ok]
  decide +kernel
def t64317 : CertTree := (.advance 0 3 t103491)
theorem t64317_ok : checkTreeNode 11 72 9 [3,5,1,0,2,0,7,0,0,4] [] [] t64317 = true := by
  dsimp only [t64317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103491_ok]
  decide +kernel
def t33354 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33354_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,7,6,5,4] [] [] t33354 = true := by
  decide +kernel
def t33353 : CertTree := (.conflictDup 4 6 8 10)
theorem t33353_ok : checkTreeNode 11 72 8 [3,0,1,0,2,7,0,6,5,4] [] [] t33353 = true := by
  decide +kernel
def t33352 : CertTree := (.conflictDup 3 5 8 10)
theorem t33352_ok : checkTreeNode 11 72 8 [3,0,1,7,2,0,0,6,5,4] [] [] t33352 = true := by
  decide +kernel
def t33351 : CertTree := (.conflictDup 0 3 7 9)
theorem t33351_ok : checkTreeNode 11 72 8 [3,7,1,0,2,0,0,6,5,4] [] [] t33351 = true := by
  decide +kernel
def t33350 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33350_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,0,6,5,4] [7] [] t33350 = true := by
  decide +kernel
def t33349 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33349_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,6,7,5,4] [] [] t33349 = true := by
  decide +kernel
def t33348 : CertTree := (.conflictDup 4 6 8 10)
theorem t33348_ok : checkTreeNode 11 72 8 [3,0,1,0,2,7,6,0,5,4] [] [] t33348 = true := by
  decide +kernel
def t33347 : CertTree := (.conflictDup 3 5 8 10)
theorem t33347_ok : checkTreeNode 11 72 8 [3,0,1,7,2,0,6,0,5,4] [] [] t33347 = true := by
  decide +kernel
def t33346 : CertTree := (.advance 1 3 t64350)
theorem t33346_ok : checkTreeNode 11 72 8 [3,7,1,0,2,0,6,0,5,4] [] [] t33346 = true := by
  dsimp only [t33346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64350_ok]
  decide +kernel
def t33345 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33345_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,6,0,5,4] [7] [] t33345 = true := by
  decide +kernel
def t33344 : CertTree := (.advance 4 6 t64349)
theorem t33344_ok : checkTreeNode 11 72 8 [3,0,1,0,2,6,0,7,5,4] [] [] t33344 = true := by
  dsimp only [t33344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64349_ok]
  decide +kernel
def t33343 : CertTree := (.advance 4 6 t64348)
theorem t33343_ok : checkTreeNode 11 72 8 [3,0,1,0,2,6,7,0,5,4] [] [] t33343 = true := by
  dsimp only [t33343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64348_ok]
  decide +kernel
def t33342 : CertTree := (.conflictDup 3 5 8 10)
theorem t33342_ok : checkTreeNode 11 72 8 [3,0,1,7,2,6,0,0,5,4] [] [] t33342 = true := by
  decide +kernel
def t33341 : CertTree := (.conflictDup 1 3 4 6)
theorem t33341_ok : checkTreeNode 11 72 8 [3,7,1,0,2,6,0,0,5,4] [] [] t33341 = true := by
  decide +kernel
def t33340 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t33340_ok : checkTreeNode 11 72 8 [3,0,1,0,2,6,0,0,5,4] [7] [] t33340 = true := by
  decide +kernel
def t33339 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t33339_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,7,5,6,4] [] [] t33339 = true := by
  decide +kernel
def t33338 : CertTree := (.branch false t64344 [(1,t64345),(3,t64346),(6,t64347)])
theorem t33338_ok : checkTreeNode 11 72 8 [3,0,1,0,2,7,0,5,6,4] [] [] t33338 = true := by
  dsimp only [t33338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64344_ok,t64345_ok,t64346_ok,t64347_ok]
  decide +kernel
def t33337 : CertTree := (.conflictDup 2 5 8 10)
theorem t33337_ok : checkTreeNode 11 72 8 [3,0,1,7,2,0,0,5,6,4] [] [] t33337 = true := by
  decide +kernel
def t33336 : CertTree := (.conflictDup 0 2 8 10)
theorem t33336_ok : checkTreeNode 11 72 8 [3,7,1,0,2,0,0,5,6,4] [] [] t33336 = true := by
  decide +kernel
def t33335 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33335_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,0,5,6,4] [7] [] t33335 = true := by
  decide +kernel
def t33334 : CertTree := (.advance 4 6 t64343)
theorem t33334_ok : checkTreeNode 11 72 8 [3,0,1,0,2,6,0,5,7,4] [] [] t33334 = true := by
  dsimp only [t33334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64343_ok]
  decide +kernel
def t33333 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t33333_ok : checkTreeNode 11 72 8 [3,0,1,0,2,6,7,5,0,4] [] [] t33333 = true := by
  decide +kernel
def t33332 : CertTree := (.conflictDup 2 4 4 6)
theorem t33332_ok : checkTreeNode 11 72 8 [3,0,1,7,2,6,0,5,0,4] [] [] t33332 = true := by
  decide +kernel
def t33331 : CertTree := (.conflictDup 1 3 4 6)
theorem t33331_ok : checkTreeNode 11 72 8 [3,7,1,0,2,6,0,5,0,4] [] [] t33331 = true := by
  decide +kernel
def t33330 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33330_ok : checkTreeNode 11 72 8 [3,0,1,0,2,6,0,5,0,4] [7] [] t33330 = true := by
  decide +kernel
def t33329 : CertTree := (.branch false t64338 [(3,t64339),(5,t64340),(6,t64341),(8,t64342)])
theorem t33329_ok : checkTreeNode 11 72 8 [3,6,1,0,2,0,0,5,0,4] [] [] t33329 = true := by
  dsimp only [t33329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64338_ok,t64339_ok,t64340_ok,t64341_ok,t64342_ok]
  decide +kernel
def t33328 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t33328_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,5,7,6,4] [] [] t33328 = true := by
  decide +kernel
def t33327 : CertTree := (.branch false t64334 [(1,t64335),(3,t64336),(7,t64337)])
theorem t33327_ok : checkTreeNode 11 72 8 [3,0,1,0,2,7,5,0,6,4] [] [] t33327 = true := by
  dsimp only [t33327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64334_ok,t64335_ok,t64336_ok,t64337_ok]
  decide +kernel
def t33326 : CertTree := (.conflictDup 2 5 8 10)
theorem t33326_ok : checkTreeNode 11 72 8 [3,0,1,7,2,0,5,0,6,4] [] [] t33326 = true := by
  decide +kernel
def t33325 : CertTree := (.conflictDup 0 2 8 10)
theorem t33325_ok : checkTreeNode 11 72 8 [3,7,1,0,2,0,5,0,6,4] [] [] t33325 = true := by
  decide +kernel
def t33324 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33324_ok : checkTreeNode 11 72 8 [3,0,1,0,2,0,5,0,6,4] [7] [] t33324 = true := by
  decide +kernel
def t33323 : CertTree := (.branch false t64329 [(3,t64330),(5,t64331),(7,t64332),(8,t64333)])
theorem t33323_ok : checkTreeNode 11 72 8 [3,6,1,0,2,0,5,0,0,4] [] [] t33323 = true := by
  dsimp only [t33323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64329_ok,t64330_ok,t64331_ok,t64332_ok,t64333_ok]
  decide +kernel
def t33322 : CertTree := (.branch false t64324 [(1,t64325),(3,t64326),(6,t64327),(7,t64328)])
theorem t33322_ok : checkTreeNode 11 72 8 [3,0,1,0,2,5,0,0,6,4] [] [] t33322 = true := by
  dsimp only [t33322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64324_ok,t64325_ok,t64326_ok,t64327_ok,t64328_ok]
  decide +kernel
def t33321 : CertTree := (.branch false t64319 [(1,t64320),(3,t64321),(6,t64322),(8,t64323)])
theorem t33321_ok : checkTreeNode 11 72 8 [3,0,1,0,2,5,0,6,0,4] [] [] t33321 = true := by
  dsimp only [t33321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64319_ok,t64320_ok,t64321_ok,t64322_ok,t64323_ok]
  decide +kernel
def t33320 : CertTree := (.dual 10 [(1,p 0x5533c731468c41852082902),(2,p 0x2279a318a),(3,p 0x2239ce)] [])
theorem t33320_ok : checkTreeNode 11 72 8 [3,5,1,0,2,0,0,0,7,4] [] [] t33320 = true := by
  decide +kernel
def t33319 : CertTree := (.advance 0 2 t64318)
theorem t33319_ok : checkTreeNode 11 72 8 [3,5,1,0,2,0,0,7,0,4] [] [] t33319 = true := by
  dsimp only [t33319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64318_ok]
  decide +kernel
def t33318 : CertTree := (.advance 0 2 t64317)
theorem t33318_ok : checkTreeNode 11 72 8 [3,5,1,0,2,0,7,0,0,4] [] [] t33318 = true := by
  dsimp only [t33318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64317_ok]
  decide +kernel
def t33317 : CertTree := (.conflictDup 0 3 4 6)
theorem t33317_ok : checkTreeNode 11 72 8 [3,5,1,0,2,7,0,0,0,4] [] [] t33317 = true := by
  decide +kernel
def t33316 : CertTree := (.conflictDup 0 3 3 5)
theorem t33316_ok : checkTreeNode 11 72 8 [3,5,1,7,2,0,0,0,0,4] [] [] t33316 = true := by
  decide +kernel
def t33315 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t33315_ok : checkTreeNode 11 72 8 [3,5,1,0,2,0,0,0,0,4] [7] [] t33315 = true := by
  decide +kernel
def t14439 : CertTree := (.branch false t33350 [(1,t33351),(3,t33352),(5,t33353),(6,t33354)])
theorem t14439_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,0,6,5,4] [] [] t14439 = true := by
  dsimp only [t14439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33350_ok,t33351_ok,t33352_ok,t33353_ok,t33354_ok]
  decide +kernel
def t14438 : CertTree := (.branch false t33345 [(1,t33346),(3,t33347),(5,t33348),(7,t33349)])
theorem t14438_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,6,0,5,4] [] [] t14438 = true := by
  dsimp only [t14438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33345_ok,t33346_ok,t33347_ok,t33348_ok,t33349_ok]
  decide +kernel
def t14437 : CertTree := (.branch false t33340 [(1,t33341),(3,t33342),(6,t33343),(7,t33344)])
theorem t14437_ok : checkTreeNode 11 72 7 [3,0,1,0,2,6,0,0,5,4] [] [] t14437 = true := by
  dsimp only [t14437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33340_ok,t33341_ok,t33342_ok,t33343_ok,t33344_ok]
  decide +kernel
def t14436 : CertTree := (.conflictDup 2 5 8 10)
theorem t14436_ok : checkTreeNode 11 72 7 [3,0,1,6,2,0,0,0,5,4] [] [] t14436 = true := by
  decide +kernel
def t14435 : CertTree := (.conflictDup 0 2 8 10)
theorem t14435_ok : checkTreeNode 11 72 7 [3,6,1,0,2,0,0,0,5,4] [] [] t14435 = true := by
  decide +kernel
def t14434 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t14434_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,0,0,5,4] [6] [] t14434 = true := by
  decide +kernel
def t14433 : CertTree := (.branch false t33335 [(1,t33336),(3,t33337),(5,t33338),(6,t33339)])
theorem t14433_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,0,5,6,4] [] [] t14433 = true := by
  dsimp only [t14433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33335_ok,t33336_ok,t33337_ok,t33338_ok,t33339_ok]
  decide +kernel
def t14432 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14432_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,6,5,0,4] [] [] t14432 = true := by
  decide +kernel
def t14431 : CertTree := (.branch false t33330 [(1,t33331),(3,t33332),(6,t33333),(8,t33334)])
theorem t14431_ok : checkTreeNode 11 72 7 [3,0,1,0,2,6,0,5,0,4] [] [] t14431 = true := by
  dsimp only [t14431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33330_ok,t33331_ok,t33332_ok,t33333_ok,t33334_ok]
  decide +kernel
def t14430 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t14430_ok : checkTreeNode 11 72 7 [3,0,1,6,2,0,0,5,0,4] [] [] t14430 = true := by
  decide +kernel
def t14429 : CertTree := (.advance 1 3 t33329)
theorem t14429_ok : checkTreeNode 11 72 7 [3,6,1,0,2,0,0,5,0,4] [] [] t14429 = true := by
  dsimp only [t14429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33329_ok]
  decide +kernel
def t14428 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t14428_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,0,5,0,4] [6] [] t14428 = true := by
  decide +kernel
def t14427 : CertTree := (.branch false t33324 [(1,t33325),(3,t33326),(5,t33327),(7,t33328)])
theorem t14427_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,5,0,6,4] [] [] t14427 = true := by
  dsimp only [t14427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33324_ok,t33325_ok,t33326_ok,t33327_ok,t33328_ok]
  decide +kernel
def t14426 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14426_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,5,6,0,4] [] [] t14426 = true := by
  decide +kernel
def t14425 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14425_ok : checkTreeNode 11 72 7 [3,0,1,0,2,6,5,0,0,4] [] [] t14425 = true := by
  decide +kernel
def t14424 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882)] [])
theorem t14424_ok : checkTreeNode 11 72 7 [3,0,1,6,2,0,5,0,0,4] [] [] t14424 = true := by
  decide +kernel
def t14423 : CertTree := (.advance 1 3 t33323)
theorem t14423_ok : checkTreeNode 11 72 7 [3,6,1,0,2,0,5,0,0,4] [] [] t14423 = true := by
  dsimp only [t14423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33323_ok]
  decide +kernel
def t14422 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t14422_ok : checkTreeNode 11 72 7 [3,0,1,0,2,0,5,0,0,4] [6] [] t14422 = true := by
  decide +kernel
def t14421 : CertTree := (.advance 4 6 t33322)
theorem t14421_ok : checkTreeNode 11 72 7 [3,0,1,0,2,5,0,0,6,4] [] [] t14421 = true := by
  dsimp only [t14421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33322_ok]
  decide +kernel
def t14420 : CertTree := (.advance 4 6 t33321)
theorem t14420_ok : checkTreeNode 11 72 7 [3,0,1,0,2,5,0,6,0,4] [] [] t14420 = true := by
  dsimp only [t14420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33321_ok]
  decide +kernel
def t14419 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14419_ok : checkTreeNode 11 72 7 [3,0,1,0,2,5,6,0,0,4] [] [] t14419 = true := by
  decide +kernel
def t14418 : CertTree := (.conflictDup 2 4 4 6)
theorem t14418_ok : checkTreeNode 11 72 7 [3,0,1,6,2,5,0,0,0,4] [] [] t14418 = true := by
  decide +kernel
def t14417 : CertTree := (.conflictDup 1 3 4 6)
theorem t14417_ok : checkTreeNode 11 72 7 [3,6,1,0,2,5,0,0,0,4] [] [] t14417 = true := by
  decide +kernel
def t14416 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t14416_ok : checkTreeNode 11 72 7 [3,0,1,0,2,5,0,0,0,4] [6] [] t14416 = true := by
  decide +kernel
def t14415 : CertTree := (.branch false t33315 [(3,t33316),(5,t33317),(6,t33318),(7,t33319),(8,t33320)])
theorem t14415_ok : checkTreeNode 11 72 7 [3,5,1,0,2,0,0,0,0,4] [] [] t14415 = true := by
  dsimp only [t14415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33315_ok,t33316_ok,t33317_ok,t33318_ok,t33319_ok,t33320_ok]
  decide +kernel
def t4744 : CertTree := (.branch false t14434 [(1,t14435),(3,t14436),(5,t14437),(6,t14438),(7,t14439)])
theorem t4744_ok : checkTreeNode 11 72 6 [3,0,1,0,2,0,0,0,5,4] [] [] t4744 = true := by
  dsimp only [t4744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14434_ok,t14435_ok,t14436_ok,t14437_ok,t14438_ok,t14439_ok]
  decide +kernel
def t4743 : CertTree := (.branch false t14428 [(1,t14429),(3,t14430),(5,t14431),(6,t14432),(8,t14433)])
theorem t4743_ok : checkTreeNode 11 72 6 [3,0,1,0,2,0,0,5,0,4] [] [] t4743 = true := by
  dsimp only [t4743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14428_ok,t14429_ok,t14430_ok,t14431_ok,t14432_ok,t14433_ok]
  decide +kernel
def t4742 : CertTree := (.branch false t14422 [(1,t14423),(3,t14424),(5,t14425),(7,t14426),(8,t14427)])
theorem t4742_ok : checkTreeNode 11 72 6 [3,0,1,0,2,0,5,0,0,4] [] [] t4742 = true := by
  dsimp only [t4742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14422_ok,t14423_ok,t14424_ok,t14425_ok,t14426_ok,t14427_ok]
  decide +kernel
def t4741 : CertTree := (.branch false t14416 [(1,t14417),(3,t14418),(6,t14419),(7,t14420),(8,t14421)])
theorem t4741_ok : checkTreeNode 11 72 6 [3,0,1,0,2,5,0,0,0,4] [] [] t4741 = true := by
  dsimp only [t4741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14416_ok,t14417_ok,t14418_ok,t14419_ok,t14420_ok,t14421_ok]
  decide +kernel
def t4740 : CertTree := (.dual 10001 [(114,p 0x155554c831439881cc3162882),(1136,p 0x155553c7314398818c3162882),(795,p 0x2a99e318c)] [])
theorem t4740_ok : checkTreeNode 11 72 6 [3,0,1,5,2,0,0,0,0,4] [] [] t4740 = true := by
  decide +kernel
def t4739 : CertTree := (.advance 1 3 t14415)
theorem t4739_ok : checkTreeNode 11 72 6 [3,5,1,0,2,0,0,0,0,4] [] [] t4739 = true := by
  dsimp only [t4739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14415_ok]
  decide +kernel
def t4738 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f1883162882),(2,p 0x2aaaa88e628d1483122082),(2,p 0xaaa79e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t4738_ok : checkTreeNode 11 72 6 [3,0,1,0,2,0,0,0,0,4] [5] [] t4738 = true := by
  decide +kernel
def t1216 : CertTree := (.dual 30 [(1,p 0x55555520c51e31062cb),(2,p 0x5555511cc51a2906249),(2,p 0x1554f3c631429081c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t1216_ok : checkTreeNode 11 72 5 [0,0,1,0,2,0,0,0,0,3] [4] [] t1216 = true := by
  decide +kernel
def t1191 : CertTree := (.branch false t4738 [(1,t4739),(3,t4740),(5,t4741),(6,t4742),(7,t4743),(8,t4744)])
theorem t1191_ok : checkTreeNode 11 72 5 [3,0,1,0,2,0,0,0,0,4] [] [] t1191 = true := by
  dsimp only [t1191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4738_ok,t4739_ok,t4740_ok,t4741_ok,t4742_ok,t4743_ok,t4744_ok]
  decide +kernel
end Pure11L72
