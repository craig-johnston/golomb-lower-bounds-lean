import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226049 : CertTree := (.conflictDup 2 5 7 10)
theorem t226049_ok : checkTreeNode 11 72 16 [1,3,15,8,2,9,5,12,6,7] [] [] t226049 = true := by
  decide +kernel
def t226048 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226048_ok : checkTreeNode 11 72 16 [1,3,0,8,2,9,5,12,6,7] [15] [] t226048 = true := by
  decide +kernel
def t220767 : CertTree := (.branch false t226048 [(2,t226049)])
theorem t220767_ok : checkTreeNode 11 72 15 [1,3,0,8,2,9,5,12,6,7] [] [] t220767 = true := by
  dsimp only [t220767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226048_ok,t226049_ok]
  decide +kernel
def t220766 : CertTree := (.conflictDup 3 6 7 10)
theorem t220766_ok : checkTreeNode 11 72 15 [1,3,6,14,2,11,5,12,8,7] [] [] t220766 = true := by
  decide +kernel
def t220765 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220765_ok : checkTreeNode 11 72 15 [1,3,6,0,2,11,5,12,8,7] [14] [] t220765 = true := by
  decide +kernel
def t220764 : CertTree := (.conflictDup 3 6 7 10)
theorem t220764_ok : checkTreeNode 11 72 15 [1,3,6,14,2,11,5,12,7,8] [] [] t220764 = true := by
  decide +kernel
def t220763 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220763_ok : checkTreeNode 11 72 15 [1,3,6,0,2,11,5,12,7,8] [14] [] t220763 = true := by
  decide +kernel
def t208749 : CertTree := (.advance 5 7 t220767)
theorem t208749_ok : checkTreeNode 11 72 14 [1,3,0,8,2,9,5,12,6,7] [] [] t208749 = true := by
  dsimp only [t208749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220767_ok]
  decide +kernel
def t208748 : CertTree := (.branch false t220765 [(3,t220766)])
theorem t208748_ok : checkTreeNode 11 72 14 [1,3,6,0,2,11,5,12,8,7] [] [] t208748 = true := by
  dsimp only [t208748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220765_ok,t220766_ok]
  decide +kernel
def t208747 : CertTree := (.conflictDup 3 5 8 10)
theorem t208747_ok : checkTreeNode 11 72 14 [1,3,6,13,2,12,5,11,7,8] [] [] t208747 = true := by
  decide +kernel
def t208746 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t208746_ok : checkTreeNode 11 72 14 [1,3,6,0,2,12,5,11,7,8] [13] [] t208746 = true := by
  decide +kernel
def t208745 : CertTree := (.branch false t220763 [(3,t220764)])
theorem t208745_ok : checkTreeNode 11 72 14 [1,3,6,0,2,11,5,12,7,8] [] [] t208745 = true := by
  dsimp only [t208745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220763_ok,t220764_ok]
  decide +kernel
def t185953 : CertTree := (.conflictDup 3 6 7 9)
theorem t185953_ok : checkTreeNode 11 72 13 [1,3,0,8,2,9,5,12,7,6] [] [] t185953 = true := by
  decide +kernel
def t185952 : CertTree := (.conflictDup 0 3 4 7)
theorem t185952_ok : checkTreeNode 11 72 13 [1,3,12,8,2,9,5,0,7,6] [] [] t185952 = true := by
  decide +kernel
def t185951 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185951_ok : checkTreeNode 11 72 13 [1,3,0,8,2,9,5,0,7,6] [12] [] t185951 = true := by
  decide +kernel
def t185950 : CertTree := (.conflictDup 5 7 7 9)
theorem t185950_ok : checkTreeNode 11 72 13 [1,3,7,0,2,12,5,8,9,6] [] [] t185950 = true := by
  decide +kernel
def t185949 : CertTree := (.conflictDup 0 4 7 10)
theorem t185949_ok : checkTreeNode 11 72 13 [1,3,7,12,2,0,5,8,9,6] [] [] t185949 = true := by
  decide +kernel
def t185948 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t185948_ok : checkTreeNode 11 72 13 [1,3,7,0,2,0,5,8,9,6] [12] [] t185948 = true := by
  decide +kernel
def t185947 : CertTree := (.advance 8 10 t208749)
theorem t185947_ok : checkTreeNode 11 72 13 [1,3,0,8,2,9,5,12,6,7] [] [] t185947 = true := by
  dsimp only [t185947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208749_ok]
  decide +kernel
def t185946 : CertTree := (.conflictDup 0 3 4 7)
theorem t185946_ok : checkTreeNode 11 72 13 [1,3,12,8,2,9,5,0,6,7] [] [] t185946 = true := by
  decide +kernel
def t185945 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185945_ok : checkTreeNode 11 72 13 [1,3,0,8,2,9,5,0,6,7] [12] [] t185945 = true := by
  decide +kernel
def t185944 : CertTree := (.conflictDup 4 6 7 9)
theorem t185944_ok : checkTreeNode 11 72 13 [1,3,7,0,2,12,5,8,6,9] [] [] t185944 = true := by
  decide +kernel
def t185943 : CertTree := (.conflictDup 0 4 7 10)
theorem t185943_ok : checkTreeNode 11 72 13 [1,3,7,12,2,0,5,8,6,9] [] [] t185943 = true := by
  decide +kernel
def t185942 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t185942_ok : checkTreeNode 11 72 13 [1,3,7,0,2,0,5,8,6,9] [12] [] t185942 = true := by
  decide +kernel
def t185941 : CertTree := (.conflictDup 4 7 7 9)
theorem t185941_ok : checkTreeNode 11 72 13 [1,3,6,0,2,12,5,11,8,7] [] [] t185941 = true := by
  decide +kernel
def t185940 : CertTree := (.conflictDup 0 5 6 9)
theorem t185940_ok : checkTreeNode 11 72 13 [1,3,6,12,2,0,5,11,8,7] [] [] t185940 = true := by
  decide +kernel
def t185939 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t185939_ok : checkTreeNode 11 72 13 [1,3,6,0,2,0,5,11,8,7] [12] [] t185939 = true := by
  decide +kernel
def t185938 : CertTree := (.advance 4 6 t208748)
theorem t185938_ok : checkTreeNode 11 72 13 [1,3,6,0,2,11,5,12,8,7] [] [] t185938 = true := by
  dsimp only [t185938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208748_ok]
  decide +kernel
def t185937 : CertTree := (.conflictDup 2 4 4 7)
theorem t185937_ok : checkTreeNode 11 72 13 [1,3,6,12,2,11,5,0,8,7] [] [] t185937 = true := by
  decide +kernel
def t185936 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t185936_ok : checkTreeNode 11 72 13 [1,3,6,0,2,11,5,0,8,7] [12] [] t185936 = true := by
  decide +kernel
def t185935 : CertTree := (.branch false t208746 [(3,t208747)])
theorem t185935_ok : checkTreeNode 11 72 13 [1,3,6,0,2,12,5,11,7,8] [] [] t185935 = true := by
  dsimp only [t185935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208746_ok,t208747_ok]
  decide +kernel
def t185934 : CertTree := (.conflictDup 2 4 7 9)
theorem t185934_ok : checkTreeNode 11 72 13 [1,3,6,12,2,0,5,11,7,8] [] [] t185934 = true := by
  decide +kernel
def t185933 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t185933_ok : checkTreeNode 11 72 13 [1,3,6,0,2,0,5,11,7,8] [12] [] t185933 = true := by
  decide +kernel
def t185932 : CertTree := (.advance 4 6 t208745)
theorem t185932_ok : checkTreeNode 11 72 13 [1,3,6,0,2,11,5,12,7,8] [] [] t185932 = true := by
  dsimp only [t185932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208745_ok]
  decide +kernel
def t185931 : CertTree := (.conflictDup 2 4 4 7)
theorem t185931_ok : checkTreeNode 11 72 13 [1,3,6,12,2,11,5,0,7,8] [] [] t185931 = true := by
  decide +kernel
def t185930 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t185930_ok : checkTreeNode 11 72 13 [1,3,6,0,2,11,5,0,7,8] [12] [] t185930 = true := by
  decide +kernel
def t154460 : CertTree := (.conflictDup 4 6 8 10)
theorem t154460_ok : checkTreeNode 11 72 12 [1,3,0,8,2,11,5,9,7,6] [] [] t154460 = true := by
  decide +kernel
def t154459 : CertTree := (.conflictDup 1 4 7 10)
theorem t154459_ok : checkTreeNode 11 72 12 [1,3,11,8,2,0,5,9,7,6] [] [] t154459 = true := by
  decide +kernel
def t154458 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154458_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,5,9,7,6] [11] [] t154458 = true := by
  decide +kernel
def t154457 : CertTree := (.branch false t185951 [(2,t185952),(7,t185953)])
theorem t154457_ok : checkTreeNode 11 72 12 [1,3,0,8,2,9,5,0,7,6] [] [] t154457 = true := by
  dsimp only [t154457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185951_ok,t185952_ok,t185953_ok]
  decide +kernel
def t154456 : CertTree := (.conflictDup 5 7 7 9)
theorem t154456_ok : checkTreeNode 11 72 12 [1,3,0,8,2,11,5,7,9,6] [] [] t154456 = true := by
  decide +kernel
def t154455 : CertTree := (.conflictDup 0 3 8 10)
theorem t154455_ok : checkTreeNode 11 72 12 [1,3,11,8,2,0,5,7,9,6] [] [] t154455 = true := by
  decide +kernel
def t154454 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154454_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,5,7,9,6] [11] [] t154454 = true := by
  decide +kernel
def t154453 : CertTree := (.conflictDup 4 7 7 9)
theorem t154453_ok : checkTreeNode 11 72 12 [1,3,0,7,2,11,5,10,8,6] [] [] t154453 = true := by
  decide +kernel
def t154452 : CertTree := (.conflictDup 1 3 8 10)
theorem t154452_ok : checkTreeNode 11 72 12 [1,3,11,7,2,0,5,10,8,6] [] [] t154452 = true := by
  decide +kernel
def t154451 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154451_ok : checkTreeNode 11 72 12 [1,3,0,7,2,0,5,10,8,6] [11] [] t154451 = true := by
  decide +kernel
def t154450 : CertTree := (.conflictDup 3 6 7 9)
theorem t154450_ok : checkTreeNode 11 72 12 [1,3,0,7,2,10,5,11,8,6] [] [] t154450 = true := by
  decide +kernel
def t154449 : CertTree := (.conflictDup 1 3 8 10)
theorem t154449_ok : checkTreeNode 11 72 12 [1,3,11,7,2,10,5,0,8,6] [] [] t154449 = true := by
  decide +kernel
def t154448 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t154448_ok : checkTreeNode 11 72 12 [1,3,0,7,2,10,5,0,8,6] [11] [] t154448 = true := by
  decide +kernel
def t154447 : CertTree := (.conflictDup 5 7 8 10)
theorem t154447_ok : checkTreeNode 11 72 12 [1,3,0,7,2,11,5,8,10,6] [] [] t154447 = true := by
  decide +kernel
def t154446 : CertTree := (.conflictDup 0 5 7 10)
theorem t154446_ok : checkTreeNode 11 72 12 [1,3,11,7,2,0,5,8,10,6] [] [] t154446 = true := by
  decide +kernel
def t154445 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154445_ok : checkTreeNode 11 72 12 [1,3,0,7,2,0,5,8,10,6] [11] [] t154445 = true := by
  decide +kernel
def t154444 : CertTree := (.branch false t185948 [(3,t185949),(5,t185950)])
theorem t154444_ok : checkTreeNode 11 72 12 [1,3,7,0,2,0,5,8,9,6] [] [] t154444 = true := by
  dsimp only [t154444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185948_ok,t185949_ok,t185950_ok]
  decide +kernel
def t154443 : CertTree := (.conflictDup 4 6 8 10)
theorem t154443_ok : checkTreeNode 11 72 12 [1,3,0,8,2,11,5,9,6,7] [] [] t154443 = true := by
  decide +kernel
def t154442 : CertTree := (.conflictDup 1 4 7 10)
theorem t154442_ok : checkTreeNode 11 72 12 [1,3,11,8,2,0,5,9,6,7] [] [] t154442 = true := by
  decide +kernel
def t154441 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154441_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,5,9,6,7] [11] [] t154441 = true := by
  decide +kernel
def t154440 : CertTree := (.branch false t185945 [(2,t185946),(7,t185947)])
theorem t154440_ok : checkTreeNode 11 72 12 [1,3,0,8,2,9,5,0,6,7] [] [] t154440 = true := by
  dsimp only [t154440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185945_ok,t185946_ok,t185947_ok]
  decide +kernel
def t154439 : CertTree := (.branch false t185942 [(3,t185943),(5,t185944)])
theorem t154439_ok : checkTreeNode 11 72 12 [1,3,7,0,2,0,5,8,6,9] [] [] t154439 = true := by
  dsimp only [t154439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185942_ok,t185943_ok,t185944_ok]
  decide +kernel
def t154438 : CertTree := (.branch false t185939 [(3,t185940),(5,t185941)])
theorem t154438_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,5,11,8,7] [] [] t154438 = true := by
  dsimp only [t154438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185939_ok,t185940_ok,t185941_ok]
  decide +kernel
def t154437 : CertTree := (.branch false t185936 [(3,t185937),(7,t185938)])
theorem t154437_ok : checkTreeNode 11 72 12 [1,3,6,0,2,11,5,0,8,7] [] [] t154437 = true := by
  dsimp only [t154437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185936_ok,t185937_ok,t185938_ok]
  decide +kernel
def t154436 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t154436_ok : checkTreeNode 11 72 12 [1,3,6,11,2,0,5,0,8,7] [] [] t154436 = true := by
  decide +kernel
def t154435 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t154435_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,5,0,8,7] [11] [] t154435 = true := by
  decide +kernel
def t154434 : CertTree := (.branch false t185933 [(3,t185934),(5,t185935)])
theorem t154434_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,5,11,7,8] [] [] t154434 = true := by
  dsimp only [t154434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185933_ok,t185934_ok,t185935_ok]
  decide +kernel
def t154433 : CertTree := (.branch false t185930 [(3,t185931),(7,t185932)])
theorem t154433_ok : checkTreeNode 11 72 12 [1,3,6,0,2,11,5,0,7,8] [] [] t154433 = true := by
  dsimp only [t154433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185930_ok,t185931_ok,t185932_ok]
  decide +kernel
def t154432 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t154432_ok : checkTreeNode 11 72 12 [1,3,6,11,2,0,5,0,7,8] [] [] t154432 = true := by
  decide +kernel
def t154431 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t154431_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,5,0,7,8] [11] [] t154431 = true := by
  decide +kernel
def t116796 : CertTree := (.branch false t154458 [(2,t154459),(5,t154460)])
theorem t116796_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,5,9,7,6] [] [] t116796 = true := by
  dsimp only [t116796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154458_ok,t154459_ok,t154460_ok]
  decide +kernel
def t116795 : CertTree := (.advance 4 6 t154457)
theorem t116795_ok : checkTreeNode 11 72 11 [1,3,0,8,2,9,5,0,7,6] [] [] t116795 = true := by
  dsimp only [t116795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154457_ok]
  decide +kernel
def t116794 : CertTree := (.conflictDup 0 3 4 6)
theorem t116794_ok : checkTreeNode 11 72 11 [1,3,8,0,2,10,5,9,7,6] [] [] t116794 = true := by
  decide +kernel
def t116793 : CertTree := (.conflictDup 0 4 7 10)
theorem t116793_ok : checkTreeNode 11 72 11 [1,3,8,10,2,0,5,9,7,6] [] [] t116793 = true := by
  decide +kernel
def t116792 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t116792_ok : checkTreeNode 11 72 11 [1,3,8,0,2,0,5,9,7,6] [10] [] t116792 = true := by
  decide +kernel
def t116791 : CertTree := (.conflictDup 3 6 7 10)
theorem t116791_ok : checkTreeNode 11 72 11 [1,3,0,9,2,10,5,7,8,6] [] [] t116791 = true := by
  decide +kernel
def t116790 : CertTree := (.conflictDup 0 3 8 10)
theorem t116790_ok : checkTreeNode 11 72 11 [1,3,10,9,2,0,5,7,8,6] [] [] t116790 = true := by
  decide +kernel
def t116789 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t116789_ok : checkTreeNode 11 72 11 [1,3,0,9,2,0,5,7,8,6] [10] [] t116789 = true := by
  decide +kernel
def t116788 : CertTree := (.branch false t154454 [(2,t154455),(5,t154456)])
theorem t116788_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,5,7,9,6] [] [] t116788 = true := by
  dsimp only [t116788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154454_ok,t154455_ok,t154456_ok]
  decide +kernel
def t116787 : CertTree := (.branch false t154451 [(2,t154452),(5,t154453)])
theorem t116787_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,5,10,8,6] [] [] t116787 = true := by
  dsimp only [t116787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154451_ok,t154452_ok,t154453_ok]
  decide +kernel
def t116786 : CertTree := (.branch false t154448 [(2,t154449),(7,t154450)])
theorem t116786_ok : checkTreeNode 11 72 11 [1,3,0,7,2,10,5,0,8,6] [] [] t116786 = true := by
  dsimp only [t116786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154448_ok,t154449_ok,t154450_ok]
  decide +kernel
def t116785 : CertTree := (.conflictDup 0 3 8 10)
theorem t116785_ok : checkTreeNode 11 72 11 [1,3,10,7,2,0,5,0,8,6] [] [] t116785 = true := by
  decide +kernel
def t116784 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t116784_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,5,0,8,6] [10] [] t116784 = true := by
  decide +kernel
def t116783 : CertTree := (.branch false t154445 [(2,t154446),(5,t154447)])
theorem t116783_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,5,8,10,6] [] [] t116783 = true := by
  dsimp only [t116783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154445_ok,t154446_ok,t154447_ok]
  decide +kernel
def t116782 : CertTree := (.dual 10 [(1,p 0x15292814938a4984a4a34518828c2)] [])
theorem t116782_ok : checkTreeNode 11 72 11 [1,3,0,7,2,10,5,8,0,6] [] [] t116782 = true := by
  decide +kernel
def t116781 : CertTree := (.conflictDup 1 3 6 8)
theorem t116781_ok : checkTreeNode 11 72 11 [1,3,10,7,2,0,5,8,0,6] [] [] t116781 = true := by
  decide +kernel
def t116780 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t116780_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,5,8,0,6] [10] [] t116780 = true := by
  decide +kernel
def t116779 : CertTree := (.advance 0 3 t154444)
theorem t116779_ok : checkTreeNode 11 72 11 [1,3,7,0,2,0,5,8,9,6] [] [] t116779 = true := by
  dsimp only [t116779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154444_ok]
  decide +kernel
def t116778 : CertTree := (.branch false t154441 [(2,t154442),(5,t154443)])
theorem t116778_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,5,9,6,7] [] [] t116778 = true := by
  dsimp only [t116778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154441_ok,t154442_ok,t154443_ok]
  decide +kernel
def t116777 : CertTree := (.advance 4 6 t154440)
theorem t116777_ok : checkTreeNode 11 72 11 [1,3,0,8,2,9,5,0,6,7] [] [] t116777 = true := by
  dsimp only [t116777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154440_ok]
  decide +kernel
def t116776 : CertTree := (.conflictDup 5 7 7 9)
theorem t116776_ok : checkTreeNode 11 72 11 [1,3,8,0,2,10,5,9,6,7] [] [] t116776 = true := by
  decide +kernel
def t116775 : CertTree := (.conflictDup 0 4 7 10)
theorem t116775_ok : checkTreeNode 11 72 11 [1,3,8,10,2,0,5,9,6,7] [] [] t116775 = true := by
  decide +kernel
def t116774 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t116774_ok : checkTreeNode 11 72 11 [1,3,8,0,2,0,5,9,6,7] [10] [] t116774 = true := by
  decide +kernel
def t116773 : CertTree := (.conflictDup 3 6 7 10)
theorem t116773_ok : checkTreeNode 11 72 11 [1,3,0,9,2,10,5,7,6,8] [] [] t116773 = true := by
  decide +kernel
def t116772 : CertTree := (.conflictDup 0 3 8 10)
theorem t116772_ok : checkTreeNode 11 72 11 [1,3,10,9,2,0,5,7,6,8] [] [] t116772 = true := by
  decide +kernel
def t116771 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t116771_ok : checkTreeNode 11 72 11 [1,3,0,9,2,0,5,7,6,8] [10] [] t116771 = true := by
  decide +kernel
def t116770 : CertTree := (.advance 0 3 t154439)
theorem t116770_ok : checkTreeNode 11 72 11 [1,3,7,0,2,0,5,8,6,9] [] [] t116770 = true := by
  dsimp only [t116770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154439_ok]
  decide +kernel
def t116769 : CertTree := (.conflictDup 5 7 8 10)
theorem t116769_ok : checkTreeNode 11 72 11 [1,3,9,0,2,10,5,6,8,7] [] [] t116769 = true := by
  decide +kernel
def t116768 : CertTree := (.conflictDup 2 5 7 10)
theorem t116768_ok : checkTreeNode 11 72 11 [1,3,9,10,2,0,5,6,8,7] [] [] t116768 = true := by
  decide +kernel
def t116767 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t116767_ok : checkTreeNode 11 72 11 [1,3,9,0,2,0,5,6,8,7] [10] [] t116767 = true := by
  decide +kernel
def t116766 : CertTree := (.branch false t154435 [(3,t154436),(5,t154437),(7,t154438)])
theorem t116766_ok : checkTreeNode 11 72 11 [1,3,6,0,2,0,5,0,8,7] [] [] t116766 = true := by
  dsimp only [t116766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154435_ok,t154436_ok,t154437_ok,t154438_ok]
  decide +kernel
def t116765 : CertTree := (.branch false t154431 [(3,t154432),(5,t154433),(7,t154434)])
theorem t116765_ok : checkTreeNode 11 72 11 [1,3,6,0,2,0,5,0,7,8] [] [] t116765 = true := by
  dsimp only [t116765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154431_ok,t154432_ok,t154433_ok,t154434_ok]
  decide +kernel
def t78268 : CertTree := (.advance 3 5 t116796)
theorem t78268_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,5,9,7,6] [] [] t78268 = true := by
  dsimp only [t78268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116796_ok]
  decide +kernel
def t78267 : CertTree := (.advance 3 5 t116795)
theorem t78267_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,5,0,7,6] [] [] t78267 = true := by
  dsimp only [t78267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116795_ok]
  decide +kernel
def t78266 : CertTree := (.conflictDup 0 3 8 10)
theorem t78266_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,5,0,7,6] [] [] t78266 = true := by
  decide +kernel
def t78265 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t78265_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,5,0,7,6] [9] [] t78265 = true := by
  decide +kernel
def t78264 : CertTree := (.branch false t116792 [(3,t116793),(5,t116794)])
theorem t78264_ok : checkTreeNode 11 72 10 [1,3,8,0,2,0,5,9,7,6] [] [] t78264 = true := by
  dsimp only [t78264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116792_ok,t116793_ok,t116794_ok]
  decide +kernel
def t78263 : CertTree := (.conflictDup 1 3 4 6)
theorem t78263_ok : checkTreeNode 11 72 10 [1,3,8,0,2,9,5,0,7,6] [] [] t78263 = true := by
  decide +kernel
def t78262 : CertTree := (.conflictDup 1 3 3 5)
theorem t78262_ok : checkTreeNode 11 72 10 [1,3,8,9,2,0,5,0,7,6] [] [] t78262 = true := by
  decide +kernel
def t78261 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t78261_ok : checkTreeNode 11 72 10 [1,3,8,0,2,0,5,0,7,6] [9] [] t78261 = true := by
  decide +kernel
def t78260 : CertTree := (.conflictDup 5 7 8 10)
theorem t78260_ok : checkTreeNode 11 72 10 [1,3,0,0,2,9,5,7,8,6] [] [] t78260 = true := by
  decide +kernel
def t78259 : CertTree := (.branch false t116789 [(2,t116790),(5,t116791)])
theorem t78259_ok : checkTreeNode 11 72 10 [1,3,0,9,2,0,5,7,8,6] [] [] t78259 = true := by
  dsimp only [t78259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116789_ok,t116790_ok,t116791_ok]
  decide +kernel
def t78258 : CertTree := (.conflictDup 1 3 6 8)
theorem t78258_ok : checkTreeNode 11 72 10 [1,3,9,0,2,0,5,7,8,6] [] [] t78258 = true := by
  decide +kernel
def t78257 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78257_ok : checkTreeNode 11 72 10 [1,3,0,0,2,0,5,7,8,6] [9] [] t78257 = true := by
  decide +kernel
def t78256 : CertTree := (.conflictDup 4 7 8 10)
theorem t78256_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,5,7,9,6] [] [] t78256 = true := by
  decide +kernel
def t78255 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t78255_ok : checkTreeNode 11 72 10 [1,3,0,9,2,8,5,7,0,6] [] [] t78255 = true := by
  decide +kernel
def t78254 : CertTree := (.conflictDup 1 3 6 8)
theorem t78254_ok : checkTreeNode 11 72 10 [1,3,9,0,2,8,5,7,0,6] [] [] t78254 = true := by
  decide +kernel
def t78253 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t78253_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,5,7,0,6] [9] [] t78253 = true := by
  decide +kernel
def t78252 : CertTree := (.advance 3 5 t116788)
theorem t78252_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,5,7,9,6] [] [] t78252 = true := by
  dsimp only [t78252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116788_ok]
  decide +kernel
def t78251 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2),(2,p 0x4a52)] [])
theorem t78251_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,5,7,0,6] [] [] t78251 = true := by
  decide +kernel
def t78250 : CertTree := (.conflictDup 1 3 6 8)
theorem t78250_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,5,7,0,6] [] [] t78250 = true := by
  decide +kernel
def t78249 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t78249_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,5,7,0,6] [9] [] t78249 = true := by
  decide +kernel
def t78248 : CertTree := (.branch false t116784 [(2,t116785),(5,t116786),(7,t116787)])
theorem t78248_ok : checkTreeNode 11 72 10 [1,3,0,7,2,0,5,0,8,6] [] [] t78248 = true := by
  dsimp only [t78248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116784_ok,t116785_ok,t116786_ok,t116787_ok]
  decide +kernel
def t78247 : CertTree := (.branch false t116780 [(2,t116781),(5,t116782),(8,t116783)])
theorem t78247_ok : checkTreeNode 11 72 10 [1,3,0,7,2,0,5,8,0,6] [] [] t78247 = true := by
  dsimp only [t78247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116780_ok,t116781_ok,t116782_ok,t116783_ok]
  decide +kernel
def t78246 : CertTree := (.conflictDup 6 8 8 10)
theorem t78246_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,5,9,8,6] [] [] t78246 = true := by
  decide +kernel
def t78245 : CertTree := (.conflictDup 5 7 8 10)
theorem t78245_ok : checkTreeNode 11 72 10 [1,3,7,0,2,9,5,0,8,6] [] [] t78245 = true := by
  decide +kernel
def t78244 : CertTree := (.conflictDup 0 3 3 5)
theorem t78244_ok : checkTreeNode 11 72 10 [1,3,7,9,2,0,5,0,8,6] [] [] t78244 = true := by
  decide +kernel
def t78243 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t78243_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,5,0,8,6] [9] [] t78243 = true := by
  decide +kernel
def t78242 : CertTree := (.advance 1 3 t116779)
theorem t78242_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,5,8,9,6] [] [] t78242 = true := by
  dsimp only [t78242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116779_ok]
  decide +kernel
def t78241 : CertTree := (.conflictDup 0 3 4 6)
theorem t78241_ok : checkTreeNode 11 72 10 [1,3,7,0,2,9,5,8,0,6] [] [] t78241 = true := by
  decide +kernel
def t78240 : CertTree := (.conflictDup 0 3 3 5)
theorem t78240_ok : checkTreeNode 11 72 10 [1,3,7,9,2,0,5,8,0,6] [] [] t78240 = true := by
  decide +kernel
def t78239 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t78239_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,5,8,0,6] [9] [] t78239 = true := by
  decide +kernel
def t78238 : CertTree := (.advance 3 5 t116778)
theorem t78238_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,5,9,6,7] [] [] t78238 = true := by
  dsimp only [t78238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116778_ok]
  decide +kernel
def t78237 : CertTree := (.advance 3 5 t116777)
theorem t78237_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,5,0,6,7] [] [] t78237 = true := by
  dsimp only [t78237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116777_ok]
  decide +kernel
def t78236 : CertTree := (.conflictDup 0 3 8 10)
theorem t78236_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,5,0,6,7] [] [] t78236 = true := by
  decide +kernel
def t78235 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t78235_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,5,0,6,7] [9] [] t78235 = true := by
  decide +kernel
def t78234 : CertTree := (.branch false t116774 [(3,t116775),(5,t116776)])
theorem t78234_ok : checkTreeNode 11 72 10 [1,3,8,0,2,0,5,9,6,7] [] [] t78234 = true := by
  dsimp only [t78234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116774_ok,t116775_ok,t116776_ok]
  decide +kernel
def t78233 : CertTree := (.conflictDup 1 3 4 6)
theorem t78233_ok : checkTreeNode 11 72 10 [1,3,8,0,2,9,5,0,6,7] [] [] t78233 = true := by
  decide +kernel
def t78232 : CertTree := (.conflictDup 1 3 3 5)
theorem t78232_ok : checkTreeNode 11 72 10 [1,3,8,9,2,0,5,0,6,7] [] [] t78232 = true := by
  decide +kernel
def t78231 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t78231_ok : checkTreeNode 11 72 10 [1,3,8,0,2,0,5,0,6,7] [9] [] t78231 = true := by
  decide +kernel
def t78230 : CertTree := (.conflictDup 5 7 8 10)
theorem t78230_ok : checkTreeNode 11 72 10 [1,3,0,0,2,9,5,7,6,8] [] [] t78230 = true := by
  decide +kernel
def t78229 : CertTree := (.branch false t116771 [(2,t116772),(5,t116773)])
theorem t78229_ok : checkTreeNode 11 72 10 [1,3,0,9,2,0,5,7,6,8] [] [] t78229 = true := by
  dsimp only [t78229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116771_ok,t116772_ok,t116773_ok]
  decide +kernel
def t78228 : CertTree := (.conflictDup 0 3 7 9)
theorem t78228_ok : checkTreeNode 11 72 10 [1,3,9,0,2,0,5,7,6,8] [] [] t78228 = true := by
  decide +kernel
def t78227 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78227_ok : checkTreeNode 11 72 10 [1,3,0,0,2,0,5,7,6,8] [9] [] t78227 = true := by
  decide +kernel
def t78226 : CertTree := (.conflictDup 6 8 8 10)
theorem t78226_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,5,9,6,8] [] [] t78226 = true := by
  decide +kernel
def t78225 : CertTree := (.conflictDup 5 7 8 10)
theorem t78225_ok : checkTreeNode 11 72 10 [1,3,7,0,2,9,5,0,6,8] [] [] t78225 = true := by
  decide +kernel
def t78224 : CertTree := (.conflictDup 0 3 3 5)
theorem t78224_ok : checkTreeNode 11 72 10 [1,3,7,9,2,0,5,0,6,8] [] [] t78224 = true := by
  decide +kernel
def t78223 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t78223_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,5,0,6,8] [9] [] t78223 = true := by
  decide +kernel
def t78222 : CertTree := (.advance 1 3 t116770)
theorem t78222_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,5,8,6,9] [] [] t78222 = true := by
  dsimp only [t78222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116770_ok]
  decide +kernel
def t78221 : CertTree := (.conflictDup 5 7 7 9)
theorem t78221_ok : checkTreeNode 11 72 10 [1,3,7,0,2,9,5,8,6,0] [] [] t78221 = true := by
  decide +kernel
def t78220 : CertTree := (.conflictDup 1 4 6 9)
theorem t78220_ok : checkTreeNode 11 72 10 [1,3,7,9,2,0,5,8,6,0] [] [] t78220 = true := by
  decide +kernel
def t78219 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e54831478c41852082902),(2,p 0xa94a48a520528e44731468a41842082102),(2,p 0x54a52452903c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t78219_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,5,8,6,0] [9] [] t78219 = true := by
  decide +kernel
def t78218 : CertTree := (.conflictDup 5 7 7 9)
theorem t78218_ok : checkTreeNode 11 72 10 [1,3,0,0,2,9,5,6,8,7] [] [] t78218 = true := by
  decide +kernel
def t78217 : CertTree := (.conflictDup 3 5 6 8)
theorem t78217_ok : checkTreeNode 11 72 10 [1,3,0,9,2,0,5,6,8,7] [] [] t78217 = true := by
  decide +kernel
def t78216 : CertTree := (.branch false t116767 [(3,t116768),(5,t116769)])
theorem t78216_ok : checkTreeNode 11 72 10 [1,3,9,0,2,0,5,6,8,7] [] [] t78216 = true := by
  dsimp only [t78216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116767_ok,t116768_ok,t116769_ok]
  decide +kernel
def t78215 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78215_ok : checkTreeNode 11 72 10 [1,3,0,0,2,0,5,6,8,7] [9] [] t78215 = true := by
  decide +kernel
def t78214 : CertTree := (.conflictDup 4 6 6 8)
theorem t78214_ok : checkTreeNode 11 72 10 [1,3,0,0,2,9,5,6,7,8] [] [] t78214 = true := by
  decide +kernel
def t78213 : CertTree := (.conflictDup 3 5 6 8)
theorem t78213_ok : checkTreeNode 11 72 10 [1,3,0,9,2,0,5,6,7,8] [] [] t78213 = true := by
  decide +kernel
def t78212 : CertTree := (.conflictDup 0 3 7 9)
theorem t78212_ok : checkTreeNode 11 72 10 [1,3,9,0,2,0,5,6,7,8] [] [] t78212 = true := by
  decide +kernel
def t78211 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78211_ok : checkTreeNode 11 72 10 [1,3,0,0,2,0,5,6,7,8] [9] [] t78211 = true := by
  decide +kernel
def t78210 : CertTree := (.advance 0 3 t116766)
theorem t78210_ok : checkTreeNode 11 72 10 [1,3,6,0,2,0,5,0,8,7] [] [] t78210 = true := by
  dsimp only [t78210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116766_ok]
  decide +kernel
def t78209 : CertTree := (.advance 0 3 t116765)
theorem t78209_ok : checkTreeNode 11 72 10 [1,3,6,0,2,0,5,0,7,8] [] [] t78209 = true := by
  dsimp only [t78209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116765_ok]
  decide +kernel
def t44896 : CertTree := (.conflictDup 6 8 8 10)
theorem t44896_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,5,8,7,6] [] [] t44896 = true := by
  decide +kernel
def t44895 : CertTree := (.conflictDup 5 7 8 10)
theorem t44895_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,5,0,7,6] [] [] t44895 = true := by
  decide +kernel
def t44894 : CertTree := (.branch false t78265 [(2,t78266),(5,t78267),(7,t78268)])
theorem t44894_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,5,0,7,6] [] [] t44894 = true := by
  dsimp only [t44894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78265_ok,t78266_ok,t78267_ok,t78268_ok]
  decide +kernel
def t44893 : CertTree := (.branch false t78261 [(3,t78262),(5,t78263),(7,t78264)])
theorem t44893_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,5,0,7,6] [] [] t44893 = true := by
  dsimp only [t44893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78261_ok,t78262_ok,t78263_ok,t78264_ok]
  decide +kernel
def t44892 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44892_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,5,0,7,6] [8] [] t44892 = true := by
  decide +kernel
def t44891 : CertTree := (.branch false t78257 [(2,t78258),(3,t78259),(5,t78260)])
theorem t44891_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,5,7,8,6] [] [] t44891 = true := by
  dsimp only [t44891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78257_ok,t78258_ok,t78259_ok,t78260_ok]
  decide +kernel
def t44890 : CertTree := (.branch false t78253 [(2,t78254),(3,t78255),(8,t78256)])
theorem t44890_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,5,7,0,6] [] [] t44890 = true := by
  dsimp only [t44890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78253_ok,t78254_ok,t78255_ok,t78256_ok]
  decide +kernel
def t44889 : CertTree := (.branch false t78249 [(2,t78250),(5,t78251),(8,t78252)])
theorem t44889_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,5,7,0,6] [] [] t44889 = true := by
  dsimp only [t44889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78249_ok,t78250_ok,t78251_ok,t78252_ok]
  decide +kernel
def t44888 : CertTree := (.conflictDup 0 3 6 8)
theorem t44888_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,5,7,0,6] [] [] t44888 = true := by
  decide +kernel
def t44887 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t44887_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,5,7,0,6] [8] [] t44887 = true := by
  decide +kernel
def t44886 : CertTree := (.conflictDup 4 7 8 10)
theorem t44886_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,5,0,8,6] [] [] t44886 = true := by
  decide +kernel
def t44885 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t44885_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,5,8,0,6] [] [] t44885 = true := by
  decide +kernel
def t44884 : CertTree := (.dual 9999 [(769,p 0x555290714830841442083c618830c2),(1539,p 0x2a4210),(769,p 0x4a52)] [])
theorem t44884_ok : checkTreeNode 11 72 9 [1,3,0,8,2,7,5,0,0,6] [] [] t44884 = true := by
  decide +kernel
def t44883 : CertTree := (.conflictDup 0 3 5 7)
theorem t44883_ok : checkTreeNode 11 72 9 [1,3,8,0,2,7,5,0,0,6] [] [] t44883 = true := by
  decide +kernel
def t44882 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t44882_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,5,0,0,6] [8] [] t44882 = true := by
  decide +kernel
def t44881 : CertTree := (.advance 3 5 t78248)
theorem t44881_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,5,0,8,6] [] [] t44881 = true := by
  dsimp only [t44881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78248_ok]
  decide +kernel
def t44880 : CertTree := (.advance 3 5 t78247)
theorem t44880_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,5,8,0,6] [] [] t44880 = true := by
  dsimp only [t44880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78247_ok]
  decide +kernel
def t44879 : CertTree := (.dual 10 [(1,p 0x5552907128308414420834518828c2),(3,p 0x4a52)] [])
theorem t44879_ok : checkTreeNode 11 72 9 [1,3,0,7,2,8,5,0,0,6] [] [] t44879 = true := by
  decide +kernel
def t44878 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t44878_ok : checkTreeNode 11 72 9 [1,3,8,7,2,0,5,0,0,6] [] [] t44878 = true := by
  decide +kernel
def t44877 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t44877_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,5,0,0,6] [8] [] t44877 = true := by
  decide +kernel
def t44876 : CertTree := (.branch false t78243 [(3,t78244),(5,t78245),(7,t78246)])
theorem t44876_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,5,0,8,6] [] [] t44876 = true := by
  dsimp only [t44876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78243_ok,t78244_ok,t78245_ok,t78246_ok]
  decide +kernel
def t44875 : CertTree := (.branch false t78239 [(3,t78240),(5,t78241),(8,t78242)])
theorem t44875_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,5,8,0,6] [] [] t44875 = true := by
  dsimp only [t44875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78239_ok,t78240_ok,t78241_ok,t78242_ok]
  decide +kernel
def t44874 : CertTree := (.conflictDup 1 3 4 6)
theorem t44874_ok : checkTreeNode 11 72 9 [1,3,7,0,2,8,5,0,0,6] [] [] t44874 = true := by
  decide +kernel
def t44873 : CertTree := (.conflictDup 1 3 3 5)
theorem t44873_ok : checkTreeNode 11 72 9 [1,3,7,8,2,0,5,0,0,6] [] [] t44873 = true := by
  decide +kernel
def t44872 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t44872_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,5,0,0,6] [8] [] t44872 = true := by
  decide +kernel
def t44871 : CertTree := (.conflictDup 6 8 8 10)
theorem t44871_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,5,8,6,7] [] [] t44871 = true := by
  decide +kernel
def t44870 : CertTree := (.conflictDup 5 7 8 10)
theorem t44870_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,5,0,6,7] [] [] t44870 = true := by
  decide +kernel
def t44869 : CertTree := (.branch false t78235 [(2,t78236),(5,t78237),(7,t78238)])
theorem t44869_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,5,0,6,7] [] [] t44869 = true := by
  dsimp only [t44869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78235_ok,t78236_ok,t78237_ok,t78238_ok]
  decide +kernel
def t44868 : CertTree := (.branch false t78231 [(3,t78232),(5,t78233),(7,t78234)])
theorem t44868_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,5,0,6,7] [] [] t44868 = true := by
  dsimp only [t44868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78231_ok,t78232_ok,t78233_ok,t78234_ok]
  decide +kernel
def t44867 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44867_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,5,0,6,7] [8] [] t44867 = true := by
  decide +kernel
def t44866 : CertTree := (.branch false t78227 [(2,t78228),(3,t78229),(5,t78230)])
theorem t44866_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,5,7,6,8] [] [] t44866 = true := by
  dsimp only [t44866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78227_ok,t78228_ok,t78229_ok,t78230_ok]
  decide +kernel
def t44865 : CertTree := (.conflictDup 5 7 7 9)
theorem t44865_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,5,7,6,0] [] [] t44865 = true := by
  decide +kernel
def t44864 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t44864_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,5,7,6,0] [] [] t44864 = true := by
  decide +kernel
def t44863 : CertTree := (.conflictDup 0 3 6 8)
theorem t44863_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,5,7,6,0] [] [] t44863 = true := by
  decide +kernel
def t44862 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t44862_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,5,7,6,0] [8] [] t44862 = true := by
  decide +kernel
def t44861 : CertTree := (.conflictDup 4 7 8 10)
theorem t44861_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,5,0,6,8] [] [] t44861 = true := by
  decide +kernel
def t44860 : CertTree := (.conflictDup 4 7 7 9)
theorem t44860_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,5,8,6,0] [] [] t44860 = true := by
  decide +kernel
def t44859 : CertTree := (.dual 10002 [(667,p 0x54a524a94838a4184a0a34618830c2),(666,p 0x15294926420e1c318818c2)] [])
theorem t44859_ok : checkTreeNode 11 72 9 [1,3,0,8,2,7,5,0,6,0] [] [] t44859 = true := by
  decide +kernel
def t44858 : CertTree := (.conflictDup 0 3 5 7)
theorem t44858_ok : checkTreeNode 11 72 9 [1,3,8,0,2,7,5,0,6,0] [] [] t44858 = true := by
  decide +kernel
def t44857 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t44857_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,5,0,6,0] [8] [] t44857 = true := by
  decide +kernel
def t44856 : CertTree := (.branch false t78223 [(3,t78224),(5,t78225),(7,t78226)])
theorem t44856_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,5,0,6,8] [] [] t44856 = true := by
  dsimp only [t44856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78223_ok,t78224_ok,t78225_ok,t78226_ok]
  decide +kernel
def t44855 : CertTree := (.branch false t78219 [(3,t78220),(5,t78221),(9,t78222)])
theorem t44855_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,5,8,6,0] [] [] t44855 = true := by
  dsimp only [t44855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78219_ok,t78220_ok,t78221_ok,t78222_ok]
  decide +kernel
def t44854 : CertTree := (.conflictDup 1 3 4 6)
theorem t44854_ok : checkTreeNode 11 72 9 [1,3,7,0,2,8,5,0,6,0] [] [] t44854 = true := by
  decide +kernel
def t44853 : CertTree := (.conflictDup 1 3 3 5)
theorem t44853_ok : checkTreeNode 11 72 9 [1,3,7,8,2,0,5,0,6,0] [] [] t44853 = true := by
  decide +kernel
def t44852 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t44852_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,5,0,6,0] [8] [] t44852 = true := by
  decide +kernel
def t44851 : CertTree := (.branch false t78215 [(2,t78216),(3,t78217),(5,t78218)])
theorem t44851_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,5,6,8,7] [] [] t44851 = true := by
  dsimp only [t44851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78215_ok,t78216_ok,t78217_ok,t78218_ok]
  decide +kernel
def t44850 : CertTree := (.dual 10004 [(455,p 0x54a4a0524e252612929134518828c2),(454,p 0x15292812938f1c318818c2),(1364,p 0xa92940b1c318818c2)] [])
theorem t44850_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,5,6,0,7] [] [] t44850 = true := by
  decide +kernel
def t44849 : CertTree := (.dual 9999 [(370,p 0x54a4a0524e4c931441882c518828c2),(741,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t44849_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,5,6,0,7] [] [] t44849 = true := by
  decide +kernel
def t44848 : CertTree := (.conflictDup 1 3 6 8)
theorem t44848_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,5,6,0,7] [] [] t44848 = true := by
  decide +kernel
def t44847 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t44847_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,5,6,0,7] [8] [] t44847 = true := by
  decide +kernel
def t44846 : CertTree := (.branch false t78211 [(2,t78212),(3,t78213),(5,t78214)])
theorem t44846_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,5,6,7,8] [] [] t44846 = true := by
  dsimp only [t44846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78211_ok,t78212_ok,t78213_ok,t78214_ok]
  decide +kernel
def t44845 : CertTree := (.conflictDup 5 7 7 9)
theorem t44845_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,5,6,7,0] [] [] t44845 = true := by
  decide +kernel
def t44844 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t44844_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,5,6,7,0] [] [] t44844 = true := by
  decide +kernel
def t44843 : CertTree := (.conflictDup 1 3 6 8)
theorem t44843_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,5,6,7,0] [] [] t44843 = true := by
  decide +kernel
def t44842 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t44842_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,5,6,7,0] [8] [] t44842 = true := by
  decide +kernel
def t44841 : CertTree := (.advance 1 3 t78210)
theorem t44841_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,5,0,8,7] [] [] t44841 = true := by
  dsimp only [t44841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78210_ok]
  decide +kernel
def t44840 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831468a41852082902),(1,p 0x25291a318a),(2,p 0x4a52)] [])
theorem t44840_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,5,8,0,7] [] [] t44840 = true := by
  decide +kernel
def t44839 : CertTree := (.conflictDup 0 3 4 6)
theorem t44839_ok : checkTreeNode 11 72 9 [1,3,6,0,2,8,5,0,0,7] [] [] t44839 = true := by
  decide +kernel
def t44838 : CertTree := (.conflictDup 0 3 3 5)
theorem t44838_ok : checkTreeNode 11 72 9 [1,3,6,8,2,0,5,0,0,7] [] [] t44838 = true := by
  decide +kernel
def t44837 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t44837_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,5,0,0,7] [8] [] t44837 = true := by
  decide +kernel
def t44836 : CertTree := (.advance 1 3 t78209)
theorem t44836_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,5,0,7,8] [] [] t44836 = true := by
  dsimp only [t44836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78209_ok]
  decide +kernel
def t44835 : CertTree := (.dual 10000 [(909,p 0xa94a48a520528e54831478c41852082902),(5455,p 0x5294)] [])
theorem t44835_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,5,8,7,0] [] [] t44835 = true := by
  decide +kernel
def t44834 : CertTree := (.conflictDup 0 3 4 6)
theorem t44834_ok : checkTreeNode 11 72 9 [1,3,6,0,2,8,5,0,7,0] [] [] t44834 = true := by
  decide +kernel
def t44833 : CertTree := (.conflictDup 0 3 3 5)
theorem t44833_ok : checkTreeNode 11 72 9 [1,3,6,8,2,0,5,0,7,0] [] [] t44833 = true := by
  decide +kernel
def t44832 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t44832_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,5,0,7,0] [8] [] t44832 = true := by
  decide +kernel
def t22029 : CertTree := (.branch false t44892 [(2,t44893),(3,t44894),(5,t44895),(7,t44896)])
theorem t22029_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,5,0,7,6] [] [] t22029 = true := by
  dsimp only [t22029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44892_ok,t44893_ok,t44894_ok,t44895_ok,t44896_ok]
  decide +kernel
def t22028 : CertTree := (.branch false t44887 [(2,t44888),(3,t44889),(5,t44890),(8,t44891)])
theorem t22028_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,5,7,0,6] [] [] t22028 = true := by
  dsimp only [t22028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44887_ok,t44888_ok,t44889_ok,t44890_ok,t44891_ok]
  decide +kernel
def t22027 : CertTree := (.branch false t44882 [(2,t44883),(3,t44884),(7,t44885),(8,t44886)])
theorem t22027_ok : checkTreeNode 11 72 8 [1,3,0,0,2,7,5,0,0,6] [] [] t22027 = true := by
  dsimp only [t22027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44882_ok,t44883_ok,t44884_ok,t44885_ok,t44886_ok]
  decide +kernel
def t22026 : CertTree := (.branch false t44877 [(2,t44878),(5,t44879),(7,t44880),(8,t44881)])
theorem t22026_ok : checkTreeNode 11 72 8 [1,3,0,7,2,0,5,0,0,6] [] [] t22026 = true := by
  dsimp only [t22026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44877_ok,t44878_ok,t44879_ok,t44880_ok,t44881_ok]
  decide +kernel
def t22025 : CertTree := (.branch false t44872 [(3,t44873),(5,t44874),(7,t44875),(8,t44876)])
theorem t22025_ok : checkTreeNode 11 72 8 [1,3,7,0,2,0,5,0,0,6] [] [] t22025 = true := by
  dsimp only [t22025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44872_ok,t44873_ok,t44874_ok,t44875_ok,t44876_ok]
  decide +kernel
def t22024 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t22024_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,5,0,0,6] [7] [] t22024 = true := by
  decide +kernel
def t22023 : CertTree := (.branch false t44867 [(2,t44868),(3,t44869),(5,t44870),(7,t44871)])
theorem t22023_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,5,0,6,7] [] [] t22023 = true := by
  dsimp only [t22023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44867_ok,t44868_ok,t44869_ok,t44870_ok,t44871_ok]
  decide +kernel
def t22022 : CertTree := (.branch false t44862 [(2,t44863),(3,t44864),(5,t44865),(9,t44866)])
theorem t22022_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,5,7,6,0] [] [] t22022 = true := by
  dsimp only [t22022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44862_ok,t44863_ok,t44864_ok,t44865_ok,t44866_ok]
  decide +kernel
def t22021 : CertTree := (.branch false t44857 [(2,t44858),(3,t44859),(7,t44860),(9,t44861)])
theorem t22021_ok : checkTreeNode 11 72 8 [1,3,0,0,2,7,5,0,6,0] [] [] t22021 = true := by
  dsimp only [t22021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44857_ok,t44858_ok,t44859_ok,t44860_ok,t44861_ok]
  decide +kernel
def t22020 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t22020_ok : checkTreeNode 11 72 8 [1,3,0,7,2,0,5,0,6,0] [] [] t22020 = true := by
  decide +kernel
def t22019 : CertTree := (.branch false t44852 [(3,t44853),(5,t44854),(7,t44855),(9,t44856)])
theorem t22019_ok : checkTreeNode 11 72 8 [1,3,7,0,2,0,5,0,6,0] [] [] t22019 = true := by
  dsimp only [t22019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44852_ok,t44853_ok,t44854_ok,t44855_ok,t44856_ok]
  decide +kernel
def t22018 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t22018_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,5,0,6,0] [7] [] t22018 = true := by
  decide +kernel
def t22017 : CertTree := (.branch false t44847 [(2,t44848),(3,t44849),(5,t44850),(8,t44851)])
theorem t22017_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,5,6,0,7] [] [] t22017 = true := by
  dsimp only [t22017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44847_ok,t44848_ok,t44849_ok,t44850_ok,t44851_ok]
  decide +kernel
def t22016 : CertTree := (.branch false t44842 [(2,t44843),(3,t44844),(5,t44845),(9,t44846)])
theorem t22016_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,5,6,7,0] [] [] t22016 = true := by
  dsimp only [t22016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44842_ok,t44843_ok,t44844_ok,t44845_ok,t44846_ok]
  decide +kernel
def t22015 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t22015_ok : checkTreeNode 11 72 8 [1,3,0,0,2,7,5,6,0,0] [] [] t22015 = true := by
  decide +kernel
def t22014 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t22014_ok : checkTreeNode 11 72 8 [1,3,0,7,2,0,5,6,0,0] [] [] t22014 = true := by
  decide +kernel
def t22013 : CertTree := (.conflictDup 0 3 6 8)
theorem t22013_ok : checkTreeNode 11 72 8 [1,3,7,0,2,0,5,6,0,0] [] [] t22013 = true := by
  decide +kernel
def t22012 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t22012_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,5,6,0,0] [7] [] t22012 = true := by
  decide +kernel
def t22011 : CertTree := (.branch false t44837 [(3,t44838),(5,t44839),(7,t44840),(8,t44841)])
theorem t22011_ok : checkTreeNode 11 72 8 [1,3,6,0,2,0,5,0,0,7] [] [] t22011 = true := by
  dsimp only [t22011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44837_ok,t44838_ok,t44839_ok,t44840_ok,t44841_ok]
  decide +kernel
def t22010 : CertTree := (.branch false t44832 [(3,t44833),(5,t44834),(7,t44835),(9,t44836)])
theorem t22010_ok : checkTreeNode 11 72 8 [1,3,6,0,2,0,5,0,7,0] [] [] t22010 = true := by
  dsimp only [t22010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44832_ok,t44833_ok,t44834_ok,t44835_ok,t44836_ok]
  decide +kernel
def t22009 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831468a41852082902),(1,p 0x5494a4318c)] [])
theorem t22009_ok : checkTreeNode 11 72 8 [1,3,6,0,2,0,5,7,0,0] [] [] t22009 = true := by
  decide +kernel
def t22008 : CertTree := (.conflictDup 1 3 4 6)
theorem t22008_ok : checkTreeNode 11 72 8 [1,3,6,0,2,7,5,0,0,0] [] [] t22008 = true := by
  decide +kernel
def t22007 : CertTree := (.conflictDup 1 3 3 5)
theorem t22007_ok : checkTreeNode 11 72 8 [1,3,6,7,2,0,5,0,0,0] [] [] t22007 = true := by
  decide +kernel
def t22006 : CertTree := (.dual 30 [(1,p 0x2aaaa520e54831478c41852082902),(2,p 0x2aaaa520e44731468a41842082102),(2,p 0xaaa52103c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t22006_ok : checkTreeNode 11 72 8 [1,3,6,0,2,0,5,0,0,0] [7] [] t22006 = true := by
  decide +kernel
def t8378 : CertTree := (.branch false t22024 [(2,t22025),(3,t22026),(5,t22027),(7,t22028),(8,t22029)])
theorem t8378_ok : checkTreeNode 11 72 7 [1,3,0,0,2,0,5,0,0,6] [] [] t8378 = true := by
  dsimp only [t8378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22024_ok,t22025_ok,t22026_ok,t22027_ok,t22028_ok,t22029_ok]
  decide +kernel
def t8377 : CertTree := (.branch false t22018 [(2,t22019),(3,t22020),(5,t22021),(7,t22022),(9,t22023)])
theorem t8377_ok : checkTreeNode 11 72 7 [1,3,0,0,2,0,5,0,6,0] [] [] t8377 = true := by
  dsimp only [t8377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22018_ok,t22019_ok,t22020_ok,t22021_ok,t22022_ok,t22023_ok]
  decide +kernel
def t8376 : CertTree := (.branch false t22012 [(2,t22013),(3,t22014),(5,t22015),(8,t22016),(9,t22017)])
theorem t8376_ok : checkTreeNode 11 72 7 [1,3,0,0,2,0,5,6,0,0] [] [] t8376 = true := by
  dsimp only [t8376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22012_ok,t22013_ok,t22014_ok,t22015_ok,t22016_ok,t22017_ok]
  decide +kernel
def t8375 : CertTree := (.dual 9998 [(526,p 0x2aaaa520e29061482913c618830c2),(1053,p 0xaaa990838b1c318818c2),(1579,p 0x2a4a52)] [])
theorem t8375_ok : checkTreeNode 11 72 7 [1,3,0,0,2,6,5,0,0,0] [] [] t8375 = true := by
  decide +kernel
def t8374 : CertTree := (.dual 10000 [(741,p 0x2aaaa520e4c831441882c518828c2),(370,p 0x2aaaa520e44731439882c518828c2),(2593,p 0x2a4a52)] [])
theorem t8374_ok : checkTreeNode 11 72 7 [1,3,0,6,2,0,5,0,0,0] [] [] t8374 = true := by
  decide +kernel
def t8373 : CertTree := (.branch false t22006 [(3,t22007),(5,t22008),(7,t22009),(8,t22010),(9,t22011)])
theorem t8373_ok : checkTreeNode 11 72 7 [1,3,6,0,2,0,5,0,0,0] [] [] t8373 = true := by
  dsimp only [t8373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22006_ok,t22007_ok,t22008_ok,t22009_ok,t22010_ok,t22011_ok]
  decide +kernel
def t8372 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t8372_ok : checkTreeNode 11 72 7 [1,3,0,0,2,0,5,0,0,0] [6] [] t8372 = true := by
  decide +kernel
def t2505 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f1883162882),(2,p 0x2aaaa88e628d1483122082),(2,p 0xaaa79e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t2505_ok : checkTreeNode 11 72 6 [1,0,3,0,2,0,0,0,0,4] [5] [] t2505 = true := by
  decide +kernel
def t2473 : CertTree := (.branch false t8372 [(2,t8373),(3,t8374),(5,t8375),(7,t8376),(8,t8377),(9,t8378)])
theorem t2473_ok : checkTreeNode 11 72 6 [1,3,0,0,2,0,5,0,0,0] [] [] t2473 = true := by
  dsimp only [t2473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8372_ok,t8373_ok,t8374_ok,t8375_ok,t8376_ok,t8377_ok,t8378_ok]
  decide +kernel
end Pure11L72
