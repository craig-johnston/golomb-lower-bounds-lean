import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229530 : CertTree := (.conflictDup 0 4 6 9)
theorem t229530_ok : checkTreeNode 11 72 17 [4,1,16,3,9,10,11,7,6,2] [14] [] t229530 = true := by
  decide +kernel
def t229529 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229529_ok : checkTreeNode 11 72 17 [4,1,0,3,9,10,11,7,6,2] [16,14] [] t229529 = true := by
  decide +kernel
def t227814 : CertTree := (.branch false t229529 [(2,t229530)])
theorem t227814_ok : checkTreeNode 11 72 16 [4,1,0,3,9,10,11,7,6,2] [14] [] t227814 = true := by
  dsimp only [t227814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229529_ok,t229530_ok]
  decide +kernel
def t224567 : CertTree := (.conflictDup 2 4 7 10)
theorem t224567_ok : checkTreeNode 11 72 15 [4,1,6,14,3,13,9,8,10,2] [] [] t224567 = true := by
  decide +kernel
def t224566 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t224566_ok : checkTreeNode 11 72 15 [4,1,6,0,3,13,9,8,10,2] [14] [] t224566 = true := by
  decide +kernel
def t224565 : CertTree := (.conflictDup 2 5 7 10)
theorem t224565_ok : checkTreeNode 11 72 15 [4,1,6,14,3,9,10,8,13,2] [] [] t224565 = true := by
  decide +kernel
def t224564 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224564_ok : checkTreeNode 11 72 15 [4,1,6,0,3,9,10,8,13,2] [14] [] t224564 = true := by
  decide +kernel
def t224563 : CertTree := (.conflictDup 0 4 7 10)
theorem t224563_ok : checkTreeNode 11 72 15 [4,1,6,14,3,9,8,10,13,2] [] [] t224563 = true := by
  decide +kernel
def t224562 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224562_ok : checkTreeNode 11 72 15 [4,1,6,0,3,9,8,10,13,2] [14] [] t224562 = true := by
  decide +kernel
def t224542 : CertTree := (.conflictDup 1 3 7 10)
theorem t224542_ok : checkTreeNode 11 72 15 [4,1,14,3,9,10,11,7,6,2] [] [] t224542 = true := by
  decide +kernel
def t224541 : CertTree := (.advance 7 10 t227814)
theorem t224541_ok : checkTreeNode 11 72 15 [4,1,0,3,9,10,11,7,6,2] [14] [] t224541 = true := by
  dsimp only [t224541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227814_ok]
  decide +kernel
def t217113 : CertTree := (.branch false t224566 [(3,t224567)])
theorem t217113_ok : checkTreeNode 11 72 14 [4,1,6,0,3,13,9,8,10,2] [] [] t217113 = true := by
  dsimp only [t217113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224566_ok,t224567_ok]
  decide +kernel
def t217112 : CertTree := (.conflictDup 1 4 7 10)
theorem t217112_ok : checkTreeNode 11 72 14 [4,1,6,13,3,0,9,8,10,2] [] [] t217112 = true := by
  decide +kernel
def t217111 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t217111_ok : checkTreeNode 11 72 14 [4,1,6,0,3,0,9,8,10,2] [13] [] t217111 = true := by
  decide +kernel
def t217110 : CertTree := (.branch false t224564 [(3,t224565)])
theorem t217110_ok : checkTreeNode 11 72 14 [4,1,6,0,3,9,10,8,13,2] [] [] t217110 = true := by
  dsimp only [t217110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224564_ok,t224565_ok]
  decide +kernel
def t217109 : CertTree := (.conflictDup 0 5 5 8)
theorem t217109_ok : checkTreeNode 11 72 14 [4,1,6,13,3,9,10,8,0,2] [] [] t217109 = true := by
  decide +kernel
def t217108 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t217108_ok : checkTreeNode 11 72 14 [4,1,6,0,3,9,10,8,0,2] [13] [] t217108 = true := by
  decide +kernel
def t217107 : CertTree := (.conflictDup 5 7 7 10)
theorem t217107_ok : checkTreeNode 11 72 14 [4,1,6,0,3,13,8,9,10,2] [] [] t217107 = true := by
  decide +kernel
def t217106 : CertTree := (.conflictDup 2 4 7 9)
theorem t217106_ok : checkTreeNode 11 72 14 [4,1,6,13,3,0,8,9,10,2] [] [] t217106 = true := by
  decide +kernel
def t217105 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t217105_ok : checkTreeNode 11 72 14 [4,1,6,0,3,0,8,9,10,2] [13] [] t217105 = true := by
  decide +kernel
def t217104 : CertTree := (.branch false t224562 [(3,t224563)])
theorem t217104_ok : checkTreeNode 11 72 14 [4,1,6,0,3,9,8,10,13,2] [] [] t217104 = true := by
  dsimp only [t217104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224562_ok,t224563_ok]
  decide +kernel
def t217103 : CertTree := (.conflictDup 0 5 5 8)
theorem t217103_ok : checkTreeNode 11 72 14 [4,1,6,13,3,9,8,10,0,2] [] [] t217103 = true := by
  decide +kernel
def t217102 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217102_ok : checkTreeNode 11 72 14 [4,1,6,0,3,9,8,10,0,2] [13] [] t217102 = true := by
  decide +kernel
def t217035 : CertTree := (.branch false t224541 [(2,t224542)])
theorem t217035_ok : checkTreeNode 11 72 14 [4,1,0,3,9,10,11,7,6,2] [] [] t217035 = true := by
  dsimp only [t217035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224541_ok,t224542_ok]
  decide +kernel
def t217034 : CertTree := (.conflictDup 1 4 7 10)
theorem t217034_ok : checkTreeNode 11 72 14 [4,1,13,3,7,12,11,9,6,2] [] [] t217034 = true := by
  decide +kernel
def t217033 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t217033_ok : checkTreeNode 11 72 14 [4,1,0,3,7,12,11,9,6,2] [13] [] t217033 = true := by
  decide +kernel
def t217032 : CertTree := (.conflictDup 1 4 7 10)
theorem t217032_ok : checkTreeNode 11 72 14 [4,1,13,3,7,12,8,6,9,2] [] [] t217032 = true := by
  decide +kernel
def t217031 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t217031_ok : checkTreeNode 11 72 14 [4,1,0,3,7,12,8,6,9,2] [13] [] t217031 = true := by
  decide +kernel
def t202053 : CertTree := (.branch false t217111 [(3,t217112),(5,t217113)])
theorem t202053_ok : checkTreeNode 11 72 13 [4,1,6,0,3,0,9,8,10,2] [] [] t202053 = true := by
  dsimp only [t202053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217111_ok,t217112_ok,t217113_ok]
  decide +kernel
def t202052 : CertTree := (.conflictDup 4 7 7 10)
theorem t202052_ok : checkTreeNode 11 72 13 [4,1,6,0,3,10,9,8,12,2] [] [] t202052 = true := by
  decide +kernel
def t202051 : CertTree := (.conflictDup 1 4 5 7)
theorem t202051_ok : checkTreeNode 11 72 13 [4,1,6,12,3,10,9,8,0,2] [] [] t202051 = true := by
  decide +kernel
def t202050 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202050_ok : checkTreeNode 11 72 13 [4,1,6,0,3,10,9,8,0,2] [12] [] t202050 = true := by
  decide +kernel
def t202049 : CertTree := (.branch false t217108 [(3,t217109),(8,t217110)])
theorem t202049_ok : checkTreeNode 11 72 13 [4,1,6,0,3,9,10,8,0,2] [] [] t202049 = true := by
  dsimp only [t202049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217108_ok,t217109_ok,t217110_ok]
  decide +kernel
def t202048 : CertTree := (.branch false t217105 [(3,t217106),(5,t217107)])
theorem t202048_ok : checkTreeNode 11 72 13 [4,1,6,0,3,0,8,9,10,2] [] [] t202048 = true := by
  dsimp only [t202048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217105_ok,t217106_ok,t217107_ok]
  decide +kernel
def t202047 : CertTree := (.conflictDup 4 7 7 9)
theorem t202047_ok : checkTreeNode 11 72 13 [4,1,6,0,3,10,8,9,12,2] [] [] t202047 = true := by
  decide +kernel
def t202046 : CertTree := (.conflictDup 2 4 5 7)
theorem t202046_ok : checkTreeNode 11 72 13 [4,1,6,12,3,10,8,9,0,2] [] [] t202046 = true := by
  decide +kernel
def t202045 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202045_ok : checkTreeNode 11 72 13 [4,1,6,0,3,10,8,9,0,2] [12] [] t202045 = true := by
  decide +kernel
def t202044 : CertTree := (.branch false t217102 [(3,t217103),(8,t217104)])
theorem t202044_ok : checkTreeNode 11 72 13 [4,1,6,0,3,9,8,10,0,2] [] [] t202044 = true := by
  dsimp only [t202044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217102_ok,t217103_ok,t217104_ok]
  decide +kernel
def t201941 : CertTree := (.advance 7 9 t217035)
theorem t201941_ok : checkTreeNode 11 72 13 [4,1,0,3,9,10,11,7,6,2] [] [] t201941 = true := by
  dsimp only [t201941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217035_ok]
  decide +kernel
def t201940 : CertTree := (.branch false t217033 [(2,t217034)])
theorem t201940_ok : checkTreeNode 11 72 13 [4,1,0,3,7,12,11,9,6,2] [] [] t201940 = true := by
  dsimp only [t201940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217033_ok,t217034_ok]
  decide +kernel
def t201939 : CertTree := (.conflictDup 0 3 7 10)
theorem t201939_ok : checkTreeNode 11 72 13 [4,1,12,3,7,0,11,9,6,2] [] [] t201939 = true := by
  decide +kernel
def t201938 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t201938_ok : checkTreeNode 11 72 13 [4,1,0,3,7,0,11,9,6,2] [12] [] t201938 = true := by
  decide +kernel
def t201937 : CertTree := (.conflictDup 3 6 6 8)
theorem t201937_ok : checkTreeNode 11 72 13 [4,1,0,3,7,11,12,9,6,2] [] [] t201937 = true := by
  decide +kernel
def t201936 : CertTree := (.conflictDup 0 3 7 10)
theorem t201936_ok : checkTreeNode 11 72 13 [4,1,12,3,7,11,0,9,6,2] [] [] t201936 = true := by
  decide +kernel
def t201935 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t201935_ok : checkTreeNode 11 72 13 [4,1,0,3,7,11,0,9,6,2] [12] [] t201935 = true := by
  decide +kernel
def t201934 : CertTree := (.conflictDup 4 6 7 10)
theorem t201934_ok : checkTreeNode 11 72 13 [4,1,0,3,7,12,9,11,6,2] [] [] t201934 = true := by
  decide +kernel
def t201933 : CertTree := (.conflictDup 0 3 7 9)
theorem t201933_ok : checkTreeNode 11 72 13 [4,1,12,3,7,0,9,11,6,2] [] [] t201933 = true := by
  decide +kernel
def t201932 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t201932_ok : checkTreeNode 11 72 13 [4,1,0,3,7,0,9,11,6,2] [12] [] t201932 = true := by
  decide +kernel
def t201931 : CertTree := (.conflictDup 5 7 7 10)
theorem t201931_ok : checkTreeNode 11 72 13 [4,1,0,3,7,11,9,12,6,2] [] [] t201931 = true := by
  decide +kernel
def t201930 : CertTree := (.conflictDup 0 4 5 7)
theorem t201930_ok : checkTreeNode 11 72 13 [4,1,12,3,7,11,9,0,6,2] [] [] t201930 = true := by
  decide +kernel
def t201929 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t201929_ok : checkTreeNode 11 72 13 [4,1,0,3,7,11,9,0,6,2] [12] [] t201929 = true := by
  decide +kernel
def t201928 : CertTree := (.conflictDup 5 7 7 10)
theorem t201928_ok : checkTreeNode 11 72 13 [4,1,0,3,7,9,11,12,6,2] [] [] t201928 = true := by
  decide +kernel
def t201927 : CertTree := (.conflictDup 0 4 5 7)
theorem t201927_ok : checkTreeNode 11 72 13 [4,1,12,3,7,9,11,0,6,2] [] [] t201927 = true := by
  decide +kernel
def t201926 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t201926_ok : checkTreeNode 11 72 13 [4,1,0,3,7,9,11,0,6,2] [12] [] t201926 = true := by
  decide +kernel
def t201925 : CertTree := (.conflictDup 2 4 7 10)
theorem t201925_ok : checkTreeNode 11 72 13 [4,1,12,3,11,8,10,6,7,2] [] [] t201925 = true := by
  decide +kernel
def t201924 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t201924_ok : checkTreeNode 11 72 13 [4,1,0,3,11,8,10,6,7,2] [12] [] t201924 = true := by
  decide +kernel
def t201923 : CertTree := (.conflictDup 3 6 6 9)
theorem t201923_ok : checkTreeNode 11 72 13 [4,1,0,3,8,12,10,6,7,2] [] [] t201923 = true := by
  decide +kernel
def t201922 : CertTree := (.conflictDup 2 4 7 10)
theorem t201922_ok : checkTreeNode 11 72 13 [4,1,12,3,8,0,10,6,7,2] [] [] t201922 = true := by
  decide +kernel
def t201921 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t201921_ok : checkTreeNode 11 72 13 [4,1,0,3,8,0,10,6,7,2] [12] [] t201921 = true := by
  decide +kernel
def t201920 : CertTree := (.conflictDup 4 6 6 8)
theorem t201920_ok : checkTreeNode 11 72 13 [4,1,0,3,8,10,12,6,7,2] [] [] t201920 = true := by
  decide +kernel
def t201919 : CertTree := (.conflictDup 2 4 7 10)
theorem t201919_ok : checkTreeNode 11 72 13 [4,1,12,3,8,10,0,6,7,2] [] [] t201919 = true := by
  decide +kernel
def t201918 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t201918_ok : checkTreeNode 11 72 13 [4,1,0,3,8,10,0,6,7,2] [12] [] t201918 = true := by
  decide +kernel
def t201917 : CertTree := (.branch false t217031 [(2,t217032)])
theorem t201917_ok : checkTreeNode 11 72 13 [4,1,0,3,7,12,8,6,9,2] [] [] t201917 = true := by
  dsimp only [t201917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217031_ok,t217032_ok]
  decide +kernel
def t201916 : CertTree := (.conflictDup 0 3 7 10)
theorem t201916_ok : checkTreeNode 11 72 13 [4,1,12,3,7,0,8,6,9,2] [] [] t201916 = true := by
  decide +kernel
def t201915 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t201915_ok : checkTreeNode 11 72 13 [4,1,0,3,7,0,8,6,9,2] [12] [] t201915 = true := by
  decide +kernel
def t175644 : CertTree := (.advance 8 10 t202053)
theorem t175644_ok : checkTreeNode 11 72 12 [4,1,6,0,3,0,9,8,10,2] [] [] t175644 = true := by
  dsimp only [t175644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202053_ok]
  decide +kernel
def t175643 : CertTree := (.branch false t202050 [(3,t202051),(8,t202052)])
theorem t175643_ok : checkTreeNode 11 72 12 [4,1,6,0,3,10,9,8,0,2] [] [] t175643 = true := by
  dsimp only [t175643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202050_ok,t202051_ok,t202052_ok]
  decide +kernel
def t175642 : CertTree := (.advance 4 6 t202049)
theorem t175642_ok : checkTreeNode 11 72 12 [4,1,6,0,3,9,10,8,0,2] [] [] t175642 = true := by
  dsimp only [t175642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202049_ok]
  decide +kernel
def t175641 : CertTree := (.advance 8 10 t202048)
theorem t175641_ok : checkTreeNode 11 72 12 [4,1,6,0,3,0,8,9,10,2] [] [] t175641 = true := by
  dsimp only [t175641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202048_ok]
  decide +kernel
def t175640 : CertTree := (.branch false t202045 [(3,t202046),(8,t202047)])
theorem t175640_ok : checkTreeNode 11 72 12 [4,1,6,0,3,10,8,9,0,2] [] [] t175640 = true := by
  dsimp only [t175640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202045_ok,t202046_ok,t202047_ok]
  decide +kernel
def t175639 : CertTree := (.advance 4 6 t202044)
theorem t175639_ok : checkTreeNode 11 72 12 [4,1,6,0,3,9,8,10,0,2] [] [] t175639 = true := by
  dsimp only [t175639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202044_ok]
  decide +kernel
def t175481 : CertTree := (.conflictDup 3 6 6 10)
theorem t175481_ok : checkTreeNode 11 72 12 [4,1,0,3,11,10,9,7,6,2] [] [] t175481 = true := by
  decide +kernel
def t175480 : CertTree := (.conflictDup 1 4 7 10)
theorem t175480_ok : checkTreeNode 11 72 12 [4,1,11,3,0,10,9,7,6,2] [] [] t175480 = true := by
  decide +kernel
def t175479 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t175479_ok : checkTreeNode 11 72 12 [4,1,0,3,0,10,9,7,6,2] [11] [] t175479 = true := by
  decide +kernel
def t175478 : CertTree := (.conflictDup 3 6 6 9)
theorem t175478_ok : checkTreeNode 11 72 12 [4,1,0,3,11,9,10,7,6,2] [] [] t175478 = true := by
  decide +kernel
def t175477 : CertTree := (.conflictDup 1 4 7 10)
theorem t175477_ok : checkTreeNode 11 72 12 [4,1,11,3,0,9,10,7,6,2] [] [] t175477 = true := by
  decide +kernel
def t175476 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t175476_ok : checkTreeNode 11 72 12 [4,1,0,3,0,9,10,7,6,2] [11] [] t175476 = true := by
  decide +kernel
def t175475 : CertTree := (.conflictDup 3 6 6 9)
theorem t175475_ok : checkTreeNode 11 72 12 [4,1,0,3,9,11,10,7,6,2] [] [] t175475 = true := by
  decide +kernel
def t175474 : CertTree := (.conflictDup 1 4 7 10)
theorem t175474_ok : checkTreeNode 11 72 12 [4,1,11,3,9,0,10,7,6,2] [] [] t175474 = true := by
  decide +kernel
def t175473 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2)] [])
theorem t175473_ok : checkTreeNode 11 72 12 [4,1,0,3,9,0,10,7,6,2] [11] [] t175473 = true := by
  decide +kernel
def t175472 : CertTree := (.advance 3 5 t201941)
theorem t175472_ok : checkTreeNode 11 72 12 [4,1,0,3,9,10,11,7,6,2] [] [] t175472 = true := by
  dsimp only [t175472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201941_ok]
  decide +kernel
def t175471 : CertTree := (.conflictDup 1 4 7 10)
theorem t175471_ok : checkTreeNode 11 72 12 [4,1,11,3,9,10,0,7,6,2] [] [] t175471 = true := by
  decide +kernel
def t175470 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t175470_ok : checkTreeNode 11 72 12 [4,1,0,3,9,10,0,7,6,2] [11] [] t175470 = true := by
  decide +kernel
def t175469 : CertTree := (.conflictDup 3 6 6 10)
theorem t175469_ok : checkTreeNode 11 72 12 [4,1,0,3,10,11,7,9,6,2] [] [] t175469 = true := by
  decide +kernel
def t175468 : CertTree := (.conflictDup 1 4 7 9)
theorem t175468_ok : checkTreeNode 11 72 12 [4,1,11,3,10,0,7,9,6,2] [] [] t175468 = true := by
  decide +kernel
def t175467 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2)] [])
theorem t175467_ok : checkTreeNode 11 72 12 [4,1,0,3,10,0,7,9,6,2] [11] [] t175467 = true := by
  decide +kernel
def t175466 : CertTree := (.conflictDup 4 6 7 10)
theorem t175466_ok : checkTreeNode 11 72 12 [4,1,0,3,10,9,7,11,6,2] [] [] t175466 = true := by
  decide +kernel
def t175465 : CertTree := (.conflictDup 0 3 5 7)
theorem t175465_ok : checkTreeNode 11 72 12 [4,1,11,3,10,9,7,0,6,2] [] [] t175465 = true := by
  decide +kernel
def t175464 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t175464_ok : checkTreeNode 11 72 12 [4,1,0,3,10,9,7,0,6,2] [11] [] t175464 = true := by
  decide +kernel
def t175463 : CertTree := (.conflictDup 5 7 7 10)
theorem t175463_ok : checkTreeNode 11 72 12 [4,1,0,3,9,11,7,10,6,2] [] [] t175463 = true := by
  decide +kernel
def t175462 : CertTree := (.conflictDup 0 3 7 9)
theorem t175462_ok : checkTreeNode 11 72 12 [4,1,11,3,9,0,7,10,6,2] [] [] t175462 = true := by
  decide +kernel
def t175461 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2)] [])
theorem t175461_ok : checkTreeNode 11 72 12 [4,1,0,3,9,0,7,10,6,2] [11] [] t175461 = true := by
  decide +kernel
def t175460 : CertTree := (.conflictDup 4 6 7 10)
theorem t175460_ok : checkTreeNode 11 72 12 [4,1,0,3,9,10,7,11,6,2] [] [] t175460 = true := by
  decide +kernel
def t175459 : CertTree := (.conflictDup 0 4 4 6)
theorem t175459_ok : checkTreeNode 11 72 12 [4,1,11,3,9,10,7,0,6,2] [] [] t175459 = true := by
  decide +kernel
def t175458 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t175458_ok : checkTreeNode 11 72 12 [4,1,0,3,9,10,7,0,6,2] [11] [] t175458 = true := by
  decide +kernel
def t175457 : CertTree := (.conflictDup 4 6 7 9)
theorem t175457_ok : checkTreeNode 11 72 12 [4,1,0,3,10,7,9,11,6,2] [] [] t175457 = true := by
  decide +kernel
def t175456 : CertTree := (.conflictDup 0 3 5 7)
theorem t175456_ok : checkTreeNode 11 72 12 [4,1,11,3,10,7,9,0,6,2] [] [] t175456 = true := by
  decide +kernel
def t175455 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t175455_ok : checkTreeNode 11 72 12 [4,1,0,3,10,7,9,0,6,2] [11] [] t175455 = true := by
  decide +kernel
def t175454 : CertTree := (.conflictDup 3 6 7 10)
theorem t175454_ok : checkTreeNode 11 72 12 [4,1,0,3,9,7,10,11,6,2] [] [] t175454 = true := by
  decide +kernel
def t175453 : CertTree := (.conflictDup 0 3 4 6)
theorem t175453_ok : checkTreeNode 11 72 12 [4,1,11,3,9,7,10,0,6,2] [] [] t175453 = true := by
  decide +kernel
def t175452 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t175452_ok : checkTreeNode 11 72 12 [4,1,0,3,9,7,10,0,6,2] [11] [] t175452 = true := by
  decide +kernel
def t175451 : CertTree := (.branch false t201938 [(2,t201939),(5,t201940)])
theorem t175451_ok : checkTreeNode 11 72 12 [4,1,0,3,7,0,11,9,6,2] [] [] t175451 = true := by
  dsimp only [t175451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201938_ok,t201939_ok,t201940_ok]
  decide +kernel
def t175450 : CertTree := (.branch false t201935 [(2,t201936),(6,t201937)])
theorem t175450_ok : checkTreeNode 11 72 12 [4,1,0,3,7,11,0,9,6,2] [] [] t175450 = true := by
  dsimp only [t175450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201935_ok,t201936_ok,t201937_ok]
  decide +kernel
def t175449 : CertTree := (.conflictDup 1 4 7 9)
theorem t175449_ok : checkTreeNode 11 72 12 [4,1,11,3,7,0,0,9,6,2] [] [] t175449 = true := by
  decide +kernel
def t175448 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t175448_ok : checkTreeNode 11 72 12 [4,1,0,3,7,0,0,9,6,2] [11] [] t175448 = true := by
  decide +kernel
def t175447 : CertTree := (.branch false t201932 [(2,t201933),(5,t201934)])
theorem t175447_ok : checkTreeNode 11 72 12 [4,1,0,3,7,0,9,11,6,2] [] [] t175447 = true := by
  dsimp only [t175447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201932_ok,t201933_ok,t201934_ok]
  decide +kernel
def t175446 : CertTree := (.branch false t201929 [(2,t201930),(7,t201931)])
theorem t175446_ok : checkTreeNode 11 72 12 [4,1,0,3,7,11,9,0,6,2] [] [] t175446 = true := by
  dsimp only [t175446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201929_ok,t201930_ok,t201931_ok]
  decide +kernel
def t175445 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t175445_ok : checkTreeNode 11 72 12 [4,1,11,3,7,0,9,0,6,2] [] [] t175445 = true := by
  decide +kernel
def t175444 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t175444_ok : checkTreeNode 11 72 12 [4,1,0,3,7,0,9,0,6,2] [11] [] t175444 = true := by
  decide +kernel
def t175443 : CertTree := (.conflictDup 3 6 7 10)
theorem t175443_ok : checkTreeNode 11 72 12 [4,1,0,3,7,9,0,11,6,2] [] [] t175443 = true := by
  decide +kernel
def t175442 : CertTree := (.branch false t201926 [(2,t201927),(7,t201928)])
theorem t175442_ok : checkTreeNode 11 72 12 [4,1,0,3,7,9,11,0,6,2] [] [] t175442 = true := by
  dsimp only [t175442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201926_ok,t201927_ok,t201928_ok]
  decide +kernel
def t175441 : CertTree := (.conflictDup 0 3 4 6)
theorem t175441_ok : checkTreeNode 11 72 12 [4,1,11,3,7,9,0,0,6,2] [] [] t175441 = true := by
  decide +kernel
def t175440 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t175440_ok : checkTreeNode 11 72 12 [4,1,0,3,7,9,0,0,6,2] [11] [] t175440 = true := by
  decide +kernel
def t175439 : CertTree := (.conflictDup 4 6 6 9)
theorem t175439_ok : checkTreeNode 11 72 12 [4,1,0,3,11,10,8,6,7,2] [] [] t175439 = true := by
  decide +kernel
def t175438 : CertTree := (.conflictDup 1 4 7 10)
theorem t175438_ok : checkTreeNode 11 72 12 [4,1,11,3,0,10,8,6,7,2] [] [] t175438 = true := by
  decide +kernel
def t175437 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t175437_ok : checkTreeNode 11 72 12 [4,1,0,3,0,10,8,6,7,2] [11] [] t175437 = true := by
  decide +kernel
def t175436 : CertTree := (.branch false t201924 [(2,t201925)])
theorem t175436_ok : checkTreeNode 11 72 12 [4,1,0,3,11,8,10,6,7,2] [] [] t175436 = true := by
  dsimp only [t175436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201924_ok,t201925_ok]
  decide +kernel
def t175435 : CertTree := (.conflictDup 1 4 7 10)
theorem t175435_ok : checkTreeNode 11 72 12 [4,1,11,3,0,8,10,6,7,2] [] [] t175435 = true := by
  decide +kernel
def t175434 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t175434_ok : checkTreeNode 11 72 12 [4,1,0,3,0,8,10,6,7,2] [11] [] t175434 = true := by
  decide +kernel
def t175433 : CertTree := (.branch false t201921 [(2,t201922),(5,t201923)])
theorem t175433_ok : checkTreeNode 11 72 12 [4,1,0,3,8,0,10,6,7,2] [] [] t175433 = true := by
  dsimp only [t175433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201921_ok,t201922_ok,t201923_ok]
  decide +kernel
def t175432 : CertTree := (.branch false t201918 [(2,t201919),(6,t201920)])
theorem t175432_ok : checkTreeNode 11 72 12 [4,1,0,3,8,10,0,6,7,2] [] [] t175432 = true := by
  dsimp only [t175432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201918_ok,t201919_ok,t201920_ok]
  decide +kernel
def t175431 : CertTree := (.conflictDup 3 6 6 10)
theorem t175431_ok : checkTreeNode 11 72 12 [4,1,0,3,9,11,7,6,8,2] [] [] t175431 = true := by
  decide +kernel
def t175430 : CertTree := (.conflictDup 0 3 7 10)
theorem t175430_ok : checkTreeNode 11 72 12 [4,1,11,3,9,0,7,6,8,2] [] [] t175430 = true := by
  decide +kernel
def t175429 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175429_ok : checkTreeNode 11 72 12 [4,1,0,3,9,0,7,6,8,2] [11] [] t175429 = true := by
  decide +kernel
def t175428 : CertTree := (.branch false t201915 [(2,t201916),(5,t201917)])
theorem t175428_ok : checkTreeNode 11 72 12 [4,1,0,3,7,0,8,6,9,2] [] [] t175428 = true := by
  dsimp only [t175428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201915_ok,t201916_ok,t201917_ok]
  decide +kernel
def t175427 : CertTree := (.conflictDup 3 6 7 10)
theorem t175427_ok : checkTreeNode 11 72 12 [4,1,0,3,7,9,8,6,11,2] [] [] t175427 = true := by
  decide +kernel
def t175426 : CertTree := (.conflictDup 2 4 6 8)
theorem t175426_ok : checkTreeNode 11 72 12 [4,1,11,3,7,9,8,6,0,2] [] [] t175426 = true := by
  decide +kernel
def t175425 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175425_ok : checkTreeNode 11 72 12 [4,1,0,3,7,9,8,6,0,2] [11] [] t175425 = true := by
  decide +kernel
def t141105 : CertTree := (.advance 0 3 t175644)
theorem t141105_ok : checkTreeNode 11 72 11 [4,1,6,0,3,0,9,8,10,2] [] [] t141105 = true := by
  dsimp only [t141105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175644_ok]
  decide +kernel
def t141104 : CertTree := (.advance 0 3 t175643)
theorem t141104_ok : checkTreeNode 11 72 11 [4,1,6,0,3,10,9,8,0,2] [] [] t141104 = true := by
  dsimp only [t141104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175643_ok]
  decide +kernel
def t141103 : CertTree := (.conflictDup 1 4 6 8)
theorem t141103_ok : checkTreeNode 11 72 11 [4,1,6,10,3,0,9,8,0,2] [] [] t141103 = true := by
  decide +kernel
def t141102 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t141102_ok : checkTreeNode 11 72 11 [4,1,6,0,3,0,9,8,0,2] [10] [] t141102 = true := by
  decide +kernel
def t141101 : CertTree := (.conflictDup 4 6 8 10)
theorem t141101_ok : checkTreeNode 11 72 11 [4,1,6,0,3,9,0,8,10,2] [] [] t141101 = true := by
  decide +kernel
def t141100 : CertTree := (.advance 0 3 t175642)
theorem t141100_ok : checkTreeNode 11 72 11 [4,1,6,0,3,9,10,8,0,2] [] [] t141100 = true := by
  dsimp only [t141100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175642_ok]
  decide +kernel
def t141099 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t141099_ok : checkTreeNode 11 72 11 [4,1,6,10,3,9,0,8,0,2] [] [] t141099 = true := by
  decide +kernel
def t141098 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t141098_ok : checkTreeNode 11 72 11 [4,1,6,0,3,9,0,8,0,2] [10] [] t141098 = true := by
  decide +kernel
def t141097 : CertTree := (.advance 0 3 t175641)
theorem t141097_ok : checkTreeNode 11 72 11 [4,1,6,0,3,0,8,9,10,2] [] [] t141097 = true := by
  dsimp only [t141097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175641_ok]
  decide +kernel
def t141096 : CertTree := (.advance 0 3 t175640)
theorem t141096_ok : checkTreeNode 11 72 11 [4,1,6,0,3,10,8,9,0,2] [] [] t141096 = true := by
  dsimp only [t141096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175640_ok]
  decide +kernel
def t141095 : CertTree := (.conflictDup 1 4 6 8)
theorem t141095_ok : checkTreeNode 11 72 11 [4,1,6,10,3,0,8,9,0,2] [] [] t141095 = true := by
  decide +kernel
def t141094 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t141094_ok : checkTreeNode 11 72 11 [4,1,6,0,3,0,8,9,0,2] [10] [] t141094 = true := by
  decide +kernel
def t141093 : CertTree := (.conflictDup 4 6 8 10)
theorem t141093_ok : checkTreeNode 11 72 11 [4,1,6,0,3,9,8,0,10,2] [] [] t141093 = true := by
  decide +kernel
def t141092 : CertTree := (.advance 0 3 t175639)
theorem t141092_ok : checkTreeNode 11 72 11 [4,1,6,0,3,9,8,10,0,2] [] [] t141092 = true := by
  dsimp only [t141092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175639_ok]
  decide +kernel
def t141091 : CertTree := (.conflictDup 1 4 5 7)
theorem t141091_ok : checkTreeNode 11 72 11 [4,1,6,10,3,9,8,0,0,2] [] [] t141091 = true := by
  decide +kernel
def t141090 : CertTree := (.dual 30 [(1,p 0x555290714830841478c41852082902),(2,p 0x2aa94838841868a41842082102),(2,p 0x54a4202908),(1,p 0xa4a42108)] [])
theorem t141090_ok : checkTreeNode 11 72 11 [4,1,6,0,3,9,8,0,0,2] [10] [] t141090 = true := by
  decide +kernel
def t140918 : CertTree := (.branch false t175479 [(2,t175480),(4,t175481)])
theorem t140918_ok : checkTreeNode 11 72 11 [4,1,0,3,0,10,9,7,6,2] [] [] t140918 = true := by
  dsimp only [t140918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175479_ok,t175480_ok,t175481_ok]
  decide +kernel
def t140917 : CertTree := (.conflictDup 3 5 7 9)
theorem t140917_ok : checkTreeNode 11 72 11 [4,1,0,3,10,0,9,7,6,2] [] [] t140917 = true := by
  decide +kernel
def t140916 : CertTree := (.conflictDup 0 3 7 10)
theorem t140916_ok : checkTreeNode 11 72 11 [4,1,10,3,0,0,9,7,6,2] [] [] t140916 = true := by
  decide +kernel
def t140915 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t140915_ok : checkTreeNode 11 72 11 [4,1,0,3,0,0,9,7,6,2] [10] [] t140915 = true := by
  decide +kernel
def t140914 : CertTree := (.branch false t175476 [(2,t175477),(4,t175478)])
theorem t140914_ok : checkTreeNode 11 72 11 [4,1,0,3,0,9,10,7,6,2] [] [] t140914 = true := by
  dsimp only [t140914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175476_ok,t175477_ok,t175478_ok]
  decide +kernel
def t140913 : CertTree := (.conflictDup 3 5 7 9)
theorem t140913_ok : checkTreeNode 11 72 11 [4,1,0,3,10,9,0,7,6,2] [] [] t140913 = true := by
  decide +kernel
def t140912 : CertTree := (.conflictDup 0 3 7 10)
theorem t140912_ok : checkTreeNode 11 72 11 [4,1,10,3,0,9,0,7,6,2] [] [] t140912 = true := by
  decide +kernel
def t140911 : CertTree := (.dual 5 [(1,p 0x111ce61a294824418818c2),(2,p 0x739c294a)] [])
theorem t140911_ok : checkTreeNode 11 72 11 [4,1,0,3,0,9,0,7,6,2] [10] [] t140911 = true := by
  decide +kernel
def t140910 : CertTree := (.branch false t175473 [(2,t175474),(5,t175475)])
theorem t140910_ok : checkTreeNode 11 72 11 [4,1,0,3,9,0,10,7,6,2] [] [] t140910 = true := by
  dsimp only [t140910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175473_ok,t175474_ok,t175475_ok]
  decide +kernel
def t140909 : CertTree := (.branch false t175470 [(2,t175471),(6,t175472)])
theorem t140909_ok : checkTreeNode 11 72 11 [4,1,0,3,9,10,0,7,6,2] [] [] t140909 = true := by
  dsimp only [t140909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175470_ok,t175471_ok,t175472_ok]
  decide +kernel
def t140908 : CertTree := (.conflictDup 0 3 7 10)
theorem t140908_ok : checkTreeNode 11 72 11 [4,1,10,3,9,0,0,7,6,2] [] [] t140908 = true := by
  decide +kernel
def t140907 : CertTree := (.dual 10 [(1,p 0x1544731431882c518828c2),(1,p 0xf34631418c6),(2,p 0x1e318c)] [])
theorem t140907_ok : checkTreeNode 11 72 11 [4,1,0,3,9,0,0,7,6,2] [10] [] t140907 = true := by
  decide +kernel
def t140906 : CertTree := (.conflictDup 5 7 7 10)
theorem t140906_ok : checkTreeNode 11 72 11 [4,1,0,3,0,10,7,9,6,2] [] [] t140906 = true := by
  decide +kernel
def t140905 : CertTree := (.branch false t175467 [(2,t175468),(5,t175469)])
theorem t140905_ok : checkTreeNode 11 72 11 [4,1,0,3,10,0,7,9,6,2] [] [] t140905 = true := by
  dsimp only [t140905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175467_ok,t175468_ok,t175469_ok]
  decide +kernel
def t140904 : CertTree := (.conflictDup 0 3 7 9)
theorem t140904_ok : checkTreeNode 11 72 11 [4,1,10,3,0,0,7,9,6,2] [] [] t140904 = true := by
  decide +kernel
def t140903 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t140903_ok : checkTreeNode 11 72 11 [4,1,0,3,0,0,7,9,6,2] [10] [] t140903 = true := by
  decide +kernel
def t140902 : CertTree := (.conflictDup 5 7 7 9)
theorem t140902_ok : checkTreeNode 11 72 11 [4,1,0,3,0,9,7,10,6,2] [] [] t140902 = true := by
  decide +kernel
def t140901 : CertTree := (.branch false t175464 [(2,t175465),(7,t175466)])
theorem t140901_ok : checkTreeNode 11 72 11 [4,1,0,3,10,9,7,0,6,2] [] [] t140901 = true := by
  dsimp only [t140901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175464_ok,t175465_ok,t175466_ok]
  decide +kernel
def t140900 : CertTree := (.dual 10001 [(1667,p 0x152107162948),(3333,p 0x2108162948)] [])
theorem t140900_ok : checkTreeNode 11 72 11 [4,1,10,3,0,9,7,0,6,2] [] [] t140900 = true := by
  decide +kernel
def t140899 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t140899_ok : checkTreeNode 11 72 11 [4,1,0,3,0,9,7,0,6,2] [10] [] t140899 = true := by
  decide +kernel
def t140898 : CertTree := (.branch false t175461 [(2,t175462),(5,t175463)])
theorem t140898_ok : checkTreeNode 11 72 11 [4,1,0,3,9,0,7,10,6,2] [] [] t140898 = true := by
  dsimp only [t140898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175461_ok,t175462_ok,t175463_ok]
  decide +kernel
def t140897 : CertTree := (.branch false t175458 [(2,t175459),(7,t175460)])
theorem t140897_ok : checkTreeNode 11 72 11 [4,1,0,3,9,10,7,0,6,2] [] [] t140897 = true := by
  dsimp only [t140897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175458_ok,t175459_ok,t175460_ok]
  decide +kernel
def t140896 : CertTree := (.dual 8 [(1,p 0x2a520e3c73143188),(2,p 0x8420318c)] [])
theorem t140896_ok : checkTreeNode 11 72 11 [4,1,10,3,9,0,7,0,6,2] [] [] t140896 = true := by
  decide +kernel
def t140895 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t140895_ok : checkTreeNode 11 72 11 [4,1,0,3,9,0,7,0,6,2] [10] [] t140895 = true := by
  decide +kernel
def t140894 : CertTree := (.conflictDup 5 7 7 10)
theorem t140894_ok : checkTreeNode 11 72 11 [4,1,0,3,0,7,10,9,6,2] [] [] t140894 = true := by
  decide +kernel
def t140893 : CertTree := (.conflictDup 4 6 7 10)
theorem t140893_ok : checkTreeNode 11 72 11 [4,1,0,3,10,7,0,9,6,2] [] [] t140893 = true := by
  decide +kernel
def t140892 : CertTree := (.conflictDup 0 3 7 9)
theorem t140892_ok : checkTreeNode 11 72 11 [4,1,10,3,0,7,0,9,6,2] [] [] t140892 = true := by
  decide +kernel
def t140891 : CertTree := (.dual 5 [(1,p 0x111ce61a294824418818c2),(2,p 0x739c294a)] [])
theorem t140891_ok : checkTreeNode 11 72 11 [4,1,0,3,0,7,0,9,6,2] [10] [] t140891 = true := by
  decide +kernel
def t140890 : CertTree := (.conflictDup 5 7 7 9)
theorem t140890_ok : checkTreeNode 11 72 11 [4,1,0,3,0,7,9,10,6,2] [] [] t140890 = true := by
  decide +kernel
def t140889 : CertTree := (.branch false t175455 [(2,t175456),(7,t175457)])
theorem t140889_ok : checkTreeNode 11 72 11 [4,1,0,3,10,7,9,0,6,2] [] [] t140889 = true := by
  dsimp only [t140889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175455_ok,t175456_ok,t175457_ok]
  decide +kernel
def t140888 : CertTree := (.dual 2 [(1,p 0x2508162948)] [])
theorem t140888_ok : checkTreeNode 11 72 11 [4,1,10,3,0,7,9,0,6,2] [] [] t140888 = true := by
  decide +kernel
def t140887 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t140887_ok : checkTreeNode 11 72 11 [4,1,0,3,0,7,9,0,6,2] [10] [] t140887 = true := by
  decide +kernel
def t140886 : CertTree := (.conflictDup 4 6 7 9)
theorem t140886_ok : checkTreeNode 11 72 11 [4,1,0,3,9,7,0,10,6,2] [] [] t140886 = true := by
  decide +kernel
def t140885 : CertTree := (.branch false t175452 [(2,t175453),(7,t175454)])
theorem t140885_ok : checkTreeNode 11 72 11 [4,1,0,3,9,7,10,0,6,2] [] [] t140885 = true := by
  dsimp only [t140885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175452_ok,t175453_ok,t175454_ok]
  decide +kernel
def t140884 : CertTree := (.dual 5 [(1,p 0xaa239cc),(1,p 0x2239ce)] [])
theorem t140884_ok : checkTreeNode 11 72 11 [4,1,10,3,9,7,0,0,6,2] [] [] t140884 = true := by
  decide +kernel
def t140883 : CertTree := (.dual 5 [(1,p 0xaa239cc24418818c2),(1,p 0x2239ce)] [])
theorem t140883_ok : checkTreeNode 11 72 11 [4,1,0,3,9,7,0,0,6,2] [10] [] t140883 = true := by
  decide +kernel
def t140882 : CertTree := (.branch false t175448 [(2,t175449),(5,t175450),(6,t175451)])
theorem t140882_ok : checkTreeNode 11 72 11 [4,1,0,3,7,0,0,9,6,2] [] [] t140882 = true := by
  dsimp only [t140882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175448_ok,t175449_ok,t175450_ok,t175451_ok]
  decide +kernel
def t140881 : CertTree := (.branch false t175444 [(2,t175445),(5,t175446),(7,t175447)])
theorem t140881_ok : checkTreeNode 11 72 11 [4,1,0,3,7,0,9,0,6,2] [] [] t140881 = true := by
  dsimp only [t140881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175444_ok,t175445_ok,t175446_ok,t175447_ok]
  decide +kernel
def t140880 : CertTree := (.branch false t175440 [(2,t175441),(6,t175442),(7,t175443)])
theorem t140880_ok : checkTreeNode 11 72 11 [4,1,0,3,7,9,0,0,6,2] [] [] t140880 = true := by
  dsimp only [t140880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175440_ok,t175441_ok,t175442_ok,t175443_ok]
  decide +kernel
def t140879 : CertTree := (.branch false t175437 [(2,t175438),(4,t175439)])
theorem t140879_ok : checkTreeNode 11 72 11 [4,1,0,3,0,10,8,6,7,2] [] [] t140879 = true := by
  dsimp only [t140879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175437_ok,t175438_ok,t175439_ok]
  decide +kernel
def t140878 : CertTree := (.conflictDup 3 5 7 9)
theorem t140878_ok : checkTreeNode 11 72 11 [4,1,0,3,10,0,8,6,7,2] [] [] t140878 = true := by
  decide +kernel
def t140877 : CertTree := (.conflictDup 0 3 7 10)
theorem t140877_ok : checkTreeNode 11 72 11 [4,1,10,3,0,0,8,6,7,2] [] [] t140877 = true := by
  decide +kernel
def t140876 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t140876_ok : checkTreeNode 11 72 11 [4,1,0,3,0,0,8,6,7,2] [10] [] t140876 = true := by
  decide +kernel
def t140875 : CertTree := (.branch false t175434 [(2,t175435),(4,t175436)])
theorem t140875_ok : checkTreeNode 11 72 11 [4,1,0,3,0,8,10,6,7,2] [] [] t140875 = true := by
  dsimp only [t140875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175434_ok,t175435_ok,t175436_ok]
  decide +kernel
def t140874 : CertTree := (.conflictDup 3 5 7 9)
theorem t140874_ok : checkTreeNode 11 72 11 [4,1,0,3,10,8,0,6,7,2] [] [] t140874 = true := by
  decide +kernel
def t140873 : CertTree := (.conflictDup 0 3 7 10)
theorem t140873_ok : checkTreeNode 11 72 11 [4,1,10,3,0,8,0,6,7,2] [] [] t140873 = true := by
  decide +kernel
def t140872 : CertTree := (.dual 5 [(1,p 0x111ce61a294824418818c2),(2,p 0x739c294a)] [])
theorem t140872_ok : checkTreeNode 11 72 11 [4,1,0,3,0,8,0,6,7,2] [10] [] t140872 = true := by
  decide +kernel
def t140871 : CertTree := (.advance 3 5 t175433)
theorem t140871_ok : checkTreeNode 11 72 11 [4,1,0,3,8,0,10,6,7,2] [] [] t140871 = true := by
  dsimp only [t140871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175433_ok]
  decide +kernel
def t140870 : CertTree := (.advance 3 5 t175432)
theorem t140870_ok : checkTreeNode 11 72 11 [4,1,0,3,8,10,0,6,7,2] [] [] t140870 = true := by
  dsimp only [t140870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175432_ok]
  decide +kernel
def t140869 : CertTree := (.conflictDup 0 3 7 10)
theorem t140869_ok : checkTreeNode 11 72 11 [4,1,10,3,8,0,0,6,7,2] [] [] t140869 = true := by
  decide +kernel
def t140868 : CertTree := (.dual 10 [(1,p 0x1544731431882c518828c2),(1,p 0xf34631418c6),(2,p 0x1e318c)] [])
theorem t140868_ok : checkTreeNode 11 72 11 [4,1,0,3,8,0,0,6,7,2] [10] [] t140868 = true := by
  decide +kernel
def t140867 : CertTree := (.branch false t175429 [(2,t175430),(5,t175431)])
theorem t140867_ok : checkTreeNode 11 72 11 [4,1,0,3,9,0,7,6,8,2] [] [] t140867 = true := by
  dsimp only [t140867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175429_ok,t175430_ok,t175431_ok]
  decide +kernel
def t140866 : CertTree := (.conflictDup 3 5 8 10)
theorem t140866_ok : checkTreeNode 11 72 11 [4,1,0,3,9,8,7,6,10,2] [] [] t140866 = true := by
  decide +kernel
def t140865 : CertTree := (.conflictDup 2 4 6 8)
theorem t140865_ok : checkTreeNode 11 72 11 [4,1,10,3,9,8,7,6,0,2] [] [] t140865 = true := by
  decide +kernel
def t140864 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140864_ok : checkTreeNode 11 72 11 [4,1,0,3,9,8,7,6,0,2] [10] [] t140864 = true := by
  decide +kernel
def t140863 : CertTree := (.conflictDup 5 7 7 9)
theorem t140863_ok : checkTreeNode 11 72 11 [4,1,0,3,8,9,7,6,10,2] [] [] t140863 = true := by
  decide +kernel
def t140862 : CertTree := (.conflictDup 2 4 6 8)
theorem t140862_ok : checkTreeNode 11 72 11 [4,1,10,3,8,9,7,6,0,2] [] [] t140862 = true := by
  decide +kernel
def t140861 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140861_ok : checkTreeNode 11 72 11 [4,1,0,3,8,9,7,6,0,2] [10] [] t140861 = true := by
  decide +kernel
def t140860 : CertTree := (.conflictDup 3 5 8 10)
theorem t140860_ok : checkTreeNode 11 72 11 [4,1,0,3,9,7,8,6,10,2] [] [] t140860 = true := by
  decide +kernel
def t140859 : CertTree := (.conflictDup 1 4 6 8)
theorem t140859_ok : checkTreeNode 11 72 11 [4,1,10,3,9,7,8,6,0,2] [] [] t140859 = true := by
  decide +kernel
def t140858 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140858_ok : checkTreeNode 11 72 11 [4,1,0,3,9,7,8,6,0,2] [10] [] t140858 = true := by
  decide +kernel
def t140857 : CertTree := (.advance 8 10 t175428)
theorem t140857_ok : checkTreeNode 11 72 11 [4,1,0,3,7,0,8,6,9,2] [] [] t140857 = true := by
  dsimp only [t140857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175428_ok]
  decide +kernel
def t140856 : CertTree := (.branch false t175425 [(2,t175426),(8,t175427)])
theorem t140856_ok : checkTreeNode 11 72 11 [4,1,0,3,7,9,8,6,0,2] [] [] t140856 = true := by
  dsimp only [t140856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175425_ok,t175426_ok,t175427_ok]
  decide +kernel
def t101755 : CertTree := (.conflictDup 0 3 8 10)
theorem t101755_ok : checkTreeNode 11 72 10 [4,1,6,0,3,0,0,8,9,2] [] [] t101755 = true := by
  decide +kernel
def t101754 : CertTree := (.branch false t141102 [(3,t141103),(5,t141104),(8,t141105)])
theorem t101754_ok : checkTreeNode 11 72 10 [4,1,6,0,3,0,9,8,0,2] [] [] t101754 = true := by
  dsimp only [t101754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141102_ok,t141103_ok,t141104_ok,t141105_ok]
  decide +kernel
def t101753 : CertTree := (.branch false t141098 [(3,t141099),(6,t141100),(8,t141101)])
theorem t101753_ok : checkTreeNode 11 72 10 [4,1,6,0,3,9,0,8,0,2] [] [] t101753 = true := by
  dsimp only [t101753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141098_ok,t141099_ok,t141100_ok,t141101_ok]
  decide +kernel
def t101752 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t101752_ok : checkTreeNode 11 72 10 [4,1,6,9,3,0,0,8,0,2] [] [] t101752 = true := by
  decide +kernel
def t101751 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t101751_ok : checkTreeNode 11 72 10 [4,1,6,0,3,0,0,8,0,2] [9] [] t101751 = true := by
  decide +kernel
def t101750 : CertTree := (.conflictDup 0 3 8 10)
theorem t101750_ok : checkTreeNode 11 72 10 [4,1,6,0,3,0,8,0,9,2] [] [] t101750 = true := by
  decide +kernel
def t101749 : CertTree := (.branch false t141094 [(3,t141095),(5,t141096),(8,t141097)])
theorem t101749_ok : checkTreeNode 11 72 10 [4,1,6,0,3,0,8,9,0,2] [] [] t101749 = true := by
  dsimp only [t101749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141094_ok,t141095_ok,t141096_ok,t141097_ok]
  decide +kernel
def t101748 : CertTree := (.branch false t141090 [(3,t141091),(7,t141092),(8,t141093)])
theorem t101748_ok : checkTreeNode 11 72 10 [4,1,6,0,3,9,8,0,0,2] [] [] t101748 = true := by
  dsimp only [t101748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141090_ok,t141091_ok,t141092_ok,t141093_ok]
  decide +kernel
def t101747 : CertTree := (.dual 16 [(2,p 0xaaa520e4473143188),(1,p 0x55121071e398a)] [])
theorem t101747_ok : checkTreeNode 11 72 10 [4,1,6,9,3,0,8,0,0,2] [] [] t101747 = true := by
  decide +kernel
def t101746 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t101746_ok : checkTreeNode 11 72 10 [4,1,6,0,3,0,8,0,0,2] [9] [] t101746 = true := by
  decide +kernel
def t101578 : CertTree := (.branch false t140915 [(2,t140916),(4,t140917),(5,t140918)])
theorem t101578_ok : checkTreeNode 11 72 10 [4,1,0,3,0,0,9,7,6,2] [] [] t101578 = true := by
  dsimp only [t101578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140915_ok,t140916_ok,t140917_ok,t140918_ok]
  decide +kernel
def t101577 : CertTree := (.branch false t140911 [(2,t140912),(4,t140913),(6,t140914)])
theorem t101577_ok : checkTreeNode 11 72 10 [4,1,0,3,0,9,0,7,6,2] [] [] t101577 = true := by
  dsimp only [t101577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140911_ok,t140912_ok,t140913_ok,t140914_ok]
  decide +kernel
def t101576 : CertTree := (.branch false t140907 [(2,t140908),(5,t140909),(6,t140910)])
theorem t101576_ok : checkTreeNode 11 72 10 [4,1,0,3,9,0,0,7,6,2] [] [] t101576 = true := by
  dsimp only [t101576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140907_ok,t140908_ok,t140909_ok,t140910_ok]
  decide +kernel
def t101575 : CertTree := (.conflictDup 1 4 7 9)
theorem t101575_ok : checkTreeNode 11 72 10 [4,1,9,3,0,0,0,7,6,2] [] [] t101575 = true := by
  decide +kernel
def t101574 : CertTree := (.dual 10 [(1,p 0x2a89e31482c418820c2),(1,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t101574_ok : checkTreeNode 11 72 10 [4,1,0,3,0,0,0,7,6,2] [9] [] t101574 = true := by
  decide +kernel
def t101573 : CertTree := (.branch false t140903 [(2,t140904),(4,t140905),(5,t140906)])
theorem t101573_ok : checkTreeNode 11 72 10 [4,1,0,3,0,0,7,9,6,2] [] [] t101573 = true := by
  dsimp only [t101573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140903_ok,t140904_ok,t140905_ok,t140906_ok]
  decide +kernel
def t101572 : CertTree := (.branch false t140899 [(2,t140900),(4,t140901),(7,t140902)])
theorem t101572_ok : checkTreeNode 11 72 10 [4,1,0,3,0,9,7,0,6,2] [] [] t101572 = true := by
  dsimp only [t101572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140899_ok,t140900_ok,t140901_ok,t140902_ok]
  decide +kernel
def t101571 : CertTree := (.branch false t140895 [(2,t140896),(5,t140897),(7,t140898)])
theorem t101571_ok : checkTreeNode 11 72 10 [4,1,0,3,9,0,7,0,6,2] [] [] t101571 = true := by
  dsimp only [t101571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140895_ok,t140896_ok,t140897_ok,t140898_ok]
  decide +kernel
def t101570 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t101570_ok : checkTreeNode 11 72 10 [4,1,9,3,0,0,7,0,6,2] [] [] t101570 = true := by
  decide +kernel
def t101569 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t101569_ok : checkTreeNode 11 72 10 [4,1,0,3,0,0,7,0,6,2] [9] [] t101569 = true := by
  decide +kernel
def t101568 : CertTree := (.branch false t140891 [(2,t140892),(4,t140893),(6,t140894)])
theorem t101568_ok : checkTreeNode 11 72 10 [4,1,0,3,0,7,0,9,6,2] [] [] t101568 = true := by
  dsimp only [t101568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140891_ok,t140892_ok,t140893_ok,t140894_ok]
  decide +kernel
def t101567 : CertTree := (.branch false t140887 [(2,t140888),(4,t140889),(7,t140890)])
theorem t101567_ok : checkTreeNode 11 72 10 [4,1,0,3,0,7,9,0,6,2] [] [] t101567 = true := by
  dsimp only [t101567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140887_ok,t140888_ok,t140889_ok,t140890_ok]
  decide +kernel
def t101566 : CertTree := (.branch false t140883 [(2,t140884),(6,t140885),(7,t140886)])
theorem t101566_ok : checkTreeNode 11 72 10 [4,1,0,3,9,7,0,0,6,2] [] [] t101566 = true := by
  dsimp only [t101566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140883_ok,t140884_ok,t140885_ok,t140886_ok]
  decide +kernel
def t101565 : CertTree := (.dual 5 [(1,p 0x5511ce61a2948),(1,p 0x44739c294a),(1,p 0x739c294a)] [])
theorem t101565_ok : checkTreeNode 11 72 10 [4,1,9,3,0,7,0,0,6,2] [] [] t101565 = true := by
  decide +kernel
def t101564 : CertTree := (.dual 5 [(1,p 0x5511ce61a294824418818c2),(1,p 0x44739c294a),(1,p 0x739c294a)] [])
theorem t101564_ok : checkTreeNode 11 72 10 [4,1,0,3,0,7,0,0,6,2] [9] [] t101564 = true := by
  decide +kernel
def t101563 : CertTree := (.advance 3 5 t140882)
theorem t101563_ok : checkTreeNode 11 72 10 [4,1,0,3,7,0,0,9,6,2] [] [] t101563 = true := by
  dsimp only [t101563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140882_ok]
  decide +kernel
def t101562 : CertTree := (.advance 3 5 t140881)
theorem t101562_ok : checkTreeNode 11 72 10 [4,1,0,3,7,0,9,0,6,2] [] [] t101562 = true := by
  dsimp only [t101562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140881_ok]
  decide +kernel
def t101561 : CertTree := (.advance 3 5 t140880)
theorem t101561_ok : checkTreeNode 11 72 10 [4,1,0,3,7,9,0,0,6,2] [] [] t101561 = true := by
  dsimp only [t101561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140880_ok]
  decide +kernel
def t101560 : CertTree := (.conflictDup 1 3 3 5)
theorem t101560_ok : checkTreeNode 11 72 10 [4,1,9,3,7,0,0,0,6,2] [] [] t101560 = true := by
  decide +kernel
def t101559 : CertTree := (.dual 10001 [(556,p 0x55544731431882c518828c2),(555,p 0x5513c731431882c518828c2),(3889,p 0x89e318c)] [])
theorem t101559_ok : checkTreeNode 11 72 10 [4,1,0,3,7,0,0,0,6,2] [9] [] t101559 = true := by
  decide +kernel
def t101558 : CertTree := (.branch false t140876 [(2,t140877),(4,t140878),(5,t140879)])
theorem t101558_ok : checkTreeNode 11 72 10 [4,1,0,3,0,0,8,6,7,2] [] [] t101558 = true := by
  dsimp only [t101558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140876_ok,t140877_ok,t140878_ok,t140879_ok]
  decide +kernel
def t101557 : CertTree := (.branch false t140872 [(2,t140873),(4,t140874),(6,t140875)])
theorem t101557_ok : checkTreeNode 11 72 10 [4,1,0,3,0,8,0,6,7,2] [] [] t101557 = true := by
  dsimp only [t101557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140872_ok,t140873_ok,t140874_ok,t140875_ok]
  decide +kernel
def t101556 : CertTree := (.branch false t140868 [(2,t140869),(5,t140870),(6,t140871)])
theorem t101556_ok : checkTreeNode 11 72 10 [4,1,0,3,8,0,0,6,7,2] [] [] t101556 = true := by
  dsimp only [t101556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140868_ok,t140869_ok,t140870_ok,t140871_ok]
  decide +kernel
def t101555 : CertTree := (.conflictDup 5 7 7 10)
theorem t101555_ok : checkTreeNode 11 72 10 [4,1,0,3,0,9,7,6,8,2] [] [] t101555 = true := by
  decide +kernel
def t101554 : CertTree := (.advance 8 10 t140867)
theorem t101554_ok : checkTreeNode 11 72 10 [4,1,0,3,9,0,7,6,8,2] [] [] t101554 = true := by
  dsimp only [t101554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140867_ok]
  decide +kernel
def t101553 : CertTree := (.conflictDup 1 3 8 10)
theorem t101553_ok : checkTreeNode 11 72 10 [4,1,9,3,0,0,7,6,8,2] [] [] t101553 = true := by
  decide +kernel
def t101552 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t101552_ok : checkTreeNode 11 72 10 [4,1,0,3,0,0,7,6,8,2] [9] [] t101552 = true := by
  decide +kernel
def t101551 : CertTree := (.conflictDup 5 7 7 9)
theorem t101551_ok : checkTreeNode 11 72 10 [4,1,0,3,0,8,7,6,9,2] [] [] t101551 = true := by
  decide +kernel
def t101550 : CertTree := (.branch false t140864 [(2,t140865),(8,t140866)])
theorem t101550_ok : checkTreeNode 11 72 10 [4,1,0,3,9,8,7,6,0,2] [] [] t101550 = true := by
  dsimp only [t101550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140864_ok,t140865_ok,t140866_ok]
  decide +kernel
def t101549 : CertTree := (.conflictDup 1 4 6 8)
theorem t101549_ok : checkTreeNode 11 72 10 [4,1,9,3,0,8,7,6,0,2] [] [] t101549 = true := by
  decide +kernel
def t101548 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101548_ok : checkTreeNode 11 72 10 [4,1,0,3,0,8,7,6,0,2] [9] [] t101548 = true := by
  decide +kernel
def t101547 : CertTree := (.conflictDup 3 5 8 10)
theorem t101547_ok : checkTreeNode 11 72 10 [4,1,0,3,8,0,7,6,9,2] [] [] t101547 = true := by
  decide +kernel
def t101546 : CertTree := (.branch false t140861 [(2,t140862),(8,t140863)])
theorem t101546_ok : checkTreeNode 11 72 10 [4,1,0,3,8,9,7,6,0,2] [] [] t101546 = true := by
  dsimp only [t101546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140861_ok,t140862_ok,t140863_ok]
  decide +kernel
def t101545 : CertTree := (.conflictDup 1 4 6 8)
theorem t101545_ok : checkTreeNode 11 72 10 [4,1,9,3,8,0,7,6,0,2] [] [] t101545 = true := by
  decide +kernel
def t101544 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101544_ok : checkTreeNode 11 72 10 [4,1,0,3,8,0,7,6,0,2] [9] [] t101544 = true := by
  decide +kernel
def t101543 : CertTree := (.conflictDup 5 7 7 10)
theorem t101543_ok : checkTreeNode 11 72 10 [4,1,0,3,0,7,9,6,8,2] [] [] t101543 = true := by
  decide +kernel
def t101542 : CertTree := (.conflictDup 4 6 7 10)
theorem t101542_ok : checkTreeNode 11 72 10 [4,1,0,3,9,7,0,6,8,2] [] [] t101542 = true := by
  decide +kernel
def t101541 : CertTree := (.conflictDup 1 3 8 10)
theorem t101541_ok : checkTreeNode 11 72 10 [4,1,9,3,0,7,0,6,8,2] [] [] t101541 = true := by
  decide +kernel
def t101540 : CertTree := (.dual 5 [(1,p 0x111ce61a294824418818c2),(2,p 0x739c294a)] [])
theorem t101540_ok : checkTreeNode 11 72 10 [4,1,0,3,0,7,0,6,8,2] [9] [] t101540 = true := by
  decide +kernel
def t101539 : CertTree := (.conflictDup 5 7 7 9)
theorem t101539_ok : checkTreeNode 11 72 10 [4,1,0,3,0,7,8,6,9,2] [] [] t101539 = true := by
  decide +kernel
def t101538 : CertTree := (.branch false t140858 [(2,t140859),(8,t140860)])
theorem t101538_ok : checkTreeNode 11 72 10 [4,1,0,3,9,7,8,6,0,2] [] [] t101538 = true := by
  dsimp only [t101538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140858_ok,t140859_ok,t140860_ok]
  decide +kernel
def t101537 : CertTree := (.conflictDup 0 3 6 8)
theorem t101537_ok : checkTreeNode 11 72 10 [4,1,9,3,0,7,8,6,0,2] [] [] t101537 = true := by
  decide +kernel
def t101536 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101536_ok : checkTreeNode 11 72 10 [4,1,0,3,0,7,8,6,0,2] [9] [] t101536 = true := by
  decide +kernel
def t101535 : CertTree := (.conflictDup 3 5 8 10)
theorem t101535_ok : checkTreeNode 11 72 10 [4,1,0,3,8,7,0,6,9,2] [] [] t101535 = true := by
  decide +kernel
def t101534 : CertTree := (.conflictDup 4 6 6 8)
theorem t101534_ok : checkTreeNode 11 72 10 [4,1,0,3,8,7,9,6,0,2] [] [] t101534 = true := by
  decide +kernel
def t101533 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t101533_ok : checkTreeNode 11 72 10 [4,1,9,3,8,7,0,6,0,2] [] [] t101533 = true := by
  decide +kernel
def t101532 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101532_ok : checkTreeNode 11 72 10 [4,1,0,3,8,7,0,6,0,2] [9] [] t101532 = true := by
  decide +kernel
def t101531 : CertTree := (.advance 3 5 t140857)
theorem t101531_ok : checkTreeNode 11 72 10 [4,1,0,3,7,0,8,6,9,2] [] [] t101531 = true := by
  dsimp only [t101531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140857_ok]
  decide +kernel
def t101530 : CertTree := (.advance 3 5 t140856)
theorem t101530_ok : checkTreeNode 11 72 10 [4,1,0,3,7,9,8,6,0,2] [] [] t101530 = true := by
  dsimp only [t101530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140856_ok]
  decide +kernel
def t101529 : CertTree := (.conflictDup 0 3 6 8)
theorem t101529_ok : checkTreeNode 11 72 10 [4,1,9,3,7,0,8,6,0,2] [] [] t101529 = true := by
  decide +kernel
def t101528 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101528_ok : checkTreeNode 11 72 10 [4,1,0,3,7,0,8,6,0,2] [9] [] t101528 = true := by
  decide +kernel
def t101527 : CertTree := (.conflictDup 4 6 7 9)
theorem t101527_ok : checkTreeNode 11 72 10 [4,1,0,3,7,8,0,6,9,2] [] [] t101527 = true := by
  decide +kernel
def t101526 : CertTree := (.conflictDup 4 6 6 8)
theorem t101526_ok : checkTreeNode 11 72 10 [4,1,0,3,7,8,9,6,0,2] [] [] t101526 = true := by
  decide +kernel
def t101525 : CertTree := (.conflictDup 1 3 3 5)
theorem t101525_ok : checkTreeNode 11 72 10 [4,1,9,3,7,8,0,6,0,2] [] [] t101525 = true := by
  decide +kernel
def t101524 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101524_ok : checkTreeNode 11 72 10 [4,1,0,3,7,8,0,6,0,2] [9] [] t101524 = true := by
  decide +kernel
def t62819 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t62819_ok : checkTreeNode 11 72 9 [4,1,6,0,3,0,0,0,8,2] [] [] t62819 = true := by
  decide +kernel
def t62818 : CertTree := (.branch false t101751 [(3,t101752),(5,t101753),(6,t101754),(8,t101755)])
theorem t62818_ok : checkTreeNode 11 72 9 [4,1,6,0,3,0,0,8,0,2] [] [] t62818 = true := by
  dsimp only [t62818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101751_ok,t101752_ok,t101753_ok,t101754_ok,t101755_ok]
  decide +kernel
def t62817 : CertTree := (.branch false t101746 [(3,t101747),(5,t101748),(7,t101749),(8,t101750)])
theorem t62817_ok : checkTreeNode 11 72 9 [4,1,6,0,3,0,8,0,0,2] [] [] t62817 = true := by
  dsimp only [t62817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101746_ok,t101747_ok,t101748_ok,t101749_ok,t101750_ok]
  decide +kernel
def t62816 : CertTree := (.conflictDup 0 3 4 6)
theorem t62816_ok : checkTreeNode 11 72 9 [4,1,6,0,3,8,0,0,0,2] [] [] t62816 = true := by
  decide +kernel
def t62815 : CertTree := (.conflictDup 0 3 3 5)
theorem t62815_ok : checkTreeNode 11 72 9 [4,1,6,8,3,0,0,0,0,2] [] [] t62815 = true := by
  decide +kernel
def t62814 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t62814_ok : checkTreeNode 11 72 9 [4,1,6,0,3,0,0,0,0,2] [8] [] t62814 = true := by
  decide +kernel
def t62662 : CertTree := (.branch false t101574 [(2,t101575),(4,t101576),(5,t101577),(6,t101578)])
theorem t62662_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,0,7,6,2] [] [] t62662 = true := by
  dsimp only [t62662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101574_ok,t101575_ok,t101576_ok,t101577_ok,t101578_ok]
  decide +kernel
def t62661 : CertTree := (.branch false t101569 [(2,t101570),(4,t101571),(5,t101572),(7,t101573)])
theorem t62661_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,7,0,6,2] [] [] t62661 = true := by
  dsimp only [t62661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101569_ok,t101570_ok,t101571_ok,t101572_ok,t101573_ok]
  decide +kernel
def t62660 : CertTree := (.branch false t101564 [(2,t101565),(4,t101566),(6,t101567),(7,t101568)])
theorem t62660_ok : checkTreeNode 11 72 9 [4,1,0,3,0,7,0,0,6,2] [] [] t62660 = true := by
  dsimp only [t62660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101564_ok,t101565_ok,t101566_ok,t101567_ok,t101568_ok]
  decide +kernel
def t62659 : CertTree := (.branch false t101559 [(2,t101560),(5,t101561),(6,t101562),(7,t101563)])
theorem t62659_ok : checkTreeNode 11 72 9 [4,1,0,3,7,0,0,0,6,2] [] [] t62659 = true := by
  dsimp only [t62659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101559_ok,t101560_ok,t101561_ok,t101562_ok,t101563_ok]
  decide +kernel
def t62658 : CertTree := (.advance 8 10 t101558)
theorem t62658_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,8,6,7,2] [] [] t62658 = true := by
  dsimp only [t62658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101558_ok]
  decide +kernel
def t62657 : CertTree := (.advance 8 10 t101557)
theorem t62657_ok : checkTreeNode 11 72 9 [4,1,0,3,0,8,0,6,7,2] [] [] t62657 = true := by
  dsimp only [t62657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101557_ok]
  decide +kernel
def t62656 : CertTree := (.advance 8 10 t101556)
theorem t62656_ok : checkTreeNode 11 72 9 [4,1,0,3,8,0,0,6,7,2] [] [] t62656 = true := by
  dsimp only [t62656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101556_ok]
  decide +kernel
def t62655 : CertTree := (.conflictDup 1 3 8 10)
theorem t62655_ok : checkTreeNode 11 72 9 [4,1,8,3,0,0,0,6,7,2] [] [] t62655 = true := by
  decide +kernel
def t62654 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t62654_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,0,6,7,2] [8] [] t62654 = true := by
  decide +kernel
def t62653 : CertTree := (.branch false t101552 [(2,t101553),(4,t101554),(5,t101555)])
theorem t62653_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,7,6,8,2] [] [] t62653 = true := by
  dsimp only [t62653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101552_ok,t101553_ok,t101554_ok,t101555_ok]
  decide +kernel
def t62652 : CertTree := (.branch false t101548 [(2,t101549),(4,t101550),(8,t101551)])
theorem t62652_ok : checkTreeNode 11 72 9 [4,1,0,3,0,8,7,6,0,2] [] [] t62652 = true := by
  dsimp only [t62652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101548_ok,t101549_ok,t101550_ok,t101551_ok]
  decide +kernel
def t62651 : CertTree := (.branch false t101544 [(2,t101545),(5,t101546),(8,t101547)])
theorem t62651_ok : checkTreeNode 11 72 9 [4,1,0,3,8,0,7,6,0,2] [] [] t62651 = true := by
  dsimp only [t62651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101544_ok,t101545_ok,t101546_ok,t101547_ok]
  decide +kernel
def t62650 : CertTree := (.conflictDup 0 3 6 8)
theorem t62650_ok : checkTreeNode 11 72 9 [4,1,8,3,0,0,7,6,0,2] [] [] t62650 = true := by
  decide +kernel
def t62649 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t62649_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,7,6,0,2] [8] [] t62649 = true := by
  decide +kernel
def t62648 : CertTree := (.branch false t101540 [(2,t101541),(4,t101542),(6,t101543)])
theorem t62648_ok : checkTreeNode 11 72 9 [4,1,0,3,0,7,0,6,8,2] [] [] t62648 = true := by
  dsimp only [t62648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101540_ok,t101541_ok,t101542_ok,t101543_ok]
  decide +kernel
def t62647 : CertTree := (.branch false t101536 [(2,t101537),(4,t101538),(8,t101539)])
theorem t62647_ok : checkTreeNode 11 72 9 [4,1,0,3,0,7,8,6,0,2] [] [] t62647 = true := by
  dsimp only [t62647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101536_ok,t101537_ok,t101538_ok,t101539_ok]
  decide +kernel
def t62646 : CertTree := (.branch false t101532 [(2,t101533),(6,t101534),(8,t101535)])
theorem t62646_ok : checkTreeNode 11 72 9 [4,1,0,3,8,7,0,6,0,2] [] [] t62646 = true := by
  dsimp only [t62646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101532_ok,t101533_ok,t101534_ok,t101535_ok]
  decide +kernel
def t62645 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t62645_ok : checkTreeNode 11 72 9 [4,1,8,3,0,7,0,6,0,2] [] [] t62645 = true := by
  decide +kernel
def t62644 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t62644_ok : checkTreeNode 11 72 9 [4,1,0,3,0,7,0,6,0,2] [8] [] t62644 = true := by
  decide +kernel
def t62643 : CertTree := (.conflictDup 3 5 8 10)
theorem t62643_ok : checkTreeNode 11 72 9 [4,1,0,3,7,0,0,6,8,2] [] [] t62643 = true := by
  decide +kernel
def t62642 : CertTree := (.branch false t101528 [(2,t101529),(5,t101530),(8,t101531)])
theorem t62642_ok : checkTreeNode 11 72 9 [4,1,0,3,7,0,8,6,0,2] [] [] t62642 = true := by
  dsimp only [t62642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101528_ok,t101529_ok,t101530_ok,t101531_ok]
  decide +kernel
def t62641 : CertTree := (.branch false t101524 [(2,t101525),(6,t101526),(8,t101527)])
theorem t62641_ok : checkTreeNode 11 72 9 [4,1,0,3,7,8,0,6,0,2] [] [] t62641 = true := by
  dsimp only [t62641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101524_ok,t101525_ok,t101526_ok,t101527_ok]
  decide +kernel
def t62640 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t62640_ok : checkTreeNode 11 72 9 [4,1,8,3,7,0,0,6,0,2] [] [] t62640 = true := by
  decide +kernel
def t62639 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t62639_ok : checkTreeNode 11 72 9 [4,1,0,3,7,0,0,6,0,2] [8] [] t62639 = true := by
  decide +kernel
def t32063 : CertTree := (.branch false t62814 [(3,t62815),(5,t62816),(6,t62817),(7,t62818),(8,t62819)])
theorem t32063_ok : checkTreeNode 11 72 8 [4,1,6,0,3,0,0,0,0,2] [] [] t32063 = true := by
  dsimp only [t32063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62814_ok,t62815_ok,t62816_ok,t62817_ok,t62818_ok,t62819_ok]
  decide +kernel
def t31987 : CertTree := (.advance 8 10 t62662)
theorem t31987_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,0,7,6,2] [] [] t31987 = true := by
  dsimp only [t31987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62662_ok]
  decide +kernel
def t31986 : CertTree := (.advance 8 10 t62661)
theorem t31986_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,7,0,6,2] [] [] t31986 = true := by
  dsimp only [t31986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62661_ok]
  decide +kernel
def t31985 : CertTree := (.advance 8 10 t62660)
theorem t31985_ok : checkTreeNode 11 72 8 [4,1,0,3,0,7,0,0,6,2] [] [] t31985 = true := by
  dsimp only [t31985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62660_ok]
  decide +kernel
def t31984 : CertTree := (.advance 8 10 t62659)
theorem t31984_ok : checkTreeNode 11 72 8 [4,1,0,3,7,0,0,0,6,2] [] [] t31984 = true := by
  dsimp only [t31984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62659_ok]
  decide +kernel
def t31983 : CertTree := (.conflictDup 1 3 8 10)
theorem t31983_ok : checkTreeNode 11 72 8 [4,1,7,3,0,0,0,0,6,2] [] [] t31983 = true := by
  decide +kernel
def t31982 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t31982_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,0,0,6,2] [7] [] t31982 = true := by
  decide +kernel
def t31981 : CertTree := (.branch false t62654 [(2,t62655),(4,t62656),(5,t62657),(6,t62658)])
theorem t31981_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,0,6,7,2] [] [] t31981 = true := by
  dsimp only [t31981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62654_ok,t62655_ok,t62656_ok,t62657_ok,t62658_ok]
  decide +kernel
def t31980 : CertTree := (.branch false t62649 [(2,t62650),(4,t62651),(5,t62652),(8,t62653)])
theorem t31980_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,7,6,0,2] [] [] t31980 = true := by
  dsimp only [t31980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62649_ok,t62650_ok,t62651_ok,t62652_ok,t62653_ok]
  decide +kernel
def t31979 : CertTree := (.branch false t62644 [(2,t62645),(4,t62646),(6,t62647),(8,t62648)])
theorem t31979_ok : checkTreeNode 11 72 8 [4,1,0,3,0,7,0,6,0,2] [] [] t31979 = true := by
  dsimp only [t31979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62644_ok,t62645_ok,t62646_ok,t62647_ok,t62648_ok]
  decide +kernel
def t31978 : CertTree := (.branch false t62639 [(2,t62640),(5,t62641),(6,t62642),(8,t62643)])
theorem t31978_ok : checkTreeNode 11 72 8 [4,1,0,3,7,0,0,6,0,2] [] [] t31978 = true := by
  dsimp only [t31978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62639_ok,t62640_ok,t62641_ok,t62642_ok,t62643_ok]
  decide +kernel
def t31977 : CertTree := (.dual 10000 [(1667,p 0x1529282279a2948),(1666,p 0x29292279a2948)] [])
theorem t31977_ok : checkTreeNode 11 72 8 [4,1,7,3,0,0,0,6,0,2] [] [] t31977 = true := by
  decide +kernel
def t31976 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t31976_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,0,6,0,2] [7] [] t31976 = true := by
  decide +kernel
def t13481 : CertTree := (.advance 1 3 t32063)
theorem t13481_ok : checkTreeNode 11 72 7 [4,1,6,0,3,0,0,0,0,2] [] [] t13481 = true := by
  dsimp only [t13481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32063_ok]
  decide +kernel
def t13480 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f34518828c2),(2,p 0x2aaaa88e628d2c418820c2),(2,p 0x2aa9e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t13480_ok : checkTreeNode 11 72 7 [4,1,0,0,3,0,0,0,0,2] [6] [] t13480 = true := by
  decide +kernel
def t13399 : CertTree := (.branch false t31982 [(2,t31983),(4,t31984),(5,t31985),(6,t31986),(7,t31987)])
theorem t13399_ok : checkTreeNode 11 72 7 [4,1,0,3,0,0,0,0,6,2] [] [] t13399 = true := by
  dsimp only [t13399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31982_ok,t31983_ok,t31984_ok,t31985_ok,t31986_ok,t31987_ok]
  decide +kernel
def t13398 : CertTree := (.branch false t31976 [(2,t31977),(4,t31978),(5,t31979),(6,t31980),(8,t31981)])
theorem t13398_ok : checkTreeNode 11 72 7 [4,1,0,3,0,0,0,6,0,2] [] [] t13398 = true := by
  dsimp only [t13398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31976_ok,t31977_ok,t31978_ok,t31979_ok,t31980_ok,t31981_ok]
  decide +kernel
end Pure11L72
