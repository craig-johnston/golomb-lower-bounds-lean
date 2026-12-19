import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t148884 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t148884_ok : checkTreeNode 11 72 11 [5,3,0,0,1,6,10,2,9,4] [] [] t148884 = true := by
  decide +kernel
def t148883 : CertTree := (.conflictDup 3 5 7 9)
theorem t148883_ok : checkTreeNode 11 72 11 [5,3,0,10,1,6,0,2,9,4] [] [] t148883 = true := by
  decide +kernel
def t148882 : CertTree := (.conflictDup 1 3 8 10)
theorem t148882_ok : checkTreeNode 11 72 11 [5,3,10,0,1,6,0,2,9,4] [] [] t148882 = true := by
  decide +kernel
def t148881 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148881_ok : checkTreeNode 11 72 11 [5,3,0,0,1,6,0,2,9,4] [10] [] t148881 = true := by
  decide +kernel
def t148880 : CertTree := (.conflictDup 1 3 7 9)
theorem t148880_ok : checkTreeNode 11 72 11 [5,3,9,0,1,6,0,2,10,4] [] [] t148880 = true := by
  decide +kernel
def t148879 : CertTree := (.conflictDup 1 3 6 8)
theorem t148879_ok : checkTreeNode 11 72 11 [5,3,9,0,1,6,10,2,0,4] [] [] t148879 = true := by
  decide +kernel
def t148878 : CertTree := (.conflictDup 0 3 3 6)
theorem t148878_ok : checkTreeNode 11 72 11 [5,3,9,10,1,6,0,2,0,4] [] [] t148878 = true := by
  decide +kernel
def t148877 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t148877_ok : checkTreeNode 11 72 11 [5,3,9,0,1,6,0,2,0,4] [10] [] t148877 = true := by
  decide +kernel
def t148876 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t148876_ok : checkTreeNode 11 72 11 [5,3,0,6,1,0,10,2,9,4] [] [] t148876 = true := by
  decide +kernel
def t148875 : CertTree := (.conflictDup 4 6 7 9)
theorem t148875_ok : checkTreeNode 11 72 11 [5,3,0,6,1,10,0,2,9,4] [] [] t148875 = true := by
  decide +kernel
def t148874 : CertTree := (.conflictDup 1 3 8 10)
theorem t148874_ok : checkTreeNode 11 72 11 [5,3,10,6,1,0,0,2,9,4] [] [] t148874 = true := by
  decide +kernel
def t148873 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148873_ok : checkTreeNode 11 72 11 [5,3,0,6,1,0,0,2,9,4] [10] [] t148873 = true := by
  decide +kernel
def t148822 : CertTree := (.dual 10001 [(1667,p 0x1e398a2c318818c2),(833,p 0xf1cc50e18c4)] [])
theorem t148822_ok : checkTreeNode 11 72 11 [5,6,0,8,1,0,2,10,3,4] [] [] t148822 = true := by
  decide +kernel
def t148821 : CertTree := (.conflictDup 0 2 4 6)
theorem t148821_ok : checkTreeNode 11 72 11 [5,6,0,8,1,10,2,0,3,4] [] [] t148821 = true := by
  decide +kernel
def t148820 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t148820_ok : checkTreeNode 11 72 11 [5,6,10,8,1,0,2,0,3,4] [] [] t148820 = true := by
  decide +kernel
def t148819 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t148819_ok : checkTreeNode 11 72 11 [5,6,0,8,1,0,2,0,3,4] [10] [] t148819 = true := by
  decide +kernel
def t109634 : CertTree := (.branch false t148881 [(2,t148882),(3,t148883),(6,t148884)])
theorem t109634_ok : checkTreeNode 11 72 10 [5,3,0,0,1,6,0,2,9,4] [] [] t109634 = true := by
  dsimp only [t109634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148881_ok,t148882_ok,t148883_ok,t148884_ok]
  decide +kernel
def t109633 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t109633_ok : checkTreeNode 11 72 10 [5,3,0,0,1,6,9,2,0,4] [] [] t109633 = true := by
  decide +kernel
def t109632 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t109632_ok : checkTreeNode 11 72 10 [5,3,0,9,1,6,0,2,0,4] [] [] t109632 = true := by
  decide +kernel
def t109631 : CertTree := (.branch false t148877 [(3,t148878),(6,t148879),(8,t148880)])
theorem t109631_ok : checkTreeNode 11 72 10 [5,3,9,0,1,6,0,2,0,4] [] [] t109631 = true := by
  dsimp only [t109631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148877_ok,t148878_ok,t148879_ok,t148880_ok]
  decide +kernel
def t109630 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t109630_ok : checkTreeNode 11 72 10 [5,3,0,0,1,6,0,2,0,4] [9] [] t109630 = true := by
  decide +kernel
def t109629 : CertTree := (.branch false t148873 [(2,t148874),(5,t148875),(6,t148876)])
theorem t109629_ok : checkTreeNode 11 72 10 [5,3,0,6,1,0,0,2,9,4] [] [] t109629 = true := by
  dsimp only [t109629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148873_ok,t148874_ok,t148875_ok,t148876_ok]
  decide +kernel
def t109628 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t109628_ok : checkTreeNode 11 72 10 [5,3,0,6,1,0,9,2,0,4] [] [] t109628 = true := by
  decide +kernel
def t109627 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t109627_ok : checkTreeNode 11 72 10 [5,3,0,6,1,9,0,2,0,4] [] [] t109627 = true := by
  decide +kernel
def t109626 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t109626_ok : checkTreeNode 11 72 10 [5,3,9,6,1,0,0,2,0,4] [] [] t109626 = true := by
  decide +kernel
def t109625 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t109625_ok : checkTreeNode 11 72 10 [5,3,0,6,1,0,0,2,0,4] [9] [] t109625 = true := by
  decide +kernel
def t109532 : CertTree := (.conflictDup 0 2 6 8)
theorem t109532_ok : checkTreeNode 11 72 10 [6,5,8,0,1,0,2,9,3,4] [] [] t109532 = true := by
  decide +kernel
def t109531 : CertTree := (.conflictDup 0 2 5 7)
theorem t109531_ok : checkTreeNode 11 72 10 [6,5,8,0,1,9,2,0,3,4] [] [] t109531 = true := by
  decide +kernel
def t109530 : CertTree := (.dual 10001 [(270,p 0x54a41c88e62873103186),(1081,p 0x2a520e4473143188),(271,p 0x22420e3c73143188)] [])
theorem t109530_ok : checkTreeNode 11 72 10 [6,5,8,9,1,0,2,0,3,4] [] [] t109530 = true := by
  decide +kernel
def t109529 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109529_ok : checkTreeNode 11 72 10 [6,5,8,0,1,0,2,0,3,4] [9] [] t109529 = true := by
  decide +kernel
def t109528 : CertTree := (.conflictDup 1 3 6 9)
theorem t109528_ok : checkTreeNode 11 72 10 [5,8,6,0,1,0,2,9,3,4] [] [] t109528 = true := by
  decide +kernel
def t109527 : CertTree := (.dual 11 [(1,p 0x15290714830941478e41852082102)] [])
theorem t109527_ok : checkTreeNode 11 72 10 [5,8,6,0,1,9,2,0,3,4] [] [] t109527 = true := by
  decide +kernel
def t109526 : CertTree := (.dual 11 [(1,p 0x54a41c78e62873103186),(1,p 0x2a4a0e3c63143188)] [])
theorem t109526_ok : checkTreeNode 11 72 10 [5,8,6,9,1,0,2,0,3,4] [] [] t109526 = true := by
  decide +kernel
def t109525 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109525_ok : checkTreeNode 11 72 10 [5,8,6,0,1,0,2,0,3,4] [9] [] t109525 = true := by
  decide +kernel
def t109524 : CertTree := (.branch false t148819 [(2,t148820),(5,t148821),(7,t148822)])
theorem t109524_ok : checkTreeNode 11 72 10 [5,6,0,8,1,0,2,0,3,4] [] [] t109524 = true := by
  dsimp only [t109524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148819_ok,t148820_ok,t148821_ok,t148822_ok]
  decide +kernel
def t109523 : CertTree := (.conflictDup 1 3 6 9)
theorem t109523_ok : checkTreeNode 11 72 10 [5,6,8,0,1,0,2,9,3,4] [] [] t109523 = true := by
  decide +kernel
def t109522 : CertTree := (.conflictDup 0 2 5 7)
theorem t109522_ok : checkTreeNode 11 72 10 [5,6,8,0,1,9,2,0,3,4] [] [] t109522 = true := by
  decide +kernel
def t109521 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t109521_ok : checkTreeNode 11 72 10 [5,6,8,9,1,0,2,0,3,4] [] [] t109521 = true := by
  decide +kernel
def t109520 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109520_ok : checkTreeNode 11 72 10 [5,6,8,0,1,0,2,0,3,4] [9] [] t109520 = true := by
  decide +kernel
def t109519 : CertTree := (.conflictDup 0 3 7 10)
theorem t109519_ok : checkTreeNode 11 72 10 [6,4,7,0,1,0,2,9,3,5] [] [] t109519 = true := by
  decide +kernel
def t109518 : CertTree := (.conflictDup 1 3 5 7)
theorem t109518_ok : checkTreeNode 11 72 10 [6,4,7,0,1,9,2,0,3,5] [] [] t109518 = true := by
  decide +kernel
def t109517 : CertTree := (.conflictDup 0 2 3 5)
theorem t109517_ok : checkTreeNode 11 72 10 [6,4,7,9,1,0,2,0,3,5] [] [] t109517 = true := by
  decide +kernel
def t109516 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109516_ok : checkTreeNode 11 72 10 [6,4,7,0,1,0,2,0,3,5] [9] [] t109516 = true := by
  decide +kernel
def t109515 : CertTree := (.conflictDup 0 3 7 10)
theorem t109515_ok : checkTreeNode 11 72 10 [4,7,6,0,1,0,2,9,3,5] [] [] t109515 = true := by
  decide +kernel
def t109514 : CertTree := (.conflictDup 0 2 5 7)
theorem t109514_ok : checkTreeNode 11 72 10 [4,7,6,0,1,9,2,0,3,5] [] [] t109514 = true := by
  decide +kernel
def t109513 : CertTree := (.dual 10000 [(526,p 0x2a520e4483143988),(527,p 0x2a520e3c73143188),(526,p 0x1525071e398a)] [])
theorem t109513_ok : checkTreeNode 11 72 10 [4,7,6,9,1,0,2,0,3,5] [] [] t109513 = true := by
  decide +kernel
def t109512 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109512_ok : checkTreeNode 11 72 10 [4,7,6,0,1,0,2,0,3,5] [9] [] t109512 = true := by
  decide +kernel
def t109511 : CertTree := (.conflictDup 0 3 7 10)
theorem t109511_ok : checkTreeNode 11 72 10 [4,6,7,0,1,0,2,9,3,5] [] [] t109511 = true := by
  decide +kernel
def t109510 : CertTree := (.conflictDup 0 2 4 6)
theorem t109510_ok : checkTreeNode 11 72 10 [4,6,7,0,1,9,2,0,3,5] [] [] t109510 = true := by
  decide +kernel
def t109509 : CertTree := (.conflictDup 0 2 3 5)
theorem t109509_ok : checkTreeNode 11 72 10 [4,6,7,9,1,0,2,0,3,5] [] [] t109509 = true := by
  decide +kernel
def t109508 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109508_ok : checkTreeNode 11 72 10 [4,6,7,0,1,0,2,0,3,5] [9] [] t109508 = true := by
  decide +kernel
def t70062 : CertTree := (.branch false t109630 [(2,t109631),(3,t109632),(6,t109633),(8,t109634)])
theorem t70062_ok : checkTreeNode 11 72 9 [5,3,0,0,1,6,0,2,0,4] [] [] t70062 = true := by
  dsimp only [t70062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109630_ok,t109631_ok,t109632_ok,t109633_ok,t109634_ok]
  decide +kernel
def t70061 : CertTree := (.branch false t109625 [(2,t109626),(5,t109627),(6,t109628),(8,t109629)])
theorem t70061_ok : checkTreeNode 11 72 9 [5,3,0,6,1,0,0,2,0,4] [] [] t70061 = true := by
  dsimp only [t70061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109625_ok,t109626_ok,t109627_ok,t109628_ok,t109629_ok]
  decide +kernel
def t70060 : CertTree := (.conflictDup 0 3 8 10)
theorem t70060_ok : checkTreeNode 11 72 9 [4,3,6,0,1,0,0,2,8,5] [] [] t70060 = true := by
  decide +kernel
def t70059 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e44831458a41852082902),(834,p 0x15292814939120c5162906)] [])
theorem t70059_ok : checkTreeNode 11 72 9 [4,3,6,0,1,0,8,2,0,5] [] [] t70059 = true := by
  decide +kernel
def t70058 : CertTree := (.conflictDup 1 3 4 6)
theorem t70058_ok : checkTreeNode 11 72 9 [4,3,6,0,1,8,0,2,0,5] [] [] t70058 = true := by
  decide +kernel
def t70057 : CertTree := (.conflictDup 1 3 3 5)
theorem t70057_ok : checkTreeNode 11 72 9 [4,3,6,8,1,0,0,2,0,5] [] [] t70057 = true := by
  decide +kernel
def t70056 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t70056_ok : checkTreeNode 11 72 9 [4,3,6,0,1,0,0,2,0,5] [8] [] t70056 = true := by
  decide +kernel
def t69943 : CertTree := (.conflictDup 0 2 7 9)
theorem t69943_ok : checkTreeNode 11 72 9 [6,5,0,0,1,0,2,8,3,4] [] [] t69943 = true := by
  decide +kernel
def t69942 : CertTree := (.conflictDup 0 2 4 7)
theorem t69942_ok : checkTreeNode 11 72 9 [6,5,0,0,1,8,2,0,3,4] [] [] t69942 = true := by
  decide +kernel
def t69941 : CertTree := (.dual 10003 [(714,p 0x2a520e44831439882c518818c2),(715,p 0x2a520e3c731439882c518818c2)] [])
theorem t69941_ok : checkTreeNode 11 72 9 [6,5,0,8,1,0,2,0,3,4] [] [] t69941 = true := by
  decide +kernel
def t69940 : CertTree := (.branch false t109529 [(3,t109530),(5,t109531),(7,t109532)])
theorem t69940_ok : checkTreeNode 11 72 9 [6,5,8,0,1,0,2,0,3,4] [] [] t69940 = true := by
  dsimp only [t69940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109529_ok,t109530_ok,t109531_ok,t109532_ok]
  decide +kernel
def t69939 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69939_ok : checkTreeNode 11 72 9 [6,5,0,0,1,0,2,0,3,4] [8] [] t69939 = true := by
  decide +kernel
def t69938 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69938_ok : checkTreeNode 11 72 9 [5,0,6,0,1,0,2,8,3,4] [] [] t69938 = true := by
  decide +kernel
def t69937 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t69937_ok : checkTreeNode 11 72 9 [5,0,6,0,1,8,2,0,3,4] [] [] t69937 = true := by
  decide +kernel
def t69936 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882)] [])
theorem t69936_ok : checkTreeNode 11 72 9 [5,0,6,8,1,0,2,0,3,4] [] [] t69936 = true := by
  decide +kernel
def t69935 : CertTree := (.branch false t109525 [(3,t109526),(5,t109527),(7,t109528)])
theorem t69935_ok : checkTreeNode 11 72 9 [5,8,6,0,1,0,2,0,3,4] [] [] t69935 = true := by
  dsimp only [t69935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109525_ok,t109526_ok,t109527_ok,t109528_ok]
  decide +kernel
def t69934 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t69934_ok : checkTreeNode 11 72 9 [5,0,6,0,1,0,2,0,3,4] [8] [] t69934 = true := by
  decide +kernel
def t69933 : CertTree := (.conflictDup 0 2 7 9)
theorem t69933_ok : checkTreeNode 11 72 9 [5,6,0,0,1,0,2,8,3,4] [] [] t69933 = true := by
  decide +kernel
def t69932 : CertTree := (.conflictDup 0 2 4 7)
theorem t69932_ok : checkTreeNode 11 72 9 [5,6,0,0,1,8,2,0,3,4] [] [] t69932 = true := by
  decide +kernel
def t69931 : CertTree := (.advance 3 5 t109524)
theorem t69931_ok : checkTreeNode 11 72 9 [5,6,0,8,1,0,2,0,3,4] [] [] t69931 = true := by
  dsimp only [t69931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109524_ok]
  decide +kernel
def t69930 : CertTree := (.branch false t109520 [(3,t109521),(5,t109522),(7,t109523)])
theorem t69930_ok : checkTreeNode 11 72 9 [5,6,8,0,1,0,2,0,3,4] [] [] t69930 = true := by
  dsimp only [t69930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109520_ok,t109521_ok,t109522_ok,t109523_ok]
  decide +kernel
def t69929 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69929_ok : checkTreeNode 11 72 9 [5,6,0,0,1,0,2,0,3,4] [8] [] t69929 = true := by
  decide +kernel
def t69928 : CertTree := (.branch false t109516 [(3,t109517),(5,t109518),(7,t109519)])
theorem t69928_ok : checkTreeNode 11 72 9 [6,4,7,0,1,0,2,0,3,5] [] [] t69928 = true := by
  dsimp only [t69928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109516_ok,t109517_ok,t109518_ok,t109519_ok]
  decide +kernel
def t69927 : CertTree := (.branch false t109512 [(3,t109513),(5,t109514),(7,t109515)])
theorem t69927_ok : checkTreeNode 11 72 9 [4,7,6,0,1,0,2,0,3,5] [] [] t69927 = true := by
  dsimp only [t69927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109512_ok,t109513_ok,t109514_ok,t109515_ok]
  decide +kernel
def t69926 : CertTree := (.branch false t109508 [(3,t109509),(5,t109510),(7,t109511)])
theorem t69926_ok : checkTreeNode 11 72 9 [4,6,7,0,1,0,2,0,3,5] [] [] t69926 = true := by
  dsimp only [t69926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109508_ok,t109509_ok,t109510_ok,t109511_ok]
  decide +kernel
def t38276 : CertTree := (.advance 0 2 t70062)
theorem t38276_ok : checkTreeNode 11 72 8 [5,3,0,0,1,6,0,2,0,4] [] [] t38276 = true := by
  dsimp only [t38276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70062_ok]
  decide +kernel
def t38275 : CertTree := (.advance 0 2 t70061)
theorem t38275_ok : checkTreeNode 11 72 8 [5,3,0,6,1,0,0,2,0,4] [] [] t38275 = true := by
  dsimp only [t38275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70061_ok]
  decide +kernel
def t38274 : CertTree := (.conflictDup 1 3 7 9)
theorem t38274_ok : checkTreeNode 11 72 8 [5,3,6,0,1,0,0,2,7,4] [] [] t38274 = true := by
  decide +kernel
def t38273 : CertTree := (.conflictDup 1 3 6 8)
theorem t38273_ok : checkTreeNode 11 72 8 [5,3,6,0,1,0,7,2,0,4] [] [] t38273 = true := by
  decide +kernel
def t38272 : CertTree := (.conflictDup 0 2 4 6)
theorem t38272_ok : checkTreeNode 11 72 8 [5,3,6,0,1,7,0,2,0,4] [] [] t38272 = true := by
  decide +kernel
def t38271 : CertTree := (.conflictDup 0 2 3 5)
theorem t38271_ok : checkTreeNode 11 72 8 [5,3,6,7,1,0,0,2,0,4] [] [] t38271 = true := by
  decide +kernel
def t38270 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38270_ok : checkTreeNode 11 72 8 [5,3,6,0,1,0,0,2,0,4] [7] [] t38270 = true := by
  decide +kernel
def t38269 : CertTree := (.branch false t70056 [(3,t70057),(5,t70058),(6,t70059),(8,t70060)])
theorem t38269_ok : checkTreeNode 11 72 8 [4,3,6,0,1,0,0,2,0,5] [] [] t38269 = true := by
  dsimp only [t38269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70056_ok,t70057_ok,t70058_ok,t70059_ok,t70060_ok]
  decide +kernel
def t38134 : CertTree := (.branch false t69939 [(2,t69940),(3,t69941),(5,t69942),(7,t69943)])
theorem t38134_ok : checkTreeNode 11 72 8 [6,5,0,0,1,0,2,0,3,4] [] [] t38134 = true := by
  dsimp only [t38134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69939_ok,t69940_ok,t69941_ok,t69942_ok,t69943_ok]
  decide +kernel
def t38133 : CertTree := (.branch false t69934 [(1,t69935),(3,t69936),(5,t69937),(7,t69938)])
theorem t38133_ok : checkTreeNode 11 72 8 [5,0,6,0,1,0,2,0,3,4] [] [] t38133 = true := by
  dsimp only [t38133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69934_ok,t69935_ok,t69936_ok,t69937_ok,t69938_ok]
  decide +kernel
def t38132 : CertTree := (.branch false t69929 [(2,t69930),(3,t69931),(5,t69932),(7,t69933)])
theorem t38132_ok : checkTreeNode 11 72 8 [5,6,0,0,1,0,2,0,3,4] [] [] t38132 = true := by
  dsimp only [t38132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69929_ok,t69930_ok,t69931_ok,t69932_ok,t69933_ok]
  decide +kernel
def t38131 : CertTree := (.conflictDup 0 2 7 9)
theorem t38131_ok : checkTreeNode 11 72 8 [6,4,0,0,1,0,2,7,3,5] [] [] t38131 = true := by
  decide +kernel
def t38130 : CertTree := (.conflictDup 4 6 8 10)
theorem t38130_ok : checkTreeNode 11 72 8 [6,4,0,0,1,7,2,0,3,5] [] [] t38130 = true := by
  decide +kernel
def t38129 : CertTree := (.conflictDup 3 5 8 10)
theorem t38129_ok : checkTreeNode 11 72 8 [6,4,0,7,1,0,2,0,3,5] [] [] t38129 = true := by
  decide +kernel
def t38128 : CertTree := (.advance 8 10 t69928)
theorem t38128_ok : checkTreeNode 11 72 8 [6,4,7,0,1,0,2,0,3,5] [] [] t38128 = true := by
  dsimp only [t38128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69928_ok]
  decide +kernel
def t38127 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t38127_ok : checkTreeNode 11 72 8 [6,4,0,0,1,0,2,0,3,5] [7] [] t38127 = true := by
  decide +kernel
def t38126 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38126_ok : checkTreeNode 11 72 8 [4,0,6,0,1,0,2,7,3,5] [] [] t38126 = true := by
  decide +kernel
def t38125 : CertTree := (.conflictDup 4 6 8 10)
theorem t38125_ok : checkTreeNode 11 72 8 [4,0,6,0,1,7,2,0,3,5] [] [] t38125 = true := by
  decide +kernel
def t38124 : CertTree := (.conflictDup 3 5 8 10)
theorem t38124_ok : checkTreeNode 11 72 8 [4,0,6,7,1,0,2,0,3,5] [] [] t38124 = true := by
  decide +kernel
def t38123 : CertTree := (.advance 8 10 t69927)
theorem t38123_ok : checkTreeNode 11 72 8 [4,7,6,0,1,0,2,0,3,5] [] [] t38123 = true := by
  dsimp only [t38123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69927_ok]
  decide +kernel
def t38122 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38122_ok : checkTreeNode 11 72 8 [4,0,6,0,1,0,2,0,3,5] [7] [] t38122 = true := by
  decide +kernel
def t38121 : CertTree := (.conflictDup 0 2 7 9)
theorem t38121_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,2,7,3,5] [] [] t38121 = true := by
  decide +kernel
def t38120 : CertTree := (.conflictDup 4 6 8 10)
theorem t38120_ok : checkTreeNode 11 72 8 [4,6,0,0,1,7,2,0,3,5] [] [] t38120 = true := by
  decide +kernel
def t38119 : CertTree := (.conflictDup 3 5 8 10)
theorem t38119_ok : checkTreeNode 11 72 8 [4,6,0,7,1,0,2,0,3,5] [] [] t38119 = true := by
  decide +kernel
def t38118 : CertTree := (.advance 8 10 t69926)
theorem t38118_ok : checkTreeNode 11 72 8 [4,6,7,0,1,0,2,0,3,5] [] [] t38118 = true := by
  dsimp only [t38118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69926_ok]
  decide +kernel
def t38117 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t38117_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,2,0,3,5] [7] [] t38117 = true := by
  decide +kernel
def t18276 : CertTree := (.conflictDup 0 2 7 9)
theorem t18276_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,0,2,6,4] [] [] t18276 = true := by
  decide +kernel
def t18275 : CertTree := (.conflictDup 0 2 6 8)
theorem t18275_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,6,2,0,4] [] [] t18275 = true := by
  decide +kernel
def t18274 : CertTree := (.advance 4 6 t38276)
theorem t18274_ok : checkTreeNode 11 72 7 [5,3,0,0,1,6,0,2,0,4] [] [] t18274 = true := by
  dsimp only [t18274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38276_ok]
  decide +kernel
def t18273 : CertTree := (.advance 3 5 t38275)
theorem t18273_ok : checkTreeNode 11 72 7 [5,3,0,6,1,0,0,2,0,4] [] [] t18273 = true := by
  dsimp only [t18273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38275_ok]
  decide +kernel
def t18272 : CertTree := (.branch false t38270 [(3,t38271),(5,t38272),(6,t38273),(8,t38274)])
theorem t18272_ok : checkTreeNode 11 72 7 [5,3,6,0,1,0,0,2,0,4] [] [] t18272 = true := by
  dsimp only [t18272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38270_ok,t38271_ok,t38272_ok,t38273_ok,t38274_ok]
  decide +kernel
def t18271 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t18271_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,0,2,0,4] [6] [] t18271 = true := by
  decide +kernel
def t18270 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t18270_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,0,2,6,5] [] [] t18270 = true := by
  decide +kernel
def t18269 : CertTree := (.dual 9999 [(1304,p 0xa94940a49c890628d2c518818c2),(435,p 0x54a4a04a4e34631458e18c4)] [])
theorem t18269_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,6,2,0,5] [] [] t18269 = true := by
  decide +kernel
def t18268 : CertTree := (.conflictDup 0 2 4 6)
theorem t18268_ok : checkTreeNode 11 72 7 [4,3,0,0,1,6,0,2,0,5] [] [] t18268 = true := by
  decide +kernel
def t18267 : CertTree := (.conflictDup 0 2 3 5)
theorem t18267_ok : checkTreeNode 11 72 7 [4,3,0,6,1,0,0,2,0,5] [] [] t18267 = true := by
  decide +kernel
def t18266 : CertTree := (.advance 0 2 t38269)
theorem t18266_ok : checkTreeNode 11 72 7 [4,3,6,0,1,0,0,2,0,5] [] [] t18266 = true := by
  dsimp only [t18266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38269_ok]
  decide +kernel
def t18265 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t18265_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,0,2,0,5] [6] [] t18265 = true := by
  decide +kernel
def t18141 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t18141_ok : checkTreeNode 11 72 7 [0,5,0,0,1,0,2,6,3,4] [] [] t18141 = true := by
  decide +kernel
def t18140 : CertTree := (.conflictDup 4 6 8 10)
theorem t18140_ok : checkTreeNode 11 72 7 [0,5,0,0,1,6,2,0,3,4] [] [] t18140 = true := by
  decide +kernel
def t18139 : CertTree := (.conflictDup 3 5 8 10)
theorem t18139_ok : checkTreeNode 11 72 7 [0,5,0,6,1,0,2,0,3,4] [] [] t18139 = true := by
  decide +kernel
def t18138 : CertTree := (.dual 10004 [(556,p 0x54a41ca94628f18830c410b),(555,p 0x54a41c78e628b14830a4107),(5556,p 0x3)] [])
theorem t18138_ok : checkTreeNode 11 72 7 [0,5,6,0,1,0,2,0,3,4] [] [] t18138 = true := by
  decide +kernel
def t18137 : CertTree := (.advance 8 10 t38134)
theorem t18137_ok : checkTreeNode 11 72 7 [6,5,0,0,1,0,2,0,3,4] [] [] t18137 = true := by
  dsimp only [t18137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38134_ok]
  decide +kernel
def t18136 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t18136_ok : checkTreeNode 11 72 7 [0,5,0,0,1,0,2,0,3,4] [6] [] t18136 = true := by
  decide +kernel
def t18135 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t18135_ok : checkTreeNode 11 72 7 [5,0,0,0,1,0,2,6,3,4] [] [] t18135 = true := by
  decide +kernel
def t18134 : CertTree := (.conflictDup 4 6 8 10)
theorem t18134_ok : checkTreeNode 11 72 7 [5,0,0,0,1,6,2,0,3,4] [] [] t18134 = true := by
  decide +kernel
def t18133 : CertTree := (.conflictDup 3 5 8 10)
theorem t18133_ok : checkTreeNode 11 72 7 [5,0,0,6,1,0,2,0,3,4] [] [] t18133 = true := by
  decide +kernel
def t18132 : CertTree := (.advance 8 10 t38133)
theorem t18132_ok : checkTreeNode 11 72 7 [5,0,6,0,1,0,2,0,3,4] [] [] t18132 = true := by
  dsimp only [t18132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38133_ok]
  decide +kernel
def t18131 : CertTree := (.advance 8 10 t38132)
theorem t18131_ok : checkTreeNode 11 72 7 [5,6,0,0,1,0,2,0,3,4] [] [] t18131 = true := by
  dsimp only [t18131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38132_ok]
  decide +kernel
def t18130 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t18130_ok : checkTreeNode 11 72 7 [5,0,0,0,1,0,2,0,3,4] [6] [] t18130 = true := by
  decide +kernel
def t18129 : CertTree := (.conflictDup 6 8 8 10)
theorem t18129_ok : checkTreeNode 11 72 7 [0,4,0,0,1,0,2,6,3,5] [] [] t18129 = true := by
  decide +kernel
def t18128 : CertTree := (.conflictDup 5 7 8 10)
theorem t18128_ok : checkTreeNode 11 72 7 [0,4,0,0,1,6,2,0,3,5] [] [] t18128 = true := by
  decide +kernel
def t18127 : CertTree := (.dual 10 [(1,p 0x54a41c890628831068a310b),(1,p 0x108403)] [])
theorem t18127_ok : checkTreeNode 11 72 7 [0,4,0,6,1,0,2,0,3,5] [] [] t18127 = true := by
  decide +kernel
def t18126 : CertTree := (.dual 10004 [(385,p 0x54a41ca94628f1c830e410b),(384,p 0x54a41c890628b14830a4107),(385,p 0x54a41c78e628b14830a4107)] [])
theorem t18126_ok : checkTreeNode 11 72 7 [0,4,6,0,1,0,2,0,3,5] [] [] t18126 = true := by
  decide +kernel
def t18125 : CertTree := (.branch false t38127 [(2,t38128),(3,t38129),(5,t38130),(7,t38131)])
theorem t18125_ok : checkTreeNode 11 72 7 [6,4,0,0,1,0,2,0,3,5] [] [] t18125 = true := by
  dsimp only [t18125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38127_ok,t38128_ok,t38129_ok,t38130_ok,t38131_ok]
  decide +kernel
def t18124 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t18124_ok : checkTreeNode 11 72 7 [0,4,0,0,1,0,2,0,3,5] [6] [] t18124 = true := by
  decide +kernel
def t18123 : CertTree := (.conflictDup 0 2 8 10)
theorem t18123_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,2,0,3,6] [] [] t18123 = true := by
  decide +kernel
def t18122 : CertTree := (.conflictDup 0 2 7 9)
theorem t18122_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,2,6,3,0] [] [] t18122 = true := by
  decide +kernel
def t18121 : CertTree := (.conflictDup 0 2 4 7)
theorem t18121_ok : checkTreeNode 11 72 7 [5,4,0,0,1,6,2,0,3,0] [] [] t18121 = true := by
  decide +kernel
def t18120 : CertTree := (.dual 9999 [(833,p 0x1529492a520e44831439882c518828c2),(278,p 0x1529492a4a0e3c731439882c518828c2),(833,p 0x2a529225081a318a),(278,p 0xa5284210),(3889,p 0x5294)] [])
theorem t18120_ok : checkTreeNode 11 72 7 [5,4,0,6,1,0,2,0,3,0] [] [] t18120 = true := by
  decide +kernel
def t18119 : CertTree := (.dual 4 [(1,p 0x54a524992838f1cc5162906)] [])
theorem t18119_ok : checkTreeNode 11 72 7 [5,4,6,0,1,0,2,0,3,0] [] [] t18119 = true := by
  decide +kernel
def t18118 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t18118_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,2,0,3,0] [6] [] t18118 = true := by
  decide +kernel
def t18117 : CertTree := (.conflictDup 6 8 8 10)
theorem t18117_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,2,6,3,5] [] [] t18117 = true := by
  decide +kernel
def t18116 : CertTree := (.conflictDup 5 7 8 10)
theorem t18116_ok : checkTreeNode 11 72 7 [4,0,0,0,1,6,2,0,3,5] [] [] t18116 = true := by
  decide +kernel
def t18115 : CertTree := (.dual 9999 [(833,p 0x54a41c99262873105962882),(278,p 0x54a41c78e62873105962882)] [])
theorem t18115_ok : checkTreeNode 11 72 7 [4,0,0,6,1,0,2,0,3,5] [] [] t18115 = true := by
  decide +kernel
def t18114 : CertTree := (.branch false t38122 [(1,t38123),(3,t38124),(5,t38125),(7,t38126)])
theorem t18114_ok : checkTreeNode 11 72 7 [4,0,6,0,1,0,2,0,3,5] [] [] t18114 = true := by
  dsimp only [t18114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38122_ok,t38123_ok,t38124_ok,t38125_ok,t38126_ok]
  decide +kernel
def t18113 : CertTree := (.branch false t38117 [(2,t38118),(3,t38119),(5,t38120),(7,t38121)])
theorem t18113_ok : checkTreeNode 11 72 7 [4,6,0,0,1,0,2,0,3,5] [] [] t18113 = true := by
  dsimp only [t18113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38117_ok,t38118_ok,t38119_ok,t38120_ok,t38121_ok]
  decide +kernel
def t18112 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t18112_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,2,0,3,5] [6] [] t18112 = true := by
  decide +kernel
def t18111 : CertTree := (.conflictDup 0 2 8 10)
theorem t18111_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,2,0,3,6] [] [] t18111 = true := by
  decide +kernel
def t18110 : CertTree := (.conflictDup 0 2 7 9)
theorem t18110_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,2,6,3,0] [] [] t18110 = true := by
  decide +kernel
def t18109 : CertTree := (.conflictDup 0 2 4 7)
theorem t18109_ok : checkTreeNode 11 72 7 [4,5,0,0,1,6,2,0,3,0] [] [] t18109 = true := by
  decide +kernel
def t18108 : CertTree := (.dual 9999 [(833,p 0x1529492a520e44831439882c518828c2),(278,p 0x1529492a4a0e3c731439882c518828c2),(833,p 0x2a529225081a318a),(278,p 0xa5284210),(3889,p 0x5294)] [])
theorem t18108_ok : checkTreeNode 11 72 7 [4,5,0,6,1,0,2,0,3,0] [] [] t18108 = true := by
  decide +kernel
def t18107 : CertTree := (.dual 4 [(1,p 0x54a524992838f1cc5162906)] [])
theorem t18107_ok : checkTreeNode 11 72 7 [4,5,6,0,1,0,2,0,3,0] [] [] t18107 = true := by
  decide +kernel
def t18106 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t18106_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,2,0,3,0] [6] [] t18106 = true := by
  decide +kernel
def t6608 : CertTree := (.dual 10000 [(714,p 0x54f1cc5163863105),(715,p 0x4cd18c5163863105),(2857,p 0x3cd18c5163863105),(714,p 0x1ce7163863105)] [])
theorem t6608_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,0,2,5,4] [] [] t6608 = true := by
  decide +kernel
def t6607 : CertTree := (.dual 10002 [(1333,p 0x15292814939120c51a58a3107),(334,p 0x15292814938d18c5163863105)] [])
theorem t6607_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,5,2,0,4] [] [] t6607 = true := by
  decide +kernel
def t6606 : CertTree := (.dual 9999 [(429,p 0x1529282a51cc28e52268c310d),(285,p 0x1529282a51cc28e51e68c310b),(286,p 0x2a52501ce7163863105),(571,p 0x5494a03863105),(4286,p 0x3)] [])
theorem t6606_ok : checkTreeNode 11 72 6 [0,3,0,0,1,5,0,2,0,4] [] [] t6606 = true := by
  decide +kernel
def t6605 : CertTree := (.dual 10000 [(909,p 0x1529282a890628731058a310b),(909,p 0x1529282268c62863103863105),(909,p 0x129483),(2728,p 0x3)] [])
theorem t6605_ok : checkTreeNode 11 72 6 [0,3,0,5,1,0,0,2,0,4] [] [] t6605 = true := by
  decide +kernel
def t6604 : CertTree := (.dual 10 [(1,p 0x1529282a890628d18830a410b),(1,p 0x1529282268c6287),(2,p 0x3)] [])
theorem t6604_ok : checkTreeNode 11 72 6 [0,3,5,0,1,0,0,2,0,4] [] [] t6604 = true := by
  decide +kernel
def t6603 : CertTree := (.branch false t18271 [(2,t18272),(3,t18273),(5,t18274),(6,t18275),(8,t18276)])
theorem t6603_ok : checkTreeNode 11 72 6 [5,3,0,0,1,0,0,2,0,4] [] [] t6603 = true := by
  dsimp only [t6603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18271_ok,t18272_ok,t18273_ok,t18274_ok,t18275_ok,t18276_ok]
  decide +kernel
def t6602 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e68a310b),(2,p 0x2a52505511cc51a5883109),(2,p 0x2a52503cf18c5163863107),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t6602_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,0,2,0,4] [5] [] t6602 = true := by
  decide +kernel
def t6601 : CertTree := (.branch false t18265 [(2,t18266),(3,t18267),(5,t18268),(6,t18269),(8,t18270)])
theorem t6601_ok : checkTreeNode 11 72 6 [4,3,0,0,1,0,0,2,0,5] [] [] t6601 = true := by
  dsimp only [t6601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18265_ok,t18266_ok,t18267_ok,t18268_ok,t18269_ok,t18270_ok]
  decide +kernel
def t6600 : CertTree := (.conflictDup 0 2 7 9)
theorem t6600_ok : checkTreeNode 11 72 6 [4,3,0,0,1,0,0,2,5,0] [] [] t6600 = true := by
  decide +kernel
def t6599 : CertTree := (.conflictDup 0 2 6 8)
theorem t6599_ok : checkTreeNode 11 72 6 [4,3,0,0,1,0,5,2,0,0] [] [] t6599 = true := by
  decide +kernel
def t6598 : CertTree := (.dual 9997 [(714,p 0x2aa94941528e614729134618830c2),(1429,p 0x5494a418c6)] [])
theorem t6598_ok : checkTreeNode 11 72 6 [4,3,0,0,1,5,0,2,0,0] [] [] t6598 = true := by
  decide +kernel
def t6597 : CertTree := (.dual 9998 [(816,p 0x2aa9494154c8314418834518828c2),(102,p 0x2aa94941544731439882c518828c2),(102,p 0x2aa94941134631431882c518828c2),(3266,p 0x2a4a52)] [])
theorem t6597_ok : checkTreeNode 11 72 6 [4,3,0,5,1,0,0,2,0,0] [] [] t6597 = true := by
  decide +kernel
def t6596 : CertTree := (.dual 10000 [(833,p 0x2aa94941544831468c41852082902),(834,p 0x2aa9494113463142908),(833,p 0x154c94a089a318a)] [])
theorem t6596_ok : checkTreeNode 11 72 6 [4,3,5,0,1,0,0,2,0,0] [] [] t6596 = true := by
  decide +kernel
def t6595 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t6595_ok : checkTreeNode 11 72 6 [4,3,0,0,1,0,0,2,0,0] [5] [] t6595 = true := by
  decide +kernel
def t6538 : CertTree := (.conflictDup 6 8 8 10)
theorem t6538_ok : checkTreeNode 11 72 6 [0,0,0,0,1,0,2,5,3,4] [] [] t6538 = true := by
  decide +kernel
def t6537 : CertTree := (.conflictDup 5 7 8 10)
theorem t6537_ok : checkTreeNode 11 72 6 [0,0,0,0,1,5,2,0,3,4] [] [] t6537 = true := by
  decide +kernel
def t6536 : CertTree := (.dual 9999 [(667,p 0xa9483931cc50e620b2c9),(666,p 0xa9483911cc50e620b249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t6536_ok : checkTreeNode 11 72 6 [0,0,0,5,1,0,2,0,3,4] [] [] t6536 = true := by
  decide +kernel
def t6535 : CertTree := (.dual 10004 [(556,p 0xa94839528c51e39062cb),(555,p 0xa94838f1cc51629062c7),(2222,p 0x143)] [])
theorem t6535_ok : checkTreeNode 11 72 6 [0,0,5,0,1,0,2,0,3,4] [] [] t6535 = true := by
  decide +kernel
def t6534 : CertTree := (.branch false t18136 [(0,t18137),(2,t18138),(3,t18139),(5,t18140),(7,t18141)])
theorem t6534_ok : checkTreeNode 11 72 6 [0,5,0,0,1,0,2,0,3,4] [] [] t6534 = true := by
  dsimp only [t6534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18136_ok,t18137_ok,t18138_ok,t18139_ok,t18140_ok,t18141_ok]
  decide +kernel
def t6533 : CertTree := (.branch false t18130 [(1,t18131),(2,t18132),(3,t18133),(5,t18134),(7,t18135)])
theorem t6533_ok : checkTreeNode 11 72 6 [5,0,0,0,1,0,2,0,3,4] [] [] t6533 = true := by
  dsimp only [t6533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18130_ok,t18131_ok,t18132_ok,t18133_ok,t18134_ok,t18135_ok]
  decide +kernel
def t6532 : CertTree := (.dual 30 [(1,p 0x1529072a418a3cd2cb),(2,p 0x15290722398a34b249),(2,p 0x29081e318a2c71c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t6532_ok : checkTreeNode 11 72 6 [0,0,0,0,1,0,2,0,3,4] [5] [] t6532 = true := by
  decide +kernel
def t6531 : CertTree := (.branch false t18124 [(0,t18125),(2,t18126),(3,t18127),(5,t18128),(7,t18129)])
theorem t6531_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,2,0,3,5] [] [] t6531 = true := by
  dsimp only [t6531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18124_ok,t18125_ok,t18126_ok,t18127_ok,t18128_ok,t18129_ok]
  decide +kernel
def t6530 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39520c51e68a310b),(2,p 0x2a5292294814a3911cc51a5883109),(2,p 0x15294914a40f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t6530_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,2,5,3,0] [] [] t6530 = true := by
  decide +kernel
def t6529 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c21051e68a310b),(2,p 0x1529492a520e21061a5883109),(2,p 0x2a52922908163863107),(1,p 0x152949084205),(9,p 0x14a503)] [])
theorem t6529_ok : checkTreeNode 11 72 6 [0,4,0,0,1,5,2,0,3,0] [] [] t6529 = true := by
  decide +kernel
def t6528 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c98e628731058a3109),(666,p 0x2a529254a41c88e62873105883109),(4667,p 0x14a503)] [])
theorem t6528_ok : checkTreeNode 11 72 6 [0,4,0,5,1,0,2,0,3,0] [] [] t6528 = true := by
  decide +kernel
def t6527 : CertTree := (.dual 10002 [(156,p 0x2a529254a41ca92628f18830a410b),(469,p 0x2a529254a41ca90628f18830a410b),(156,p 0x2a529254a41c990628d14830a4109),(157,p 0x2a529254a41c88e628d1483084109),(156,p 0x2a529254a41c88e628b1483084107),(5000,p 0x14a503)] [])
theorem t6527_ok : checkTreeNode 11 72 6 [0,4,5,0,1,0,2,0,3,0] [] [] t6527 = true := by
  decide +kernel
def t6526 : CertTree := (.branch false t18118 [(2,t18119),(3,t18120),(5,t18121),(7,t18122),(9,t18123)])
theorem t6526_ok : checkTreeNode 11 72 6 [5,4,0,0,1,0,2,0,3,0] [] [] t6526 = true := by
  dsimp only [t6526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18118_ok,t18119_ok,t18120_ok,t18121_ok,t18122_ok,t18123_ok]
  decide +kernel
def t6525 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e68a310b),(2,p 0x54a524a9483911cc51a5883109),(2,p 0x15294914840f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t6525_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,2,0,3,0] [5] [] t6525 = true := by
  decide +kernel
def t6524 : CertTree := (.branch false t18112 [(1,t18113),(2,t18114),(3,t18115),(5,t18116),(7,t18117)])
theorem t6524_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,2,0,3,5] [] [] t6524 = true := by
  dsimp only [t6524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18112_ok,t18113_ok,t18114_ok,t18115_ok,t18116_ok,t18117_ok]
  decide +kernel
def t6523 : CertTree := (.dual 10001 [(259,p 0x2a5292294814a39120c51a5922082),(689,p 0x2a5292294814a39120c51a58e1882),(259,p 0x2a5292294814a3911cc51a58e1882),(603,p 0x15294914a40f18c51638e1882),(1121,p 0x2a529229481638a1082)] [])
theorem t6523_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,2,5,3,0] [] [] t6523 = true := by
  decide +kernel
def t6522 : CertTree := (.dual 10003 [(448,p 0x2a529254a41c520c29051e79e3882),(385,p 0x2a529254a41c520c29051e58e1882),(525,p 0x1529491238e1082),(154,p 0x54a52438e1082),(525,p 0x1529490a1082),(2593,p 0x5294)] [])
theorem t6522_ok : checkTreeNode 11 72 6 [4,0,0,0,1,5,2,0,3,0] [] [] t6522 = true := by
  decide +kernel
def t6521 : CertTree := (.dual 10000 [(1111,p 0x2a529254a41c99062873105962882),(5556,p 0x5294)] [])
theorem t6521_ok : checkTreeNode 11 72 6 [4,0,0,5,1,0,2,0,3,0] [] [] t6521 = true := by
  decide +kernel
def t6520 : CertTree := (.dual 20 [(1,p 0x2a529254a41c992628f1c83162882),(2,p 0x2a529254941c78e628b14830e1882),(4,p 0xa5281084)] [])
theorem t6520_ok : checkTreeNode 11 72 6 [4,0,5,0,1,0,2,0,3,0] [] [] t6520 = true := by
  decide +kernel
def t6519 : CertTree := (.branch false t18106 [(2,t18107),(3,t18108),(5,t18109),(7,t18110),(9,t18111)])
theorem t6519_ok : checkTreeNode 11 72 6 [4,5,0,0,1,0,2,0,3,0] [] [] t6519 = true := by
  dsimp only [t6519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18106_ok,t18107_ok,t18108_ok,t18109_ok,t18110_ok,t18111_ok]
  decide +kernel
def t6518 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e6962882),(2,p 0x54a524a9483911cc51a5922082),(2,p 0x15294914840f18c51638e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t6518_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,2,0,3,0] [5] [] t6518 = true := by
  decide +kernel
def t1868 : CertTree := (.branch false t6602 [(0,t6603),(2,t6604),(3,t6605),(5,t6606),(6,t6607),(8,t6608)])
theorem t1868_ok : checkTreeNode 11 72 5 [0,3,0,0,1,0,0,2,0,4] [] [] t1868 = true := by
  dsimp only [t1868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6602_ok,t6603_ok,t6604_ok,t6605_ok,t6606_ok,t6607_ok,t6608_ok]
  decide +kernel
def t1867 : CertTree := (.dual 10004 [(302,p 0x54a524529055528c52268c310b),(34,p 0x54a524529055324c51a58a310b),(1812,p 0x54a52452904cd18c5163863107),(469,p 0x15294914a40d18c5163863105),(604,p 0x2a529218c60a4205)] [])
theorem t1867_ok : checkTreeNode 11 72 5 [0,3,0,0,1,0,0,2,4,0] [] [] t1867 = true := by
  decide +kernel
def t1866 : CertTree := (.dual 10002 [(333,p 0x555292814939120c51a5883109),(1000,p 0x55529281493911cc51a5883109),(334,p 0x55529281493911cc5163863105),(3333,p 0x14a503)] [])
theorem t1866_ok : checkTreeNode 11 72 5 [0,3,0,0,1,0,4,2,0,0] [] [] t1866 = true := by
  decide +kernel
def t1865 : CertTree := (.dual 9999 [(714,p 0x55529282a51cc28e52268c310d),(715,p 0x154c94a03863105),(1428,p 0xa929485),(1429,p 0x14a503)] [])
theorem t1865_ok : checkTreeNode 11 72 5 [0,3,0,0,1,4,0,2,0,0] [] [] t1865 = true := by
  decide +kernel
def t1864 : CertTree := (.dual 10003 [(667,p 0x55529282a990628831068c310b),(666,p 0x55529282268c62863104883105),(1334,p 0x55325280e7385),(2666,p 0x14a503)] [])
theorem t1864_ok : checkTreeNode 11 72 5 [0,3,0,4,1,0,0,2,0,0] [] [] t1864 = true := by
  decide +kernel
def t1863 : CertTree := (.dual 10001 [(667,p 0x55529282a890628d18830c410b),(333,p 0x55529282a890628b14830a4107),(111,p 0x55529282268c628b14830a4107),(889,p 0x55529282268c6287),(2667,p 0x14a503)] [])
theorem t1863_ok : checkTreeNode 11 72 5 [0,3,4,0,1,0,0,2,0,0] [] [] t1863 = true := by
  decide +kernel
def t1862 : CertTree := (.branch false t6595 [(2,t6596),(3,t6597),(5,t6598),(6,t6599),(8,t6600),(9,t6601)])
theorem t1862_ok : checkTreeNode 11 72 5 [4,3,0,0,1,0,0,2,0,0] [] [] t1862 = true := by
  dsimp only [t1862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6595_ok,t6596_ok,t6597_ok,t6598_ok,t6599_ok,t6600_ok,t6601_ok]
  decide +kernel
def t1861 : CertTree := (.dual 30 [(1,p 0xaaa525055520c51e68a310b),(2,p 0xaaa52505511cc51a5883109),(2,p 0xaaa52503cf18c5163863107),(1,p 0xa94948f18c6084205),(9,p 0x14a503)] [])
theorem t1861_ok : checkTreeNode 11 72 5 [0,3,0,0,1,0,0,2,0,0] [4] [] t1861 = true := by
  decide +kernel
def t1844 : CertTree := (.branch false t6532 [(0,t6533),(1,t6534),(2,t6535),(3,t6536),(5,t6537),(7,t6538)])
theorem t1844_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,2,0,3,4] [] [] t1844 = true := by
  dsimp only [t1844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6532_ok,t6533_ok,t6534_ok,t6535_ok,t6536_ok,t6537_ok,t6538_ok]
  decide +kernel
def t1843 : CertTree := (.dual 30 [(1,p 0x54a524529029472a418a3cd2cb),(2,p 0x54a5245290294722398a34b249),(2,p 0x2a529229481e318a2c71c7),(1,p 0xa94a4863182108145),(9,p 0x14a503)] [])
theorem t1843_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,2,4,3,0] [] [] t1843 = true := by
  decide +kernel
def t1842 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a3cd2cb),(2,p 0x2a529254a41c420c34b249),(2,p 0x54a52452102c71c7),(1,p 0x54a5242108145),(9,p 0x14a503)] [])
theorem t1842_ok : checkTreeNode 11 72 5 [0,0,0,0,1,4,2,0,3,0] [] [] t1842 = true := by
  decide +kernel
def t1841 : CertTree := (.dual 9999 [(667,p 0x54a524a9483931cc50e620b2c9),(666,p 0x54a524a9483911cc50e620b249),(1334,p 0x5294143),(3333,p 0x14a503)] [])
theorem t1841_ok : checkTreeNode 11 72 5 [0,0,0,4,1,0,2,0,3,0] [] [] t1841 = true := by
  decide +kernel
def t1840 : CertTree := (.dual 9998 [(588,p 0x54a524a94839524c51e39062cb),(588,p 0x54a524a94838f1cc5162906247),(1177,p 0x52941c3),(3529,p 0x14a503)] [])
theorem t1840_ok : checkTreeNode 11 72 5 [0,0,4,0,1,0,2,0,3,0] [] [] t1840 = true := by
  decide +kernel
def t1839 : CertTree := (.branch false t6525 [(0,t6526),(2,t6527),(3,t6528),(5,t6529),(7,t6530),(9,t6531)])
theorem t1839_ok : checkTreeNode 11 72 5 [0,4,0,0,1,0,2,0,3,0] [] [] t1839 = true := by
  dsimp only [t1839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6525_ok,t6526_ok,t6527_ok,t6528_ok,t6529_ok,t6530_ok,t6531_ok]
  decide +kernel
def t1838 : CertTree := (.branch false t6518 [(1,t6519),(2,t6520),(3,t6521),(5,t6522),(7,t6523),(9,t6524)])
theorem t1838_ok : checkTreeNode 11 72 5 [4,0,0,0,1,0,2,0,3,0] [] [] t1838 = true := by
  dsimp only [t1838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6518_ok,t6519_ok,t6520_ok,t6521_ok,t6522_ok,t6523_ok,t6524_ok]
  decide +kernel
def t1837 : CertTree := (.dual 30 [(1,p 0xa94a49529072a418a3cd2cb),(2,p 0xa94a495290722398a34b249),(2,p 0x2a529229081e318a2c71c7),(1,p 0xa94a4863182108145),(9,p 0x14a503)] [])
theorem t1837_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,2,0,3,0] [4] [] t1837 = true := by
  decide +kernel
def t358 : CertTree := (.branch false t1861 [(0,t1862),(2,t1863),(3,t1864),(5,t1865),(6,t1866),(8,t1867),(9,t1868)])
theorem t358_ok : checkTreeNode 11 72 4 [0,3,0,0,1,0,0,2,0,0] [] [] t358 = true := by
  dsimp only [t358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1861_ok,t1862_ok,t1863_ok,t1864_ok,t1865_ok,t1866_ok,t1867_ok,t1868_ok]
  decide +kernel
def t356 : CertTree := (.dual 30 [(1,p 0x1554a4a0aaa418a3cd2cb),(2,p 0x1554a4a0aa2398a34b249),(2,p 0x1554a4a079e318a2c71c7),(1,p 0x2a52523c63182108145),(9,p 0x14a503)] [])
theorem t356_ok : checkTreeNode 11 72 4 [0,0,0,0,1,0,0,2,0,0] [3] [] t356 = true := by
  decide +kernel
def t354 : CertTree := (.branch false t1837 [(0,t1838),(1,t1839),(2,t1840),(3,t1841),(5,t1842),(7,t1843),(9,t1844)])
theorem t354_ok : checkTreeNode 11 72 4 [0,0,0,0,1,0,2,0,3,0] [] [] t354 = true := by
  dsimp only [t354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1837_ok,t1838_ok,t1839_ok,t1840_ok,t1841_ok,t1842_ok,t1843_ok,t1844_ok]
  decide +kernel
end Pure11L72
