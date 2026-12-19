import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t121164 : CertTree := (.conflictDup 4 7 7 11)
theorem t121164_ok : checkTreeNode 12 85 12 [1,0,2,0,10,7,6,11,4,5,3] [] [] t121164 = true := by
  decide +kernel
def t121163 : CertTree := (.conflictDup 2 4 5 7)
theorem t121163_ok : checkTreeNode 12 85 12 [1,0,2,11,10,7,6,0,4,5,3] [] [] t121163 = true := by
  decide +kernel
def t121162 : CertTree := (.conflictDup 0 2 8 11)
theorem t121162_ok : checkTreeNode 12 85 12 [1,11,2,0,10,7,6,0,4,5,3] [] [] t121162 = true := by
  decide +kernel
def t121161 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t121161_ok : checkTreeNode 12 85 12 [1,0,2,0,10,7,6,0,4,5,3] [11] [] t121161 = true := by
  decide +kernel
def t121160 : CertTree := (.conflictDup 4 7 7 11)
theorem t121160_ok : checkTreeNode 12 85 12 [1,0,2,0,10,6,7,11,4,5,3] [] [] t121160 = true := by
  decide +kernel
def t121159 : CertTree := (.conflictDup 2 4 5 7)
theorem t121159_ok : checkTreeNode 12 85 12 [1,0,2,11,10,6,7,0,4,5,3] [] [] t121159 = true := by
  decide +kernel
def t121158 : CertTree := (.conflictDup 0 2 8 11)
theorem t121158_ok : checkTreeNode 12 85 12 [1,11,2,0,10,6,7,0,4,5,3] [] [] t121158 = true := by
  decide +kernel
def t121157 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t121157_ok : checkTreeNode 12 85 12 [1,0,2,0,10,6,7,0,4,5,3] [11] [] t121157 = true := by
  decide +kernel
def t83911 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t83911_ok : checkTreeNode 12 85 11 [1,0,2,0,0,7,6,10,4,5,3] [] [] t83911 = true := by
  decide +kernel
def t83910 : CertTree := (.branch false t121161 [(1,t121162),(3,t121163),(7,t121164)])
theorem t83910_ok : checkTreeNode 12 85 11 [1,0,2,0,10,7,6,0,4,5,3] [] [] t83910 = true := by
  dsimp only [t83910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121161_ok,t121162_ok,t121163_ok,t121164_ok]
  decide +kernel
def t83909 : CertTree := (.conflictDup 2 4 8 11)
theorem t83909_ok : checkTreeNode 12 85 11 [1,0,2,10,0,7,6,0,4,5,3] [] [] t83909 = true := by
  decide +kernel
def t83908 : CertTree := (.conflictDup 1 3 8 11)
theorem t83908_ok : checkTreeNode 12 85 11 [1,10,2,0,0,7,6,0,4,5,3] [] [] t83908 = true := by
  decide +kernel
def t83907 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t83907_ok : checkTreeNode 12 85 11 [1,0,2,0,0,7,6,0,4,5,3] [10] [] t83907 = true := by
  decide +kernel
def t83906 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t83906_ok : checkTreeNode 12 85 11 [1,0,2,0,0,6,7,10,4,5,3] [] [] t83906 = true := by
  decide +kernel
def t83905 : CertTree := (.branch false t121157 [(1,t121158),(3,t121159),(7,t121160)])
theorem t83905_ok : checkTreeNode 12 85 11 [1,0,2,0,10,6,7,0,4,5,3] [] [] t83905 = true := by
  dsimp only [t83905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121157_ok,t121158_ok,t121159_ok,t121160_ok]
  decide +kernel
def t83904 : CertTree := (.conflictDup 2 4 8 11)
theorem t83904_ok : checkTreeNode 12 85 11 [1,0,2,10,0,6,7,0,4,5,3] [] [] t83904 = true := by
  decide +kernel
def t83903 : CertTree := (.conflictDup 1 3 8 11)
theorem t83903_ok : checkTreeNode 12 85 11 [1,10,2,0,0,6,7,0,4,5,3] [] [] t83903 = true := by
  decide +kernel
def t83902 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t83902_ok : checkTreeNode 12 85 11 [1,0,2,0,0,6,7,0,4,5,3] [10] [] t83902 = true := by
  decide +kernel
def t47974 : CertTree := (.branch false t83907 [(1,t83908),(3,t83909),(4,t83910),(7,t83911)])
theorem t47974_ok : checkTreeNode 12 85 10 [1,0,2,0,0,7,6,0,4,5,3] [] [] t47974 = true := by
  dsimp only [t47974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83907_ok,t83908_ok,t83909_ok,t83910_ok,t83911_ok]
  decide +kernel
def t47973 : CertTree := (.branch false t83902 [(1,t83903),(3,t83904),(4,t83905),(7,t83906)])
theorem t47973_ok : checkTreeNode 12 85 10 [1,0,2,0,0,6,7,0,4,5,3] [] [] t47973 = true := by
  dsimp only [t47973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83902_ok,t83903_ok,t83904_ok,t83905_ok,t83906_ok]
  decide +kernel
def t24569 : CertTree := (.advance 8 10 t47974)
theorem t24569_ok : checkTreeNode 12 85 9 [1,0,2,0,0,7,6,0,4,5,3] [] [] t24569 = true := by
  dsimp only [t24569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47974_ok]
  decide +kernel
def t24568 : CertTree := (.advance 8 10 t47973)
theorem t24568_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,7,0,4,5,3] [] [] t24568 = true := by
  dsimp only [t24568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47973_ok]
  decide +kernel
def t24567 : CertTree := (.conflictDup 6 8 8 11)
theorem t24567_ok : checkTreeNode 12 85 9 [1,0,2,0,0,7,5,8,4,6,3] [] [] t24567 = true := by
  decide +kernel
def t24566 : CertTree := (.dual 16 [(1,p 0x2e5a0e2d0612828f1c83162882),(2,p 0x10840910830e1882)] [])
theorem t24566_ok : checkTreeNode 12 85 9 [1,0,2,0,8,7,5,0,4,6,3] [] [] t24566 = true := by
  decide +kernel
def t24565 : CertTree := (.conflictDup 2 4 8 10)
theorem t24565_ok : checkTreeNode 12 85 9 [1,0,2,8,0,7,5,0,4,6,3] [] [] t24565 = true := by
  decide +kernel
def t24564 : CertTree := (.conflictDup 0 2 9 11)
theorem t24564_ok : checkTreeNode 12 85 9 [1,8,2,0,0,7,5,0,4,6,3] [] [] t24564 = true := by
  decide +kernel
def t24563 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t24563_ok : checkTreeNode 12 85 9 [1,0,2,0,0,7,5,0,4,6,3] [8] [] t24563 = true := by
  decide +kernel
def t24562 : CertTree := (.conflictDup 4 6 7 9)
theorem t24562_ok : checkTreeNode 12 85 9 [1,0,2,0,7,5,0,8,4,6,3] [] [] t24562 = true := by
  decide +kernel
def t24561 : CertTree := (.conflictDup 5 7 8 11)
theorem t24561_ok : checkTreeNode 12 85 9 [1,0,2,0,7,5,8,0,4,6,3] [] [] t24561 = true := by
  decide +kernel
def t24560 : CertTree := (.conflictDup 2 4 8 10)
theorem t24560_ok : checkTreeNode 12 85 9 [1,0,2,8,7,5,0,0,4,6,3] [] [] t24560 = true := by
  decide +kernel
def t24559 : CertTree := (.conflictDup 0 2 9 11)
theorem t24559_ok : checkTreeNode 12 85 9 [1,8,2,0,7,5,0,0,4,6,3] [] [] t24559 = true := by
  decide +kernel
def t24558 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t24558_ok : checkTreeNode 12 85 9 [1,0,2,0,7,5,0,0,4,6,3] [8] [] t24558 = true := by
  decide +kernel
def t11961 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t11961_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,6,7,4,5,3] [] [] t11961 = true := by
  decide +kernel
def t11960 : CertTree := (.advance 9 11 t24569)
theorem t11960_ok : checkTreeNode 12 85 8 [1,0,2,0,0,7,6,0,4,5,3] [] [] t11960 = true := by
  dsimp only [t11960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24569_ok]
  decide +kernel
def t11959 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t11959_ok : checkTreeNode 12 85 8 [1,0,2,0,7,0,6,0,4,5,3] [] [] t11959 = true := by
  decide +kernel
def t11958 : CertTree := (.conflictDup 2 4 8 10)
theorem t11958_ok : checkTreeNode 12 85 8 [1,0,2,7,0,0,6,0,4,5,3] [] [] t11958 = true := by
  decide +kernel
def t11957 : CertTree := (.conflictDup 0 2 9 11)
theorem t11957_ok : checkTreeNode 12 85 8 [1,7,2,0,0,0,6,0,4,5,3] [] [] t11957 = true := by
  decide +kernel
def t11956 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t11956_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,6,0,4,5,3] [7] [] t11956 = true := by
  decide +kernel
def t11955 : CertTree := (.dual 10000 [(357,p 0x2e59cc4cf1c831a3082),(357,p 0x2649cc3cd1883122082),(1072,p 0x1e39cc34910830e1882)] [])
theorem t11955_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,0,7,4,5,3] [] [] t11955 = true := by
  decide +kernel
def t11954 : CertTree := (.advance 9 11 t24568)
theorem t11954_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,7,0,4,5,3] [] [] t11954 = true := by
  dsimp only [t11954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24568_ok]
  decide +kernel
def t11953 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t11953_ok : checkTreeNode 12 85 8 [1,0,2,0,7,6,0,0,4,5,3] [] [] t11953 = true := by
  decide +kernel
def t11952 : CertTree := (.conflictDup 2 4 8 10)
theorem t11952_ok : checkTreeNode 12 85 8 [1,0,2,7,0,6,0,0,4,5,3] [] [] t11952 = true := by
  decide +kernel
def t11951 : CertTree := (.conflictDup 0 2 9 11)
theorem t11951_ok : checkTreeNode 12 85 8 [1,7,2,0,0,6,0,0,4,5,3] [] [] t11951 = true := by
  decide +kernel
def t11950 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t11950_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,0,0,4,5,3] [7] [] t11950 = true := by
  decide +kernel
def t11949 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t11949_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,5,7,4,6,3] [] [] t11949 = true := by
  decide +kernel
def t11948 : CertTree := (.branch false t24563 [(1,t24564),(3,t24565),(4,t24566),(7,t24567)])
theorem t11948_ok : checkTreeNode 12 85 8 [1,0,2,0,0,7,5,0,4,6,3] [] [] t11948 = true := by
  dsimp only [t11948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24563_ok,t24564_ok,t24565_ok,t24566_ok,t24567_ok]
  decide +kernel
def t11947 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t11947_ok : checkTreeNode 12 85 8 [1,0,2,0,7,0,5,0,4,6,3] [] [] t11947 = true := by
  decide +kernel
def t11946 : CertTree := (.conflictDup 2 4 9 11)
theorem t11946_ok : checkTreeNode 12 85 8 [1,0,2,7,0,0,5,0,4,6,3] [] [] t11946 = true := by
  decide +kernel
def t11945 : CertTree := (.conflictDup 1 3 9 11)
theorem t11945_ok : checkTreeNode 12 85 8 [1,7,2,0,0,0,5,0,4,6,3] [] [] t11945 = true := by
  decide +kernel
def t11944 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t11944_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,5,0,4,6,3] [7] [] t11944 = true := by
  decide +kernel
def t11943 : CertTree := (.conflictDup 5 7 8 10)
theorem t11943_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,5,0,4,7,3] [] [] t11943 = true := by
  decide +kernel
def t11942 : CertTree := (.conflictDup 5 7 7 9)
theorem t11942_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,5,7,4,0,3] [] [] t11942 = true := by
  decide +kernel
def t11941 : CertTree := (.dual 10006 [(556,p 0x172d492e5a0e250612828f1c831a3082),(1111,p 0x5cb524990838910830e1882)] [])
theorem t11941_ok : checkTreeNode 12 85 8 [1,0,2,0,7,6,5,0,4,0,3] [] [] t11941 = true := by
  decide +kernel
def t11940 : CertTree := (.dual 10000 [(333,p 0x172d492e520e25061e39481ca3162882),(1000,p 0x172d492e4a0e21061e314814a3122082),(334,p 0x2e5a9214a50e1882)] [])
theorem t11940_ok : checkTreeNode 12 85 8 [1,0,2,7,0,6,5,0,4,0,3] [] [] t11940 = true := by
  decide +kernel
def t11939 : CertTree := (.dual 10000 [(1389,p 0x172d49264a0e21061e58a41842082102),(278,p 0x2e5a924c841c7922106),(277,p 0x2e5a924c841c6922106),(278,p 0xb96a4884206922106),(1111,p 0x14a508420294a)] [])
theorem t11939_ok : checkTreeNode 12 85 8 [1,7,2,0,0,6,5,0,4,0,3] [] [] t11939 = true := by
  decide +kernel
def t11938 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t11938_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,5,0,4,0,3] [7] [] t11938 = true := by
  decide +kernel
def t11937 : CertTree := (.dual 10000 [(357,p 0x2e59cc4cf1c831a3082),(357,p 0x2649cc3cd1883122082),(1072,p 0x1e39cc34910830e1882)] [])
theorem t11937_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,0,7,4,6,3] [] [] t11937 = true := by
  decide +kernel
def t11936 : CertTree := (.dual 16 [(1,p 0x5cb41c5a0c44f1c83162882),(1,p 0x4a1034910830e1882),(1,p 0x421034910830e1882)] [])
theorem t11936_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,7,0,4,6,3] [] [] t11936 = true := by
  decide +kernel
def t11935 : CertTree := (.branch false t24558 [(1,t24559),(3,t24560),(6,t24561),(7,t24562)])
theorem t11935_ok : checkTreeNode 12 85 8 [1,0,2,0,7,5,0,0,4,6,3] [] [] t11935 = true := by
  dsimp only [t11935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24558_ok,t24559_ok,t24560_ok,t24561_ok,t24562_ok]
  decide +kernel
def t11934 : CertTree := (.conflictDup 2 4 9 11)
theorem t11934_ok : checkTreeNode 12 85 8 [1,0,2,7,0,5,0,0,4,6,3] [] [] t11934 = true := by
  decide +kernel
def t11933 : CertTree := (.conflictDup 1 3 9 11)
theorem t11933_ok : checkTreeNode 12 85 8 [1,7,2,0,0,5,0,0,4,6,3] [] [] t11933 = true := by
  decide +kernel
def t11932 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t11932_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,0,0,4,6,3] [7] [] t11932 = true := by
  decide +kernel
def t11931 : CertTree := (.conflictDup 5 7 8 10)
theorem t11931_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,6,0,4,7,3] [] [] t11931 = true := by
  decide +kernel
def t11930 : CertTree := (.conflictDup 5 7 7 9)
theorem t11930_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,6,7,4,0,3] [] [] t11930 = true := by
  decide +kernel
def t11929 : CertTree := (.dual 10006 [(556,p 0x172d492e5a0e250612828f1c831a3082),(1111,p 0x5cb524990838910830e1882)] [])
theorem t11929_ok : checkTreeNode 12 85 8 [1,0,2,0,7,5,6,0,4,0,3] [] [] t11929 = true := by
  decide +kernel
def t11928 : CertTree := (.dual 10000 [(333,p 0x172d492e520e25061e39481ca3162882),(1000,p 0x172d492e4a0e21061e314814a3122082),(334,p 0x2e5a9214a50e1882)] [])
theorem t11928_ok : checkTreeNode 12 85 8 [1,0,2,7,0,5,6,0,4,0,3] [] [] t11928 = true := by
  decide +kernel
def t11927 : CertTree := (.dual 10000 [(1389,p 0x172d49264a0e21061e58a41842082102),(278,p 0x2e5a924c841c7922106),(277,p 0x2e5a924c841c6922106),(278,p 0xb96a4884206922106),(1111,p 0x14a508420294a)] [])
theorem t11927_ok : checkTreeNode 12 85 8 [1,7,2,0,0,5,6,0,4,0,3] [] [] t11927 = true := by
  decide +kernel
def t11926 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t11926_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,6,0,4,0,3] [7] [] t11926 = true := by
  decide +kernel
def t11925 : CertTree := (.conflictDup 4 6 8 10)
theorem t11925_ok : checkTreeNode 12 85 8 [1,0,2,0,6,5,0,0,4,7,3] [] [] t11925 = true := by
  decide +kernel
def t11924 : CertTree := (.conflictDup 4 6 7 9)
theorem t11924_ok : checkTreeNode 12 85 8 [1,0,2,0,6,5,0,7,4,0,3] [] [] t11924 = true := by
  decide +kernel
def t11923 : CertTree := (.dual 10006 [(556,p 0x172d492e5a0e250612828f1c831a3082),(1111,p 0x5cb524990838910830e1882)] [])
theorem t11923_ok : checkTreeNode 12 85 8 [1,0,2,0,6,5,7,0,4,0,3] [] [] t11923 = true := by
  decide +kernel
def t11922 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t11922_ok : checkTreeNode 12 85 8 [1,0,2,7,6,5,0,0,4,0,3] [] [] t11922 = true := by
  decide +kernel
def t11921 : CertTree := (.dual 11 [(1,p 0x172d492e992730839468c41852082902),(1,p 0xb96a4933c73982108),(1,p 0xa52839ce)] [])
theorem t11921_ok : checkTreeNode 12 85 8 [1,7,2,0,6,5,0,0,4,0,3] [] [] t11921 = true := by
  decide +kernel
def t11920 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t11920_ok : checkTreeNode 12 85 8 [1,0,2,0,6,5,0,0,4,0,3] [7] [] t11920 = true := by
  decide +kernel
def t11919 : CertTree := (.conflictDup 4 6 8 10)
theorem t11919_ok : checkTreeNode 12 85 8 [1,0,2,0,5,6,0,0,4,7,3] [] [] t11919 = true := by
  decide +kernel
def t11918 : CertTree := (.conflictDup 4 6 7 9)
theorem t11918_ok : checkTreeNode 12 85 8 [1,0,2,0,5,6,0,7,4,0,3] [] [] t11918 = true := by
  decide +kernel
def t11917 : CertTree := (.dual 10006 [(556,p 0x172d492e5a0e250612828f1c831a3082),(1111,p 0x5cb524990838910830e1882)] [])
theorem t11917_ok : checkTreeNode 12 85 8 [1,0,2,0,5,6,7,0,4,0,3] [] [] t11917 = true := by
  decide +kernel
def t11916 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t11916_ok : checkTreeNode 12 85 8 [1,0,2,7,5,6,0,0,4,0,3] [] [] t11916 = true := by
  decide +kernel
def t11915 : CertTree := (.dual 11 [(1,p 0x172d492e992730839468c41852082902),(1,p 0xb96a4933c73982108),(1,p 0xa52839ce)] [])
theorem t11915_ok : checkTreeNode 12 85 8 [1,7,2,0,5,6,0,0,4,0,3] [] [] t11915 = true := by
  decide +kernel
def t11914 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t11914_ok : checkTreeNode 12 85 8 [1,0,2,0,5,6,0,0,4,0,3] [7] [] t11914 = true := by
  decide +kernel
def t4932 : CertTree := (.dual 10002 [(909,p 0x55144d1883122082),(455,p 0x4513cb1483122082),(454,p 0x3cd14a50e1882)] [])
theorem t4932_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,0,6,4,5,3] [] [] t4932 = true := by
  decide +kernel
def t4931 : CertTree := (.branch false t11956 [(1,t11957),(3,t11958),(4,t11959),(5,t11960),(7,t11961)])
theorem t4931_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,6,0,4,5,3] [] [] t4931 = true := by
  dsimp only [t4931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11956_ok,t11957_ok,t11958_ok,t11959_ok,t11960_ok,t11961_ok]
  decide +kernel
def t4930 : CertTree := (.branch false t11950 [(1,t11951),(3,t11952),(4,t11953),(6,t11954),(7,t11955)])
theorem t4930_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,0,0,4,5,3] [] [] t4930 = true := by
  dsimp only [t4930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11950_ok,t11951_ok,t11952_ok,t11953_ok,t11954_ok,t11955_ok]
  decide +kernel
def t4929 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t4929_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,0,0,4,5,3] [] [] t4929 = true := by
  decide +kernel
def t4928 : CertTree := (.conflictDup 2 4 9 11)
theorem t4928_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,0,0,4,5,3] [] [] t4928 = true := by
  decide +kernel
def t4927 : CertTree := (.conflictDup 1 3 9 11)
theorem t4927_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,0,0,4,5,3] [] [] t4927 = true := by
  decide +kernel
def t4926 : CertTree := (.dual 48 [(2,p 0x175d344f1883162882),(1,p 0x174d13cd1483122082),(2,p 0x174513cd1083122082),(3,p 0x4513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t4926_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,0,0,4,5,3] [6] [] t4926 = true := by
  decide +kernel
def t4925 : CertTree := (.branch false t11944 [(1,t11945),(3,t11946),(4,t11947),(5,t11948),(7,t11949)])
theorem t4925_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,5,0,4,6,3] [] [] t4925 = true := by
  dsimp only [t4925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11944_ok,t11945_ok,t11946_ok,t11947_ok,t11948_ok,t11949_ok]
  decide +kernel
def t4924 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t4924_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,5,6,4,0,3] [] [] t4924 = true := by
  decide +kernel
def t4923 : CertTree := (.branch false t11938 [(1,t11939),(3,t11940),(4,t11941),(7,t11942),(9,t11943)])
theorem t4923_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,5,0,4,0,3] [] [] t4923 = true := by
  dsimp only [t4923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11938_ok,t11939_ok,t11940_ok,t11941_ok,t11942_ok,t11943_ok]
  decide +kernel
def t4922 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t4922_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,5,0,4,0,3] [] [] t4922 = true := by
  decide +kernel
def t4921 : CertTree := (.dual 10002 [(417,p 0x2e5a925cb41c99e39481ca3162882),(833,p 0x2e5a925c941c89e314814a3122082),(417,p 0xb96a48f14a50e1882)] [])
theorem t4921_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,5,0,4,0,3] [] [] t4921 = true := by
  decide +kernel
def t4920 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c79e58a41842082102),(1,p 0xb96a49325071e7922106)] [])
theorem t4920_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,5,0,4,0,3] [] [] t4920 = true := by
  decide +kernel
def t4919 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t4919_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,5,0,4,0,3] [6] [] t4919 = true := by
  decide +kernel
def t4918 : CertTree := (.branch false t11932 [(1,t11933),(3,t11934),(4,t11935),(6,t11936),(7,t11937)])
theorem t4918_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,0,0,4,6,3] [] [] t4918 = true := by
  dsimp only [t4918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11932_ok,t11933_ok,t11934_ok,t11935_ok,t11936_ok,t11937_ok]
  decide +kernel
def t4917 : CertTree := (.dual 10002 [(280,p 0x2e5a922d482649cc44d1883122082),(1055,p 0x2e5a922d482641cc3cd1483122082),(187,p 0x2e5a922d482641cc3c910830e1882),(310,p 0xb52839ce18a50e1882),(249,p 0xa528294a)] [])
theorem t4917_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,0,6,4,0,3] [] [] t4917 = true := by
  decide +kernel
def t4916 : CertTree := (.branch false t11926 [(1,t11927),(3,t11928),(4,t11929),(7,t11930),(9,t11931)])
theorem t4916_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,6,0,4,0,3] [] [] t4916 = true := by
  dsimp only [t4916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11926_ok,t11927_ok,t11928_ok,t11929_ok,t11930_ok,t11931_ok]
  decide +kernel
def t4915 : CertTree := (.branch false t11920 [(1,t11921),(3,t11922),(6,t11923),(7,t11924),(9,t11925)])
theorem t4915_ok : checkTreeNode 12 85 7 [1,0,2,0,6,5,0,0,4,0,3] [] [] t4915 = true := by
  dsimp only [t4915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11920_ok,t11921_ok,t11922_ok,t11923_ok,t11924_ok,t11925_ok]
  decide +kernel
def t4914 : CertTree := (.dual 10006 [(26,p 0x2e5a925d72ce62e39481ca31e3082),(25,p 0x2e5a925d72ce62639481ca31e3082),(26,p 0x2e5a925d72ce62639481ca31a3082),(969,p 0x2e5a925d324e61e314818a3122082),(281,p 0x5cb52499e39cc1ca50e1882),(561,p 0x5cb52489e39cc18a50e1882)] [])
theorem t4914_ok : checkTreeNode 12 85 7 [1,0,2,6,0,5,0,0,4,0,3] [] [] t4914 = true := by
  decide +kernel
def t4913 : CertTree := (.dual 10000 [(476,p 0x2e5a925d324e62268c41842082102),(476,p 0x2e5a9255324e61e68c41842082102),(1191,p 0xb96a4933c73986922106),(476,p 0x739c294a)] [])
theorem t4913_ok : checkTreeNode 12 85 7 [1,6,2,0,0,5,0,0,4,0,3] [] [] t4913 = true := by
  decide +kernel
def t4912 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f1883162882),(1,p 0x5cb524ba641cc3cd1483122082),(2,p 0x5cb524ba241cc3cd1083122082),(3,p 0x172d492288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t4912_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,0,0,4,0,3] [6] [] t4912 = true := by
  decide +kernel
def t4911 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t4911_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,0,0,4,6,3] [] [] t4911 = true := by
  decide +kernel
def t4910 : CertTree := (.dual 10002 [(106,p 0x2e5a922d482a992628d1883162882),(1064,p 0x2e5a922d482688e628d1483122082),(373,p 0x2e5a922d482688e628b14830e1882),(319,p 0x5a943cd18c50e1882)] [])
theorem t4910_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,0,6,4,0,3] [] [] t4910 = true := by
  decide +kernel
def t4909 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t4909_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,6,0,4,0,3] [] [] t4909 = true := by
  decide +kernel
def t4908 : CertTree := (.branch false t11914 [(1,t11915),(3,t11916),(6,t11917),(7,t11918),(9,t11919)])
theorem t4908_ok : checkTreeNode 12 85 7 [1,0,2,0,5,6,0,0,4,0,3] [] [] t4908 = true := by
  dsimp only [t4908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11914_ok,t11915_ok,t11916_ok,t11917_ok,t11918_ok,t11919_ok]
  decide +kernel
def t4907 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t4907_ok : checkTreeNode 12 85 7 [1,0,2,6,5,0,0,0,4,0,3] [] [] t4907 = true := by
  decide +kernel
def t4906 : CertTree := (.dual 10002 [(1667,p 0x2e5a925533c731458a41842082102),(1666,p 0xa52889e318c),(1667,p 0x318c)] [])
theorem t4906_ok : checkTreeNode 12 85 7 [1,6,2,0,5,0,0,0,4,0,3] [] [] t4906 = true := by
  decide +kernel
def t4905 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t4905_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,0,0,4,0,3] [6] [] t4905 = true := by
  decide +kernel
def t1725 : CertTree := (.branch false t4926 [(1,t4927),(3,t4928),(4,t4929),(5,t4930),(6,t4931),(7,t4932)])
theorem t1725_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,0,4,5,3] [] [] t1725 = true := by
  dsimp only [t1725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4926_ok,t4927_ok,t4928_ok,t4929_ok,t4930_ok,t4931_ok,t4932_ok]
  decide +kernel
def t1724 : CertTree := (.dual 10002 [(121,p 0x5cb5245a905d54cd1883162882),(1243,p 0x5cb5245a904d13cd1483122082),(91,p 0x172d4916a4113cd10840e1882),(212,p 0x2e529244f18a50e1882),(91,p 0x2e529244d18a50e1882)] [])
theorem t1724_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,5,4,0,3] [] [] t1724 = true := by
  decide +kernel
def t1723 : CertTree := (.branch false t4919 [(1,t4920),(3,t4921),(4,t4922),(5,t4923),(7,t4924),(9,t4925)])
theorem t1723_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,5,0,4,0,3] [] [] t1723 = true := by
  dsimp only [t1723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4919_ok,t4920_ok,t4921_ok,t4922_ok,t4923_ok,t4924_ok,t4925_ok]
  decide +kernel
def t1722 : CertTree := (.branch false t4912 [(1,t4913),(3,t4914),(4,t4915),(6,t4916),(7,t4917),(9,t4918)])
theorem t1722_ok : checkTreeNode 12 85 6 [1,0,2,0,0,5,0,0,4,0,3] [] [] t1722 = true := by
  dsimp only [t1722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4912_ok,t4913_ok,t4914_ok,t4915_ok,t4916_ok,t4917_ok,t4918_ok]
  decide +kernel
def t1721 : CertTree := (.branch false t4905 [(1,t4906),(3,t4907),(5,t4908),(6,t4909),(7,t4910),(9,t4911)])
theorem t1721_ok : checkTreeNode 12 85 6 [1,0,2,0,5,0,0,0,4,0,3] [] [] t1721 = true := by
  dsimp only [t1721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4905_ok,t4906_ok,t4907_ok,t4908_ok,t4909_ok,t4910_ok,t4911_ok]
  decide +kernel
def t1720 : CertTree := (.dual 10001 [(60,p 0x5cb524ba689e39481ca3162882),(181,p 0x5cb524ba689e39481ca3122082),(964,p 0x5cb524ba689e314814a3122082),(60,p 0x5cb524aa689e314814a3122082),(181,p 0x5cb5249a289e314814a3122082),(120,p 0x2e5a924513cd14a4122082),(121,p 0x16a51144f14a50e1882)] [])
theorem t1720_ok : checkTreeNode 12 85 6 [1,0,2,5,0,0,0,0,4,0,3] [] [] t1720 = true := by
  decide +kernel
def t1719 : CertTree := (.dual 9 [(1,p 0x5cb524ba689e68a41842082102),(1,p 0x1729492679a5922106),(2,p 0x79a294a)] [])
theorem t1719_ok : checkTreeNode 12 85 6 [1,5,2,0,0,0,0,0,4,0,3] [] [] t1719 = true := by
  decide +kernel
def t1718 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f1883162882),(1,p 0xb96a4974d13cd1483122082),(2,p 0xb96a4974513cd1083122082),(3,p 0x2e5a924513cd14840e1882),(1,p 0x5a9444f34b10840a1082)] [])
theorem t1718_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,0,4,0,3] [5] [] t1718 = true := by
  decide +kernel
def t451 : CertTree := (.dual 10003 [(1429,p 0x175cb524ba641cc3c72905922082),(1428,p 0x5ca5281084)] [])
theorem t451_ok : checkTreeNode 12 85 5 [1,0,0,2,0,3,0,0,4,0,0] [] [] t451 = true := by
  decide +kernel
def t450 : CertTree := (.dual 25 [(1,p 0x175d72d282e51cc44829069a2882),(2,p 0x175d72d282641cc3c62905922082),(2,p 0x17294a0a1082)] [])
theorem t450_ok : checkTreeNode 12 85 5 [1,0,0,2,0,3,0,4,0,0,0] [] [] t450 = true := by
  decide +kernel
def t449 : CertTree := (.dual 10003 [(952,p 0x175d75ca41c420c3c72905922082),(477,p 0x175d74c941c420c3c72905922082),(1428,p 0x5ca5281084)] [])
theorem t449_ok : checkTreeNode 12 85 5 [1,0,0,2,0,3,4,0,0,0,0] [] [] t449 = true := by
  decide +kernel
def t448 : CertTree := (.dual 10003 [(1429,p 0x175d75d320e60e72873905922082),(1428,p 0x5ca5281084)] [])
theorem t448_ok : checkTreeNode 12 85 5 [1,0,0,2,4,3,0,0,0,0,0] [] [] t448 = true := by
  decide +kernel
def t447 : CertTree := (.dual 10003 [(1429,p 0x175d75d320e61e394814a3122082),(1428,p 0x5ca5281084)] [])
theorem t447_ok : checkTreeNode 12 85 5 [1,0,4,2,0,3,0,0,0,0,0] [] [] t447 = true := by
  decide +kernel
def t446 : CertTree := (.dual 10003 [(1429,p 0x175d75d320e61e39482c418820c2),(1428,p 0x2e5294)] [])
theorem t446_ok : checkTreeNode 12 85 5 [1,4,0,2,0,3,0,0,0,0,0] [] [] t446 = true := by
  decide +kernel
def t445 : CertTree := (.dual 48 [(2,p 0x2ebaebae49cc4472906962882),(1,p 0x2ebaeba641cc3c62905922082),(2,p 0x2ebaeba241cc3c62904922082),(3,p 0x2ebae8a239cc34529038e1882),(1,p 0x172d4a2239ce14a50a1082),(15,p 0x5ad6)] [])
theorem t445_ok : checkTreeNode 12 85 5 [1,0,0,2,0,3,0,0,0,0,0] [4] [] t445 = true := by
  decide +kernel
def t442 : CertTree := (.branch false t1718 [(1,t1719),(3,t1720),(4,t1721),(5,t1722),(6,t1723),(7,t1724),(9,t1725)])
theorem t442_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,0,0,4,0,3] [] [] t442 = true := by
  dsimp only [t442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1718_ok,t1719_ok,t1720_ok,t1721_ok,t1722_ok,t1723_ok,t1724_ok,t1725_ok]
  decide +kernel
end Pure12L85
