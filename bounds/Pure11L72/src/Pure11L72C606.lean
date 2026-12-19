import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229799 : CertTree := (.conflictDup 0 3 6 10)
theorem t229799_ok : checkTreeNode 11 72 17 [3,4,16,8,1,13,6,5,10,2] [] [] t229799 = true := by
  decide +kernel
def t229798 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229798_ok : checkTreeNode 11 72 17 [3,4,0,8,1,13,6,5,10,2] [16] [] t229798 = true := by
  decide +kernel
def t229797 : CertTree := (.conflictDup 2 4 7 10)
theorem t229797_ok : checkTreeNode 11 72 17 [3,4,13,11,1,9,5,16,6,2] [] [] t229797 = true := by
  decide +kernel
def t229796 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t229796_ok : checkTreeNode 11 72 17 [3,4,13,11,1,9,5,0,6,2] [16] [] t229796 = true := by
  decide +kernel
def t229795 : CertTree := (.conflictDup 2 4 6 9)
theorem t229795_ok : checkTreeNode 11 72 17 [3,4,16,12,1,5,9,11,8,2] [] [] t229795 = true := by
  decide +kernel
def t229794 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229794_ok : checkTreeNode 11 72 17 [3,4,0,12,1,5,9,11,8,2] [16] [] t229794 = true := by
  decide +kernel
def t229793 : CertTree := (.conflictDup 2 4 6 9)
theorem t229793_ok : checkTreeNode 11 72 17 [3,4,11,16,1,5,8,9,10,2] [] [] t229793 = true := by
  decide +kernel
def t229792 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229792_ok : checkTreeNode 11 72 17 [3,4,11,0,1,5,8,9,10,2] [16] [] t229792 = true := by
  decide +kernel
def t228399 : CertTree := (.branch false t229798 [(2,t229799)])
theorem t228399_ok : checkTreeNode 11 72 16 [3,4,0,8,1,13,6,5,10,2] [] [] t228399 = true := by
  dsimp only [t228399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229798_ok,t229799_ok]
  decide +kernel
def t228398 : CertTree := (.branch false t229796 [(7,t229797)])
theorem t228398_ok : checkTreeNode 11 72 16 [3,4,13,11,1,9,5,0,6,2] [] [] t228398 = true := by
  dsimp only [t228398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229796_ok,t229797_ok]
  decide +kernel
def t228397 : CertTree := (.branch false t229794 [(2,t229795)])
theorem t228397_ok : checkTreeNode 11 72 16 [3,4,0,12,1,5,9,11,8,2] [] [] t228397 = true := by
  dsimp only [t228397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229794_ok,t229795_ok]
  decide +kernel
def t228396 : CertTree := (.branch false t229792 [(3,t229793)])
theorem t228396_ok : checkTreeNode 11 72 16 [3,4,11,0,1,5,8,9,10,2] [] [] t228396 = true := by
  dsimp only [t228396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229792_ok,t229793_ok]
  decide +kernel
def t228395 : CertTree := (.conflictDup 2 4 7 10)
theorem t228395_ok : checkTreeNode 11 72 16 [3,4,15,8,1,5,12,10,11,2] [] [] t228395 = true := by
  decide +kernel
def t228394 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228394_ok : checkTreeNode 11 72 16 [3,4,0,8,1,5,12,10,11,2] [15] [] t228394 = true := by
  decide +kernel
def t225627 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t225627_ok : checkTreeNode 11 72 15 [3,4,0,14,1,9,12,5,6,2] [] [] t225627 = true := by
  decide +kernel
def t225626 : CertTree := (.conflictDup 0 3 5 7)
theorem t225626_ok : checkTreeNode 11 72 15 [3,4,14,0,1,9,12,5,6,2] [] [] t225626 = true := by
  decide +kernel
def t225625 : CertTree := (.dual 1 [] [])
theorem t225625_ok : checkTreeNode 11 72 15 [3,4,0,0,1,9,12,5,6,2] [14] [] t225625 = true := by
  decide +kernel
def t225624 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t225624_ok : checkTreeNode 11 72 15 [3,4,0,9,1,14,12,5,6,2] [] [] t225624 = true := by
  decide +kernel
def t225623 : CertTree := (.conflictDup 2 4 6 9)
theorem t225623_ok : checkTreeNode 11 72 15 [3,4,14,9,1,0,12,5,6,2] [] [] t225623 = true := by
  decide +kernel
def t225622 : CertTree := (.dual 1 [] [])
theorem t225622_ok : checkTreeNode 11 72 15 [3,4,0,9,1,0,12,5,6,2] [14] [] t225622 = true := by
  decide +kernel
def t225621 : CertTree := (.advance 7 9 t228399)
theorem t225621_ok : checkTreeNode 11 72 15 [3,4,0,8,1,13,6,5,10,2] [] [] t225621 = true := by
  dsimp only [t225621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228399_ok]
  decide +kernel
def t225620 : CertTree := (.advance 4 7 t228398)
theorem t225620_ok : checkTreeNode 11 72 15 [3,4,13,11,1,9,5,0,6,2] [] [] t225620 = true := by
  dsimp only [t225620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228398_ok]
  decide +kernel
def t225619 : CertTree := (.advance 4 7 t228397)
theorem t225619_ok : checkTreeNode 11 72 15 [3,4,0,12,1,5,9,11,8,2] [] [] t225619 = true := by
  dsimp only [t225619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228397_ok]
  decide +kernel
def t225618 : CertTree := (.conflictDup 1 6 6 10)
theorem t225618_ok : checkTreeNode 11 72 15 [3,4,9,14,1,5,12,11,8,2] [] [] t225618 = true := by
  decide +kernel
def t225617 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t225617_ok : checkTreeNode 11 72 15 [3,4,9,0,1,5,12,11,8,2] [14] [] t225617 = true := by
  decide +kernel
def t225616 : CertTree := (.conflictDup 0 3 7 10)
theorem t225616_ok : checkTreeNode 11 72 15 [3,4,14,9,1,5,12,8,11,2] [] [] t225616 = true := by
  decide +kernel
def t225615 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225615_ok : checkTreeNode 11 72 15 [3,4,0,9,1,5,12,8,11,2] [14] [] t225615 = true := by
  decide +kernel
def t225614 : CertTree := (.advance 1 3 t228396)
theorem t225614_ok : checkTreeNode 11 72 15 [3,4,11,0,1,5,8,9,10,2] [] [] t225614 = true := by
  dsimp only [t225614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228396_ok]
  decide +kernel
def t225613 : CertTree := (.branch false t228394 [(2,t228395)])
theorem t225613_ok : checkTreeNode 11 72 15 [3,4,0,8,1,5,12,10,11,2] [] [] t225613 = true := by
  dsimp only [t225613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228394_ok,t228395_ok]
  decide +kernel
def t219945 : CertTree := (.branch false t225625 [(2,t225626),(3,t225627)])
theorem t219945_ok : checkTreeNode 11 72 14 [3,4,0,0,1,9,12,5,6,2] [] [] t219945 = true := by
  dsimp only [t219945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225625_ok,t225626_ok,t225627_ok]
  decide +kernel
def t219944 : CertTree := (.branch false t225622 [(2,t225623),(5,t225624)])
theorem t219944_ok : checkTreeNode 11 72 14 [3,4,0,9,1,0,12,5,6,2] [] [] t219944 = true := by
  dsimp only [t219944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225622_ok,t225623_ok,t225624_ok]
  decide +kernel
def t219943 : CertTree := (.advance 4 6 t225621)
theorem t219943_ok : checkTreeNode 11 72 14 [3,4,0,8,1,13,6,5,10,2] [] [] t219943 = true := by
  dsimp only [t219943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225621_ok]
  decide +kernel
def t219942 : CertTree := (.conflictDup 1 3 7 10)
theorem t219942_ok : checkTreeNode 11 72 14 [3,4,13,8,1,0,6,5,10,2] [] [] t219942 = true := by
  decide +kernel
def t219941 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219941_ok : checkTreeNode 11 72 14 [3,4,0,8,1,0,6,5,10,2] [13] [] t219941 = true := by
  decide +kernel
def t219940 : CertTree := (.conflictDup 3 6 7 10)
theorem t219940_ok : checkTreeNode 11 72 14 [3,4,0,11,1,9,5,13,6,2] [] [] t219940 = true := by
  decide +kernel
def t219939 : CertTree := (.advance 5 7 t225620)
theorem t219939_ok : checkTreeNode 11 72 14 [3,4,13,11,1,9,5,0,6,2] [] [] t219939 = true := by
  dsimp only [t219939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225620_ok]
  decide +kernel
def t219938 : CertTree := (.dual 2 [(1,p 0x21080e18c4)] [])
theorem t219938_ok : checkTreeNode 11 72 14 [3,4,0,11,1,9,5,0,6,2] [13] [] t219938 = true := by
  decide +kernel
def t219937 : CertTree := (.conflictDup 3 6 7 10)
theorem t219937_ok : checkTreeNode 11 72 14 [3,4,0,9,1,11,5,13,6,2] [] [] t219937 = true := by
  decide +kernel
def t219936 : CertTree := (.conflictDup 1 3 4 7)
theorem t219936_ok : checkTreeNode 11 72 14 [3,4,13,9,1,11,5,0,6,2] [] [] t219936 = true := by
  decide +kernel
def t219935 : CertTree := (.dual 9 [(1,p 0xa948388418420a2c518828c2)] [])
theorem t219935_ok : checkTreeNode 11 72 14 [3,4,0,9,1,11,5,0,6,2] [13] [] t219935 = true := by
  decide +kernel
def t219934 : CertTree := (.conflictDup 5 7 7 10)
theorem t219934_ok : checkTreeNode 11 72 14 [3,4,0,8,1,13,5,6,10,2] [] [] t219934 = true := by
  decide +kernel
def t219933 : CertTree := (.conflictDup 2 4 6 9)
theorem t219933_ok : checkTreeNode 11 72 14 [3,4,13,8,1,0,5,6,10,2] [] [] t219933 = true := by
  decide +kernel
def t219932 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219932_ok : checkTreeNode 11 72 14 [3,4,0,8,1,0,5,6,10,2] [13] [] t219932 = true := by
  decide +kernel
def t219931 : CertTree := (.advance 5 7 t225619)
theorem t219931_ok : checkTreeNode 11 72 14 [3,4,0,12,1,5,9,11,8,2] [] [] t219931 = true := by
  dsimp only [t219931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225619_ok]
  decide +kernel
def t219930 : CertTree := (.branch false t225617 [(3,t225618)])
theorem t219930_ok : checkTreeNode 11 72 14 [3,4,9,0,1,5,12,11,8,2] [] [] t219930 = true := by
  dsimp only [t219930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225617_ok,t225618_ok]
  decide +kernel
def t219929 : CertTree := (.branch false t225615 [(2,t225616)])
theorem t219929_ok : checkTreeNode 11 72 14 [3,4,0,9,1,5,12,8,11,2] [] [] t219929 = true := by
  dsimp only [t219929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225615_ok,t225616_ok]
  decide +kernel
def t219928 : CertTree := (.conflictDup 2 4 7 10)
theorem t219928_ok : checkTreeNode 11 72 14 [3,4,13,9,1,5,11,8,12,2] [] [] t219928 = true := by
  decide +kernel
def t219927 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t219927_ok : checkTreeNode 11 72 14 [3,4,0,9,1,5,11,8,12,2] [13] [] t219927 = true := by
  decide +kernel
def t219926 : CertTree := (.advance 4 7 t225614)
theorem t219926_ok : checkTreeNode 11 72 14 [3,4,11,0,1,5,8,9,10,2] [] [] t219926 = true := by
  dsimp only [t219926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225614_ok]
  decide +kernel
def t219925 : CertTree := (.advance 3 6 t225613)
theorem t219925_ok : checkTreeNode 11 72 14 [3,4,0,8,1,5,12,10,11,2] [] [] t219925 = true := by
  dsimp only [t219925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225613_ok]
  decide +kernel
def t219924 : CertTree := (.conflictDup 4 7 7 9)
theorem t219924_ok : checkTreeNode 11 72 14 [3,4,8,0,1,5,13,10,9,2] [] [] t219924 = true := by
  decide +kernel
def t219923 : CertTree := (.conflictDup 2 4 7 10)
theorem t219923_ok : checkTreeNode 11 72 14 [3,4,8,13,1,5,0,10,9,2] [] [] t219923 = true := by
  decide +kernel
def t219922 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t219922_ok : checkTreeNode 11 72 14 [3,4,8,0,1,5,0,10,9,2] [13] [] t219922 = true := by
  decide +kernel
def t207020 : CertTree := (.advance 7 10 t219945)
theorem t207020_ok : checkTreeNode 11 72 13 [3,4,0,0,1,9,12,5,6,2] [] [] t207020 = true := by
  dsimp only [t207020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219945_ok]
  decide +kernel
def t207019 : CertTree := (.conflictDup 3 5 7 10)
theorem t207019_ok : checkTreeNode 11 72 13 [3,4,0,12,1,9,0,5,6,2] [] [] t207019 = true := by
  decide +kernel
def t207018 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t207018_ok : checkTreeNode 11 72 13 [3,4,12,0,1,9,0,5,6,2] [] [] t207018 = true := by
  decide +kernel
def t207017 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t207017_ok : checkTreeNode 11 72 13 [3,4,0,0,1,9,0,5,6,2] [12] [] t207017 = true := by
  decide +kernel
def t207016 : CertTree := (.advance 7 10 t219944)
theorem t207016_ok : checkTreeNode 11 72 13 [3,4,0,9,1,0,12,5,6,2] [] [] t207016 = true := by
  dsimp only [t207016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219944_ok]
  decide +kernel
def t207015 : CertTree := (.conflictDup 4 6 7 10)
theorem t207015_ok : checkTreeNode 11 72 13 [3,4,0,9,1,12,0,5,6,2] [] [] t207015 = true := by
  decide +kernel
def t207014 : CertTree := (.dual 2 [(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t207014_ok : checkTreeNode 11 72 13 [3,4,12,9,1,0,0,5,6,2] [] [] t207014 = true := by
  decide +kernel
def t207013 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t207013_ok : checkTreeNode 11 72 13 [3,4,0,9,1,0,0,5,6,2] [12] [] t207013 = true := by
  decide +kernel
def t207012 : CertTree := (.branch false t219941 [(2,t219942),(5,t219943)])
theorem t207012_ok : checkTreeNode 11 72 13 [3,4,0,8,1,0,6,5,10,2] [] [] t207012 = true := by
  dsimp only [t207012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219941_ok,t219942_ok,t219943_ok]
  decide +kernel
def t207011 : CertTree := (.conflictDup 5 7 7 10)
theorem t207011_ok : checkTreeNode 11 72 13 [3,4,6,0,1,8,11,5,12,2] [] [] t207011 = true := by
  decide +kernel
def t207010 : CertTree := (.conflictDup 2 5 5 7)
theorem t207010_ok : checkTreeNode 11 72 13 [3,4,6,12,1,8,11,5,0,2] [] [] t207010 = true := by
  decide +kernel
def t207009 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207009_ok : checkTreeNode 11 72 13 [3,4,6,0,1,8,11,5,0,2] [12] [] t207009 = true := by
  decide +kernel
def t207008 : CertTree := (.conflictDup 5 7 7 10)
theorem t207008_ok : checkTreeNode 11 72 13 [3,4,0,10,1,12,5,9,6,2] [] [] t207008 = true := by
  decide +kernel
def t207007 : CertTree := (.conflictDup 2 4 6 10)
theorem t207007_ok : checkTreeNode 11 72 13 [3,4,12,10,1,0,5,9,6,2] [] [] t207007 = true := by
  decide +kernel
def t207006 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t207006_ok : checkTreeNode 11 72 13 [3,4,0,10,1,0,5,9,6,2] [12] [] t207006 = true := by
  decide +kernel
def t207005 : CertTree := (.conflictDup 3 6 6 9)
theorem t207005_ok : checkTreeNode 11 72 13 [3,4,0,12,1,9,5,11,6,2] [] [] t207005 = true := by
  decide +kernel
def t207004 : CertTree := (.conflictDup 0 3 7 10)
theorem t207004_ok : checkTreeNode 11 72 13 [3,4,12,0,1,9,5,11,6,2] [] [] t207004 = true := by
  decide +kernel
def t207003 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t207003_ok : checkTreeNode 11 72 13 [3,4,0,0,1,9,5,11,6,2] [12] [] t207003 = true := by
  decide +kernel
def t207002 : CertTree := (.branch false t219938 [(2,t219939),(7,t219940)])
theorem t207002_ok : checkTreeNode 11 72 13 [3,4,0,11,1,9,5,0,6,2] [] [] t207002 = true := by
  dsimp only [t207002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219938_ok,t219939_ok,t219940_ok]
  decide +kernel
def t207001 : CertTree := (.conflictDup 5 7 7 9)
theorem t207001_ok : checkTreeNode 11 72 13 [3,4,0,9,1,12,5,11,6,2] [] [] t207001 = true := by
  decide +kernel
def t207000 : CertTree := (.conflictDup 0 3 7 10)
theorem t207000_ok : checkTreeNode 11 72 13 [3,4,12,9,1,0,5,11,6,2] [] [] t207000 = true := by
  decide +kernel
def t206999 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t206999_ok : checkTreeNode 11 72 13 [3,4,0,9,1,0,5,11,6,2] [12] [] t206999 = true := by
  decide +kernel
def t206998 : CertTree := (.branch false t219935 [(2,t219936),(7,t219937)])
theorem t206998_ok : checkTreeNode 11 72 13 [3,4,0,9,1,11,5,0,6,2] [] [] t206998 = true := by
  dsimp only [t206998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219935_ok,t219936_ok,t219937_ok]
  decide +kernel
def t206997 : CertTree := (.conflictDup 2 4 7 10)
theorem t206997_ok : checkTreeNode 11 72 13 [3,4,11,9,1,0,5,12,6,2] [] [] t206997 = true := by
  decide +kernel
def t206996 : CertTree := (.conflictDup 0 3 4 7)
theorem t206996_ok : checkTreeNode 11 72 13 [3,4,11,9,1,12,5,0,6,2] [] [] t206996 = true := by
  decide +kernel
def t206995 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t206995_ok : checkTreeNode 11 72 13 [3,4,11,9,1,0,5,0,6,2] [12] [] t206995 = true := by
  decide +kernel
def t206994 : CertTree := (.conflictDup 2 5 7 10)
theorem t206994_ok : checkTreeNode 11 72 13 [3,4,9,10,1,0,5,12,6,2] [] [] t206994 = true := by
  decide +kernel
def t206993 : CertTree := (.conflictDup 1 3 4 6)
theorem t206993_ok : checkTreeNode 11 72 13 [3,4,9,10,1,12,5,0,6,2] [] [] t206993 = true := by
  decide +kernel
def t206992 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t206992_ok : checkTreeNode 11 72 13 [3,4,9,10,1,0,5,0,6,2] [12] [] t206992 = true := by
  decide +kernel
def t206991 : CertTree := (.branch false t219932 [(2,t219933),(5,t219934)])
theorem t206991_ok : checkTreeNode 11 72 13 [3,4,0,8,1,0,5,6,10,2] [] [] t206991 = true := by
  dsimp only [t206991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219932_ok,t219933_ok,t219934_ok]
  decide +kernel
def t206990 : CertTree := (.conflictDup 5 7 7 9)
theorem t206990_ok : checkTreeNode 11 72 13 [3,4,11,0,1,5,12,9,8,2] [] [] t206990 = true := by
  decide +kernel
def t206989 : CertTree := (.conflictDup 0 3 3 6)
theorem t206989_ok : checkTreeNode 11 72 13 [3,4,11,12,1,5,0,9,8,2] [] [] t206989 = true := by
  decide +kernel
def t206988 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t206988_ok : checkTreeNode 11 72 13 [3,4,11,0,1,5,0,9,8,2] [12] [] t206988 = true := by
  decide +kernel
def t206987 : CertTree := (.advance 3 5 t219931)
theorem t206987_ok : checkTreeNode 11 72 13 [3,4,0,12,1,5,9,11,8,2] [] [] t206987 = true := by
  dsimp only [t206987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219931_ok]
  decide +kernel
def t206986 : CertTree := (.conflictDup 0 3 7 9)
theorem t206986_ok : checkTreeNode 11 72 13 [3,4,12,0,1,5,9,11,8,2] [] [] t206986 = true := by
  decide +kernel
def t206985 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t206985_ok : checkTreeNode 11 72 13 [3,4,0,0,1,5,9,11,8,2] [12] [] t206985 = true := by
  decide +kernel
def t206984 : CertTree := (.advance 1 3 t219930)
theorem t206984_ok : checkTreeNode 11 72 13 [3,4,9,0,1,5,12,11,8,2] [] [] t206984 = true := by
  dsimp only [t206984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219930_ok]
  decide +kernel
def t206983 : CertTree := (.conflictDup 2 4 7 10)
theorem t206983_ok : checkTreeNode 11 72 13 [3,4,9,12,1,5,0,11,8,2] [] [] t206983 = true := by
  decide +kernel
def t206982 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t206982_ok : checkTreeNode 11 72 13 [3,4,9,0,1,5,0,11,8,2] [12] [] t206982 = true := by
  decide +kernel
def t206981 : CertTree := (.conflictDup 3 6 6 8)
theorem t206981_ok : checkTreeNode 11 72 13 [3,4,0,12,1,5,10,8,9,2] [] [] t206981 = true := by
  decide +kernel
def t206980 : CertTree := (.conflictDup 0 3 7 10)
theorem t206980_ok : checkTreeNode 11 72 13 [3,4,12,0,1,5,10,8,9,2] [] [] t206980 = true := by
  decide +kernel
def t206979 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t206979_ok : checkTreeNode 11 72 13 [3,4,0,0,1,5,10,8,9,2] [12] [] t206979 = true := by
  decide +kernel
def t206978 : CertTree := (.advance 8 10 t219929)
theorem t206978_ok : checkTreeNode 11 72 13 [3,4,0,9,1,5,12,8,11,2] [] [] t206978 = true := by
  dsimp only [t206978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219929_ok]
  decide +kernel
def t206977 : CertTree := (.conflictDup 2 4 7 10)
theorem t206977_ok : checkTreeNode 11 72 13 [3,4,12,9,1,5,0,8,11,2] [] [] t206977 = true := by
  decide +kernel
def t206976 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t206976_ok : checkTreeNode 11 72 13 [3,4,0,9,1,5,0,8,11,2] [12] [] t206976 = true := by
  decide +kernel
def t206975 : CertTree := (.branch false t219927 [(2,t219928)])
theorem t206975_ok : checkTreeNode 11 72 13 [3,4,0,9,1,5,11,8,12,2] [] [] t206975 = true := by
  dsimp only [t206975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219927_ok,t219928_ok]
  decide +kernel
def t206974 : CertTree := (.conflictDup 0 3 6 8)
theorem t206974_ok : checkTreeNode 11 72 13 [3,4,12,9,1,5,11,8,0,2] [] [] t206974 = true := by
  decide +kernel
def t206973 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t206973_ok : checkTreeNode 11 72 13 [3,4,0,9,1,5,11,8,0,2] [12] [] t206973 = true := by
  decide +kernel
def t206972 : CertTree := (.conflictDup 3 6 6 8)
theorem t206972_ok : checkTreeNode 11 72 13 [3,4,0,12,1,5,8,10,9,2] [] [] t206972 = true := by
  decide +kernel
def t206971 : CertTree := (.conflictDup 0 3 7 9)
theorem t206971_ok : checkTreeNode 11 72 13 [3,4,12,0,1,5,8,10,9,2] [] [] t206971 = true := by
  decide +kernel
def t206970 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t206970_ok : checkTreeNode 11 72 13 [3,4,0,0,1,5,8,10,9,2] [12] [] t206970 = true := by
  decide +kernel
def t206969 : CertTree := (.advance 5 7 t219926)
theorem t206969_ok : checkTreeNode 11 72 13 [3,4,11,0,1,5,8,9,10,2] [] [] t206969 = true := by
  dsimp only [t206969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219926_ok]
  decide +kernel
def t206968 : CertTree := (.advance 8 10 t219925)
theorem t206968_ok : checkTreeNode 11 72 13 [3,4,0,8,1,5,12,10,11,2] [] [] t206968 = true := by
  dsimp only [t206968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219925_ok]
  decide +kernel
def t206967 : CertTree := (.conflictDup 2 5 7 9)
theorem t206967_ok : checkTreeNode 11 72 13 [3,4,12,8,1,5,0,10,11,2] [] [] t206967 = true := by
  decide +kernel
def t206966 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t206966_ok : checkTreeNode 11 72 13 [3,4,0,8,1,5,0,10,11,2] [12] [] t206966 = true := by
  decide +kernel
def t206965 : CertTree := (.branch false t219922 [(3,t219923),(6,t219924)])
theorem t206965_ok : checkTreeNode 11 72 13 [3,4,8,0,1,5,0,10,9,2] [] [] t206965 = true := by
  dsimp only [t206965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219922_ok,t219923_ok,t219924_ok]
  decide +kernel
def t182446 : CertTree := (.branch false t207017 [(2,t207018),(3,t207019),(6,t207020)])
theorem t182446_ok : checkTreeNode 11 72 12 [3,4,0,0,1,9,0,5,6,2] [] [] t182446 = true := by
  dsimp only [t182446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207017_ok,t207018_ok,t207019_ok,t207020_ok]
  decide +kernel
def t182445 : CertTree := (.branch false t207013 [(2,t207014),(5,t207015),(6,t207016)])
theorem t182445_ok : checkTreeNode 11 72 12 [3,4,0,9,1,0,0,5,6,2] [] [] t182445 = true := by
  dsimp only [t182445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207013_ok,t207014_ok,t207015_ok,t207016_ok]
  decide +kernel
def t182444 : CertTree := (.advance 8 10 t207012)
theorem t182444_ok : checkTreeNode 11 72 12 [3,4,0,8,1,0,6,5,10,2] [] [] t182444 = true := by
  dsimp only [t182444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207012_ok]
  decide +kernel
def t182443 : CertTree := (.conflictDup 0 3 8 10)
theorem t182443_ok : checkTreeNode 11 72 12 [3,4,6,0,1,8,0,5,11,2] [] [] t182443 = true := by
  decide +kernel
def t182442 : CertTree := (.branch false t207009 [(3,t207010),(8,t207011)])
theorem t182442_ok : checkTreeNode 11 72 12 [3,4,6,0,1,8,11,5,0,2] [] [] t182442 = true := by
  dsimp only [t182442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207009_ok,t207010_ok,t207011_ok]
  decide +kernel
def t182441 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t182441_ok : checkTreeNode 11 72 12 [3,4,6,11,1,8,0,5,0,2] [] [] t182441 = true := by
  decide +kernel
def t182440 : CertTree := (.dual 10000 [(667,p 0x54a4a0a90730839468a41852082902),(666,p 0x2a52504c739839ca2c520c2904),(1334,p 0xa4a439ce)] [])
theorem t182440_ok : checkTreeNode 11 72 12 [3,4,6,0,1,8,0,5,0,2] [11] [] t182440 = true := by
  decide +kernel
def t182439 : CertTree := (.branch false t207006 [(2,t207007),(5,t207008)])
theorem t182439_ok : checkTreeNode 11 72 12 [3,4,0,10,1,0,5,9,6,2] [] [] t182439 = true := by
  dsimp only [t182439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207006_ok,t207007_ok,t207008_ok]
  decide +kernel
def t182438 : CertTree := (.branch false t207003 [(2,t207004),(3,t207005)])
theorem t182438_ok : checkTreeNode 11 72 12 [3,4,0,0,1,9,5,11,6,2] [] [] t182438 = true := by
  dsimp only [t182438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207003_ok,t207004_ok,t207005_ok]
  decide +kernel
def t182437 : CertTree := (.advance 3 5 t207002)
theorem t182437_ok : checkTreeNode 11 72 12 [3,4,0,11,1,9,5,0,6,2] [] [] t182437 = true := by
  dsimp only [t182437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207002_ok]
  decide +kernel
def t182436 : CertTree := (.conflictDup 1 3 4 7)
theorem t182436_ok : checkTreeNode 11 72 12 [3,4,11,0,1,9,5,0,6,2] [] [] t182436 = true := by
  decide +kernel
def t182435 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t182435_ok : checkTreeNode 11 72 12 [3,4,0,0,1,9,5,0,6,2] [11] [] t182435 = true := by
  decide +kernel
def t182434 : CertTree := (.branch false t206999 [(2,t207000),(5,t207001)])
theorem t182434_ok : checkTreeNode 11 72 12 [3,4,0,9,1,0,5,11,6,2] [] [] t182434 = true := by
  dsimp only [t182434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206999_ok,t207000_ok,t207001_ok]
  decide +kernel
def t182433 : CertTree := (.advance 4 6 t206998)
theorem t182433_ok : checkTreeNode 11 72 12 [3,4,0,9,1,11,5,0,6,2] [] [] t182433 = true := by
  dsimp only [t182433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206998_ok]
  decide +kernel
def t182432 : CertTree := (.branch false t206995 [(5,t206996),(7,t206997)])
theorem t182432_ok : checkTreeNode 11 72 12 [3,4,11,9,1,0,5,0,6,2] [] [] t182432 = true := by
  dsimp only [t182432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206995_ok,t206996_ok,t206997_ok]
  decide +kernel
def t182431 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182431_ok : checkTreeNode 11 72 12 [3,4,0,9,1,0,5,0,6,2] [11] [] t182431 = true := by
  decide +kernel
def t182430 : CertTree := (.branch false t206992 [(5,t206993),(7,t206994)])
theorem t182430_ok : checkTreeNode 11 72 12 [3,4,9,10,1,0,5,0,6,2] [] [] t182430 = true := by
  dsimp only [t182430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206992_ok,t206993_ok,t206994_ok]
  decide +kernel
def t182429 : CertTree := (.advance 8 10 t206991)
theorem t182429_ok : checkTreeNode 11 72 12 [3,4,0,8,1,0,5,6,10,2] [] [] t182429 = true := by
  dsimp only [t182429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206991_ok]
  decide +kernel
def t182428 : CertTree := (.conflictDup 4 7 7 9)
theorem t182428_ok : checkTreeNode 11 72 12 [3,4,0,0,1,5,11,9,8,2] [] [] t182428 = true := by
  decide +kernel
def t182427 : CertTree := (.conflictDup 3 6 7 9)
theorem t182427_ok : checkTreeNode 11 72 12 [3,4,0,11,1,5,0,9,8,2] [] [] t182427 = true := by
  decide +kernel
def t182426 : CertTree := (.branch false t206988 [(3,t206989),(6,t206990)])
theorem t182426_ok : checkTreeNode 11 72 12 [3,4,11,0,1,5,0,9,8,2] [] [] t182426 = true := by
  dsimp only [t182426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206988_ok,t206989_ok,t206990_ok]
  decide +kernel
def t182425 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t182425_ok : checkTreeNode 11 72 12 [3,4,0,0,1,5,0,9,8,2] [11] [] t182425 = true := by
  decide +kernel
def t182424 : CertTree := (.branch false t206985 [(2,t206986),(3,t206987)])
theorem t182424_ok : checkTreeNode 11 72 12 [3,4,0,0,1,5,9,11,8,2] [] [] t182424 = true := by
  dsimp only [t182424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206985_ok,t206986_ok,t206987_ok]
  decide +kernel
def t182423 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t182423_ok : checkTreeNode 11 72 12 [3,4,0,11,1,5,9,0,8,2] [] [] t182423 = true := by
  decide +kernel
def t182422 : CertTree := (.conflictDup 1 3 4 7)
theorem t182422_ok : checkTreeNode 11 72 12 [3,4,11,0,1,5,9,0,8,2] [] [] t182422 = true := by
  decide +kernel
def t182421 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t182421_ok : checkTreeNode 11 72 12 [3,4,0,0,1,5,9,0,8,2] [11] [] t182421 = true := by
  decide +kernel
def t182420 : CertTree := (.branch false t206982 [(3,t206983),(6,t206984)])
theorem t182420_ok : checkTreeNode 11 72 12 [3,4,9,0,1,5,0,11,8,2] [] [] t182420 = true := by
  dsimp only [t182420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206982_ok,t206983_ok,t206984_ok]
  decide +kernel
def t182419 : CertTree := (.conflictDup 0 3 5 7)
theorem t182419_ok : checkTreeNode 11 72 12 [3,4,9,0,1,5,11,0,8,2] [] [] t182419 = true := by
  decide +kernel
def t182418 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t182418_ok : checkTreeNode 11 72 12 [3,4,9,11,1,5,0,0,8,2] [] [] t182418 = true := by
  decide +kernel
def t182417 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t182417_ok : checkTreeNode 11 72 12 [3,4,9,0,1,5,0,0,8,2] [11] [] t182417 = true := by
  decide +kernel
def t182416 : CertTree := (.branch false t206979 [(2,t206980),(3,t206981)])
theorem t182416_ok : checkTreeNode 11 72 12 [3,4,0,0,1,5,10,8,9,2] [] [] t182416 = true := by
  dsimp only [t182416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206979_ok,t206980_ok,t206981_ok]
  decide +kernel
def t182415 : CertTree := (.conflictDup 3 5 8 10)
theorem t182415_ok : checkTreeNode 11 72 12 [3,4,0,11,1,5,9,8,10,2] [] [] t182415 = true := by
  decide +kernel
def t182414 : CertTree := (.conflictDup 0 3 7 9)
theorem t182414_ok : checkTreeNode 11 72 12 [3,4,11,0,1,5,9,8,10,2] [] [] t182414 = true := by
  decide +kernel
def t182413 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t182413_ok : checkTreeNode 11 72 12 [3,4,0,0,1,5,9,8,10,2] [11] [] t182413 = true := by
  decide +kernel
def t182412 : CertTree := (.branch false t206976 [(2,t206977),(6,t206978)])
theorem t182412_ok : checkTreeNode 11 72 12 [3,4,0,9,1,5,0,8,11,2] [] [] t182412 = true := by
  dsimp only [t182412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206976_ok,t206977_ok,t206978_ok]
  decide +kernel
def t182411 : CertTree := (.branch false t206973 [(2,t206974),(8,t206975)])
theorem t182411_ok : checkTreeNode 11 72 12 [3,4,0,9,1,5,11,8,0,2] [] [] t182411 = true := by
  dsimp only [t182411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206973_ok,t206974_ok,t206975_ok]
  decide +kernel
def t182410 : CertTree := (.conflictDup 1 3 3 6)
theorem t182410_ok : checkTreeNode 11 72 12 [3,4,11,9,1,5,0,8,0,2] [] [] t182410 = true := by
  decide +kernel
def t182409 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t182409_ok : checkTreeNode 11 72 12 [3,4,0,9,1,5,0,8,0,2] [11] [] t182409 = true := by
  decide +kernel
def t182408 : CertTree := (.conflictDup 0 3 5 7)
theorem t182408_ok : checkTreeNode 11 72 12 [3,4,9,0,1,5,11,8,10,2] [] [] t182408 = true := by
  decide +kernel
def t182407 : CertTree := (.conflictDup 3 5 8 10)
theorem t182407_ok : checkTreeNode 11 72 12 [3,4,9,11,1,5,0,8,10,2] [] [] t182407 = true := by
  decide +kernel
def t182406 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t182406_ok : checkTreeNode 11 72 12 [3,4,9,0,1,5,0,8,10,2] [11] [] t182406 = true := by
  decide +kernel
def t182405 : CertTree := (.branch false t206970 [(2,t206971),(3,t206972)])
theorem t182405_ok : checkTreeNode 11 72 12 [3,4,0,0,1,5,8,10,9,2] [] [] t182405 = true := by
  dsimp only [t182405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206970_ok,t206971_ok,t206972_ok]
  decide +kernel
def t182404 : CertTree := (.conflictDup 3 5 8 10)
theorem t182404_ok : checkTreeNode 11 72 12 [3,4,0,11,1,5,8,9,10,2] [] [] t182404 = true := by
  decide +kernel
def t182403 : CertTree := (.advance 8 10 t206969)
theorem t182403_ok : checkTreeNode 11 72 12 [3,4,11,0,1,5,8,9,10,2] [] [] t182403 = true := by
  dsimp only [t182403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206969_ok]
  decide +kernel
def t182402 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t182402_ok : checkTreeNode 11 72 12 [3,4,0,0,1,5,8,9,10,2] [11] [] t182402 = true := by
  decide +kernel
def t182401 : CertTree := (.branch false t206966 [(2,t206967),(6,t206968)])
theorem t182401_ok : checkTreeNode 11 72 12 [3,4,0,8,1,5,0,10,11,2] [] [] t182401 = true := by
  dsimp only [t182401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206966_ok,t206967_ok,t206968_ok]
  decide +kernel
def t182400 : CertTree := (.dual 13 [(1,p 0x15292814938a498524a3c618830c2)] [])
theorem t182400_ok : checkTreeNode 11 72 12 [3,4,0,8,1,5,11,10,0,2] [] [] t182400 = true := by
  decide +kernel
def t182399 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t182399_ok : checkTreeNode 11 72 12 [3,4,11,8,1,5,0,10,0,2] [] [] t182399 = true := by
  decide +kernel
def t182398 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t182398_ok : checkTreeNode 11 72 12 [3,4,0,8,1,5,0,10,0,2] [11] [] t182398 = true := by
  decide +kernel
def t182397 : CertTree := (.advance 1 3 t206965)
theorem t182397_ok : checkTreeNode 11 72 12 [3,4,8,0,1,5,0,10,9,2] [] [] t182397 = true := by
  dsimp only [t182397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206965_ok]
  decide +kernel
def t149356 : CertTree := (.conflictDup 4 6 7 9)
theorem t149356_ok : checkTreeNode 11 72 11 [3,4,0,0,1,10,9,5,6,2] [] [] t149356 = true := by
  decide +kernel
def t149355 : CertTree := (.conflictDup 3 5 7 9)
theorem t149355_ok : checkTreeNode 11 72 11 [3,4,0,10,1,0,9,5,6,2] [] [] t149355 = true := by
  decide +kernel
def t149354 : CertTree := (.conflictDup 1 3 6 8)
theorem t149354_ok : checkTreeNode 11 72 11 [3,4,10,0,1,0,9,5,6,2] [] [] t149354 = true := by
  decide +kernel
def t149353 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t149353_ok : checkTreeNode 11 72 11 [3,4,0,0,1,0,9,5,6,2] [10] [] t149353 = true := by
  decide +kernel
def t149352 : CertTree := (.advance 7 9 t182446)
theorem t149352_ok : checkTreeNode 11 72 11 [3,4,0,0,1,9,0,5,6,2] [] [] t149352 = true := by
  dsimp only [t149352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182446_ok]
  decide +kernel
def t149351 : CertTree := (.advance 7 9 t182445)
theorem t149351_ok : checkTreeNode 11 72 11 [3,4,0,9,1,0,0,5,6,2] [] [] t149351 = true := by
  dsimp only [t149351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182445_ok]
  decide +kernel
def t149350 : CertTree := (.conflictDup 4 7 7 9)
theorem t149350_ok : checkTreeNode 11 72 11 [3,4,0,0,1,8,6,5,10,2] [] [] t149350 = true := by
  decide +kernel
def t149349 : CertTree := (.conflictDup 3 5 6 8)
theorem t149349_ok : checkTreeNode 11 72 11 [3,4,0,10,1,8,6,5,0,2] [] [] t149349 = true := by
  decide +kernel
def t149348 : CertTree := (.conflictDup 1 3 5 7)
theorem t149348_ok : checkTreeNode 11 72 11 [3,4,10,0,1,8,6,5,0,2] [] [] t149348 = true := by
  decide +kernel
def t149347 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t149347_ok : checkTreeNode 11 72 11 [3,4,0,0,1,8,6,5,0,2] [10] [] t149347 = true := by
  decide +kernel
def t149346 : CertTree := (.advance 6 8 t182444)
theorem t149346_ok : checkTreeNode 11 72 11 [3,4,0,8,1,0,6,5,10,2] [] [] t149346 = true := by
  dsimp only [t149346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182444_ok]
  decide +kernel
def t149345 : CertTree := (.conflictDup 4 6 6 8)
theorem t149345_ok : checkTreeNode 11 72 11 [3,4,0,8,1,10,6,5,0,2] [] [] t149345 = true := by
  decide +kernel
def t149344 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t149344_ok : checkTreeNode 11 72 11 [3,4,10,8,1,0,6,5,0,2] [] [] t149344 = true := by
  decide +kernel
def t149343 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t149343_ok : checkTreeNode 11 72 11 [3,4,0,8,1,0,6,5,0,2] [10] [] t149343 = true := by
  decide +kernel
def t149342 : CertTree := (.branch false t182440 [(3,t182441),(6,t182442),(8,t182443)])
theorem t149342_ok : checkTreeNode 11 72 11 [3,4,6,0,1,8,0,5,0,2] [] [] t149342 = true := by
  dsimp only [t149342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182440_ok,t182441_ok,t182442_ok,t182443_ok]
  decide +kernel
def t149341 : CertTree := (.conflictDup 5 7 7 9)
theorem t149341_ok : checkTreeNode 11 72 11 [3,4,0,0,1,10,5,9,6,2] [] [] t149341 = true := by
  decide +kernel
def t149340 : CertTree := (.advance 3 5 t182439)
theorem t149340_ok : checkTreeNode 11 72 11 [3,4,0,10,1,0,5,9,6,2] [] [] t149340 = true := by
  dsimp only [t149340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182439_ok]
  decide +kernel
def t149339 : CertTree := (.conflictDup 0 3 7 10)
theorem t149339_ok : checkTreeNode 11 72 11 [3,4,10,0,1,0,5,9,6,2] [] [] t149339 = true := by
  decide +kernel
def t149338 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t149338_ok : checkTreeNode 11 72 11 [3,4,0,0,1,0,5,9,6,2] [10] [] t149338 = true := by
  decide +kernel
def t149337 : CertTree := (.branch false t182435 [(2,t182436),(3,t182437),(7,t182438)])
theorem t149337_ok : checkTreeNode 11 72 11 [3,4,0,0,1,9,5,0,6,2] [] [] t149337 = true := by
  dsimp only [t149337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182435_ok,t182436_ok,t182437_ok,t182438_ok]
  decide +kernel
def t149336 : CertTree := (.branch false t182431 [(2,t182432),(5,t182433),(7,t182434)])
theorem t149336_ok : checkTreeNode 11 72 11 [3,4,0,9,1,0,5,0,6,2] [] [] t149336 = true := by
  dsimp only [t149336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182431_ok,t182432_ok,t182433_ok,t182434_ok]
  decide +kernel
def t149335 : CertTree := (.conflictDup 0 3 7 9)
theorem t149335_ok : checkTreeNode 11 72 11 [3,4,9,0,1,0,5,10,6,2] [] [] t149335 = true := by
  decide +kernel
def t149334 : CertTree := (.conflictDup 0 3 4 7)
theorem t149334_ok : checkTreeNode 11 72 11 [3,4,9,0,1,10,5,0,6,2] [] [] t149334 = true := by
  decide +kernel
def t149333 : CertTree := (.advance 3 5 t182430)
theorem t149333_ok : checkTreeNode 11 72 11 [3,4,9,10,1,0,5,0,6,2] [] [] t149333 = true := by
  dsimp only [t149333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182430_ok]
  decide +kernel
def t149332 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t149332_ok : checkTreeNode 11 72 11 [3,4,9,0,1,0,5,0,6,2] [10] [] t149332 = true := by
  decide +kernel
def t149331 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t149331_ok : checkTreeNode 11 72 11 [3,4,0,0,1,8,5,6,10,2] [] [] t149331 = true := by
  decide +kernel
def t149330 : CertTree := (.conflictDup 3 5 6 8)
theorem t149330_ok : checkTreeNode 11 72 11 [3,4,0,10,1,8,5,6,0,2] [] [] t149330 = true := by
  decide +kernel
def t149329 : CertTree := (.conflictDup 1 3 4 7)
theorem t149329_ok : checkTreeNode 11 72 11 [3,4,10,0,1,8,5,6,0,2] [] [] t149329 = true := by
  decide +kernel
def t149328 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t149328_ok : checkTreeNode 11 72 11 [3,4,0,0,1,8,5,6,0,2] [10] [] t149328 = true := by
  decide +kernel
def t149327 : CertTree := (.advance 6 8 t182429)
theorem t149327_ok : checkTreeNode 11 72 11 [3,4,0,8,1,0,5,6,10,2] [] [] t149327 = true := by
  dsimp only [t149327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182429_ok]
  decide +kernel
def t149326 : CertTree := (.conflictDup 4 6 6 8)
theorem t149326_ok : checkTreeNode 11 72 11 [3,4,0,8,1,10,5,6,0,2] [] [] t149326 = true := by
  decide +kernel
def t149325 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t149325_ok : checkTreeNode 11 72 11 [3,4,10,8,1,0,5,6,0,2] [] [] t149325 = true := by
  decide +kernel
def t149324 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t149324_ok : checkTreeNode 11 72 11 [3,4,0,8,1,0,5,6,0,2] [10] [] t149324 = true := by
  decide +kernel
def t149323 : CertTree := (.branch false t182425 [(2,t182426),(3,t182427),(6,t182428)])
theorem t149323_ok : checkTreeNode 11 72 11 [3,4,0,0,1,5,0,9,8,2] [] [] t149323 = true := by
  dsimp only [t149323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182425_ok,t182426_ok,t182427_ok,t182428_ok]
  decide +kernel
def t149322 : CertTree := (.branch false t182421 [(2,t182422),(3,t182423),(7,t182424)])
theorem t149322_ok : checkTreeNode 11 72 11 [3,4,0,0,1,5,9,0,8,2] [] [] t149322 = true := by
  dsimp only [t149322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182421_ok,t182422_ok,t182423_ok,t182424_ok]
  decide +kernel
def t149321 : CertTree := (.branch false t182417 [(3,t182418),(6,t182419),(7,t182420)])
theorem t149321_ok : checkTreeNode 11 72 11 [3,4,9,0,1,5,0,0,8,2] [] [] t149321 = true := by
  dsimp only [t149321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182417_ok,t182418_ok,t182419_ok,t182420_ok]
  decide +kernel
def t149320 : CertTree := (.advance 8 10 t182416)
theorem t149320_ok : checkTreeNode 11 72 11 [3,4,0,0,1,5,10,8,9,2] [] [] t149320 = true := by
  dsimp only [t149320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182416_ok]
  decide +kernel
def t149319 : CertTree := (.conflictDup 3 5 8 10)
theorem t149319_ok : checkTreeNode 11 72 11 [3,4,0,10,1,5,0,8,9,2] [] [] t149319 = true := by
  decide +kernel
def t149318 : CertTree := (.conflictDup 0 3 7 9)
theorem t149318_ok : checkTreeNode 11 72 11 [3,4,10,0,1,5,0,8,9,2] [] [] t149318 = true := by
  decide +kernel
def t149317 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t149317_ok : checkTreeNode 11 72 11 [3,4,0,0,1,5,0,8,9,2] [10] [] t149317 = true := by
  decide +kernel
def t149316 : CertTree := (.branch false t182413 [(2,t182414),(3,t182415)])
theorem t149316_ok : checkTreeNode 11 72 11 [3,4,0,0,1,5,9,8,10,2] [] [] t149316 = true := by
  dsimp only [t149316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182413_ok,t182414_ok,t182415_ok]
  decide +kernel
def t149315 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(2308,p 0x4a52)] [])
theorem t149315_ok : checkTreeNode 11 72 11 [3,4,0,10,1,5,9,8,0,2] [] [] t149315 = true := by
  decide +kernel
def t149314 : CertTree := (.conflictDup 0 3 6 8)
theorem t149314_ok : checkTreeNode 11 72 11 [3,4,10,0,1,5,9,8,0,2] [] [] t149314 = true := by
  decide +kernel
def t149313 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t149313_ok : checkTreeNode 11 72 11 [3,4,0,0,1,5,9,8,0,2] [10] [] t149313 = true := by
  decide +kernel
def t149312 : CertTree := (.branch false t182409 [(2,t182410),(6,t182411),(8,t182412)])
theorem t149312_ok : checkTreeNode 11 72 11 [3,4,0,9,1,5,0,8,0,2] [] [] t149312 = true := by
  dsimp only [t149312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182409_ok,t182410_ok,t182411_ok,t182412_ok]
  decide +kernel
def t149311 : CertTree := (.branch false t182406 [(3,t182407),(6,t182408)])
theorem t149311_ok : checkTreeNode 11 72 11 [3,4,9,0,1,5,0,8,10,2] [] [] t149311 = true := by
  dsimp only [t149311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182406_ok,t182407_ok,t182408_ok]
  decide +kernel
def t149310 : CertTree := (.conflictDup 0 3 4 7)
theorem t149310_ok : checkTreeNode 11 72 11 [3,4,9,0,1,5,10,8,0,2] [] [] t149310 = true := by
  decide +kernel
def t149309 : CertTree := (.conflictDup 0 3 3 6)
theorem t149309_ok : checkTreeNode 11 72 11 [3,4,9,10,1,5,0,8,0,2] [] [] t149309 = true := by
  decide +kernel
def t149308 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t149308_ok : checkTreeNode 11 72 11 [3,4,9,0,1,5,0,8,0,2] [10] [] t149308 = true := by
  decide +kernel
def t149307 : CertTree := (.advance 8 10 t182405)
theorem t149307_ok : checkTreeNode 11 72 11 [3,4,0,0,1,5,8,10,9,2] [] [] t149307 = true := by
  dsimp only [t149307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182405_ok]
  decide +kernel
def t149306 : CertTree := (.conflictDup 3 5 8 10)
theorem t149306_ok : checkTreeNode 11 72 11 [3,4,0,10,1,5,8,0,9,2] [] [] t149306 = true := by
  decide +kernel
def t149305 : CertTree := (.conflictDup 1 3 4 7)
theorem t149305_ok : checkTreeNode 11 72 11 [3,4,10,0,1,5,8,0,9,2] [] [] t149305 = true := by
  decide +kernel
def t149304 : CertTree := (.dual 11 [(1,p 0x15290710830d24418818c2),(2,p 0x890838b1c318818c2)] [])
theorem t149304_ok : checkTreeNode 11 72 11 [3,4,0,0,1,5,8,0,9,2] [10] [] t149304 = true := by
  decide +kernel
def t149303 : CertTree := (.branch false t182402 [(2,t182403),(3,t182404)])
theorem t149303_ok : checkTreeNode 11 72 11 [3,4,0,0,1,5,8,9,10,2] [] [] t149303 = true := by
  dsimp only [t149303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182402_ok,t182403_ok,t182404_ok]
  decide +kernel
def t149302 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(1154,p 0x5252)] [])
theorem t149302_ok : checkTreeNode 11 72 11 [3,4,0,10,1,5,8,9,0,2] [] [] t149302 = true := by
  decide +kernel
def t149301 : CertTree := (.conflictDup 0 3 6 8)
theorem t149301_ok : checkTreeNode 11 72 11 [3,4,10,0,1,5,8,9,0,2] [] [] t149301 = true := by
  decide +kernel
def t149300 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t149300_ok : checkTreeNode 11 72 11 [3,4,0,0,1,5,8,9,0,2] [10] [] t149300 = true := by
  decide +kernel
def t149299 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t149299_ok : checkTreeNode 11 72 11 [3,4,0,8,1,5,0,0,10,2] [] [] t149299 = true := by
  decide +kernel
def t149298 : CertTree := (.branch false t182398 [(2,t182399),(6,t182400),(8,t182401)])
theorem t149298_ok : checkTreeNode 11 72 11 [3,4,0,8,1,5,0,10,0,2] [] [] t149298 = true := by
  dsimp only [t149298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182398_ok,t182399_ok,t182400_ok,t182401_ok]
  decide +kernel
def t149297 : CertTree := (.dual 16 [(1,p 0x555290714830a41442083c618830c2),(3,p 0x54842018c6)] [])
theorem t149297_ok : checkTreeNode 11 72 11 [3,4,0,8,1,5,10,0,0,2] [] [] t149297 = true := by
  decide +kernel
def t149296 : CertTree := (.conflictDup 1 3 3 6)
theorem t149296_ok : checkTreeNode 11 72 11 [3,4,10,8,1,5,0,0,0,2] [] [] t149296 = true := by
  decide +kernel
def t149295 : CertTree := (.dual 9998 [(571,p 0xaaaa94730a39439c834618830c2),(858,p 0x5553c739839ca1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t149295_ok : checkTreeNode 11 72 11 [3,4,0,8,1,5,0,0,0,2] [10] [] t149295 = true := by
  decide +kernel
def t149294 : CertTree := (.advance 8 10 t182397)
theorem t149294_ok : checkTreeNode 11 72 11 [3,4,8,0,1,5,0,10,9,2] [] [] t149294 = true := by
  dsimp only [t149294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182397_ok]
  decide +kernel
def t149293 : CertTree := (.conflictDup 0 3 5 7)
theorem t149293_ok : checkTreeNode 11 72 11 [3,4,8,0,1,5,10,0,9,2] [] [] t149293 = true := by
  decide +kernel
def t149292 : CertTree := (.conflictDup 3 5 8 10)
theorem t149292_ok : checkTreeNode 11 72 11 [3,4,8,10,1,5,0,0,9,2] [] [] t149292 = true := by
  decide +kernel
def t149291 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t149291_ok : checkTreeNode 11 72 11 [3,4,8,0,1,5,0,0,9,2] [10] [] t149291 = true := by
  decide +kernel
def t149290 : CertTree := (.conflictDup 1 3 8 10)
theorem t149290_ok : checkTreeNode 11 72 11 [3,4,8,0,1,5,0,9,10,2] [] [] t149290 = true := by
  decide +kernel
def t149289 : CertTree := (.conflictDup 0 3 5 7)
theorem t149289_ok : checkTreeNode 11 72 11 [3,4,8,0,1,5,10,9,0,2] [] [] t149289 = true := by
  decide +kernel
def t149288 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t149288_ok : checkTreeNode 11 72 11 [3,4,8,10,1,5,0,9,0,2] [] [] t149288 = true := by
  decide +kernel
def t149287 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t149287_ok : checkTreeNode 11 72 11 [3,4,8,0,1,5,0,9,0,2] [10] [] t149287 = true := by
  decide +kernel
def t110166 : CertTree := (.branch false t149353 [(2,t149354),(3,t149355),(5,t149356)])
theorem t110166_ok : checkTreeNode 11 72 10 [3,4,0,0,1,0,9,5,6,2] [] [] t110166 = true := by
  dsimp only [t110166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149353_ok,t149354_ok,t149355_ok,t149356_ok]
  decide +kernel
def t110165 : CertTree := (.advance 4 6 t149352)
theorem t110165_ok : checkTreeNode 11 72 10 [3,4,0,0,1,9,0,5,6,2] [] [] t110165 = true := by
  dsimp only [t110165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149352_ok]
  decide +kernel
def t110164 : CertTree := (.advance 3 5 t149351)
theorem t110164_ok : checkTreeNode 11 72 10 [3,4,0,9,1,0,0,5,6,2] [] [] t110164 = true := by
  dsimp only [t110164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149351_ok]
  decide +kernel
def t110163 : CertTree := (.conflictDup 1 3 7 10)
theorem t110163_ok : checkTreeNode 11 72 10 [3,4,9,0,1,0,0,5,6,2] [] [] t110163 = true := by
  decide +kernel
def t110162 : CertTree := (.dual 16 [(1,p 0x2a992628d34518828c2),(2,p 0x1334631458e18c4),(1,p 0xd18c51618c6),(1,p 0x18c6)] [])
theorem t110162_ok : checkTreeNode 11 72 10 [3,4,0,0,1,0,0,5,6,2] [9] [] t110162 = true := by
  decide +kernel
def t110161 : CertTree := (.conflictDup 4 6 8 10)
theorem t110161_ok : checkTreeNode 11 72 10 [3,4,0,0,1,9,6,5,8,2] [] [] t110161 = true := by
  decide +kernel
def t110160 : CertTree := (.conflictDup 3 5 8 10)
theorem t110160_ok : checkTreeNode 11 72 10 [3,4,0,9,1,0,6,5,8,2] [] [] t110160 = true := by
  decide +kernel
def t110159 : CertTree := (.conflictDup 1 3 7 9)
theorem t110159_ok : checkTreeNode 11 72 10 [3,4,9,0,1,0,6,5,8,2] [] [] t110159 = true := by
  decide +kernel
def t110158 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110158_ok : checkTreeNode 11 72 10 [3,4,0,0,1,0,6,5,8,2] [9] [] t110158 = true := by
  decide +kernel
def t110157 : CertTree := (.branch false t149347 [(2,t149348),(3,t149349),(8,t149350)])
theorem t110157_ok : checkTreeNode 11 72 10 [3,4,0,0,1,8,6,5,0,2] [] [] t110157 = true := by
  dsimp only [t110157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149347_ok,t149348_ok,t149349_ok,t149350_ok]
  decide +kernel
def t110156 : CertTree := (.branch false t149343 [(2,t149344),(5,t149345),(8,t149346)])
theorem t110156_ok : checkTreeNode 11 72 10 [3,4,0,8,1,0,6,5,0,2] [] [] t110156 = true := by
  dsimp only [t110156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149343_ok,t149344_ok,t149345_ok,t149346_ok]
  decide +kernel
def t110155 : CertTree := (.conflictDup 6 8 8 10)
theorem t110155_ok : checkTreeNode 11 72 10 [3,4,8,0,1,0,6,5,9,2] [] [] t110155 = true := by
  decide +kernel
def t110154 : CertTree := (.conflictDup 0 3 5 7)
theorem t110154_ok : checkTreeNode 11 72 10 [3,4,8,0,1,9,6,5,0,2] [] [] t110154 = true := by
  decide +kernel
def t110153 : CertTree := (.dual 13 [(1,p 0x54a4a0524e4483143188),(1,p 0x2a5250292722418a)] [])
theorem t110153_ok : checkTreeNode 11 72 10 [3,4,8,9,1,0,6,5,0,2] [] [] t110153 = true := by
  decide +kernel
def t110152 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t110152_ok : checkTreeNode 11 72 10 [3,4,8,0,1,0,6,5,0,2] [9] [] t110152 = true := by
  decide +kernel
def t110151 : CertTree := (.advance 1 3 t149342)
theorem t110151_ok : checkTreeNode 11 72 10 [3,4,6,0,1,8,0,5,0,2] [] [] t110151 = true := by
  dsimp only [t110151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149342_ok]
  decide +kernel
def t110150 : CertTree := (.branch false t149338 [(2,t149339),(3,t149340),(5,t149341)])
theorem t110150_ok : checkTreeNode 11 72 10 [3,4,0,0,1,0,5,9,6,2] [] [] t110150 = true := by
  dsimp only [t110150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149338_ok,t149339_ok,t149340_ok,t149341_ok]
  decide +kernel
def t110149 : CertTree := (.advance 4 6 t149337)
theorem t110149_ok : checkTreeNode 11 72 10 [3,4,0,0,1,9,5,0,6,2] [] [] t110149 = true := by
  dsimp only [t110149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149337_ok]
  decide +kernel
def t110148 : CertTree := (.advance 3 5 t149336)
theorem t110148_ok : checkTreeNode 11 72 10 [3,4,0,9,1,0,5,0,6,2] [] [] t110148 = true := by
  dsimp only [t110148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149336_ok]
  decide +kernel
def t110147 : CertTree := (.branch false t149332 [(3,t149333),(5,t149334),(7,t149335)])
theorem t110147_ok : checkTreeNode 11 72 10 [3,4,9,0,1,0,5,0,6,2] [] [] t110147 = true := by
  dsimp only [t110147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149332_ok,t149333_ok,t149334_ok,t149335_ok]
  decide +kernel
def t110146 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x54841c78e628b1c318818c2)] [])
theorem t110146_ok : checkTreeNode 11 72 10 [3,4,0,0,1,0,5,0,6,2] [9] [] t110146 = true := by
  decide +kernel
def t110145 : CertTree := (.conflictDup 4 6 8 10)
theorem t110145_ok : checkTreeNode 11 72 10 [3,4,0,0,1,9,5,6,8,2] [] [] t110145 = true := by
  decide +kernel
def t110144 : CertTree := (.conflictDup 3 5 8 10)
theorem t110144_ok : checkTreeNode 11 72 10 [3,4,0,9,1,0,5,6,8,2] [] [] t110144 = true := by
  decide +kernel
def t110143 : CertTree := (.conflictDup 0 3 7 10)
theorem t110143_ok : checkTreeNode 11 72 10 [3,4,9,0,1,0,5,6,8,2] [] [] t110143 = true := by
  decide +kernel
def t110142 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110142_ok : checkTreeNode 11 72 10 [3,4,0,0,1,0,5,6,8,2] [9] [] t110142 = true := by
  decide +kernel
def t110141 : CertTree := (.branch false t149328 [(2,t149329),(3,t149330),(8,t149331)])
theorem t110141_ok : checkTreeNode 11 72 10 [3,4,0,0,1,8,5,6,0,2] [] [] t110141 = true := by
  dsimp only [t110141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149328_ok,t149329_ok,t149330_ok,t149331_ok]
  decide +kernel
def t110140 : CertTree := (.branch false t149324 [(2,t149325),(5,t149326),(8,t149327)])
theorem t110140_ok : checkTreeNode 11 72 10 [3,4,0,8,1,0,5,6,0,2] [] [] t110140 = true := by
  dsimp only [t110140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149324_ok,t149325_ok,t149326_ok,t149327_ok]
  decide +kernel
def t110139 : CertTree := (.conflictDup 6 8 8 10)
theorem t110139_ok : checkTreeNode 11 72 10 [3,4,8,0,1,0,5,6,9,2] [] [] t110139 = true := by
  decide +kernel
def t110138 : CertTree := (.conflictDup 0 3 4 7)
theorem t110138_ok : checkTreeNode 11 72 10 [3,4,8,0,1,9,5,6,0,2] [] [] t110138 = true := by
  decide +kernel
def t110137 : CertTree := (.dual 13 [(1,p 0x54a4a0524e4483143188),(1,p 0x2a5250292722418a)] [])
theorem t110137_ok : checkTreeNode 11 72 10 [3,4,8,9,1,0,5,6,0,2] [] [] t110137 = true := by
  decide +kernel
def t110136 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t110136_ok : checkTreeNode 11 72 10 [3,4,8,0,1,0,5,6,0,2] [9] [] t110136 = true := by
  decide +kernel
def t110135 : CertTree := (.advance 8 10 t149323)
theorem t110135_ok : checkTreeNode 11 72 10 [3,4,0,0,1,5,0,9,8,2] [] [] t110135 = true := by
  dsimp only [t110135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149323_ok]
  decide +kernel
def t110134 : CertTree := (.advance 8 10 t149322)
theorem t110134_ok : checkTreeNode 11 72 10 [3,4,0,0,1,5,9,0,8,2] [] [] t110134 = true := by
  dsimp only [t110134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149322_ok]
  decide +kernel
def t110133 : CertTree := (.conflictDup 3 5 8 10)
theorem t110133_ok : checkTreeNode 11 72 10 [3,4,0,9,1,5,0,0,8,2] [] [] t110133 = true := by
  decide +kernel
def t110132 : CertTree := (.advance 8 10 t149321)
theorem t110132_ok : checkTreeNode 11 72 10 [3,4,9,0,1,5,0,0,8,2] [] [] t110132 = true := by
  dsimp only [t110132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149321_ok]
  decide +kernel
def t110131 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t110131_ok : checkTreeNode 11 72 10 [3,4,0,0,1,5,0,0,8,2] [9] [] t110131 = true := by
  decide +kernel
def t110130 : CertTree := (.branch false t149317 [(2,t149318),(3,t149319),(6,t149320)])
theorem t110130_ok : checkTreeNode 11 72 10 [3,4,0,0,1,5,0,8,9,2] [] [] t110130 = true := by
  dsimp only [t110130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149317_ok,t149318_ok,t149319_ok,t149320_ok]
  decide +kernel
def t110129 : CertTree := (.branch false t149313 [(2,t149314),(3,t149315),(8,t149316)])
theorem t110129_ok : checkTreeNode 11 72 10 [3,4,0,0,1,5,9,8,0,2] [] [] t110129 = true := by
  dsimp only [t110129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149313_ok,t149314_ok,t149315_ok,t149316_ok]
  decide +kernel
def t110128 : CertTree := (.advance 3 5 t149312)
theorem t110128_ok : checkTreeNode 11 72 10 [3,4,0,9,1,5,0,8,0,2] [] [] t110128 = true := by
  dsimp only [t110128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149312_ok]
  decide +kernel
def t110127 : CertTree := (.branch false t149308 [(3,t149309),(6,t149310),(8,t149311)])
theorem t110127_ok : checkTreeNode 11 72 10 [3,4,9,0,1,5,0,8,0,2] [] [] t110127 = true := by
  dsimp only [t110127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149308_ok,t149309_ok,t149310_ok,t149311_ok]
  decide +kernel
def t110126 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t110126_ok : checkTreeNode 11 72 10 [3,4,0,0,1,5,0,8,0,2] [9] [] t110126 = true := by
  decide +kernel
def t110125 : CertTree := (.branch false t149304 [(2,t149305),(3,t149306),(7,t149307)])
theorem t110125_ok : checkTreeNode 11 72 10 [3,4,0,0,1,5,8,0,9,2] [] [] t110125 = true := by
  dsimp only [t110125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149304_ok,t149305_ok,t149306_ok,t149307_ok]
  decide +kernel
def t110124 : CertTree := (.branch false t149300 [(2,t149301),(3,t149302),(8,t149303)])
theorem t110124_ok : checkTreeNode 11 72 10 [3,4,0,0,1,5,8,9,0,2] [] [] t110124 = true := by
  dsimp only [t110124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149300_ok,t149301_ok,t149302_ok,t149303_ok]
  decide +kernel
def t110123 : CertTree := (.dual 16 [(1,p 0x555290714830a41442083c618830c2),(3,p 0x54842018c6)] [])
theorem t110123_ok : checkTreeNode 11 72 10 [3,4,0,9,1,5,8,0,0,2] [] [] t110123 = true := by
  decide +kernel
def t110122 : CertTree := (.conflictDup 1 3 5 7)
theorem t110122_ok : checkTreeNode 11 72 10 [3,4,9,0,1,5,8,0,0,2] [] [] t110122 = true := by
  decide +kernel
def t110121 : CertTree := (.dual 9998 [(571,p 0xaaa520e290614828f34618830c2),(858,p 0xa94840d1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t110121_ok : checkTreeNode 11 72 10 [3,4,0,0,1,5,8,0,0,2] [9] [] t110121 = true := by
  decide +kernel
def t110120 : CertTree := (.branch false t149295 [(2,t149296),(6,t149297),(7,t149298),(8,t149299)])
theorem t110120_ok : checkTreeNode 11 72 10 [3,4,0,8,1,5,0,0,0,2] [] [] t110120 = true := by
  dsimp only [t110120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149295_ok,t149296_ok,t149297_ok,t149298_ok,t149299_ok]
  decide +kernel
def t110119 : CertTree := (.branch false t149291 [(3,t149292),(6,t149293),(7,t149294)])
theorem t110119_ok : checkTreeNode 11 72 10 [3,4,8,0,1,5,0,0,9,2] [] [] t110119 = true := by
  dsimp only [t110119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149291_ok,t149292_ok,t149293_ok,t149294_ok]
  decide +kernel
def t110118 : CertTree := (.branch false t149287 [(3,t149288),(6,t149289),(8,t149290)])
theorem t110118_ok : checkTreeNode 11 72 10 [3,4,8,0,1,5,0,9,0,2] [] [] t110118 = true := by
  dsimp only [t110118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149287_ok,t149288_ok,t149289_ok,t149290_ok]
  decide +kernel
def t110117 : CertTree := (.conflictDup 0 3 4 7)
theorem t110117_ok : checkTreeNode 11 72 10 [3,4,8,0,1,5,9,0,0,2] [] [] t110117 = true := by
  decide +kernel
def t110116 : CertTree := (.conflictDup 0 3 3 6)
theorem t110116_ok : checkTreeNode 11 72 10 [3,4,8,9,1,5,0,0,0,2] [] [] t110116 = true := by
  decide +kernel
def t110115 : CertTree := (.dual 10000 [(667,p 0xaaaa90730839468a41852082902),(666,p 0x5554c739839ca2c520c2904),(1334,p 0xaa239ce)] [])
theorem t110115_ok : checkTreeNode 11 72 10 [3,4,8,0,1,5,0,0,0,2] [9] [] t110115 = true := by
  decide +kernel
def t70486 : CertTree := (.branch false t110162 [(2,t110163),(3,t110164),(5,t110165),(6,t110166)])
theorem t70486_ok : checkTreeNode 11 72 9 [3,4,0,0,1,0,0,5,6,2] [] [] t70486 = true := by
  dsimp only [t70486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110162_ok,t110163_ok,t110164_ok,t110165_ok,t110166_ok]
  decide +kernel
def t70485 : CertTree := (.branch false t110158 [(2,t110159),(3,t110160),(5,t110161)])
theorem t70485_ok : checkTreeNode 11 72 9 [3,4,0,0,1,0,6,5,8,2] [] [] t70485 = true := by
  dsimp only [t70485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110158_ok,t110159_ok,t110160_ok,t110161_ok]
  decide +kernel
def t70484 : CertTree := (.advance 4 6 t110157)
theorem t70484_ok : checkTreeNode 11 72 9 [3,4,0,0,1,8,6,5,0,2] [] [] t70484 = true := by
  dsimp only [t70484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110157_ok]
  decide +kernel
def t70483 : CertTree := (.advance 3 5 t110156)
theorem t70483_ok : checkTreeNode 11 72 9 [3,4,0,8,1,0,6,5,0,2] [] [] t70483 = true := by
  dsimp only [t70483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110156_ok]
  decide +kernel
def t70482 : CertTree := (.branch false t110152 [(3,t110153),(5,t110154),(8,t110155)])
theorem t70482_ok : checkTreeNode 11 72 9 [3,4,8,0,1,0,6,5,0,2] [] [] t70482 = true := by
  dsimp only [t70482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110152_ok,t110153_ok,t110154_ok,t110155_ok]
  decide +kernel
def t70481 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t70481_ok : checkTreeNode 11 72 9 [3,4,0,0,1,0,6,5,0,2] [8] [] t70481 = true := by
  decide +kernel
def t70480 : CertTree := (.conflictDup 1 3 8 10)
theorem t70480_ok : checkTreeNode 11 72 9 [3,4,6,0,1,0,0,5,8,2] [] [] t70480 = true := by
  decide +kernel
def t70479 : CertTree := (.conflictDup 0 3 6 8)
theorem t70479_ok : checkTreeNode 11 72 9 [3,4,6,0,1,0,8,5,0,2] [] [] t70479 = true := by
  decide +kernel
def t70478 : CertTree := (.advance 4 6 t110151)
theorem t70478_ok : checkTreeNode 11 72 9 [3,4,6,0,1,8,0,5,0,2] [] [] t70478 = true := by
  dsimp only [t70478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110151_ok]
  decide +kernel
def t70477 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t70477_ok : checkTreeNode 11 72 9 [3,4,6,8,1,0,0,5,0,2] [] [] t70477 = true := by
  decide +kernel
def t70476 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t70476_ok : checkTreeNode 11 72 9 [3,4,6,0,1,0,0,5,0,2] [8] [] t70476 = true := by
  decide +kernel
def t70475 : CertTree := (.branch false t110146 [(2,t110147),(3,t110148),(5,t110149),(7,t110150)])
theorem t70475_ok : checkTreeNode 11 72 9 [3,4,0,0,1,0,5,0,6,2] [] [] t70475 = true := by
  dsimp only [t70475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110146_ok,t110147_ok,t110148_ok,t110149_ok,t110150_ok]
  decide +kernel
def t70474 : CertTree := (.branch false t110142 [(2,t110143),(3,t110144),(5,t110145)])
theorem t70474_ok : checkTreeNode 11 72 9 [3,4,0,0,1,0,5,6,8,2] [] [] t70474 = true := by
  dsimp only [t70474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110142_ok,t110143_ok,t110144_ok,t110145_ok]
  decide +kernel
def t70473 : CertTree := (.advance 4 6 t110141)
theorem t70473_ok : checkTreeNode 11 72 9 [3,4,0,0,1,8,5,6,0,2] [] [] t70473 = true := by
  dsimp only [t70473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110141_ok]
  decide +kernel
def t70472 : CertTree := (.advance 3 5 t110140)
theorem t70472_ok : checkTreeNode 11 72 9 [3,4,0,8,1,0,5,6,0,2] [] [] t70472 = true := by
  dsimp only [t70472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110140_ok]
  decide +kernel
def t70471 : CertTree := (.branch false t110136 [(3,t110137),(5,t110138),(8,t110139)])
theorem t70471_ok : checkTreeNode 11 72 9 [3,4,8,0,1,0,5,6,0,2] [] [] t70471 = true := by
  dsimp only [t70471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110136_ok,t110137_ok,t110138_ok,t110139_ok]
  decide +kernel
def t70470 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t70470_ok : checkTreeNode 11 72 9 [3,4,0,0,1,0,5,6,0,2] [8] [] t70470 = true := by
  decide +kernel
def t70469 : CertTree := (.conflictDup 1 3 8 10)
theorem t70469_ok : checkTreeNode 11 72 9 [3,4,6,0,1,0,5,0,8,2] [] [] t70469 = true := by
  decide +kernel
def t70468 : CertTree := (.conflictDup 0 3 6 8)
theorem t70468_ok : checkTreeNode 11 72 9 [3,4,6,0,1,0,5,8,0,2] [] [] t70468 = true := by
  decide +kernel
def t70467 : CertTree := (.conflictDup 0 3 5 7)
theorem t70467_ok : checkTreeNode 11 72 9 [3,4,6,0,1,8,5,0,0,2] [] [] t70467 = true := by
  decide +kernel
def t70466 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t70466_ok : checkTreeNode 11 72 9 [3,4,6,8,1,0,5,0,0,2] [] [] t70466 = true := by
  decide +kernel
def t70465 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t70465_ok : checkTreeNode 11 72 9 [3,4,6,0,1,0,5,0,0,2] [8] [] t70465 = true := by
  decide +kernel
def t70464 : CertTree := (.branch false t110131 [(2,t110132),(3,t110133),(6,t110134),(7,t110135)])
theorem t70464_ok : checkTreeNode 11 72 9 [3,4,0,0,1,5,0,0,8,2] [] [] t70464 = true := by
  dsimp only [t70464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110131_ok,t110132_ok,t110133_ok,t110134_ok,t110135_ok]
  decide +kernel
def t70463 : CertTree := (.branch false t110126 [(2,t110127),(3,t110128),(6,t110129),(8,t110130)])
theorem t70463_ok : checkTreeNode 11 72 9 [3,4,0,0,1,5,0,8,0,2] [] [] t70463 = true := by
  dsimp only [t70463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110126_ok,t110127_ok,t110128_ok,t110129_ok,t110130_ok]
  decide +kernel
def t70462 : CertTree := (.branch false t110121 [(2,t110122),(3,t110123),(7,t110124),(8,t110125)])
theorem t70462_ok : checkTreeNode 11 72 9 [3,4,0,0,1,5,8,0,0,2] [] [] t70462 = true := by
  dsimp only [t70462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110121_ok,t110122_ok,t110123_ok,t110124_ok,t110125_ok]
  decide +kernel
def t70461 : CertTree := (.advance 3 5 t110120)
theorem t70461_ok : checkTreeNode 11 72 9 [3,4,0,8,1,5,0,0,0,2] [] [] t70461 = true := by
  dsimp only [t70461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110120_ok]
  decide +kernel
def t70460 : CertTree := (.branch false t110115 [(3,t110116),(6,t110117),(7,t110118),(8,t110119)])
theorem t70460_ok : checkTreeNode 11 72 9 [3,4,8,0,1,5,0,0,0,2] [] [] t70460 = true := by
  dsimp only [t70460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110115_ok,t110116_ok,t110117_ok,t110118_ok,t110119_ok]
  decide +kernel
def t70459 : CertTree := (.dual 9998 [(571,p 0x1555528e614728f34618830c2),(858,p 0x1554f1ce60e728d1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t70459_ok : checkTreeNode 11 72 9 [3,4,0,0,1,5,0,0,0,2] [8] [] t70459 = true := by
  decide +kernel
def t38606 : CertTree := (.advance 8 10 t70486)
theorem t38606_ok : checkTreeNode 11 72 8 [3,4,0,0,1,0,0,5,6,2] [] [] t38606 = true := by
  dsimp only [t38606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70486_ok]
  decide +kernel
def t38605 : CertTree := (.branch false t70481 [(2,t70482),(3,t70483),(5,t70484),(8,t70485)])
theorem t38605_ok : checkTreeNode 11 72 8 [3,4,0,0,1,0,6,5,0,2] [] [] t38605 = true := by
  dsimp only [t38605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70481_ok,t70482_ok,t70483_ok,t70484_ok,t70485_ok]
  decide +kernel
def t38604 : CertTree := (.branch false t70476 [(3,t70477),(5,t70478),(6,t70479),(8,t70480)])
theorem t38604_ok : checkTreeNode 11 72 8 [3,4,6,0,1,0,0,5,0,2] [] [] t38604 = true := by
  dsimp only [t38604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70476_ok,t70477_ok,t70478_ok,t70479_ok,t70480_ok]
  decide +kernel
def t38603 : CertTree := (.advance 8 10 t70475)
theorem t38603_ok : checkTreeNode 11 72 8 [3,4,0,0,1,0,5,0,6,2] [] [] t38603 = true := by
  dsimp only [t38603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70475_ok]
  decide +kernel
def t38602 : CertTree := (.branch false t70470 [(2,t70471),(3,t70472),(5,t70473),(8,t70474)])
theorem t38602_ok : checkTreeNode 11 72 8 [3,4,0,0,1,0,5,6,0,2] [] [] t38602 = true := by
  dsimp only [t38602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70470_ok,t70471_ok,t70472_ok,t70473_ok,t70474_ok]
  decide +kernel
def t38601 : CertTree := (.branch false t70465 [(3,t70466),(5,t70467),(7,t70468),(8,t70469)])
theorem t38601_ok : checkTreeNode 11 72 8 [3,4,6,0,1,0,5,0,0,2] [] [] t38601 = true := by
  dsimp only [t38601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70465_ok,t70466_ok,t70467_ok,t70468_ok,t70469_ok]
  decide +kernel
def t38600 : CertTree := (.branch false t70459 [(2,t70460),(3,t70461),(6,t70462),(7,t70463),(8,t70464)])
theorem t38600_ok : checkTreeNode 11 72 8 [3,4,0,0,1,5,0,0,0,2] [] [] t38600 = true := by
  dsimp only [t38600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70459_ok,t70460_ok,t70461_ok,t70462_ok,t70463_ok,t70464_ok]
  decide +kernel
def t18528 : CertTree := (.advance 0 2 t38606)
theorem t18528_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,0,5,6,2] [] [] t18528 = true := by
  dsimp only [t18528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38606_ok]
  decide +kernel
def t18527 : CertTree := (.advance 0 2 t38605)
theorem t18527_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,6,5,0,2] [] [] t18527 = true := by
  dsimp only [t18527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38605_ok]
  decide +kernel
def t18526 : CertTree := (.conflictDup 0 2 4 6)
theorem t18526_ok : checkTreeNode 11 72 7 [3,4,0,0,1,6,0,5,0,2] [] [] t18526 = true := by
  decide +kernel
def t18525 : CertTree := (.conflictDup 0 2 3 5)
theorem t18525_ok : checkTreeNode 11 72 7 [3,4,0,6,1,0,0,5,0,2] [] [] t18525 = true := by
  decide +kernel
def t18524 : CertTree := (.advance 0 2 t38604)
theorem t18524_ok : checkTreeNode 11 72 7 [3,4,6,0,1,0,0,5,0,2] [] [] t18524 = true := by
  dsimp only [t18524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38604_ok]
  decide +kernel
def t18523 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t18523_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,0,5,0,2] [6] [] t18523 = true := by
  decide +kernel
def t18522 : CertTree := (.advance 0 2 t38603)
theorem t18522_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,5,0,6,2] [] [] t18522 = true := by
  dsimp only [t18522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38603_ok]
  decide +kernel
def t18521 : CertTree := (.advance 0 2 t38602)
theorem t18521_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,5,6,0,2] [] [] t18521 = true := by
  dsimp only [t18521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38602_ok]
  decide +kernel
def t18520 : CertTree := (.conflictDup 0 2 4 6)
theorem t18520_ok : checkTreeNode 11 72 7 [3,4,0,0,1,6,5,0,0,2] [] [] t18520 = true := by
  decide +kernel
def t18519 : CertTree := (.conflictDup 0 2 3 5)
theorem t18519_ok : checkTreeNode 11 72 7 [3,4,0,6,1,0,5,0,0,2] [] [] t18519 = true := by
  decide +kernel
def t18518 : CertTree := (.advance 0 2 t38601)
theorem t18518_ok : checkTreeNode 11 72 7 [3,4,6,0,1,0,5,0,0,2] [] [] t18518 = true := by
  dsimp only [t18518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38601_ok]
  decide +kernel
def t18517 : CertTree := (.dual 20 [(1,p 0x1554a41ca90628f34518828c2),(1,p 0x1554a41c88e628d2c418820c2),(1,p 0x54a42078c628b1c318818c2)] [])
theorem t18517_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,5,0,0,2] [6] [] t18517 = true := by
  decide +kernel
def t18516 : CertTree := (.advance 0 2 t38600)
theorem t18516_ok : checkTreeNode 11 72 7 [3,4,0,0,1,5,0,0,0,2] [] [] t18516 = true := by
  dsimp only [t18516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38600_ok]
  decide +kernel
def t6764 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e6962882),(2,p 0x2a52505511cc51a5922082),(2,p 0x2a52503cf18c51638e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t6764_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,0,4,0,2] [5] [] t6764 = true := by
  decide +kernel
def t6747 : CertTree := (.conflictDup 0 2 8 10)
theorem t6747_ok : checkTreeNode 11 72 6 [3,4,0,0,1,0,0,0,5,2] [] [] t6747 = true := by
  decide +kernel
def t6746 : CertTree := (.branch false t18523 [(2,t18524),(3,t18525),(5,t18526),(6,t18527),(8,t18528)])
theorem t6746_ok : checkTreeNode 11 72 6 [3,4,0,0,1,0,0,5,0,2] [] [] t6746 = true := by
  dsimp only [t6746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18523_ok,t18524_ok,t18525_ok,t18526_ok,t18527_ok,t18528_ok]
  decide +kernel
def t6745 : CertTree := (.branch false t18517 [(2,t18518),(3,t18519),(5,t18520),(7,t18521),(8,t18522)])
theorem t6745_ok : checkTreeNode 11 72 6 [3,4,0,0,1,0,5,0,0,2] [] [] t6745 = true := by
  dsimp only [t6745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18517_ok,t18518_ok,t18519_ok,t18520_ok,t18521_ok,t18522_ok]
  decide +kernel
def t6744 : CertTree := (.advance 4 6 t18516)
theorem t6744_ok : checkTreeNode 11 72 6 [3,4,0,0,1,5,0,0,0,2] [] [] t6744 = true := by
  dsimp only [t6744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18516_ok]
  decide +kernel
end Pure11L72
