import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224047 : CertTree := (.conflictDup 2 5 7 10)
theorem t224047_ok : checkTreeNode 11 72 15 [4,1,14,2,6,7,11,10,9,3] [] [] t224047 = true := by
  decide +kernel
def t224046 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224046_ok : checkTreeNode 11 72 15 [4,1,0,2,6,7,11,10,9,3] [14] [] t224046 = true := by
  decide +kernel
def t215732 : CertTree := (.conflictDup 1 5 7 10)
theorem t215732_ok : checkTreeNode 11 72 14 [4,1,13,2,6,9,11,12,7,3] [] [] t215732 = true := by
  decide +kernel
def t215731 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215731_ok : checkTreeNode 11 72 14 [4,1,0,2,6,9,11,12,7,3] [13] [] t215731 = true := by
  decide +kernel
def t215730 : CertTree := (.branch false t224046 [(2,t224047)])
theorem t215730_ok : checkTreeNode 11 72 14 [4,1,0,2,6,7,11,10,9,3] [] [] t215730 = true := by
  dsimp only [t215730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224046_ok,t224047_ok]
  decide +kernel
def t215687 : CertTree := (.conflictDup 2 5 7 10)
theorem t215687_ok : checkTreeNode 11 72 14 [3,1,13,2,8,7,9,12,6,5] [] [] t215687 = true := by
  decide +kernel
def t215686 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215686_ok : checkTreeNode 11 72 14 [3,1,0,2,8,7,9,12,6,5] [13] [] t215686 = true := by
  decide +kernel
def t215685 : CertTree := (.conflictDup 1 4 7 9)
theorem t215685_ok : checkTreeNode 11 72 14 [3,1,13,2,7,8,12,10,6,5] [] [] t215685 = true := by
  decide +kernel
def t215684 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215684_ok : checkTreeNode 11 72 14 [3,1,0,2,7,8,12,10,6,5] [13] [] t215684 = true := by
  decide +kernel
def t198991 : CertTree := (.conflictDup 3 6 6 8)
theorem t198991_ok : checkTreeNode 11 72 13 [4,1,0,2,6,12,11,9,7,3] [] [] t198991 = true := by
  decide +kernel
def t198990 : CertTree := (.conflictDup 0 4 7 10)
theorem t198990_ok : checkTreeNode 11 72 13 [4,1,12,2,6,0,11,9,7,3] [] [] t198990 = true := by
  decide +kernel
def t198989 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t198989_ok : checkTreeNode 11 72 13 [4,1,0,2,6,0,11,9,7,3] [12] [] t198989 = true := by
  decide +kernel
def t198988 : CertTree := (.conflictDup 5 7 7 10)
theorem t198988_ok : checkTreeNode 11 72 13 [4,1,0,2,6,12,9,11,7,3] [] [] t198988 = true := by
  decide +kernel
def t198987 : CertTree := (.conflictDup 1 5 7 10)
theorem t198987_ok : checkTreeNode 11 72 13 [4,1,12,2,6,0,9,11,7,3] [] [] t198987 = true := by
  decide +kernel
def t198986 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t198986_ok : checkTreeNode 11 72 13 [4,1,0,2,6,0,9,11,7,3] [12] [] t198986 = true := by
  decide +kernel
def t198985 : CertTree := (.conflictDup 3 6 7 9)
theorem t198985_ok : checkTreeNode 11 72 13 [4,1,0,2,6,11,9,12,7,3] [] [] t198985 = true := by
  decide +kernel
def t198984 : CertTree := (.conflictDup 2 5 5 7)
theorem t198984_ok : checkTreeNode 11 72 13 [4,1,12,2,6,11,9,0,7,3] [] [] t198984 = true := by
  decide +kernel
def t198983 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t198983_ok : checkTreeNode 11 72 13 [4,1,0,2,6,11,9,0,7,3] [12] [] t198983 = true := by
  decide +kernel
def t198982 : CertTree := (.conflictDup 5 7 7 10)
theorem t198982_ok : checkTreeNode 11 72 13 [4,1,0,2,6,9,12,11,7,3] [] [] t198982 = true := by
  decide +kernel
def t198981 : CertTree := (.conflictDup 1 5 7 10)
theorem t198981_ok : checkTreeNode 11 72 13 [4,1,12,2,6,9,0,11,7,3] [] [] t198981 = true := by
  decide +kernel
def t198980 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t198980_ok : checkTreeNode 11 72 13 [4,1,0,2,6,9,0,11,7,3] [12] [] t198980 = true := by
  decide +kernel
def t198979 : CertTree := (.branch false t215731 [(2,t215732)])
theorem t198979_ok : checkTreeNode 11 72 13 [4,1,0,2,6,9,11,12,7,3] [] [] t198979 = true := by
  dsimp only [t198979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215731_ok,t215732_ok]
  decide +kernel
def t198978 : CertTree := (.conflictDup 2 5 5 7)
theorem t198978_ok : checkTreeNode 11 72 13 [4,1,12,2,6,9,11,0,7,3] [] [] t198978 = true := by
  decide +kernel
def t198977 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t198977_ok : checkTreeNode 11 72 13 [4,1,0,2,6,9,11,0,7,3] [12] [] t198977 = true := by
  decide +kernel
def t198976 : CertTree := (.advance 4 6 t215730)
theorem t198976_ok : checkTreeNode 11 72 13 [4,1,0,2,6,7,11,10,9,3] [] [] t198976 = true := by
  dsimp only [t198976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215730_ok]
  decide +kernel
def t198888 : CertTree := (.conflictDup 3 6 6 9)
theorem t198888_ok : checkTreeNode 11 72 13 [3,1,0,2,8,12,9,7,6,5] [] [] t198888 = true := by
  decide +kernel
def t198887 : CertTree := (.conflictDup 0 4 7 10)
theorem t198887_ok : checkTreeNode 11 72 13 [3,1,12,2,8,0,9,7,6,5] [] [] t198887 = true := by
  decide +kernel
def t198886 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198886_ok : checkTreeNode 11 72 13 [3,1,0,2,8,0,9,7,6,5] [12] [] t198886 = true := by
  decide +kernel
def t198885 : CertTree := (.conflictDup 3 6 6 8)
theorem t198885_ok : checkTreeNode 11 72 13 [3,1,0,2,8,9,12,7,6,5] [] [] t198885 = true := by
  decide +kernel
def t198884 : CertTree := (.conflictDup 0 4 7 10)
theorem t198884_ok : checkTreeNode 11 72 13 [3,1,12,2,8,9,0,7,6,5] [] [] t198884 = true := by
  decide +kernel
def t198883 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198883_ok : checkTreeNode 11 72 13 [3,1,0,2,8,9,0,7,6,5] [12] [] t198883 = true := by
  decide +kernel
def t198882 : CertTree := (.conflictDup 4 6 7 10)
theorem t198882_ok : checkTreeNode 11 72 13 [3,1,0,2,8,12,7,9,6,5] [] [] t198882 = true := by
  decide +kernel
def t198881 : CertTree := (.conflictDup 1 4 7 9)
theorem t198881_ok : checkTreeNode 11 72 13 [3,1,12,2,8,0,7,9,6,5] [] [] t198881 = true := by
  decide +kernel
def t198880 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198880_ok : checkTreeNode 11 72 13 [3,1,0,2,8,0,7,9,6,5] [12] [] t198880 = true := by
  decide +kernel
def t198879 : CertTree := (.conflictDup 3 6 6 8)
theorem t198879_ok : checkTreeNode 11 72 13 [3,1,0,2,8,9,7,12,6,5] [] [] t198879 = true := by
  decide +kernel
def t198878 : CertTree := (.conflictDup 0 3 5 7)
theorem t198878_ok : checkTreeNode 11 72 13 [3,1,12,2,8,9,7,0,6,5] [] [] t198878 = true := by
  decide +kernel
def t198877 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198877_ok : checkTreeNode 11 72 13 [3,1,0,2,8,9,7,0,6,5] [12] [] t198877 = true := by
  decide +kernel
def t198876 : CertTree := (.branch false t215686 [(2,t215687)])
theorem t198876_ok : checkTreeNode 11 72 13 [3,1,0,2,8,7,9,12,6,5] [] [] t198876 = true := by
  dsimp only [t198876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215686_ok,t215687_ok]
  decide +kernel
def t198875 : CertTree := (.conflictDup 0 3 5 7)
theorem t198875_ok : checkTreeNode 11 72 13 [3,1,12,2,8,7,9,0,6,5] [] [] t198875 = true := by
  decide +kernel
def t198874 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198874_ok : checkTreeNode 11 72 13 [3,1,0,2,8,7,9,0,6,5] [12] [] t198874 = true := by
  decide +kernel
def t198873 : CertTree := (.conflictDup 4 6 7 10)
theorem t198873_ok : checkTreeNode 11 72 13 [3,1,0,2,7,12,10,8,6,5] [] [] t198873 = true := by
  decide +kernel
def t198872 : CertTree := (.conflictDup 2 4 7 9)
theorem t198872_ok : checkTreeNode 11 72 13 [3,1,12,2,7,0,10,8,6,5] [] [] t198872 = true := by
  decide +kernel
def t198871 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198871_ok : checkTreeNode 11 72 13 [3,1,0,2,7,0,10,8,6,5] [12] [] t198871 = true := by
  decide +kernel
def t198870 : CertTree := (.conflictDup 3 6 7 10)
theorem t198870_ok : checkTreeNode 11 72 13 [3,1,0,2,7,12,8,10,6,5] [] [] t198870 = true := by
  decide +kernel
def t198869 : CertTree := (.conflictDup 2 5 7 10)
theorem t198869_ok : checkTreeNode 11 72 13 [3,1,12,2,7,0,8,10,6,5] [] [] t198869 = true := by
  decide +kernel
def t198868 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198868_ok : checkTreeNode 11 72 13 [3,1,0,2,7,0,8,10,6,5] [12] [] t198868 = true := by
  decide +kernel
def t198867 : CertTree := (.conflictDup 5 7 7 9)
theorem t198867_ok : checkTreeNode 11 72 13 [3,1,0,2,7,10,8,12,6,5] [] [] t198867 = true := by
  decide +kernel
def t198866 : CertTree := (.conflictDup 0 4 5 7)
theorem t198866_ok : checkTreeNode 11 72 13 [3,1,12,2,7,10,8,0,6,5] [] [] t198866 = true := by
  decide +kernel
def t198865 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198865_ok : checkTreeNode 11 72 13 [3,1,0,2,7,10,8,0,6,5] [12] [] t198865 = true := by
  decide +kernel
def t198864 : CertTree := (.branch false t215684 [(2,t215685)])
theorem t198864_ok : checkTreeNode 11 72 13 [3,1,0,2,7,8,12,10,6,5] [] [] t198864 = true := by
  dsimp only [t198864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215684_ok,t215685_ok]
  decide +kernel
def t198863 : CertTree := (.conflictDup 2 5 7 10)
theorem t198863_ok : checkTreeNode 11 72 13 [3,1,12,2,7,8,0,10,6,5] [] [] t198863 = true := by
  decide +kernel
def t198862 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198862_ok : checkTreeNode 11 72 13 [3,1,0,2,7,8,0,10,6,5] [12] [] t198862 = true := by
  decide +kernel
def t198861 : CertTree := (.conflictDup 5 7 7 9)
theorem t198861_ok : checkTreeNode 11 72 13 [3,1,0,2,7,8,10,12,6,5] [] [] t198861 = true := by
  decide +kernel
def t198860 : CertTree := (.conflictDup 0 4 5 7)
theorem t198860_ok : checkTreeNode 11 72 13 [3,1,12,2,7,8,10,0,6,5] [] [] t198860 = true := by
  decide +kernel
def t198859 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198859_ok : checkTreeNode 11 72 13 [3,1,0,2,7,8,10,0,6,5] [12] [] t198859 = true := by
  decide +kernel
def t171571 : CertTree := (.branch false t198989 [(2,t198990),(5,t198991)])
theorem t171571_ok : checkTreeNode 11 72 12 [4,1,0,2,6,0,11,9,7,3] [] [] t171571 = true := by
  dsimp only [t171571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198989_ok,t198990_ok,t198991_ok]
  decide +kernel
def t171570 : CertTree := (.conflictDup 3 6 7 10)
theorem t171570_ok : checkTreeNode 11 72 12 [4,1,0,2,6,11,0,9,7,3] [] [] t171570 = true := by
  decide +kernel
def t171569 : CertTree := (.conflictDup 2 5 7 10)
theorem t171569_ok : checkTreeNode 11 72 12 [4,1,11,2,6,0,0,9,7,3] [] [] t171569 = true := by
  decide +kernel
def t171568 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t171568_ok : checkTreeNode 11 72 12 [4,1,0,2,6,0,0,9,7,3] [11] [] t171568 = true := by
  decide +kernel
def t171567 : CertTree := (.branch false t198986 [(2,t198987),(5,t198988)])
theorem t171567_ok : checkTreeNode 11 72 12 [4,1,0,2,6,0,9,11,7,3] [] [] t171567 = true := by
  dsimp only [t171567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198986_ok,t198987_ok,t198988_ok]
  decide +kernel
def t171566 : CertTree := (.branch false t198983 [(2,t198984),(7,t198985)])
theorem t171566_ok : checkTreeNode 11 72 12 [4,1,0,2,6,11,9,0,7,3] [] [] t171566 = true := by
  dsimp only [t171566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198983_ok,t198984_ok,t198985_ok]
  decide +kernel
def t171565 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t171565_ok : checkTreeNode 11 72 12 [4,1,11,2,6,0,9,0,7,3] [] [] t171565 = true := by
  decide +kernel
def t171564 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t171564_ok : checkTreeNode 11 72 12 [4,1,0,2,6,0,9,0,7,3] [11] [] t171564 = true := by
  decide +kernel
def t171563 : CertTree := (.branch false t198980 [(2,t198981),(6,t198982)])
theorem t171563_ok : checkTreeNode 11 72 12 [4,1,0,2,6,9,0,11,7,3] [] [] t171563 = true := by
  dsimp only [t171563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198980_ok,t198981_ok,t198982_ok]
  decide +kernel
def t171562 : CertTree := (.branch false t198977 [(2,t198978),(7,t198979)])
theorem t171562_ok : checkTreeNode 11 72 12 [4,1,0,2,6,9,11,0,7,3] [] [] t171562 = true := by
  dsimp only [t171562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198977_ok,t198978_ok,t198979_ok]
  decide +kernel
def t171561 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t171561_ok : checkTreeNode 11 72 12 [4,1,11,2,6,9,0,0,7,3] [] [] t171561 = true := by
  decide +kernel
def t171560 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t171560_ok : checkTreeNode 11 72 12 [4,1,0,2,6,9,0,0,7,3] [11] [] t171560 = true := by
  decide +kernel
def t171559 : CertTree := (.conflictDup 3 6 7 10)
theorem t171559_ok : checkTreeNode 11 72 12 [4,1,0,2,6,11,10,7,9,3] [] [] t171559 = true := by
  decide +kernel
def t171558 : CertTree := (.conflictDup 1 3 8 10)
theorem t171558_ok : checkTreeNode 11 72 12 [4,1,11,2,6,0,10,7,9,3] [] [] t171558 = true := by
  decide +kernel
def t171557 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171557_ok : checkTreeNode 11 72 12 [4,1,0,2,6,0,10,7,9,3] [11] [] t171557 = true := by
  decide +kernel
def t171556 : CertTree := (.conflictDup 5 7 7 10)
theorem t171556_ok : checkTreeNode 11 72 12 [4,1,0,2,6,11,9,7,10,3] [] [] t171556 = true := by
  decide +kernel
def t171555 : CertTree := (.conflictDup 2 4 8 10)
theorem t171555_ok : checkTreeNode 11 72 12 [4,1,11,2,6,0,9,7,10,3] [] [] t171555 = true := by
  decide +kernel
def t171554 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171554_ok : checkTreeNode 11 72 12 [4,1,0,2,6,0,9,7,10,3] [11] [] t171554 = true := by
  decide +kernel
def t171553 : CertTree := (.conflictDup 3 6 7 9)
theorem t171553_ok : checkTreeNode 11 72 12 [4,1,0,2,6,11,7,10,9,3] [] [] t171553 = true := by
  decide +kernel
def t171552 : CertTree := (.conflictDup 1 3 8 10)
theorem t171552_ok : checkTreeNode 11 72 12 [4,1,11,2,6,0,7,10,9,3] [] [] t171552 = true := by
  decide +kernel
def t171551 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171551_ok : checkTreeNode 11 72 12 [4,1,0,2,6,0,7,10,9,3] [11] [] t171551 = true := by
  decide +kernel
def t171550 : CertTree := (.conflictDup 4 7 7 10)
theorem t171550_ok : checkTreeNode 11 72 12 [4,1,0,2,6,10,7,11,9,3] [] [] t171550 = true := by
  decide +kernel
def t171549 : CertTree := (.conflictDup 1 3 8 10)
theorem t171549_ok : checkTreeNode 11 72 12 [4,1,11,2,6,10,7,0,9,3] [] [] t171549 = true := by
  decide +kernel
def t171548 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171548_ok : checkTreeNode 11 72 12 [4,1,0,2,6,10,7,0,9,3] [11] [] t171548 = true := by
  decide +kernel
def t171547 : CertTree := (.conflictDup 3 6 7 9)
theorem t171547_ok : checkTreeNode 11 72 12 [4,1,0,2,6,11,7,9,10,3] [] [] t171547 = true := by
  decide +kernel
def t171546 : CertTree := (.conflictDup 2 4 8 10)
theorem t171546_ok : checkTreeNode 11 72 12 [4,1,11,2,6,0,7,9,10,3] [] [] t171546 = true := by
  decide +kernel
def t171545 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171545_ok : checkTreeNode 11 72 12 [4,1,0,2,6,0,7,9,10,3] [11] [] t171545 = true := by
  decide +kernel
def t171544 : CertTree := (.conflictDup 3 7 7 10)
theorem t171544_ok : checkTreeNode 11 72 12 [4,1,0,2,6,9,7,11,10,3] [] [] t171544 = true := by
  decide +kernel
def t171543 : CertTree := (.conflictDup 2 4 8 10)
theorem t171543_ok : checkTreeNode 11 72 12 [4,1,11,2,6,9,7,0,10,3] [] [] t171543 = true := by
  decide +kernel
def t171542 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171542_ok : checkTreeNode 11 72 12 [4,1,0,2,6,9,7,0,10,3] [11] [] t171542 = true := by
  decide +kernel
def t171541 : CertTree := (.advance 8 10 t198976)
theorem t171541_ok : checkTreeNode 11 72 12 [4,1,0,2,6,7,11,10,9,3] [] [] t171541 = true := by
  dsimp only [t171541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198976_ok]
  decide +kernel
def t171540 : CertTree := (.conflictDup 1 3 8 10)
theorem t171540_ok : checkTreeNode 11 72 12 [4,1,11,2,6,7,0,10,9,3] [] [] t171540 = true := by
  decide +kernel
def t171539 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t171539_ok : checkTreeNode 11 72 12 [4,1,0,2,6,7,0,10,9,3] [11] [] t171539 = true := by
  decide +kernel
def t171538 : CertTree := (.conflictDup 4 7 7 10)
theorem t171538_ok : checkTreeNode 11 72 12 [4,1,0,2,6,7,10,11,9,3] [] [] t171538 = true := by
  decide +kernel
def t171537 : CertTree := (.conflictDup 1 3 8 10)
theorem t171537_ok : checkTreeNode 11 72 12 [4,1,11,2,6,7,10,0,9,3] [] [] t171537 = true := by
  decide +kernel
def t171536 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171536_ok : checkTreeNode 11 72 12 [4,1,0,2,6,7,10,0,9,3] [11] [] t171536 = true := by
  decide +kernel
def t171535 : CertTree := (.conflictDup 4 7 7 10)
theorem t171535_ok : checkTreeNode 11 72 12 [4,1,0,2,6,7,10,9,11,3] [] [] t171535 = true := by
  decide +kernel
def t171534 : CertTree := (.conflictDup 2 5 6 8)
theorem t171534_ok : checkTreeNode 11 72 12 [4,1,11,2,6,7,10,9,0,3] [] [] t171534 = true := by
  decide +kernel
def t171533 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t171533_ok : checkTreeNode 11 72 12 [4,1,0,2,6,7,10,9,0,3] [11] [] t171533 = true := by
  decide +kernel
def t171532 : CertTree := (.conflictDup 3 7 7 10)
theorem t171532_ok : checkTreeNode 11 72 12 [4,1,0,2,6,7,9,10,11,3] [] [] t171532 = true := by
  decide +kernel
def t171531 : CertTree := (.conflictDup 2 5 6 8)
theorem t171531_ok : checkTreeNode 11 72 12 [4,1,11,2,6,7,9,10,0,3] [] [] t171531 = true := by
  decide +kernel
def t171530 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t171530_ok : checkTreeNode 11 72 12 [4,1,0,2,6,7,9,10,0,3] [11] [] t171530 = true := by
  decide +kernel
def t171430 : CertTree := (.branch false t198886 [(2,t198887),(5,t198888)])
theorem t171430_ok : checkTreeNode 11 72 12 [3,1,0,2,8,0,9,7,6,5] [] [] t171430 = true := by
  dsimp only [t171430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198886_ok,t198887_ok,t198888_ok]
  decide +kernel
def t171429 : CertTree := (.branch false t198883 [(2,t198884),(6,t198885)])
theorem t171429_ok : checkTreeNode 11 72 12 [3,1,0,2,8,9,0,7,6,5] [] [] t171429 = true := by
  dsimp only [t171429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198883_ok,t198884_ok,t198885_ok]
  decide +kernel
def t171428 : CertTree := (.branch false t198880 [(2,t198881),(5,t198882)])
theorem t171428_ok : checkTreeNode 11 72 12 [3,1,0,2,8,0,7,9,6,5] [] [] t171428 = true := by
  dsimp only [t171428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198880_ok,t198881_ok,t198882_ok]
  decide +kernel
def t171427 : CertTree := (.branch false t198877 [(2,t198878),(7,t198879)])
theorem t171427_ok : checkTreeNode 11 72 12 [3,1,0,2,8,9,7,0,6,5] [] [] t171427 = true := by
  dsimp only [t171427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198877_ok,t198878_ok,t198879_ok]
  decide +kernel
def t171426 : CertTree := (.branch false t198874 [(2,t198875),(7,t198876)])
theorem t171426_ok : checkTreeNode 11 72 12 [3,1,0,2,8,7,9,0,6,5] [] [] t171426 = true := by
  dsimp only [t171426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198874_ok,t198875_ok,t198876_ok]
  decide +kernel
def t171425 : CertTree := (.branch false t198871 [(2,t198872),(5,t198873)])
theorem t171425_ok : checkTreeNode 11 72 12 [3,1,0,2,7,0,10,8,6,5] [] [] t171425 = true := by
  dsimp only [t171425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198871_ok,t198872_ok,t198873_ok]
  decide +kernel
def t171424 : CertTree := (.branch false t198868 [(2,t198869),(5,t198870)])
theorem t171424_ok : checkTreeNode 11 72 12 [3,1,0,2,7,0,8,10,6,5] [] [] t171424 = true := by
  dsimp only [t171424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198868_ok,t198869_ok,t198870_ok]
  decide +kernel
def t171423 : CertTree := (.branch false t198865 [(2,t198866),(7,t198867)])
theorem t171423_ok : checkTreeNode 11 72 12 [3,1,0,2,7,10,8,0,6,5] [] [] t171423 = true := by
  dsimp only [t171423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198865_ok,t198866_ok,t198867_ok]
  decide +kernel
def t171422 : CertTree := (.branch false t198862 [(2,t198863),(6,t198864)])
theorem t171422_ok : checkTreeNode 11 72 12 [3,1,0,2,7,8,0,10,6,5] [] [] t171422 = true := by
  dsimp only [t171422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198862_ok,t198863_ok,t198864_ok]
  decide +kernel
def t171421 : CertTree := (.branch false t198859 [(2,t198860),(7,t198861)])
theorem t171421_ok : checkTreeNode 11 72 12 [3,1,0,2,7,8,10,0,6,5] [] [] t171421 = true := by
  dsimp only [t171421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198859_ok,t198860_ok,t198861_ok]
  decide +kernel
def t136113 : CertTree := (.branch false t171568 [(2,t171569),(5,t171570),(6,t171571)])
theorem t136113_ok : checkTreeNode 11 72 11 [4,1,0,2,6,0,0,9,7,3] [] [] t136113 = true := by
  dsimp only [t136113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171568_ok,t171569_ok,t171570_ok,t171571_ok]
  decide +kernel
def t136112 : CertTree := (.branch false t171564 [(2,t171565),(5,t171566),(7,t171567)])
theorem t136112_ok : checkTreeNode 11 72 11 [4,1,0,2,6,0,9,0,7,3] [] [] t136112 = true := by
  dsimp only [t136112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171564_ok,t171565_ok,t171566_ok,t171567_ok]
  decide +kernel
def t136111 : CertTree := (.branch false t171560 [(2,t171561),(6,t171562),(7,t171563)])
theorem t136111_ok : checkTreeNode 11 72 11 [4,1,0,2,6,9,0,0,7,3] [] [] t136111 = true := by
  dsimp only [t136111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171560_ok,t171561_ok,t171562_ok,t171563_ok]
  decide +kernel
def t136110 : CertTree := (.branch false t171557 [(2,t171558),(5,t171559)])
theorem t136110_ok : checkTreeNode 11 72 11 [4,1,0,2,6,0,10,7,9,3] [] [] t136110 = true := by
  dsimp only [t136110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171557_ok,t171558_ok,t171559_ok]
  decide +kernel
def t136109 : CertTree := (.conflictDup 4 6 7 9)
theorem t136109_ok : checkTreeNode 11 72 11 [4,1,0,2,6,10,0,7,9,3] [] [] t136109 = true := by
  decide +kernel
def t136108 : CertTree := (.conflictDup 2 4 8 10)
theorem t136108_ok : checkTreeNode 11 72 11 [4,1,10,2,6,0,0,7,9,3] [] [] t136108 = true := by
  decide +kernel
def t136107 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136107_ok : checkTreeNode 11 72 11 [4,1,0,2,6,0,0,7,9,3] [10] [] t136107 = true := by
  decide +kernel
def t136106 : CertTree := (.branch false t171554 [(2,t171555),(5,t171556)])
theorem t136106_ok : checkTreeNode 11 72 11 [4,1,0,2,6,0,9,7,10,3] [] [] t136106 = true := by
  dsimp only [t136106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171554_ok,t171555_ok,t171556_ok]
  decide +kernel
def t136105 : CertTree := (.conflictDup 4 6 6 8)
theorem t136105_ok : checkTreeNode 11 72 11 [4,1,0,2,6,10,9,7,0,3] [] [] t136105 = true := by
  decide +kernel
def t136104 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t136104_ok : checkTreeNode 11 72 11 [4,1,10,2,6,0,9,7,0,3] [] [] t136104 = true := by
  decide +kernel
def t136103 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t136103_ok : checkTreeNode 11 72 11 [4,1,0,2,6,0,9,7,0,3] [10] [] t136103 = true := by
  decide +kernel
def t136102 : CertTree := (.conflictDup 3 6 7 9)
theorem t136102_ok : checkTreeNode 11 72 11 [4,1,0,2,6,9,0,7,10,3] [] [] t136102 = true := by
  decide +kernel
def t136101 : CertTree := (.conflictDup 3 6 6 8)
theorem t136101_ok : checkTreeNode 11 72 11 [4,1,0,2,6,9,10,7,0,3] [] [] t136101 = true := by
  decide +kernel
def t136100 : CertTree := (.conflictDup 0 3 4 6)
theorem t136100_ok : checkTreeNode 11 72 11 [4,1,10,2,6,9,0,7,0,3] [] [] t136100 = true := by
  decide +kernel
def t136099 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t136099_ok : checkTreeNode 11 72 11 [4,1,0,2,6,9,0,7,0,3] [10] [] t136099 = true := by
  decide +kernel
def t136098 : CertTree := (.branch false t171551 [(2,t171552),(5,t171553)])
theorem t136098_ok : checkTreeNode 11 72 11 [4,1,0,2,6,0,7,10,9,3] [] [] t136098 = true := by
  dsimp only [t136098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171551_ok,t171552_ok,t171553_ok]
  decide +kernel
def t136097 : CertTree := (.branch false t171548 [(2,t171549),(7,t171550)])
theorem t136097_ok : checkTreeNode 11 72 11 [4,1,0,2,6,10,7,0,9,3] [] [] t136097 = true := by
  dsimp only [t136097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171548_ok,t171549_ok,t171550_ok]
  decide +kernel
def t136096 : CertTree := (.conflictDup 2 4 8 10)
theorem t136096_ok : checkTreeNode 11 72 11 [4,1,10,2,6,0,7,0,9,3] [] [] t136096 = true := by
  decide +kernel
def t136095 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2)] [])
theorem t136095_ok : checkTreeNode 11 72 11 [4,1,0,2,6,0,7,0,9,3] [10] [] t136095 = true := by
  decide +kernel
def t136094 : CertTree := (.branch false t171545 [(2,t171546),(5,t171547)])
theorem t136094_ok : checkTreeNode 11 72 11 [4,1,0,2,6,0,7,9,10,3] [] [] t136094 = true := by
  dsimp only [t136094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171545_ok,t171546_ok,t171547_ok]
  decide +kernel
def t136093 : CertTree := (.conflictDup 4 6 6 8)
theorem t136093_ok : checkTreeNode 11 72 11 [4,1,0,2,6,10,7,9,0,3] [] [] t136093 = true := by
  decide +kernel
def t136092 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t136092_ok : checkTreeNode 11 72 11 [4,1,10,2,6,0,7,9,0,3] [] [] t136092 = true := by
  decide +kernel
def t136091 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t136091_ok : checkTreeNode 11 72 11 [4,1,0,2,6,0,7,9,0,3] [10] [] t136091 = true := by
  decide +kernel
def t136090 : CertTree := (.branch false t171542 [(2,t171543),(7,t171544)])
theorem t136090_ok : checkTreeNode 11 72 11 [4,1,0,2,6,9,7,0,10,3] [] [] t136090 = true := by
  dsimp only [t136090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171542_ok,t171543_ok,t171544_ok]
  decide +kernel
def t136089 : CertTree := (.conflictDup 3 6 6 8)
theorem t136089_ok : checkTreeNode 11 72 11 [4,1,0,2,6,9,7,10,0,3] [] [] t136089 = true := by
  decide +kernel
def t136088 : CertTree := (.conflictDup 0 3 4 6)
theorem t136088_ok : checkTreeNode 11 72 11 [4,1,10,2,6,9,7,0,0,3] [] [] t136088 = true := by
  decide +kernel
def t136087 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t136087_ok : checkTreeNode 11 72 11 [4,1,0,2,6,9,7,0,0,3] [10] [] t136087 = true := by
  decide +kernel
def t136086 : CertTree := (.branch false t171539 [(2,t171540),(6,t171541)])
theorem t136086_ok : checkTreeNode 11 72 11 [4,1,0,2,6,7,0,10,9,3] [] [] t136086 = true := by
  dsimp only [t136086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171539_ok,t171540_ok,t171541_ok]
  decide +kernel
def t136085 : CertTree := (.branch false t171536 [(2,t171537),(7,t171538)])
theorem t136085_ok : checkTreeNode 11 72 11 [4,1,0,2,6,7,10,0,9,3] [] [] t136085 = true := by
  dsimp only [t136085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171536_ok,t171537_ok,t171538_ok]
  decide +kernel
def t136084 : CertTree := (.conflictDup 2 4 8 10)
theorem t136084_ok : checkTreeNode 11 72 11 [4,1,10,2,6,7,0,0,9,3] [] [] t136084 = true := by
  decide +kernel
def t136083 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t136083_ok : checkTreeNode 11 72 11 [4,1,0,2,6,7,0,0,9,3] [10] [] t136083 = true := by
  decide +kernel
def t136082 : CertTree := (.conflictDup 4 6 8 10)
theorem t136082_ok : checkTreeNode 11 72 11 [4,1,0,2,6,7,0,9,10,3] [] [] t136082 = true := by
  decide +kernel
def t136081 : CertTree := (.branch false t171533 [(2,t171534),(8,t171535)])
theorem t136081_ok : checkTreeNode 11 72 11 [4,1,0,2,6,7,10,9,0,3] [] [] t136081 = true := by
  dsimp only [t136081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171533_ok,t171534_ok,t171535_ok]
  decide +kernel
def t136080 : CertTree := (.conflictDup 1 4 4 6)
theorem t136080_ok : checkTreeNode 11 72 11 [4,1,10,2,6,7,0,9,0,3] [] [] t136080 = true := by
  decide +kernel
def t136079 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t136079_ok : checkTreeNode 11 72 11 [4,1,0,2,6,7,0,9,0,3] [10] [] t136079 = true := by
  decide +kernel
def t136078 : CertTree := (.conflictDup 4 6 8 10)
theorem t136078_ok : checkTreeNode 11 72 11 [4,1,0,2,6,7,9,0,10,3] [] [] t136078 = true := by
  decide +kernel
def t136077 : CertTree := (.branch false t171530 [(2,t171531),(8,t171532)])
theorem t136077_ok : checkTreeNode 11 72 11 [4,1,0,2,6,7,9,10,0,3] [] [] t136077 = true := by
  dsimp only [t136077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171530_ok,t171531_ok,t171532_ok]
  decide +kernel
def t136076 : CertTree := (.conflictDup 1 4 4 6)
theorem t136076_ok : checkTreeNode 11 72 11 [4,1,10,2,6,7,9,0,0,3] [] [] t136076 = true := by
  decide +kernel
def t136075 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t136075_ok : checkTreeNode 11 72 11 [4,1,0,2,6,7,9,0,0,3] [10] [] t136075 = true := by
  decide +kernel
def t135953 : CertTree := (.conflictDup 3 6 6 9)
theorem t135953_ok : checkTreeNode 11 72 11 [3,1,0,2,10,9,8,7,6,5] [] [] t135953 = true := by
  decide +kernel
def t135952 : CertTree := (.conflictDup 1 3 8 10)
theorem t135952_ok : checkTreeNode 11 72 11 [3,1,10,2,0,9,8,7,6,5] [] [] t135952 = true := by
  decide +kernel
def t135951 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135951_ok : checkTreeNode 11 72 11 [3,1,0,2,0,9,8,7,6,5] [10] [] t135951 = true := by
  decide +kernel
def t135950 : CertTree := (.conflictDup 4 6 7 10)
theorem t135950_ok : checkTreeNode 11 72 11 [3,1,0,2,10,8,9,7,6,5] [] [] t135950 = true := by
  decide +kernel
def t135949 : CertTree := (.conflictDup 1 3 8 10)
theorem t135949_ok : checkTreeNode 11 72 11 [3,1,10,2,0,8,9,7,6,5] [] [] t135949 = true := by
  decide +kernel
def t135948 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135948_ok : checkTreeNode 11 72 11 [3,1,0,2,0,8,9,7,6,5] [10] [] t135948 = true := by
  decide +kernel
def t135947 : CertTree := (.advance 8 10 t171430)
theorem t135947_ok : checkTreeNode 11 72 11 [3,1,0,2,8,0,9,7,6,5] [] [] t135947 = true := by
  dsimp only [t135947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171430_ok]
  decide +kernel
def t135946 : CertTree := (.advance 8 10 t171429)
theorem t135946_ok : checkTreeNode 11 72 11 [3,1,0,2,8,9,0,7,6,5] [] [] t135946 = true := by
  dsimp only [t135946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171429_ok]
  decide +kernel
def t135945 : CertTree := (.conflictDup 4 6 7 10)
theorem t135945_ok : checkTreeNode 11 72 11 [3,1,0,2,10,9,7,8,6,5] [] [] t135945 = true := by
  decide +kernel
def t135944 : CertTree := (.conflictDup 1 3 8 10)
theorem t135944_ok : checkTreeNode 11 72 11 [3,1,10,2,0,9,7,8,6,5] [] [] t135944 = true := by
  decide +kernel
def t135943 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135943_ok : checkTreeNode 11 72 11 [3,1,0,2,0,9,7,8,6,5] [10] [] t135943 = true := by
  decide +kernel
def t135942 : CertTree := (.advance 8 10 t171428)
theorem t135942_ok : checkTreeNode 11 72 11 [3,1,0,2,8,0,7,9,6,5] [] [] t135942 = true := by
  dsimp only [t135942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171428_ok]
  decide +kernel
def t135941 : CertTree := (.advance 8 10 t171427)
theorem t135941_ok : checkTreeNode 11 72 11 [3,1,0,2,8,9,7,0,6,5] [] [] t135941 = true := by
  dsimp only [t135941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171427_ok]
  decide +kernel
def t135940 : CertTree := (.conflictDup 3 6 7 10)
theorem t135940_ok : checkTreeNode 11 72 11 [3,1,0,2,10,7,9,8,6,5] [] [] t135940 = true := by
  decide +kernel
def t135939 : CertTree := (.conflictDup 1 3 8 10)
theorem t135939_ok : checkTreeNode 11 72 11 [3,1,10,2,0,7,9,8,6,5] [] [] t135939 = true := by
  decide +kernel
def t135938 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135938_ok : checkTreeNode 11 72 11 [3,1,0,2,0,7,9,8,6,5] [10] [] t135938 = true := by
  decide +kernel
def t135937 : CertTree := (.advance 8 10 t171426)
theorem t135937_ok : checkTreeNode 11 72 11 [3,1,0,2,8,7,9,0,6,5] [] [] t135937 = true := by
  dsimp only [t135937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171426_ok]
  decide +kernel
def t135936 : CertTree := (.advance 8 10 t171425)
theorem t135936_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,10,8,6,5] [] [] t135936 = true := by
  dsimp only [t135936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171425_ok]
  decide +kernel
def t135935 : CertTree := (.conflictDup 3 6 7 10)
theorem t135935_ok : checkTreeNode 11 72 11 [3,1,0,2,7,10,0,8,6,5] [] [] t135935 = true := by
  decide +kernel
def t135934 : CertTree := (.conflictDup 1 3 8 10)
theorem t135934_ok : checkTreeNode 11 72 11 [3,1,10,2,7,0,0,8,6,5] [] [] t135934 = true := by
  decide +kernel
def t135933 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135933_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,0,8,6,5] [10] [] t135933 = true := by
  decide +kernel
def t135932 : CertTree := (.advance 8 10 t171424)
theorem t135932_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,8,10,6,5] [] [] t135932 = true := by
  dsimp only [t135932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171424_ok]
  decide +kernel
def t135931 : CertTree := (.advance 8 10 t171423)
theorem t135931_ok : checkTreeNode 11 72 11 [3,1,0,2,7,10,8,0,6,5] [] [] t135931 = true := by
  dsimp only [t135931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171423_ok]
  decide +kernel
def t135930 : CertTree := (.conflictDup 1 3 8 10)
theorem t135930_ok : checkTreeNode 11 72 11 [3,1,10,2,7,0,8,0,6,5] [] [] t135930 = true := by
  decide +kernel
def t135929 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t135929_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,8,0,6,5] [10] [] t135929 = true := by
  decide +kernel
def t135928 : CertTree := (.advance 8 10 t171422)
theorem t135928_ok : checkTreeNode 11 72 11 [3,1,0,2,7,8,0,10,6,5] [] [] t135928 = true := by
  dsimp only [t135928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171422_ok]
  decide +kernel
def t135927 : CertTree := (.advance 8 10 t171421)
theorem t135927_ok : checkTreeNode 11 72 11 [3,1,0,2,7,8,10,0,6,5] [] [] t135927 = true := by
  dsimp only [t135927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171421_ok]
  decide +kernel
def t135926 : CertTree := (.conflictDup 1 3 8 10)
theorem t135926_ok : checkTreeNode 11 72 11 [3,1,10,2,7,8,0,0,6,5] [] [] t135926 = true := by
  decide +kernel
def t135925 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t135925_ok : checkTreeNode 11 72 11 [3,1,0,2,7,8,0,0,6,5] [10] [] t135925 = true := by
  decide +kernel
def t97254 : CertTree := (.advance 8 10 t136113)
theorem t97254_ok : checkTreeNode 11 72 10 [4,1,0,2,6,0,0,9,7,3] [] [] t97254 = true := by
  dsimp only [t97254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136113_ok]
  decide +kernel
def t97253 : CertTree := (.advance 8 10 t136112)
theorem t97253_ok : checkTreeNode 11 72 10 [4,1,0,2,6,0,9,0,7,3] [] [] t97253 = true := by
  dsimp only [t97253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136112_ok]
  decide +kernel
def t97252 : CertTree := (.advance 8 10 t136111)
theorem t97252_ok : checkTreeNode 11 72 10 [4,1,0,2,6,9,0,0,7,3] [] [] t97252 = true := by
  dsimp only [t97252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136111_ok]
  decide +kernel
def t97251 : CertTree := (.conflictDup 1 3 8 10)
theorem t97251_ok : checkTreeNode 11 72 10 [4,1,9,2,6,0,0,0,7,3] [] [] t97251 = true := by
  decide +kernel
def t97250 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97250_ok : checkTreeNode 11 72 10 [4,1,0,2,6,0,0,0,7,3] [9] [] t97250 = true := by
  decide +kernel
def t97249 : CertTree := (.branch false t136107 [(2,t136108),(5,t136109),(6,t136110)])
theorem t97249_ok : checkTreeNode 11 72 10 [4,1,0,2,6,0,0,7,9,3] [] [] t97249 = true := by
  dsimp only [t97249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136107_ok,t136108_ok,t136109_ok,t136110_ok]
  decide +kernel
def t97248 : CertTree := (.branch false t136103 [(2,t136104),(5,t136105),(8,t136106)])
theorem t97248_ok : checkTreeNode 11 72 10 [4,1,0,2,6,0,9,7,0,3] [] [] t97248 = true := by
  dsimp only [t97248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136103_ok,t136104_ok,t136105_ok,t136106_ok]
  decide +kernel
def t97247 : CertTree := (.branch false t136099 [(2,t136100),(6,t136101),(8,t136102)])
theorem t97247_ok : checkTreeNode 11 72 10 [4,1,0,2,6,9,0,7,0,3] [] [] t97247 = true := by
  dsimp only [t97247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136099_ok,t136100_ok,t136101_ok,t136102_ok]
  decide +kernel
def t97246 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t97246_ok : checkTreeNode 11 72 10 [4,1,9,2,6,0,0,7,0,3] [] [] t97246 = true := by
  decide +kernel
def t97245 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t97245_ok : checkTreeNode 11 72 10 [4,1,0,2,6,0,0,7,0,3] [9] [] t97245 = true := by
  decide +kernel
def t97244 : CertTree := (.branch false t136095 [(2,t136096),(5,t136097),(7,t136098)])
theorem t97244_ok : checkTreeNode 11 72 10 [4,1,0,2,6,0,7,0,9,3] [] [] t97244 = true := by
  dsimp only [t97244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136095_ok,t136096_ok,t136097_ok,t136098_ok]
  decide +kernel
def t97243 : CertTree := (.branch false t136091 [(2,t136092),(5,t136093),(8,t136094)])
theorem t97243_ok : checkTreeNode 11 72 10 [4,1,0,2,6,0,7,9,0,3] [] [] t97243 = true := by
  dsimp only [t97243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136091_ok,t136092_ok,t136093_ok,t136094_ok]
  decide +kernel
def t97242 : CertTree := (.branch false t136087 [(2,t136088),(7,t136089),(8,t136090)])
theorem t97242_ok : checkTreeNode 11 72 10 [4,1,0,2,6,9,7,0,0,3] [] [] t97242 = true := by
  dsimp only [t97242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136087_ok,t136088_ok,t136089_ok,t136090_ok]
  decide +kernel
def t97241 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t97241_ok : checkTreeNode 11 72 10 [4,1,9,2,6,0,7,0,0,3] [] [] t97241 = true := by
  decide +kernel
def t97240 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t97240_ok : checkTreeNode 11 72 10 [4,1,0,2,6,0,7,0,0,3] [9] [] t97240 = true := by
  decide +kernel
def t97239 : CertTree := (.branch false t136083 [(2,t136084),(6,t136085),(7,t136086)])
theorem t97239_ok : checkTreeNode 11 72 10 [4,1,0,2,6,7,0,0,9,3] [] [] t97239 = true := by
  dsimp only [t97239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136083_ok,t136084_ok,t136085_ok,t136086_ok]
  decide +kernel
def t97238 : CertTree := (.branch false t136079 [(2,t136080),(6,t136081),(8,t136082)])
theorem t97238_ok : checkTreeNode 11 72 10 [4,1,0,2,6,7,0,9,0,3] [] [] t97238 = true := by
  dsimp only [t97238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136079_ok,t136080_ok,t136081_ok,t136082_ok]
  decide +kernel
def t97237 : CertTree := (.branch false t136075 [(2,t136076),(7,t136077),(8,t136078)])
theorem t97237_ok : checkTreeNode 11 72 10 [4,1,0,2,6,7,9,0,0,3] [] [] t97237 = true := by
  dsimp only [t97237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136075_ok,t136076_ok,t136077_ok,t136078_ok]
  decide +kernel
def t97236 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t97236_ok : checkTreeNode 11 72 10 [4,1,9,2,6,7,0,0,0,3] [] [] t97236 = true := by
  decide +kernel
def t97235 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t97235_ok : checkTreeNode 11 72 10 [4,1,0,2,6,7,0,0,0,3] [9] [] t97235 = true := by
  decide +kernel
def t97087 : CertTree := (.branch false t135951 [(2,t135952),(4,t135953)])
theorem t97087_ok : checkTreeNode 11 72 10 [3,1,0,2,0,9,8,7,6,5] [] [] t97087 = true := by
  dsimp only [t97087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135951_ok,t135952_ok,t135953_ok]
  decide +kernel
def t97086 : CertTree := (.conflictDup 3 5 8 10)
theorem t97086_ok : checkTreeNode 11 72 10 [3,1,0,2,9,0,8,7,6,5] [] [] t97086 = true := by
  decide +kernel
def t97085 : CertTree := (.conflictDup 2 4 8 10)
theorem t97085_ok : checkTreeNode 11 72 10 [3,1,9,2,0,0,8,7,6,5] [] [] t97085 = true := by
  decide +kernel
def t97084 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97084_ok : checkTreeNode 11 72 10 [3,1,0,2,0,0,8,7,6,5] [9] [] t97084 = true := by
  decide +kernel
def t97083 : CertTree := (.branch false t135948 [(2,t135949),(4,t135950)])
theorem t97083_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,9,7,6,5] [] [] t97083 = true := by
  dsimp only [t97083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135948_ok,t135949_ok,t135950_ok]
  decide +kernel
def t97082 : CertTree := (.conflictDup 3 5 8 10)
theorem t97082_ok : checkTreeNode 11 72 10 [3,1,0,2,9,8,0,7,6,5] [] [] t97082 = true := by
  decide +kernel
def t97081 : CertTree := (.conflictDup 2 4 8 10)
theorem t97081_ok : checkTreeNode 11 72 10 [3,1,9,2,0,8,0,7,6,5] [] [] t97081 = true := by
  decide +kernel
def t97080 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97080_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,0,7,6,5] [9] [] t97080 = true := by
  decide +kernel
def t97079 : CertTree := (.advance 3 5 t135947)
theorem t97079_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,9,7,6,5] [] [] t97079 = true := by
  dsimp only [t97079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135947_ok]
  decide +kernel
def t97078 : CertTree := (.advance 3 5 t135946)
theorem t97078_ok : checkTreeNode 11 72 10 [3,1,0,2,8,9,0,7,6,5] [] [] t97078 = true := by
  dsimp only [t97078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135946_ok]
  decide +kernel
def t97077 : CertTree := (.conflictDup 2 4 8 10)
theorem t97077_ok : checkTreeNode 11 72 10 [3,1,9,2,8,0,0,7,6,5] [] [] t97077 = true := by
  decide +kernel
def t97076 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97076_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,0,7,6,5] [9] [] t97076 = true := by
  decide +kernel
def t97075 : CertTree := (.branch false t135943 [(2,t135944),(4,t135945)])
theorem t97075_ok : checkTreeNode 11 72 10 [3,1,0,2,0,9,7,8,6,5] [] [] t97075 = true := by
  dsimp only [t97075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135943_ok,t135944_ok,t135945_ok]
  decide +kernel
def t97074 : CertTree := (.conflictDup 3 5 8 10)
theorem t97074_ok : checkTreeNode 11 72 10 [3,1,0,2,9,0,7,8,6,5] [] [] t97074 = true := by
  decide +kernel
def t97073 : CertTree := (.conflictDup 2 4 8 10)
theorem t97073_ok : checkTreeNode 11 72 10 [3,1,9,2,0,0,7,8,6,5] [] [] t97073 = true := by
  decide +kernel
def t97072 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97072_ok : checkTreeNode 11 72 10 [3,1,0,2,0,0,7,8,6,5] [9] [] t97072 = true := by
  decide +kernel
def t97071 : CertTree := (.conflictDup 5 7 7 9)
theorem t97071_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,7,9,6,5] [] [] t97071 = true := by
  decide +kernel
def t97070 : CertTree := (.conflictDup 3 5 8 10)
theorem t97070_ok : checkTreeNode 11 72 10 [3,1,0,2,9,8,7,0,6,5] [] [] t97070 = true := by
  decide +kernel
def t97069 : CertTree := (.conflictDup 2 4 8 10)
theorem t97069_ok : checkTreeNode 11 72 10 [3,1,9,2,0,8,7,0,6,5] [] [] t97069 = true := by
  decide +kernel
def t97068 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t97068_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,7,0,6,5] [9] [] t97068 = true := by
  decide +kernel
def t97067 : CertTree := (.advance 3 5 t135942)
theorem t97067_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,7,9,6,5] [] [] t97067 = true := by
  dsimp only [t97067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135942_ok]
  decide +kernel
def t97066 : CertTree := (.advance 3 5 t135941)
theorem t97066_ok : checkTreeNode 11 72 10 [3,1,0,2,8,9,7,0,6,5] [] [] t97066 = true := by
  dsimp only [t97066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135941_ok]
  decide +kernel
def t97065 : CertTree := (.conflictDup 2 4 8 10)
theorem t97065_ok : checkTreeNode 11 72 10 [3,1,9,2,8,0,7,0,6,5] [] [] t97065 = true := by
  decide +kernel
def t97064 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t97064_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,7,0,6,5] [9] [] t97064 = true := by
  decide +kernel
def t97063 : CertTree := (.branch false t135938 [(2,t135939),(4,t135940)])
theorem t97063_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,9,8,6,5] [] [] t97063 = true := by
  dsimp only [t97063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135938_ok,t135939_ok,t135940_ok]
  decide +kernel
def t97062 : CertTree := (.conflictDup 3 5 8 10)
theorem t97062_ok : checkTreeNode 11 72 10 [3,1,0,2,9,7,0,8,6,5] [] [] t97062 = true := by
  decide +kernel
def t97061 : CertTree := (.conflictDup 2 4 8 10)
theorem t97061_ok : checkTreeNode 11 72 10 [3,1,9,2,0,7,0,8,6,5] [] [] t97061 = true := by
  decide +kernel
def t97060 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97060_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,0,8,6,5] [9] [] t97060 = true := by
  decide +kernel
def t97059 : CertTree := (.conflictDup 5 7 7 9)
theorem t97059_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,8,9,6,5] [] [] t97059 = true := by
  decide +kernel
def t97058 : CertTree := (.conflictDup 3 5 8 10)
theorem t97058_ok : checkTreeNode 11 72 10 [3,1,0,2,9,7,8,0,6,5] [] [] t97058 = true := by
  decide +kernel
def t97057 : CertTree := (.conflictDup 2 4 8 10)
theorem t97057_ok : checkTreeNode 11 72 10 [3,1,9,2,0,7,8,0,6,5] [] [] t97057 = true := by
  decide +kernel
def t97056 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t97056_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,8,0,6,5] [9] [] t97056 = true := by
  decide +kernel
def t97055 : CertTree := (.conflictDup 4 6 7 9)
theorem t97055_ok : checkTreeNode 11 72 10 [3,1,0,2,8,7,0,9,6,5] [] [] t97055 = true := by
  decide +kernel
def t97054 : CertTree := (.advance 3 5 t135937)
theorem t97054_ok : checkTreeNode 11 72 10 [3,1,0,2,8,7,9,0,6,5] [] [] t97054 = true := by
  dsimp only [t97054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135937_ok]
  decide +kernel
def t97053 : CertTree := (.conflictDup 2 4 8 10)
theorem t97053_ok : checkTreeNode 11 72 10 [3,1,9,2,8,7,0,0,6,5] [] [] t97053 = true := by
  decide +kernel
def t97052 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t97052_ok : checkTreeNode 11 72 10 [3,1,0,2,8,7,0,0,6,5] [9] [] t97052 = true := by
  decide +kernel
def t97051 : CertTree := (.branch false t135933 [(2,t135934),(5,t135935),(6,t135936)])
theorem t97051_ok : checkTreeNode 11 72 10 [3,1,0,2,7,0,0,8,6,5] [] [] t97051 = true := by
  dsimp only [t97051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135933_ok,t135934_ok,t135935_ok,t135936_ok]
  decide +kernel
def t97050 : CertTree := (.branch false t135929 [(2,t135930),(5,t135931),(7,t135932)])
theorem t97050_ok : checkTreeNode 11 72 10 [3,1,0,2,7,0,8,0,6,5] [] [] t97050 = true := by
  dsimp only [t97050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135929_ok,t135930_ok,t135931_ok,t135932_ok]
  decide +kernel
def t97049 : CertTree := (.branch false t135925 [(2,t135926),(6,t135927),(7,t135928)])
theorem t97049_ok : checkTreeNode 11 72 10 [3,1,0,2,7,8,0,0,6,5] [] [] t97049 = true := by
  dsimp only [t97049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135925_ok,t135926_ok,t135927_ok,t135928_ok]
  decide +kernel
def t59545 : CertTree := (.branch false t97250 [(2,t97251),(5,t97252),(6,t97253),(7,t97254)])
theorem t59545_ok : checkTreeNode 11 72 9 [4,1,0,2,6,0,0,0,7,3] [] [] t59545 = true := by
  dsimp only [t59545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97250_ok,t97251_ok,t97252_ok,t97253_ok,t97254_ok]
  decide +kernel
def t59544 : CertTree := (.branch false t97245 [(2,t97246),(5,t97247),(6,t97248),(8,t97249)])
theorem t59544_ok : checkTreeNode 11 72 9 [4,1,0,2,6,0,0,7,0,3] [] [] t59544 = true := by
  dsimp only [t59544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97245_ok,t97246_ok,t97247_ok,t97248_ok,t97249_ok]
  decide +kernel
def t59543 : CertTree := (.branch false t97240 [(2,t97241),(5,t97242),(7,t97243),(8,t97244)])
theorem t59543_ok : checkTreeNode 11 72 9 [4,1,0,2,6,0,7,0,0,3] [] [] t59543 = true := by
  dsimp only [t59543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97240_ok,t97241_ok,t97242_ok,t97243_ok,t97244_ok]
  decide +kernel
def t59542 : CertTree := (.branch false t97235 [(2,t97236),(6,t97237),(7,t97238),(8,t97239)])
theorem t59542_ok : checkTreeNode 11 72 9 [4,1,0,2,6,7,0,0,0,3] [] [] t59542 = true := by
  dsimp only [t59542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97235_ok,t97236_ok,t97237_ok,t97238_ok,t97239_ok]
  decide +kernel
def t59375 : CertTree := (.branch false t97084 [(2,t97085),(4,t97086),(5,t97087)])
theorem t59375_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,8,7,6,5] [] [] t59375 = true := by
  dsimp only [t59375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97084_ok,t97085_ok,t97086_ok,t97087_ok]
  decide +kernel
def t59374 : CertTree := (.branch false t97080 [(2,t97081),(4,t97082),(6,t97083)])
theorem t59374_ok : checkTreeNode 11 72 9 [3,1,0,2,0,8,0,7,6,5] [] [] t59374 = true := by
  dsimp only [t59374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97080_ok,t97081_ok,t97082_ok,t97083_ok]
  decide +kernel
def t59373 : CertTree := (.branch false t97076 [(2,t97077),(5,t97078),(6,t97079)])
theorem t59373_ok : checkTreeNode 11 72 9 [3,1,0,2,8,0,0,7,6,5] [] [] t59373 = true := by
  dsimp only [t59373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97076_ok,t97077_ok,t97078_ok,t97079_ok]
  decide +kernel
def t59372 : CertTree := (.conflictDup 1 4 8 10)
theorem t59372_ok : checkTreeNode 11 72 9 [3,1,8,2,0,0,0,7,6,5] [] [] t59372 = true := by
  decide +kernel
def t59371 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59371_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,0,7,6,5] [8] [] t59371 = true := by
  decide +kernel
def t59370 : CertTree := (.branch false t97072 [(2,t97073),(4,t97074),(5,t97075)])
theorem t59370_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,7,8,6,5] [] [] t59370 = true := by
  dsimp only [t59370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97072_ok,t97073_ok,t97074_ok,t97075_ok]
  decide +kernel
def t59369 : CertTree := (.branch false t97068 [(2,t97069),(4,t97070),(7,t97071)])
theorem t59369_ok : checkTreeNode 11 72 9 [3,1,0,2,0,8,7,0,6,5] [] [] t59369 = true := by
  dsimp only [t59369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97068_ok,t97069_ok,t97070_ok,t97071_ok]
  decide +kernel
def t59368 : CertTree := (.branch false t97064 [(2,t97065),(5,t97066),(7,t97067)])
theorem t59368_ok : checkTreeNode 11 72 9 [3,1,0,2,8,0,7,0,6,5] [] [] t59368 = true := by
  dsimp only [t59368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97064_ok,t97065_ok,t97066_ok,t97067_ok]
  decide +kernel
def t59367 : CertTree := (.conflictDup 1 4 8 10)
theorem t59367_ok : checkTreeNode 11 72 9 [3,1,8,2,0,0,7,0,6,5] [] [] t59367 = true := by
  decide +kernel
def t59366 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t59366_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,7,0,6,5] [8] [] t59366 = true := by
  decide +kernel
def t59365 : CertTree := (.branch false t97060 [(2,t97061),(4,t97062),(6,t97063)])
theorem t59365_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,0,8,6,5] [] [] t59365 = true := by
  dsimp only [t59365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97060_ok,t97061_ok,t97062_ok,t97063_ok]
  decide +kernel
def t59364 : CertTree := (.branch false t97056 [(2,t97057),(4,t97058),(7,t97059)])
theorem t59364_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,8,0,6,5] [] [] t59364 = true := by
  dsimp only [t59364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97056_ok,t97057_ok,t97058_ok,t97059_ok]
  decide +kernel
def t59363 : CertTree := (.branch false t97052 [(2,t97053),(6,t97054),(7,t97055)])
theorem t59363_ok : checkTreeNode 11 72 9 [3,1,0,2,8,7,0,0,6,5] [] [] t59363 = true := by
  dsimp only [t59363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97052_ok,t97053_ok,t97054_ok,t97055_ok]
  decide +kernel
def t59362 : CertTree := (.conflictDup 1 4 8 10)
theorem t59362_ok : checkTreeNode 11 72 9 [3,1,8,2,0,7,0,0,6,5] [] [] t59362 = true := by
  decide +kernel
def t59361 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59361_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,0,0,6,5] [8] [] t59361 = true := by
  decide +kernel
def t59360 : CertTree := (.advance 3 5 t97051)
theorem t59360_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,0,8,6,5] [] [] t59360 = true := by
  dsimp only [t59360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97051_ok]
  decide +kernel
def t59359 : CertTree := (.advance 3 5 t97050)
theorem t59359_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,8,0,6,5] [] [] t59359 = true := by
  dsimp only [t59359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97050_ok]
  decide +kernel
def t59358 : CertTree := (.advance 3 5 t97049)
theorem t59358_ok : checkTreeNode 11 72 9 [3,1,0,2,7,8,0,0,6,5] [] [] t59358 = true := by
  dsimp only [t59358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97049_ok]
  decide +kernel
def t59357 : CertTree := (.conflictDup 1 4 8 10)
theorem t59357_ok : checkTreeNode 11 72 9 [3,1,8,2,7,0,0,0,6,5] [] [] t59357 = true := by
  decide +kernel
def t59356 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t59356_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,0,0,6,5] [8] [] t59356 = true := by
  decide +kernel
def t30313 : CertTree := (.advance 3 5 t59545)
theorem t30313_ok : checkTreeNode 11 72 8 [4,1,0,2,6,0,0,0,7,3] [] [] t30313 = true := by
  dsimp only [t30313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59545_ok]
  decide +kernel
def t30312 : CertTree := (.advance 3 5 t59544)
theorem t30312_ok : checkTreeNode 11 72 8 [4,1,0,2,6,0,0,7,0,3] [] [] t30312 = true := by
  dsimp only [t30312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59544_ok]
  decide +kernel
def t30311 : CertTree := (.advance 3 5 t59543)
theorem t30311_ok : checkTreeNode 11 72 8 [4,1,0,2,6,0,7,0,0,3] [] [] t30311 = true := by
  dsimp only [t30311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59543_ok]
  decide +kernel
def t30310 : CertTree := (.advance 3 5 t59542)
theorem t30310_ok : checkTreeNode 11 72 8 [4,1,0,2,6,7,0,0,0,3] [] [] t30310 = true := by
  dsimp only [t30310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59542_ok]
  decide +kernel
def t30309 : CertTree := (.conflictDup 1 3 3 5)
theorem t30309_ok : checkTreeNode 11 72 8 [4,1,7,2,6,0,0,0,0,3] [] [] t30309 = true := by
  decide +kernel
def t30308 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t30308_ok : checkTreeNode 11 72 8 [4,1,0,2,6,0,0,0,0,3] [7] [] t30308 = true := by
  decide +kernel
def t30203 : CertTree := (.branch false t59371 [(2,t59372),(4,t59373),(5,t59374),(6,t59375)])
theorem t30203_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,0,7,6,5] [] [] t30203 = true := by
  dsimp only [t30203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59371_ok,t59372_ok,t59373_ok,t59374_ok,t59375_ok]
  decide +kernel
def t30202 : CertTree := (.branch false t59366 [(2,t59367),(4,t59368),(5,t59369),(7,t59370)])
theorem t30202_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,7,0,6,5] [] [] t30202 = true := by
  dsimp only [t30202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59366_ok,t59367_ok,t59368_ok,t59369_ok,t59370_ok]
  decide +kernel
def t30201 : CertTree := (.branch false t59361 [(2,t59362),(4,t59363),(6,t59364),(7,t59365)])
theorem t30201_ok : checkTreeNode 11 72 8 [3,1,0,2,0,7,0,0,6,5] [] [] t30201 = true := by
  dsimp only [t30201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59361_ok,t59362_ok,t59363_ok,t59364_ok,t59365_ok]
  decide +kernel
def t30200 : CertTree := (.branch false t59356 [(2,t59357),(5,t59358),(6,t59359),(7,t59360)])
theorem t30200_ok : checkTreeNode 11 72 8 [3,1,0,2,7,0,0,0,6,5] [] [] t30200 = true := by
  dsimp only [t30200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59356_ok,t59357_ok,t59358_ok,t59359_ok,t59360_ok]
  decide +kernel
def t30199 : CertTree := (.conflictDup 0 3 8 10)
theorem t30199_ok : checkTreeNode 11 72 8 [3,1,7,2,0,0,0,0,6,5] [] [] t30199 = true := by
  decide +kernel
def t30198 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t30198_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,0,0,6,5] [7] [] t30198 = true := by
  decide +kernel
def t12488 : CertTree := (.branch false t30308 [(2,t30309),(5,t30310),(6,t30311),(7,t30312),(8,t30313)])
theorem t12488_ok : checkTreeNode 11 72 7 [4,1,0,2,6,0,0,0,0,3] [] [] t12488 = true := by
  dsimp only [t12488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30308_ok,t30309_ok,t30310_ok,t30311_ok,t30312_ok,t30313_ok]
  decide +kernel
def t12487 : CertTree := (.dual 1 [(1,p 0x2689e318c)] [])
theorem t12487_ok : checkTreeNode 11 72 7 [4,1,6,2,0,0,0,0,0,3] [] [] t12487 = true := by
  decide +kernel
def t12486 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394834518828c2),(2,p 0x2aaaa89e31482c418820c2),(2,p 0x2aa9e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t12486_ok : checkTreeNode 11 72 7 [4,1,0,2,0,0,0,0,0,3] [6] [] t12486 = true := by
  decide +kernel
def t12416 : CertTree := (.branch false t30198 [(2,t30199),(4,t30200),(5,t30201),(6,t30202),(7,t30203)])
theorem t12416_ok : checkTreeNode 11 72 7 [3,1,0,2,0,0,0,0,6,5] [] [] t12416 = true := by
  dsimp only [t12416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30198_ok,t30199_ok,t30200_ok,t30201_ok,t30202_ok,t30203_ok]
  decide +kernel
end Pure11L72
