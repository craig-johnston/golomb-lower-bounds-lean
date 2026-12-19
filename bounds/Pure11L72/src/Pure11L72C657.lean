import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220780 : CertTree := (.conflictDup 0 6 6 10)
theorem t220780_ok : checkTreeNode 11 72 15 [1,3,14,9,2,6,13,10,5,7] [] [] t220780 = true := by
  decide +kernel
def t220779 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220779_ok : checkTreeNode 11 72 15 [1,3,0,9,2,6,13,10,5,7] [14] [] t220779 = true := by
  decide +kernel
def t208782 : CertTree := (.conflictDup 4 6 6 8)
theorem t208782_ok : checkTreeNode 11 72 14 [1,3,0,8,2,13,9,6,5,7] [] [] t208782 = true := by
  decide +kernel
def t208781 : CertTree := (.conflictDup 0 5 6 10)
theorem t208781_ok : checkTreeNode 11 72 14 [1,3,13,8,2,0,9,6,5,7] [] [] t208781 = true := by
  decide +kernel
def t208780 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t208780_ok : checkTreeNode 11 72 14 [1,3,0,8,2,0,9,6,5,7] [13] [] t208780 = true := by
  decide +kernel
def t208779 : CertTree := (.conflictDup 3 7 7 10)
theorem t208779_ok : checkTreeNode 11 72 14 [1,3,0,9,2,8,6,13,5,7] [] [] t208779 = true := by
  decide +kernel
def t208778 : CertTree := (.conflictDup 1 3 4 7)
theorem t208778_ok : checkTreeNode 11 72 14 [1,3,13,9,2,8,6,0,5,7] [] [] t208778 = true := by
  decide +kernel
def t208777 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208777_ok : checkTreeNode 11 72 14 [1,3,0,9,2,8,6,0,5,7] [13] [] t208777 = true := by
  decide +kernel
def t208776 : CertTree := (.conflictDup 3 7 7 10)
theorem t208776_ok : checkTreeNode 11 72 14 [1,3,0,8,2,9,6,13,5,7] [] [] t208776 = true := by
  decide +kernel
def t208775 : CertTree := (.conflictDup 0 3 4 7)
theorem t208775_ok : checkTreeNode 11 72 14 [1,3,13,8,2,9,6,0,5,7] [] [] t208775 = true := by
  decide +kernel
def t208774 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208774_ok : checkTreeNode 11 72 14 [1,3,0,8,2,9,6,0,5,7] [13] [] t208774 = true := by
  decide +kernel
def t208773 : CertTree := (.branch false t220779 [(2,t220780)])
theorem t208773_ok : checkTreeNode 11 72 14 [1,3,0,9,2,6,13,10,5,7] [] [] t208773 = true := by
  dsimp only [t208773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220779_ok,t220780_ok]
  decide +kernel
def t208772 : CertTree := (.conflictDup 2 4 7 10)
theorem t208772_ok : checkTreeNode 11 72 14 [1,3,13,9,2,6,0,10,5,7] [] [] t208772 = true := by
  decide +kernel
def t208771 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t208771_ok : checkTreeNode 11 72 14 [1,3,0,9,2,6,0,10,5,7] [13] [] t208771 = true := by
  decide +kernel
def t208770 : CertTree := (.conflictDup 4 7 7 9)
theorem t208770_ok : checkTreeNode 11 72 14 [1,3,0,9,2,6,10,13,5,7] [] [] t208770 = true := by
  decide +kernel
def t208769 : CertTree := (.conflictDup 1 3 5 7)
theorem t208769_ok : checkTreeNode 11 72 14 [1,3,13,9,2,6,10,0,5,7] [] [] t208769 = true := by
  decide +kernel
def t208768 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208768_ok : checkTreeNode 11 72 14 [1,3,0,9,2,6,10,0,5,7] [13] [] t208768 = true := by
  decide +kernel
def t185986 : CertTree := (.branch false t208780 [(2,t208781),(5,t208782)])
theorem t185986_ok : checkTreeNode 11 72 13 [1,3,0,8,2,0,9,6,5,7] [] [] t185986 = true := by
  dsimp only [t185986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208780_ok,t208781_ok,t208782_ok]
  decide +kernel
def t185985 : CertTree := (.conflictDup 3 6 6 9)
theorem t185985_ok : checkTreeNode 11 72 13 [1,3,0,7,2,12,10,6,5,8] [] [] t185985 = true := by
  decide +kernel
def t185984 : CertTree := (.conflictDup 2 4 7 10)
theorem t185984_ok : checkTreeNode 11 72 13 [1,3,12,7,2,0,10,6,5,8] [] [] t185984 = true := by
  decide +kernel
def t185983 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185983_ok : checkTreeNode 11 72 13 [1,3,0,7,2,0,10,6,5,8] [12] [] t185983 = true := by
  decide +kernel
def t185982 : CertTree := (.branch false t208777 [(2,t208778),(7,t208779)])
theorem t185982_ok : checkTreeNode 11 72 13 [1,3,0,9,2,8,6,0,5,7] [] [] t185982 = true := by
  dsimp only [t185982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208777_ok,t208778_ok,t208779_ok]
  decide +kernel
def t185981 : CertTree := (.branch false t208774 [(2,t208775),(7,t208776)])
theorem t185981_ok : checkTreeNode 11 72 13 [1,3,0,8,2,9,6,0,5,7] [] [] t185981 = true := by
  dsimp only [t185981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208774_ok,t208775_ok,t208776_ok]
  decide +kernel
def t185980 : CertTree := (.conflictDup 4 6 7 9)
theorem t185980_ok : checkTreeNode 11 72 13 [1,3,7,0,2,12,6,9,5,8] [] [] t185980 = true := by
  decide +kernel
def t185979 : CertTree := (.conflictDup 1 4 7 10)
theorem t185979_ok : checkTreeNode 11 72 13 [1,3,7,12,2,0,6,9,5,8] [] [] t185979 = true := by
  decide +kernel
def t185978 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t185978_ok : checkTreeNode 11 72 13 [1,3,7,0,2,0,6,9,5,8] [12] [] t185978 = true := by
  decide +kernel
def t185977 : CertTree := (.branch false t208771 [(2,t208772),(6,t208773)])
theorem t185977_ok : checkTreeNode 11 72 13 [1,3,0,9,2,6,0,10,5,7] [] [] t185977 = true := by
  dsimp only [t185977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208771_ok,t208772_ok,t208773_ok]
  decide +kernel
def t185976 : CertTree := (.branch false t208768 [(2,t208769),(7,t208770)])
theorem t185976_ok : checkTreeNode 11 72 13 [1,3,0,9,2,6,10,0,5,7] [] [] t185976 = true := by
  dsimp only [t185976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208768_ok,t208769_ok,t208770_ok]
  decide +kernel
def t154536 : CertTree := (.advance 8 10 t185986)
theorem t154536_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,9,6,5,7] [] [] t154536 = true := by
  dsimp only [t154536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185986_ok]
  decide +kernel
def t154535 : CertTree := (.branch false t185983 [(2,t185984),(5,t185985)])
theorem t154535_ok : checkTreeNode 11 72 12 [1,3,0,7,2,0,10,6,5,8] [] [] t154535 = true := by
  dsimp only [t154535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185983_ok,t185984_ok,t185985_ok]
  decide +kernel
def t154534 : CertTree := (.advance 8 10 t185982)
theorem t154534_ok : checkTreeNode 11 72 12 [1,3,0,9,2,8,6,0,5,7] [] [] t154534 = true := by
  dsimp only [t154534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185982_ok]
  decide +kernel
def t154533 : CertTree := (.conflictDup 3 6 7 10)
theorem t154533_ok : checkTreeNode 11 72 12 [1,3,0,8,2,11,6,9,5,7] [] [] t154533 = true := by
  decide +kernel
def t154532 : CertTree := (.conflictDup 2 5 7 10)
theorem t154532_ok : checkTreeNode 11 72 12 [1,3,11,8,2,0,6,9,5,7] [] [] t154532 = true := by
  decide +kernel
def t154531 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154531_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,6,9,5,7] [11] [] t154531 = true := by
  decide +kernel
def t154530 : CertTree := (.advance 8 10 t185981)
theorem t154530_ok : checkTreeNode 11 72 12 [1,3,0,8,2,9,6,0,5,7] [] [] t154530 = true := by
  dsimp only [t154530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185981_ok]
  decide +kernel
def t154529 : CertTree := (.conflictDup 4 6 8 10)
theorem t154529_ok : checkTreeNode 11 72 12 [1,3,0,7,2,11,6,10,5,8] [] [] t154529 = true := by
  decide +kernel
def t154528 : CertTree := (.conflictDup 1 5 7 10)
theorem t154528_ok : checkTreeNode 11 72 12 [1,3,11,7,2,0,6,10,5,8] [] [] t154528 = true := by
  decide +kernel
def t154527 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154527_ok : checkTreeNode 11 72 12 [1,3,0,7,2,0,6,10,5,8] [11] [] t154527 = true := by
  decide +kernel
def t154526 : CertTree := (.conflictDup 5 7 7 9)
theorem t154526_ok : checkTreeNode 11 72 12 [1,3,0,7,2,10,6,11,5,8] [] [] t154526 = true := by
  decide +kernel
def t154525 : CertTree := (.conflictDup 2 4 4 7)
theorem t154525_ok : checkTreeNode 11 72 12 [1,3,11,7,2,10,6,0,5,8] [] [] t154525 = true := by
  decide +kernel
def t154524 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t154524_ok : checkTreeNode 11 72 12 [1,3,0,7,2,10,6,0,5,8] [11] [] t154524 = true := by
  decide +kernel
def t154523 : CertTree := (.branch false t185978 [(3,t185979),(5,t185980)])
theorem t154523_ok : checkTreeNode 11 72 12 [1,3,7,0,2,0,6,9,5,8] [] [] t154523 = true := by
  dsimp only [t154523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185978_ok,t185979_ok,t185980_ok]
  decide +kernel
def t154522 : CertTree := (.conflictDup 3 6 6 8)
theorem t154522_ok : checkTreeNode 11 72 12 [1,3,0,11,2,6,10,9,5,7] [] [] t154522 = true := by
  decide +kernel
def t154521 : CertTree := (.conflictDup 1 3 7 9)
theorem t154521_ok : checkTreeNode 11 72 12 [1,3,11,0,2,6,10,9,5,7] [] [] t154521 = true := by
  decide +kernel
def t154520 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t154520_ok : checkTreeNode 11 72 12 [1,3,0,0,2,6,10,9,5,7] [11] [] t154520 = true := by
  decide +kernel
def t154519 : CertTree := (.advance 8 10 t185977)
theorem t154519_ok : checkTreeNode 11 72 12 [1,3,0,9,2,6,0,10,5,7] [] [] t154519 = true := by
  dsimp only [t154519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185977_ok]
  decide +kernel
def t154518 : CertTree := (.advance 8 10 t185976)
theorem t154518_ok : checkTreeNode 11 72 12 [1,3,0,9,2,6,10,0,5,7] [] [] t154518 = true := by
  dsimp only [t154518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185976_ok]
  decide +kernel
def t116904 : CertTree := (.advance 7 9 t154536)
theorem t116904_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,9,6,5,7] [] [] t116904 = true := by
  dsimp only [t116904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154536_ok]
  decide +kernel
def t116903 : CertTree := (.conflictDup 4 7 7 10)
theorem t116903_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,10,6,5,8] [] [] t116903 = true := by
  decide +kernel
def t116902 : CertTree := (.conflictDup 3 6 7 10)
theorem t116902_ok : checkTreeNode 11 72 11 [1,3,0,10,2,7,0,6,5,8] [] [] t116902 = true := by
  decide +kernel
def t116901 : CertTree := (.conflictDup 1 3 8 10)
theorem t116901_ok : checkTreeNode 11 72 11 [1,3,10,0,2,7,0,6,5,8] [] [] t116901 = true := by
  decide +kernel
def t116900 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t116900_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,0,6,5,8] [10] [] t116900 = true := by
  decide +kernel
def t116899 : CertTree := (.advance 7 9 t154535)
theorem t116899_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,10,6,5,8] [] [] t116899 = true := by
  dsimp only [t116899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154535_ok]
  decide +kernel
def t116898 : CertTree := (.conflictDup 3 6 7 10)
theorem t116898_ok : checkTreeNode 11 72 11 [1,3,0,7,2,10,0,6,5,8] [] [] t116898 = true := by
  decide +kernel
def t116897 : CertTree := (.conflictDup 1 3 8 10)
theorem t116897_ok : checkTreeNode 11 72 11 [1,3,10,7,2,0,0,6,5,8] [] [] t116897 = true := by
  decide +kernel
def t116896 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t116896_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,0,6,5,8] [10] [] t116896 = true := by
  decide +kernel
def t116895 : CertTree := (.conflictDup 4 6 8 10)
theorem t116895_ok : checkTreeNode 11 72 11 [1,3,0,9,2,10,6,8,5,7] [] [] t116895 = true := by
  decide +kernel
def t116894 : CertTree := (.conflictDup 1 3 7 9)
theorem t116894_ok : checkTreeNode 11 72 11 [1,3,10,9,2,0,6,8,5,7] [] [] t116894 = true := by
  decide +kernel
def t116893 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t116893_ok : checkTreeNode 11 72 11 [1,3,0,9,2,0,6,8,5,7] [10] [] t116893 = true := by
  decide +kernel
def t116892 : CertTree := (.advance 3 5 t154534)
theorem t116892_ok : checkTreeNode 11 72 11 [1,3,0,9,2,8,6,0,5,7] [] [] t116892 = true := by
  dsimp only [t116892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154534_ok]
  decide +kernel
def t116891 : CertTree := (.branch false t154531 [(2,t154532),(5,t154533)])
theorem t116891_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,6,9,5,7] [] [] t116891 = true := by
  dsimp only [t116891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154531_ok,t154532_ok,t154533_ok]
  decide +kernel
def t116890 : CertTree := (.advance 4 6 t154530)
theorem t116890_ok : checkTreeNode 11 72 11 [1,3,0,8,2,9,6,0,5,7] [] [] t116890 = true := by
  dsimp only [t116890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154530_ok]
  decide +kernel
def t116889 : CertTree := (.branch false t154527 [(2,t154528),(5,t154529)])
theorem t116889_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,6,10,5,8] [] [] t116889 = true := by
  dsimp only [t116889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154527_ok,t154528_ok,t154529_ok]
  decide +kernel
def t116888 : CertTree := (.branch false t154524 [(2,t154525),(7,t154526)])
theorem t116888_ok : checkTreeNode 11 72 11 [1,3,0,7,2,10,6,0,5,8] [] [] t116888 = true := by
  dsimp only [t116888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154524_ok,t154525_ok,t154526_ok]
  decide +kernel
def t116887 : CertTree := (.conflictDup 1 3 8 10)
theorem t116887_ok : checkTreeNode 11 72 11 [1,3,10,7,2,0,6,0,5,8] [] [] t116887 = true := by
  decide +kernel
def t116886 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t116886_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,6,0,5,8] [10] [] t116886 = true := by
  decide +kernel
def t116885 : CertTree := (.advance 0 3 t154523)
theorem t116885_ok : checkTreeNode 11 72 11 [1,3,7,0,2,0,6,9,5,8] [] [] t116885 = true := by
  dsimp only [t116885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154523_ok]
  decide +kernel
def t116884 : CertTree := (.branch false t154520 [(2,t154521),(3,t154522)])
theorem t116884_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,10,9,5,7] [] [] t116884 = true := by
  dsimp only [t116884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154520_ok,t154521_ok,t154522_ok]
  decide +kernel
def t116883 : CertTree := (.conflictDup 3 5 8 10)
theorem t116883_ok : checkTreeNode 11 72 11 [1,3,0,10,2,6,0,9,5,7] [] [] t116883 = true := by
  decide +kernel
def t116882 : CertTree := (.conflictDup 0 3 7 9)
theorem t116882_ok : checkTreeNode 11 72 11 [1,3,10,0,2,6,0,9,5,7] [] [] t116882 = true := by
  decide +kernel
def t116881 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t116881_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,0,9,5,7] [10] [] t116881 = true := by
  decide +kernel
def t116880 : CertTree := (.conflictDup 5 7 7 9)
theorem t116880_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,9,10,5,7] [] [] t116880 = true := by
  decide +kernel
def t116879 : CertTree := (.conflictDup 3 5 8 10)
theorem t116879_ok : checkTreeNode 11 72 11 [1,3,0,10,2,6,9,0,5,7] [] [] t116879 = true := by
  decide +kernel
def t116878 : CertTree := (.dual 4 [(2,p 0x94202908)] [])
theorem t116878_ok : checkTreeNode 11 72 11 [1,3,10,0,2,6,9,0,5,7] [] [] t116878 = true := by
  decide +kernel
def t116877 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t116877_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,9,0,5,7] [10] [] t116877 = true := by
  decide +kernel
def t116876 : CertTree := (.advance 3 5 t154519)
theorem t116876_ok : checkTreeNode 11 72 11 [1,3,0,9,2,6,0,10,5,7] [] [] t116876 = true := by
  dsimp only [t116876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154519_ok]
  decide +kernel
def t116875 : CertTree := (.advance 3 5 t154518)
theorem t116875_ok : checkTreeNode 11 72 11 [1,3,0,9,2,6,10,0,5,7] [] [] t116875 = true := by
  dsimp only [t116875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154518_ok]
  decide +kernel
def t116874 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t116874_ok : checkTreeNode 11 72 11 [1,3,10,9,2,6,0,0,5,7] [] [] t116874 = true := by
  decide +kernel
def t116873 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t116873_ok : checkTreeNode 11 72 11 [1,3,0,9,2,6,0,0,5,7] [10] [] t116873 = true := by
  decide +kernel
def t116872 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t116872_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,10,7,5,9] [] [] t116872 = true := by
  decide +kernel
def t116871 : CertTree := (.conflictDup 3 5 7 9)
theorem t116871_ok : checkTreeNode 11 72 11 [1,3,0,10,2,6,0,7,5,9] [] [] t116871 = true := by
  decide +kernel
def t116870 : CertTree := (.conflictDup 0 3 8 10)
theorem t116870_ok : checkTreeNode 11 72 11 [1,3,10,0,2,6,0,7,5,9] [] [] t116870 = true := by
  decide +kernel
def t116869 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t116869_ok : checkTreeNode 11 72 11 [1,3,0,0,2,6,0,7,5,9] [10] [] t116869 = true := by
  decide +kernel
def t78399 : CertTree := (.conflictDup 4 6 7 9)
theorem t78399_ok : checkTreeNode 11 72 10 [1,3,0,0,2,9,8,6,5,7] [] [] t78399 = true := by
  decide +kernel
def t78398 : CertTree := (.conflictDup 3 5 7 9)
theorem t78398_ok : checkTreeNode 11 72 10 [1,3,0,9,2,0,8,6,5,7] [] [] t78398 = true := by
  decide +kernel
def t78397 : CertTree := (.conflictDup 1 3 8 10)
theorem t78397_ok : checkTreeNode 11 72 10 [1,3,9,0,2,0,8,6,5,7] [] [] t78397 = true := by
  decide +kernel
def t78396 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78396_ok : checkTreeNode 11 72 10 [1,3,0,0,2,0,8,6,5,7] [9] [] t78396 = true := by
  decide +kernel
def t78395 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t78395_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,9,6,5,7] [] [] t78395 = true := by
  decide +kernel
def t78394 : CertTree := (.conflictDup 3 5 7 9)
theorem t78394_ok : checkTreeNode 11 72 10 [1,3,0,9,2,8,0,6,5,7] [] [] t78394 = true := by
  decide +kernel
def t78393 : CertTree := (.conflictDup 1 3 8 10)
theorem t78393_ok : checkTreeNode 11 72 10 [1,3,9,0,2,8,0,6,5,7] [] [] t78393 = true := by
  decide +kernel
def t78392 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t78392_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,0,6,5,7] [9] [] t78392 = true := by
  decide +kernel
def t78391 : CertTree := (.advance 3 5 t116904)
theorem t78391_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,9,6,5,7] [] [] t78391 = true := by
  dsimp only [t78391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116904_ok]
  decide +kernel
def t78390 : CertTree := (.conflictDup 4 6 7 9)
theorem t78390_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,0,6,5,7] [] [] t78390 = true := by
  decide +kernel
def t78389 : CertTree := (.conflictDup 1 3 8 10)
theorem t78389_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,0,6,5,7] [] [] t78389 = true := by
  decide +kernel
def t78388 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t78388_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,0,6,5,7] [9] [] t78388 = true := by
  decide +kernel
def t78387 : CertTree := (.branch false t116900 [(2,t116901),(3,t116902),(6,t116903)])
theorem t78387_ok : checkTreeNode 11 72 10 [1,3,0,0,2,7,0,6,5,8] [] [] t78387 = true := by
  dsimp only [t78387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116900_ok,t116901_ok,t116902_ok,t116903_ok]
  decide +kernel
def t78386 : CertTree := (.branch false t116896 [(2,t116897),(5,t116898),(6,t116899)])
theorem t78386_ok : checkTreeNode 11 72 10 [1,3,0,7,2,0,0,6,5,8] [] [] t78386 = true := by
  dsimp only [t78386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116896_ok,t116897_ok,t116898_ok,t116899_ok]
  decide +kernel
def t78385 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t78385_ok : checkTreeNode 11 72 10 [1,3,0,0,2,9,6,8,5,7] [] [] t78385 = true := by
  decide +kernel
def t78384 : CertTree := (.branch false t116893 [(2,t116894),(5,t116895)])
theorem t78384_ok : checkTreeNode 11 72 10 [1,3,0,9,2,0,6,8,5,7] [] [] t78384 = true := by
  dsimp only [t78384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116893_ok,t116894_ok,t116895_ok]
  decide +kernel
def t78383 : CertTree := (.conflictDup 1 3 8 10)
theorem t78383_ok : checkTreeNode 11 72 10 [1,3,9,0,2,0,6,8,5,7] [] [] t78383 = true := by
  decide +kernel
def t78382 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78382_ok : checkTreeNode 11 72 10 [1,3,0,0,2,0,6,8,5,7] [9] [] t78382 = true := by
  decide +kernel
def t78381 : CertTree := (.conflictDup 5 7 7 9)
theorem t78381_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,6,9,5,7] [] [] t78381 = true := by
  decide +kernel
def t78380 : CertTree := (.advance 4 6 t116892)
theorem t78380_ok : checkTreeNode 11 72 10 [1,3,0,9,2,8,6,0,5,7] [] [] t78380 = true := by
  dsimp only [t78380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116892_ok]
  decide +kernel
def t78379 : CertTree := (.conflictDup 1 3 8 10)
theorem t78379_ok : checkTreeNode 11 72 10 [1,3,9,0,2,8,6,0,5,7] [] [] t78379 = true := by
  decide +kernel
def t78378 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t78378_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,6,0,5,7] [9] [] t78378 = true := by
  decide +kernel
def t78377 : CertTree := (.advance 3 5 t116891)
theorem t78377_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,6,9,5,7] [] [] t78377 = true := by
  dsimp only [t78377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116891_ok]
  decide +kernel
def t78376 : CertTree := (.advance 3 5 t116890)
theorem t78376_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,6,0,5,7] [] [] t78376 = true := by
  dsimp only [t78376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116890_ok]
  decide +kernel
def t78375 : CertTree := (.conflictDup 1 3 8 10)
theorem t78375_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,6,0,5,7] [] [] t78375 = true := by
  decide +kernel
def t78374 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t78374_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,6,0,5,7] [9] [] t78374 = true := by
  decide +kernel
def t78373 : CertTree := (.branch false t116886 [(2,t116887),(5,t116888),(7,t116889)])
theorem t78373_ok : checkTreeNode 11 72 10 [1,3,0,7,2,0,6,0,5,8] [] [] t78373 = true := by
  dsimp only [t78373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116886_ok,t116887_ok,t116888_ok,t116889_ok]
  decide +kernel
def t78372 : CertTree := (.advance 1 3 t116885)
theorem t78372_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,6,9,5,8] [] [] t78372 = true := by
  dsimp only [t78372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116885_ok]
  decide +kernel
def t78371 : CertTree := (.conflictDup 0 3 4 6)
theorem t78371_ok : checkTreeNode 11 72 10 [1,3,7,0,2,9,6,0,5,8] [] [] t78371 = true := by
  decide +kernel
def t78370 : CertTree := (.conflictDup 0 3 3 5)
theorem t78370_ok : checkTreeNode 11 72 10 [1,3,7,9,2,0,6,0,5,8] [] [] t78370 = true := by
  decide +kernel
def t78369 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t78369_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,6,0,5,8] [9] [] t78369 = true := by
  decide +kernel
def t78368 : CertTree := (.conflictDup 6 8 8 10)
theorem t78368_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,6,8,5,9] [] [] t78368 = true := by
  decide +kernel
def t78367 : CertTree := (.conflictDup 0 3 4 6)
theorem t78367_ok : checkTreeNode 11 72 10 [1,3,7,0,2,9,6,8,5,0] [] [] t78367 = true := by
  decide +kernel
def t78366 : CertTree := (.conflictDup 1 4 6 9)
theorem t78366_ok : checkTreeNode 11 72 10 [1,3,7,9,2,0,6,8,5,0] [] [] t78366 = true := by
  decide +kernel
def t78365 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e54831478c41852082902),(2,p 0xa94a48a520528e44731468a41842082102),(2,p 0x54a52452903c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t78365_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,6,8,5,0] [9] [] t78365 = true := by
  decide +kernel
def t78364 : CertTree := (.branch false t116881 [(2,t116882),(3,t116883),(6,t116884)])
theorem t78364_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,0,9,5,7] [] [] t78364 = true := by
  dsimp only [t78364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116881_ok,t116882_ok,t116883_ok,t116884_ok]
  decide +kernel
def t78363 : CertTree := (.branch false t116877 [(2,t116878),(3,t116879),(7,t116880)])
theorem t78363_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,9,0,5,7] [] [] t78363 = true := by
  dsimp only [t78363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116877_ok,t116878_ok,t116879_ok,t116880_ok]
  decide +kernel
def t78362 : CertTree := (.branch false t116873 [(2,t116874),(6,t116875),(7,t116876)])
theorem t78362_ok : checkTreeNode 11 72 10 [1,3,0,9,2,6,0,0,5,7] [] [] t78362 = true := by
  dsimp only [t78362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116873_ok,t116874_ok,t116875_ok,t116876_ok]
  decide +kernel
def t78361 : CertTree := (.conflictDup 1 3 8 10)
theorem t78361_ok : checkTreeNode 11 72 10 [1,3,9,0,2,6,0,0,5,7] [] [] t78361 = true := by
  decide +kernel
def t78360 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t78360_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,0,0,5,7] [9] [] t78360 = true := by
  decide +kernel
def t78359 : CertTree := (.branch false t116869 [(2,t116870),(3,t116871),(6,t116872)])
theorem t78359_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,0,7,5,9] [] [] t78359 = true := by
  dsimp only [t78359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116869_ok,t116870_ok,t116871_ok,t116872_ok]
  decide +kernel
def t78358 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t78358_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,9,7,5,0] [] [] t78358 = true := by
  decide +kernel
def t78357 : CertTree := (.dual 10 [(1,p 0xa94a48a520a92730839439c834518828c2),(6,p 0x5294)] [])
theorem t78357_ok : checkTreeNode 11 72 10 [1,3,0,9,2,6,0,7,5,0] [] [] t78357 = true := by
  decide +kernel
def t78356 : CertTree := (.conflictDup 1 3 7 9)
theorem t78356_ok : checkTreeNode 11 72 10 [1,3,9,0,2,6,0,7,5,0] [] [] t78356 = true := by
  decide +kernel
def t78355 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t78355_ok : checkTreeNode 11 72 10 [1,3,0,0,2,6,0,7,5,0] [9] [] t78355 = true := by
  decide +kernel
def t45018 : CertTree := (.branch false t78396 [(2,t78397),(3,t78398),(5,t78399)])
theorem t45018_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,8,6,5,7] [] [] t45018 = true := by
  dsimp only [t45018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78396_ok,t78397_ok,t78398_ok,t78399_ok]
  decide +kernel
def t45017 : CertTree := (.branch false t78392 [(2,t78393),(3,t78394),(6,t78395)])
theorem t45017_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,0,6,5,7] [] [] t45017 = true := by
  dsimp only [t45017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78392_ok,t78393_ok,t78394_ok,t78395_ok]
  decide +kernel
def t45016 : CertTree := (.branch false t78388 [(2,t78389),(5,t78390),(6,t78391)])
theorem t45016_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,0,6,5,7] [] [] t45016 = true := by
  dsimp only [t45016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78388_ok,t78389_ok,t78390_ok,t78391_ok]
  decide +kernel
def t45015 : CertTree := (.conflictDup 0 3 8 10)
theorem t45015_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,0,6,5,7] [] [] t45015 = true := by
  decide +kernel
def t45014 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t45014_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,0,6,5,7] [8] [] t45014 = true := by
  decide +kernel
def t45013 : CertTree := (.conflictDup 6 8 8 10)
theorem t45013_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,7,6,5,8] [] [] t45013 = true := by
  decide +kernel
def t45012 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t45012_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,7,6,5,0] [] [] t45012 = true := by
  decide +kernel
def t45011 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t45011_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,7,6,5,0] [] [] t45011 = true := by
  decide +kernel
def t45010 : CertTree := (.conflictDup 1 3 7 9)
theorem t45010_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,7,6,5,0] [] [] t45010 = true := by
  decide +kernel
def t45009 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45009_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,7,6,5,0] [8] [] t45009 = true := by
  decide +kernel
def t45008 : CertTree := (.advance 4 6 t78387)
theorem t45008_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,0,6,5,8] [] [] t45008 = true := by
  dsimp only [t45008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78387_ok]
  decide +kernel
def t45007 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t45007_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,8,6,5,0] [] [] t45007 = true := by
  decide +kernel
def t45006 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t45006_ok : checkTreeNode 11 72 9 [1,3,0,8,2,7,0,6,5,0] [] [] t45006 = true := by
  decide +kernel
def t45005 : CertTree := (.conflictDup 1 3 7 9)
theorem t45005_ok : checkTreeNode 11 72 9 [1,3,8,0,2,7,0,6,5,0] [] [] t45005 = true := by
  decide +kernel
def t45004 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t45004_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,0,6,5,0] [8] [] t45004 = true := by
  decide +kernel
def t45003 : CertTree := (.advance 3 5 t78386)
theorem t45003_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,0,6,5,8] [] [] t45003 = true := by
  dsimp only [t45003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78386_ok]
  decide +kernel
def t45002 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t45002_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,8,6,5,0] [] [] t45002 = true := by
  decide +kernel
def t45001 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t45001_ok : checkTreeNode 11 72 9 [1,3,0,7,2,8,0,6,5,0] [] [] t45001 = true := by
  decide +kernel
def t45000 : CertTree := (.conflictDup 1 3 7 9)
theorem t45000_ok : checkTreeNode 11 72 9 [1,3,8,7,2,0,0,6,5,0] [] [] t45000 = true := by
  decide +kernel
def t44999 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t44999_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,0,6,5,0] [8] [] t44999 = true := by
  decide +kernel
def t44998 : CertTree := (.branch false t78382 [(2,t78383),(3,t78384),(5,t78385)])
theorem t44998_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,6,8,5,7] [] [] t44998 = true := by
  dsimp only [t44998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78382_ok,t78383_ok,t78384_ok,t78385_ok]
  decide +kernel
def t44997 : CertTree := (.branch false t78378 [(2,t78379),(3,t78380),(7,t78381)])
theorem t44997_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,6,0,5,7] [] [] t44997 = true := by
  dsimp only [t44997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78378_ok,t78379_ok,t78380_ok,t78381_ok]
  decide +kernel
def t44996 : CertTree := (.branch false t78374 [(2,t78375),(5,t78376),(7,t78377)])
theorem t44996_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,6,0,5,7] [] [] t44996 = true := by
  dsimp only [t44996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78374_ok,t78375_ok,t78376_ok,t78377_ok]
  decide +kernel
def t44995 : CertTree := (.conflictDup 0 3 8 10)
theorem t44995_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,6,0,5,7] [] [] t44995 = true := by
  decide +kernel
def t44994 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44994_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,6,0,5,7] [8] [] t44994 = true := by
  decide +kernel
def t44993 : CertTree := (.conflictDup 6 8 8 10)
theorem t44993_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,6,7,5,8] [] [] t44993 = true := by
  decide +kernel
def t44992 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t44992_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,6,7,5,0] [] [] t44992 = true := by
  decide +kernel
def t44991 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t44991_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,6,7,5,0] [] [] t44991 = true := by
  decide +kernel
def t44990 : CertTree := (.conflictDup 0 3 7 9)
theorem t44990_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,6,7,5,0] [] [] t44990 = true := by
  decide +kernel
def t44989 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t44989_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,6,7,5,0] [8] [] t44989 = true := by
  decide +kernel
def t44988 : CertTree := (.conflictDup 5 7 8 10)
theorem t44988_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,6,0,5,8] [] [] t44988 = true := by
  decide +kernel
def t44987 : CertTree := (.conflictDup 5 7 7 9)
theorem t44987_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,6,8,5,0] [] [] t44987 = true := by
  decide +kernel
def t44986 : CertTree := (.dual 10002 [(667,p 0x54a524a94838a4184a0a34618830c2),(666,p 0x15294926420e1c318818c2)] [])
theorem t44986_ok : checkTreeNode 11 72 9 [1,3,0,8,2,7,6,0,5,0] [] [] t44986 = true := by
  decide +kernel
def t44985 : CertTree := (.dual 4 [(1,p 0xa94a4932107162106),(1,p 0xa94a4884202108)] [])
theorem t44985_ok : checkTreeNode 11 72 9 [1,3,8,0,2,7,6,0,5,0] [] [] t44985 = true := by
  decide +kernel
def t44984 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t44984_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,6,0,5,0] [8] [] t44984 = true := by
  decide +kernel
def t44983 : CertTree := (.advance 3 5 t78373)
theorem t44983_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,6,0,5,8] [] [] t44983 = true := by
  dsimp only [t44983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78373_ok]
  decide +kernel
def t44982 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t44982_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,6,8,5,0] [] [] t44982 = true := by
  decide +kernel
def t44981 : CertTree := (.dual 12 [(1,p 0xa94a4952907128309414420834618830c2)] [])
theorem t44981_ok : checkTreeNode 11 72 9 [1,3,0,7,2,8,6,0,5,0] [] [] t44981 = true := by
  decide +kernel
def t44980 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t44980_ok : checkTreeNode 11 72 9 [1,3,8,7,2,0,6,0,5,0] [] [] t44980 = true := by
  decide +kernel
def t44979 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t44979_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,6,0,5,0] [8] [] t44979 = true := by
  decide +kernel
def t44978 : CertTree := (.branch false t78369 [(3,t78370),(5,t78371),(7,t78372)])
theorem t44978_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,6,0,5,8] [] [] t44978 = true := by
  dsimp only [t44978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78369_ok,t78370_ok,t78371_ok,t78372_ok]
  decide +kernel
def t44977 : CertTree := (.branch false t78365 [(3,t78366),(5,t78367),(9,t78368)])
theorem t44977_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,6,8,5,0] [] [] t44977 = true := by
  dsimp only [t44977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78365_ok,t78366_ok,t78367_ok,t78368_ok]
  decide +kernel
def t44976 : CertTree := (.conflictDup 1 3 4 6)
theorem t44976_ok : checkTreeNode 11 72 9 [1,3,7,0,2,8,6,0,5,0] [] [] t44976 = true := by
  decide +kernel
def t44975 : CertTree := (.conflictDup 1 3 3 5)
theorem t44975_ok : checkTreeNode 11 72 9 [1,3,7,8,2,0,6,0,5,0] [] [] t44975 = true := by
  decide +kernel
def t44974 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t44974_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,6,0,5,0] [8] [] t44974 = true := by
  decide +kernel
def t44973 : CertTree := (.branch false t78360 [(2,t78361),(3,t78362),(6,t78363),(7,t78364)])
theorem t44973_ok : checkTreeNode 11 72 9 [1,3,0,0,2,6,0,0,5,7] [] [] t44973 = true := by
  dsimp only [t44973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78360_ok,t78361_ok,t78362_ok,t78363_ok,t78364_ok]
  decide +kernel
def t44972 : CertTree := (.branch false t78355 [(2,t78356),(3,t78357),(6,t78358),(9,t78359)])
theorem t44972_ok : checkTreeNode 11 72 9 [1,3,0,0,2,6,0,7,5,0] [] [] t44972 = true := by
  dsimp only [t44972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78355_ok,t78356_ok,t78357_ok,t78358_ok,t78359_ok]
  decide +kernel
def t22095 : CertTree := (.branch false t45014 [(2,t45015),(3,t45016),(5,t45017),(6,t45018)])
theorem t22095_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,0,6,5,7] [] [] t22095 = true := by
  dsimp only [t22095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45014_ok,t45015_ok,t45016_ok,t45017_ok,t45018_ok]
  decide +kernel
def t22094 : CertTree := (.branch false t45009 [(2,t45010),(3,t45011),(5,t45012),(9,t45013)])
theorem t22094_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,7,6,5,0] [] [] t22094 = true := by
  dsimp only [t22094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45009_ok,t45010_ok,t45011_ok,t45012_ok,t45013_ok]
  decide +kernel
def t22093 : CertTree := (.branch false t45004 [(2,t45005),(3,t45006),(6,t45007),(9,t45008)])
theorem t22093_ok : checkTreeNode 11 72 8 [1,3,0,0,2,7,0,6,5,0] [] [] t22093 = true := by
  dsimp only [t22093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45004_ok,t45005_ok,t45006_ok,t45007_ok,t45008_ok]
  decide +kernel
def t22092 : CertTree := (.branch false t44999 [(2,t45000),(5,t45001),(6,t45002),(9,t45003)])
theorem t22092_ok : checkTreeNode 11 72 8 [1,3,0,7,2,0,0,6,5,0] [] [] t22092 = true := by
  dsimp only [t22092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44999_ok,t45000_ok,t45001_ok,t45002_ok,t45003_ok]
  decide +kernel
def t22091 : CertTree := (.conflictDup 0 3 7 9)
theorem t22091_ok : checkTreeNode 11 72 8 [1,3,7,0,2,0,0,6,5,0] [] [] t22091 = true := by
  decide +kernel
def t22090 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t22090_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,0,6,5,0] [7] [] t22090 = true := by
  decide +kernel
def t22089 : CertTree := (.branch false t44994 [(2,t44995),(3,t44996),(5,t44997),(7,t44998)])
theorem t22089_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,6,0,5,7] [] [] t22089 = true := by
  dsimp only [t22089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44994_ok,t44995_ok,t44996_ok,t44997_ok,t44998_ok]
  decide +kernel
def t22088 : CertTree := (.branch false t44989 [(2,t44990),(3,t44991),(5,t44992),(9,t44993)])
theorem t22088_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,6,7,5,0] [] [] t22088 = true := by
  dsimp only [t22088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44989_ok,t44990_ok,t44991_ok,t44992_ok,t44993_ok]
  decide +kernel
def t22087 : CertTree := (.branch false t44984 [(2,t44985),(3,t44986),(7,t44987),(9,t44988)])
theorem t22087_ok : checkTreeNode 11 72 8 [1,3,0,0,2,7,6,0,5,0] [] [] t22087 = true := by
  dsimp only [t22087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44984_ok,t44985_ok,t44986_ok,t44987_ok,t44988_ok]
  decide +kernel
def t22086 : CertTree := (.branch false t44979 [(2,t44980),(5,t44981),(7,t44982),(9,t44983)])
theorem t22086_ok : checkTreeNode 11 72 8 [1,3,0,7,2,0,6,0,5,0] [] [] t22086 = true := by
  dsimp only [t22086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44979_ok,t44980_ok,t44981_ok,t44982_ok,t44983_ok]
  decide +kernel
def t22085 : CertTree := (.branch false t44974 [(3,t44975),(5,t44976),(7,t44977),(9,t44978)])
theorem t22085_ok : checkTreeNode 11 72 8 [1,3,7,0,2,0,6,0,5,0] [] [] t22085 = true := by
  dsimp only [t22085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44974_ok,t44975_ok,t44976_ok,t44977_ok,t44978_ok]
  decide +kernel
def t22084 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t22084_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,6,0,5,0] [7] [] t22084 = true := by
  decide +kernel
def t22083 : CertTree := (.advance 4 6 t44973)
theorem t22083_ok : checkTreeNode 11 72 8 [1,3,0,0,2,6,0,0,5,7] [] [] t22083 = true := by
  dsimp only [t22083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44973_ok]
  decide +kernel
def t22082 : CertTree := (.advance 4 6 t44972)
theorem t22082_ok : checkTreeNode 11 72 8 [1,3,0,0,2,6,0,7,5,0] [] [] t22082 = true := by
  dsimp only [t22082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44972_ok]
  decide +kernel
def t22081 : CertTree := (.dual 10006 [(278,p 0x1529492a520e290614829334618830c2),(278,p 0x1529492a520e250612828f34618830c2),(1111,p 0x54a524990838b1c318818c2),(5000,p 0x5294)] [])
theorem t22081_ok : checkTreeNode 11 72 8 [1,3,0,0,2,6,7,0,5,0] [] [] t22081 = true := by
  decide +kernel
def t22080 : CertTree := (.dual 9999 [(833,p 0x1529492aa92730839441c834618830c2),(1667,p 0xa5284210),(5000,p 0x5294)] [])
theorem t22080_ok : checkTreeNode 11 72 8 [1,3,0,7,2,6,0,0,5,0] [] [] t22080 = true := by
  decide +kernel
def t22079 : CertTree := (.dual 10003 [(667,p 0x1529492aa92730939478c41862083102),(666,p 0x2a52924c739c2908),(2000,p 0x294a2239ce),(4000,p 0x5294)] [])
theorem t22079_ok : checkTreeNode 11 72 8 [1,3,7,0,2,6,0,0,5,0] [] [] t22079 = true := by
  decide +kernel
def t22078 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t22078_ok : checkTreeNode 11 72 8 [1,3,0,0,2,6,0,0,5,0] [7] [] t22078 = true := by
  decide +kernel
def t8391 : CertTree := (.branch false t22090 [(2,t22091),(3,t22092),(5,t22093),(6,t22094),(9,t22095)])
theorem t8391_ok : checkTreeNode 11 72 7 [1,3,0,0,2,0,0,6,5,0] [] [] t8391 = true := by
  dsimp only [t8391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22090_ok,t22091_ok,t22092_ok,t22093_ok,t22094_ok,t22095_ok]
  decide +kernel
def t8390 : CertTree := (.branch false t22084 [(2,t22085),(3,t22086),(5,t22087),(7,t22088),(9,t22089)])
theorem t8390_ok : checkTreeNode 11 72 7 [1,3,0,0,2,0,6,0,5,0] [] [] t8390 = true := by
  dsimp only [t8390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22084_ok,t22085_ok,t22086_ok,t22087_ok,t22088_ok,t22089_ok]
  decide +kernel
def t8389 : CertTree := (.branch false t22078 [(2,t22079),(3,t22080),(6,t22081),(7,t22082),(9,t22083)])
theorem t8389_ok : checkTreeNode 11 72 7 [1,3,0,0,2,6,0,0,5,0] [] [] t8389 = true := by
  dsimp only [t8389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22078_ok,t22079_ok,t22080_ok,t22081_ok,t22082_ok,t22083_ok]
  decide +kernel
end Pure11L72
