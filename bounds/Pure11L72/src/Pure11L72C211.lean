import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t216624 : CertTree := (.conflictDup 2 4 7 9)
theorem t216624_ok : checkTreeNode 11 72 14 [7,1,10,5,0,3,9,13,2,4] [] [] t216624 = true := by
  decide +kernel
def t216623 : CertTree := (.conflictDup 1 4 4 6)
theorem t216623_ok : checkTreeNode 11 72 14 [7,1,10,5,13,3,9,0,2,4] [] [] t216623 = true := by
  decide +kernel
def t216622 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216622_ok : checkTreeNode 11 72 14 [7,1,10,5,0,3,9,0,2,4] [13] [] t216622 = true := by
  decide +kernel
def t200663 : CertTree := (.branch false t216622 [(4,t216623),(7,t216624)])
theorem t200663_ok : checkTreeNode 11 72 13 [7,1,10,5,0,3,9,0,2,4] [] [] t200663 = true := by
  dsimp only [t200663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216622_ok,t216623_ok,t216624_ok]
  decide +kernel
def t200662 : CertTree := (.conflictDup 3 5 5 7)
theorem t200662_ok : checkTreeNode 11 72 13 [5,1,0,4,11,3,12,8,2,7] [] [] t200662 = true := by
  decide +kernel
def t200661 : CertTree := (.conflictDup 1 4 7 10)
theorem t200661_ok : checkTreeNode 11 72 13 [5,1,12,4,11,3,0,8,2,7] [] [] t200661 = true := by
  decide +kernel
def t200660 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200660_ok : checkTreeNode 11 72 13 [5,1,0,4,11,3,0,8,2,7] [12] [] t200660 = true := by
  decide +kernel
def t200659 : CertTree := (.conflictDup 4 7 7 10)
theorem t200659_ok : checkTreeNode 11 72 13 [5,1,0,4,10,3,8,12,2,7] [] [] t200659 = true := by
  decide +kernel
def t200658 : CertTree := (.conflictDup 1 3 4 6)
theorem t200658_ok : checkTreeNode 11 72 13 [5,1,12,4,10,3,8,0,2,7] [] [] t200658 = true := by
  decide +kernel
def t200657 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200657_ok : checkTreeNode 11 72 13 [5,1,0,4,10,3,8,0,2,7] [12] [] t200657 = true := by
  decide +kernel
def t173886 : CertTree := (.conflictDup 4 6 7 9)
theorem t173886_ok : checkTreeNode 11 72 12 [7,1,0,5,10,3,9,11,2,4] [] [] t173886 = true := by
  decide +kernel
def t173885 : CertTree := (.conflictDup 1 3 5 7)
theorem t173885_ok : checkTreeNode 11 72 12 [7,1,11,5,10,3,9,0,2,4] [] [] t173885 = true := by
  decide +kernel
def t173884 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173884_ok : checkTreeNode 11 72 12 [7,1,0,5,10,3,9,0,2,4] [11] [] t173884 = true := by
  decide +kernel
def t173883 : CertTree := (.advance 5 7 t200663)
theorem t173883_ok : checkTreeNode 11 72 12 [7,1,10,5,0,3,9,0,2,4] [] [] t173883 = true := by
  dsimp only [t173883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200663_ok]
  decide +kernel
def t173882 : CertTree := (.conflictDup 3 6 7 10)
theorem t173882_ok : checkTreeNode 11 72 12 [7,1,0,5,9,3,10,11,2,4] [] [] t173882 = true := by
  decide +kernel
def t173881 : CertTree := (.conflictDup 1 3 4 6)
theorem t173881_ok : checkTreeNode 11 72 12 [7,1,11,5,9,3,10,0,2,4] [] [] t173881 = true := by
  decide +kernel
def t173880 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173880_ok : checkTreeNode 11 72 12 [7,1,0,5,9,3,10,0,2,4] [11] [] t173880 = true := by
  decide +kernel
def t173879 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t173879_ok : checkTreeNode 11 72 12 [5,1,0,4,0,3,11,8,2,7] [] [] t173879 = true := by
  decide +kernel
def t173878 : CertTree := (.branch false t200660 [(2,t200661),(6,t200662)])
theorem t173878_ok : checkTreeNode 11 72 12 [5,1,0,4,11,3,0,8,2,7] [] [] t173878 = true := by
  dsimp only [t173878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200660_ok,t200661_ok,t200662_ok]
  decide +kernel
def t173877 : CertTree := (.conflictDup 0 3 7 10)
theorem t173877_ok : checkTreeNode 11 72 12 [5,1,11,4,0,3,0,8,2,7] [] [] t173877 = true := by
  decide +kernel
def t173876 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173876_ok : checkTreeNode 11 72 12 [5,1,0,4,0,3,0,8,2,7] [11] [] t173876 = true := by
  decide +kernel
def t173875 : CertTree := (.branch false t200657 [(2,t200658),(7,t200659)])
theorem t173875_ok : checkTreeNode 11 72 12 [5,1,0,4,10,3,8,0,2,7] [] [] t173875 = true := by
  dsimp only [t173875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200657_ok,t200658_ok,t200659_ok]
  decide +kernel
def t139188 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t139188_ok : checkTreeNode 11 72 11 [7,1,0,5,0,3,10,9,2,4] [] [] t139188 = true := by
  decide +kernel
def t139187 : CertTree := (.conflictDup 3 5 7 10)
theorem t139187_ok : checkTreeNode 11 72 11 [7,1,0,5,10,3,0,9,2,4] [] [] t139187 = true := by
  decide +kernel
def t139186 : CertTree := (.conflictDup 2 4 7 10)
theorem t139186_ok : checkTreeNode 11 72 11 [7,1,10,5,0,3,0,9,2,4] [] [] t139186 = true := by
  decide +kernel
def t139185 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139185_ok : checkTreeNode 11 72 11 [7,1,0,5,0,3,0,9,2,4] [10] [] t139185 = true := by
  decide +kernel
def t139184 : CertTree := (.conflictDup 5 7 7 9)
theorem t139184_ok : checkTreeNode 11 72 11 [7,1,0,5,0,3,9,10,2,4] [] [] t139184 = true := by
  decide +kernel
def t139183 : CertTree := (.branch false t173884 [(2,t173885),(7,t173886)])
theorem t139183_ok : checkTreeNode 11 72 11 [7,1,0,5,10,3,9,0,2,4] [] [] t139183 = true := by
  dsimp only [t139183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173884_ok,t173885_ok,t173886_ok]
  decide +kernel
def t139182 : CertTree := (.advance 1 3 t173883)
theorem t139182_ok : checkTreeNode 11 72 11 [7,1,10,5,0,3,9,0,2,4] [] [] t139182 = true := by
  dsimp only [t139182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173883_ok]
  decide +kernel
def t139181 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139181_ok : checkTreeNode 11 72 11 [7,1,0,5,0,3,9,0,2,4] [10] [] t139181 = true := by
  decide +kernel
def t139180 : CertTree := (.conflictDup 4 6 7 9)
theorem t139180_ok : checkTreeNode 11 72 11 [7,1,0,5,9,3,0,10,2,4] [] [] t139180 = true := by
  decide +kernel
def t139179 : CertTree := (.branch false t173880 [(2,t173881),(7,t173882)])
theorem t139179_ok : checkTreeNode 11 72 11 [7,1,0,5,9,3,10,0,2,4] [] [] t139179 = true := by
  dsimp only [t139179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173880_ok,t173881_ok,t173882_ok]
  decide +kernel
def t139178 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t139178_ok : checkTreeNode 11 72 11 [7,1,10,5,9,3,0,0,2,4] [] [] t139178 = true := by
  decide +kernel
def t139177 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139177_ok : checkTreeNode 11 72 11 [7,1,0,5,9,3,0,0,2,4] [10] [] t139177 = true := by
  decide +kernel
def t139176 : CertTree := (.branch false t173876 [(2,t173877),(4,t173878),(6,t173879)])
theorem t139176_ok : checkTreeNode 11 72 11 [5,1,0,4,0,3,0,8,2,7] [] [] t139176 = true := by
  dsimp only [t139176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173876_ok,t173877_ok,t173878_ok,t173879_ok]
  decide +kernel
def t139175 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t139175_ok : checkTreeNode 11 72 11 [5,1,0,4,0,3,8,10,2,7] [] [] t139175 = true := by
  decide +kernel
def t139174 : CertTree := (.advance 5 7 t173875)
theorem t139174_ok : checkTreeNode 11 72 11 [5,1,0,4,10,3,8,0,2,7] [] [] t139174 = true := by
  dsimp only [t139174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173875_ok]
  decide +kernel
def t139173 : CertTree := (.conflictDup 1 3 5 7)
theorem t139173_ok : checkTreeNode 11 72 11 [5,1,10,4,0,3,8,0,2,7] [] [] t139173 = true := by
  decide +kernel
def t139172 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139172_ok : checkTreeNode 11 72 11 [5,1,0,4,0,3,8,0,2,7] [10] [] t139172 = true := by
  decide +kernel
def t139171 : CertTree := (.conflictDup 3 5 7 9)
theorem t139171_ok : checkTreeNode 11 72 11 [5,1,0,4,8,3,0,10,2,7] [] [] t139171 = true := by
  decide +kernel
def t139170 : CertTree := (.dual 84 [(6,p 0x1529071483094144a0834618830c2),(1,p 0x54941c420c34618830c2)] [])
theorem t139170_ok : checkTreeNode 11 72 11 [5,1,0,4,8,3,10,0,2,7] [] [] t139170 = true := by
  decide +kernel
def t139169 : CertTree := (.conflictDup 1 3 4 6)
theorem t139169_ok : checkTreeNode 11 72 11 [5,1,10,4,8,3,0,0,2,7] [] [] t139169 = true := by
  decide +kernel
def t139168 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139168_ok : checkTreeNode 11 72 11 [5,1,0,4,8,3,0,0,2,7] [10] [] t139168 = true := by
  decide +kernel
def t100200 : CertTree := (.branch false t139185 [(2,t139186),(4,t139187),(6,t139188)])
theorem t100200_ok : checkTreeNode 11 72 10 [7,1,0,5,0,3,0,9,2,4] [] [] t100200 = true := by
  dsimp only [t100200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139185_ok,t139186_ok,t139187_ok,t139188_ok]
  decide +kernel
def t100199 : CertTree := (.branch false t139181 [(2,t139182),(4,t139183),(7,t139184)])
theorem t100199_ok : checkTreeNode 11 72 10 [7,1,0,5,0,3,9,0,2,4] [] [] t100199 = true := by
  dsimp only [t100199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139181_ok,t139182_ok,t139183_ok,t139184_ok]
  decide +kernel
def t100198 : CertTree := (.branch false t139177 [(2,t139178),(6,t139179),(7,t139180)])
theorem t100198_ok : checkTreeNode 11 72 10 [7,1,0,5,9,3,0,0,2,4] [] [] t100198 = true := by
  dsimp only [t100198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139177_ok,t139178_ok,t139179_ok,t139180_ok]
  decide +kernel
def t100197 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t100197_ok : checkTreeNode 11 72 10 [7,1,9,5,0,3,0,0,2,4] [] [] t100197 = true := by
  decide +kernel
def t100196 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100196_ok : checkTreeNode 11 72 10 [7,1,0,5,0,3,0,0,2,4] [9] [] t100196 = true := by
  decide +kernel
def t100195 : CertTree := (.advance 7 9 t139176)
theorem t100195_ok : checkTreeNode 11 72 10 [5,1,0,4,0,3,0,8,2,7] [] [] t100195 = true := by
  dsimp only [t100195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139176_ok]
  decide +kernel
def t100194 : CertTree := (.branch false t139172 [(2,t139173),(4,t139174),(7,t139175)])
theorem t100194_ok : checkTreeNode 11 72 10 [5,1,0,4,0,3,8,0,2,7] [] [] t100194 = true := by
  dsimp only [t100194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139172_ok,t139173_ok,t139174_ok,t139175_ok]
  decide +kernel
def t100193 : CertTree := (.branch false t139168 [(2,t139169),(6,t139170),(7,t139171)])
theorem t100193_ok : checkTreeNode 11 72 10 [5,1,0,4,8,3,0,0,2,7] [] [] t100193 = true := by
  dsimp only [t100193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139168_ok,t139169_ok,t139170_ok,t139171_ok]
  decide +kernel
def t61837 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t61837_ok : checkTreeNode 11 72 9 [0,1,0,5,0,3,8,7,2,4] [] [] t61837 = true := by
  decide +kernel
def t61836 : CertTree := (.conflictDup 3 5 7 10)
theorem t61836_ok : checkTreeNode 11 72 9 [0,1,0,5,8,3,0,7,2,4] [] [] t61836 = true := by
  decide +kernel
def t61835 : CertTree := (.conflictDup 2 4 7 10)
theorem t61835_ok : checkTreeNode 11 72 9 [0,1,8,5,0,3,0,7,2,4] [] [] t61835 = true := by
  decide +kernel
def t61834 : CertTree := (.conflictDup 0 2 7 9)
theorem t61834_ok : checkTreeNode 11 72 9 [8,1,0,5,0,3,0,7,2,4] [] [] t61834 = true := by
  decide +kernel
def t61833 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t61833_ok : checkTreeNode 11 72 9 [0,1,0,5,0,3,0,7,2,4] [8] [] t61833 = true := by
  decide +kernel
def t61832 : CertTree := (.branch false t100196 [(2,t100197),(4,t100198),(6,t100199),(7,t100200)])
theorem t61832_ok : checkTreeNode 11 72 9 [7,1,0,5,0,3,0,0,2,4] [] [] t61832 = true := by
  dsimp only [t61832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100196_ok,t100197_ok,t100198_ok,t100199_ok,t100200_ok]
  decide +kernel
def t61831 : CertTree := (.advance 8 10 t100195)
theorem t61831_ok : checkTreeNode 11 72 9 [5,1,0,4,0,3,0,8,2,7] [] [] t61831 = true := by
  dsimp only [t61831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100195_ok]
  decide +kernel
def t61830 : CertTree := (.advance 8 10 t100194)
theorem t61830_ok : checkTreeNode 11 72 9 [5,1,0,4,0,3,8,0,2,7] [] [] t61830 = true := by
  dsimp only [t61830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100194_ok]
  decide +kernel
def t61829 : CertTree := (.advance 8 10 t100193)
theorem t61829_ok : checkTreeNode 11 72 9 [5,1,0,4,8,3,0,0,2,7] [] [] t61829 = true := by
  dsimp only [t61829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100193_ok]
  decide +kernel
def t61828 : CertTree := (.conflictDup 1 3 8 10)
theorem t61828_ok : checkTreeNode 11 72 9 [5,1,8,4,0,3,0,0,2,7] [] [] t61828 = true := by
  decide +kernel
def t61827 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t61827_ok : checkTreeNode 11 72 9 [5,1,0,4,0,3,0,0,2,7] [8] [] t61827 = true := by
  decide +kernel
def t31626 : CertTree := (.dual 30 [(1,p 0x89e68a310b),(2,p 0x79a5883109),(2,p 0x6963863107),(1,p 0x5884205),(9,p 0x3)] [])
theorem t31626_ok : checkTreeNode 11 72 8 [0,1,0,0,0,3,5,7,2,4] [] [] t31626 = true := by
  decide +kernel
def t31625 : CertTree := (.dual 2 [(1,p 0x2508163863105)] [])
theorem t31625_ok : checkTreeNode 11 72 8 [0,1,0,0,7,3,5,0,2,4] [] [] t31625 = true := by
  decide +kernel
def t31624 : CertTree := (.dual 9999 [(833,p 0x54a41c520c3c729068c3109),(278,p 0x54a41c520c3c72904883109)] [])
theorem t31624_ok : checkTreeNode 11 72 8 [0,1,0,7,0,3,5,0,2,4] [] [] t31624 = true := by
  decide +kernel
def t31623 : CertTree := (.conflictDup 1 3 5 7)
theorem t31623_ok : checkTreeNode 11 72 8 [0,1,7,0,0,3,5,0,2,4] [] [] t31623 = true := by
  decide +kernel
def t31622 : CertTree := (.conflictDup 0 2 5 7)
theorem t31622_ok : checkTreeNode 11 72 8 [7,1,0,0,0,3,5,0,2,4] [] [] t31622 = true := by
  decide +kernel
def t31621 : CertTree := (.dual 30 [(1,p 0xa94838a41889e68a310b),(2,p 0xa94838841879a5883109),(2,p 0xa4206963863107),(1,p 0x5884205),(9,p 0x3)] [])
theorem t31621_ok : checkTreeNode 11 72 8 [0,1,0,0,0,3,5,0,2,4] [7] [] t31621 = true := by
  decide +kernel
def t31620 : CertTree := (.dual 10004 [(667,p 0x2a51cc28e51e68c3109),(1333,p 0x1ce7163863105),(333,p 0x3863105)] [])
theorem t31620_ok : checkTreeNode 11 72 8 [0,1,0,0,5,3,0,7,2,4] [] [] t31620 = true := by
  decide +kernel
def t31619 : CertTree := (.dual 2 [(1,p 0x2508163863105)] [])
theorem t31619_ok : checkTreeNode 11 72 8 [0,1,0,0,5,3,7,0,2,4] [] [] t31619 = true := by
  decide +kernel
def t31618 : CertTree := (.dual 2 [(1,p 0x133c73983863105)] [])
theorem t31618_ok : checkTreeNode 11 72 8 [0,1,0,7,5,3,0,0,2,4] [] [] t31618 = true := by
  decide +kernel
def t31617 : CertTree := (.conflictDup 1 3 4 6)
theorem t31617_ok : checkTreeNode 11 72 8 [0,1,7,0,5,3,0,0,2,4] [] [] t31617 = true := by
  decide +kernel
def t31616 : CertTree := (.conflictDup 0 2 4 6)
theorem t31616_ok : checkTreeNode 11 72 8 [7,1,0,0,5,3,0,0,2,4] [] [] t31616 = true := by
  decide +kernel
def t31615 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e68a310b),(2,p 0xaaa41cc1ce51a5883109),(2,p 0x54f1ce6163863107),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t31615_ok : checkTreeNode 11 72 8 [0,1,0,0,5,3,0,0,2,4] [7] [] t31615 = true := by
  decide +kernel
def t31614 : CertTree := (.branch false t61833 [(0,t61834),(2,t61835),(4,t61836),(6,t61837)])
theorem t31614_ok : checkTreeNode 11 72 8 [0,1,0,5,0,3,0,7,2,4] [] [] t31614 = true := by
  dsimp only [t31614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61833_ok,t61834_ok,t61835_ok,t61836_ok,t61837_ok]
  decide +kernel
def t31613 : CertTree := (.dual 9999 [(833,p 0x54a41c520c3c729068c3109),(278,p 0x54a41c520c3c72904883109)] [])
theorem t31613_ok : checkTreeNode 11 72 8 [0,1,0,5,0,3,7,0,2,4] [] [] t31613 = true := by
  decide +kernel
def t31612 : CertTree := (.dual 2 [(1,p 0x133c73983863105)] [])
theorem t31612_ok : checkTreeNode 11 72 8 [0,1,0,5,7,3,0,0,2,4] [] [] t31612 = true := by
  decide +kernel
def t31611 : CertTree := (.dual 9999 [(833,p 0x55524e61e314818a30a5109),(417,p 0x2a990730d18a40c5189),(208,p 0x2a88e730d14a40a5189),(625,p 0xe7383),(3542,p 0x3)] [])
theorem t31611_ok : checkTreeNode 11 72 8 [0,1,7,5,0,3,0,0,2,4] [] [] t31611 = true := by
  decide +kernel
def t31610 : CertTree := (.advance 0 2 t61832)
theorem t31610_ok : checkTreeNode 11 72 8 [7,1,0,5,0,3,0,0,2,4] [] [] t31610 = true := by
  dsimp only [t31610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61832_ok]
  decide +kernel
def t31609 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t31609_ok : checkTreeNode 11 72 8 [0,1,0,5,0,3,0,0,2,4] [7] [] t31609 = true := by
  decide +kernel
def t31608 : CertTree := (.branch false t61827 [(2,t61828),(4,t61829),(6,t61830),(7,t61831)])
theorem t31608_ok : checkTreeNode 11 72 8 [5,1,0,4,0,3,0,0,2,7] [] [] t31608 = true := by
  dsimp only [t31608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61827_ok,t61828_ok,t61829_ok,t61830_ok,t61831_ok]
  decide +kernel
def t31607 : CertTree := (.dual 10002 [(98,p 0x15294914a41528e626494834618830c2),(1275,p 0x15294914a41324e61a314824418820c2),(196,p 0x15294914a41320e61a314824418820c2),(2549,p 0x54a524294a)] [])
theorem t31607_ok : checkTreeNode 11 72 8 [5,1,0,4,0,3,0,7,2,0] [] [] t31607 = true := by
  decide +kernel
def t31606 : CertTree := (.dual 10003 [(213,p 0x1529492a520e29062239483c718830c2),(1064,p 0x1529492a4a0e25061e394824418820c2),(106,p 0x15294926420e21061a314824418820c2)] [])
theorem t31606_ok : checkTreeNode 11 72 8 [5,1,0,4,0,3,7,0,2,0] [] [] t31606 = true := by
  decide +kernel
def t31605 : CertTree := (.dual 2 [(1,p 0x2a52924cf1ce60e18c4)] [])
theorem t31605_ok : checkTreeNode 11 72 8 [5,1,0,4,7,3,0,0,2,0] [] [] t31605 = true := by
  decide +kernel
def t31604 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t31604_ok : checkTreeNode 11 72 8 [5,1,7,4,0,3,0,0,2,0] [] [] t31604 = true := by
  decide +kernel
def t31603 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t31603_ok : checkTreeNode 11 72 8 [5,1,0,4,0,3,0,0,2,0] [7] [] t31603 = true := by
  decide +kernel
def t13271 : CertTree := (.branch false t31621 [(0,t31622),(2,t31623),(3,t31624),(4,t31625),(7,t31626)])
theorem t13271_ok : checkTreeNode 11 72 7 [0,1,0,0,0,3,5,0,2,4] [] [] t13271 = true := by
  dsimp only [t13271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31621_ok,t31622_ok,t31623_ok,t31624_ok,t31625_ok,t31626_ok]
  decide +kernel
def t13270 : CertTree := (.branch false t31615 [(0,t31616),(2,t31617),(3,t31618),(6,t31619),(7,t31620)])
theorem t13270_ok : checkTreeNode 11 72 7 [0,1,0,0,5,3,0,0,2,4] [] [] t13270 = true := by
  dsimp only [t13270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31615_ok,t31616_ok,t31617_ok,t31618_ok,t31619_ok,t31620_ok]
  decide +kernel
def t13269 : CertTree := (.branch false t31609 [(0,t31610),(2,t31611),(4,t31612),(6,t31613),(7,t31614)])
theorem t13269_ok : checkTreeNode 11 72 7 [0,1,0,5,0,3,0,0,2,4] [] [] t13269 = true := by
  dsimp only [t13269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31609_ok,t31610_ok,t31611_ok,t31612_ok,t31613_ok,t31614_ok]
  decide +kernel
def t13268 : CertTree := (.dual 5 [(1,p 0x2641cc3462904883107),(1,p 0xa5285)] [])
theorem t13268_ok : checkTreeNode 11 72 7 [0,1,0,4,0,3,0,6,2,5] [] [] t13268 = true := by
  decide +kernel
def t13267 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109),(2778,p 0x5)] [])
theorem t13267_ok : checkTreeNode 11 72 7 [0,1,0,4,0,3,6,0,2,5] [] [] t13267 = true := by
  decide +kernel
def t13266 : CertTree := (.dual 9999 [(571,p 0x55528e614728739068c310d),(858,p 0x2a78e73073943863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t13266_ok : checkTreeNode 11 72 7 [0,1,0,4,6,3,0,0,2,5] [] [] t13266 = true := by
  decide +kernel
def t13265 : CertTree := (.conflictDup 1 3 8 10)
theorem t13265_ok : checkTreeNode 11 72 7 [0,1,6,4,0,3,0,0,2,5] [] [] t13265 = true := by
  decide +kernel
def t13264 : CertTree := (.conflictDup 0 2 8 10)
theorem t13264_ok : checkTreeNode 11 72 7 [6,1,0,4,0,3,0,0,2,5] [] [] t13264 = true := by
  decide +kernel
def t13263 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t13263_ok : checkTreeNode 11 72 7 [0,1,0,4,0,3,0,0,2,5] [6] [] t13263 = true := by
  decide +kernel
def t13262 : CertTree := (.branch false t31603 [(2,t31604),(4,t31605),(6,t31606),(7,t31607),(9,t31608)])
theorem t13262_ok : checkTreeNode 11 72 7 [5,1,0,4,0,3,0,0,2,0] [] [] t13262 = true := by
  dsimp only [t13262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31603_ok,t31604_ok,t31605_ok,t31606_ok,t31607_ok,t31608_ok]
  decide +kernel
def t4296 : CertTree := (.dual 10002 [(1429,p 0x4c939869a4883107),(1428,p 0x739c6923863105),(714,p 0x6884205),(715,p 0x84205)] [])
theorem t4296_ok : checkTreeNode 11 72 6 [0,1,0,0,0,3,0,5,2,4] [] [] t4296 = true := by
  decide +kernel
def t4295 : CertTree := (.advance 8 10 t13271)
theorem t4295_ok : checkTreeNode 11 72 6 [0,1,0,0,0,3,5,0,2,4] [] [] t4295 = true := by
  dsimp only [t4295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13271_ok]
  decide +kernel
def t4294 : CertTree := (.advance 8 10 t13270)
theorem t4294_ok : checkTreeNode 11 72 6 [0,1,0,0,5,3,0,0,2,4] [] [] t4294 = true := by
  dsimp only [t4294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13270_ok]
  decide +kernel
def t4293 : CertTree := (.advance 8 10 t13269)
theorem t4293_ok : checkTreeNode 11 72 6 [0,1,0,5,0,3,0,0,2,4] [] [] t4293 = true := by
  dsimp only [t4293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13269_ok]
  decide +kernel
def t4292 : CertTree := (.conflictDup 1 3 8 10)
theorem t4292_ok : checkTreeNode 11 72 6 [0,1,5,0,0,3,0,0,2,4] [] [] t4292 = true := by
  decide +kernel
def t4291 : CertTree := (.conflictDup 0 2 8 10)
theorem t4291_ok : checkTreeNode 11 72 6 [5,1,0,0,0,3,0,0,2,4] [] [] t4291 = true := by
  decide +kernel
def t4290 : CertTree := (.dual 30 [(1,p 0x1554a39889e68a310b),(2,p 0x1554839879a5883109),(2,p 0x153c73986963863107),(1,p 0x739c5884205),(9,p 0x3)] [])
theorem t4290_ok : checkTreeNode 11 72 6 [0,1,0,0,0,3,0,0,2,4] [5] [] t4290 = true := by
  decide +kernel
def t4289 : CertTree := (.branch false t13263 [(0,t13264),(2,t13265),(4,t13266),(6,t13267),(7,t13268)])
theorem t4289_ok : checkTreeNode 11 72 6 [0,1,0,4,0,3,0,0,2,5] [] [] t4289 = true := by
  dsimp only [t4289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13263_ok,t13264_ok,t13265_ok,t13266_ok,t13267_ok,t13268_ok]
  decide +kernel
def t4288 : CertTree := (.dual 10002 [(541,p 0x2a529229482a51cc44729068c310b),(270,p 0x2a529229482a51cc3c729068a3109),(270,p 0x2a529229482641cc3462904883109),(2568,p 0xa94a485)] [])
theorem t4288_ok : checkTreeNode 11 72 6 [0,1,0,4,0,3,0,5,2,0] [] [] t4288 = true := by
  decide +kernel
def t4287 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c4a0c3c729058a3109),(666,p 0x2a529254a41c420c3c72905883109),(4667,p 0x14a503)] [])
theorem t4287_ok : checkTreeNode 11 72 6 [0,1,0,4,0,3,5,0,2,0] [] [] t4287 = true := by
  decide +kernel
def t4286 : CertTree := (.dual 9999 [(571,p 0x2a529255528e614728739068c310d),(858,p 0x1529492a78e73073943863107),(285,p 0xa94a4884203863105),(286,p 0x294a108405),(2857,p 0x14a503)] [])
theorem t4286_ok : checkTreeNode 11 72 6 [0,1,0,4,5,3,0,0,2,0] [] [] t4286 = true := by
  decide +kernel
def t4285 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a30a510b),(2,p 0x1529492aa90730f18a40a5189),(2,p 0xa94a4953c739868a5207),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t4285_ok : checkTreeNode 11 72 6 [0,1,5,4,0,3,0,0,2,0] [] [] t4285 = true := by
  decide +kernel
def t4284 : CertTree := (.advance 0 2 t13262)
theorem t4284_ok : checkTreeNode 11 72 6 [5,1,0,4,0,3,0,0,2,0] [] [] t4284 = true := by
  dsimp only [t4284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13262_ok]
  decide +kernel
def t4283 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44729068a310b),(2,p 0x54a524aaa41cc3c62905883109),(2,p 0x54a524a9e39cc3452903863107),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t4283_ok : checkTreeNode 11 72 6 [0,1,0,4,0,3,0,0,2,0] [5] [] t4283 = true := by
  decide +kernel
def t1070 : CertTree := (.dual 30 [(1,p 0xa94a49529072a89e68a310b),(2,p 0xa94a49529072279a5883109),(2,p 0x2a529229081e6963863107),(1,p 0x1529491a5884205),(9,p 0x14a503)] [])
theorem t1070_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,3,0,2,0] [4] [] t1070 = true := by
  decide +kernel
def t1069 : CertTree := (.branch false t4290 [(0,t4291),(2,t4292),(3,t4293),(4,t4294),(6,t4295),(7,t4296)])
theorem t1069_ok : checkTreeNode 11 72 5 [0,1,0,0,0,3,0,0,2,4] [] [] t1069 = true := by
  dsimp only [t1069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4290_ok,t4291_ok,t4292_ok,t4293_ok,t4294_ok,t4295_ok,t4296_ok]
  decide +kernel
def t1068 : CertTree := (.dual 10002 [(1667,p 0x54a52452904c939869a4883107),(833,p 0xa94a48a5206923863105),(833,p 0x54a5246884205),(834,p 0x14a505)] [])
theorem t1068_ok : checkTreeNode 11 72 5 [0,1,0,0,0,3,0,4,2,0] [] [] t1068 = true := by
  decide +kernel
def t1067 : CertTree := (.dual 10001 [(294,p 0x54a524a94838a41889e68c3109),(662,p 0x54a524a94838a41879e4883109),(1103,p 0xa94a4884206923863105),(441,p 0x54a5245923863105),(147,p 0x54a5245884205),(441,p 0x152949084205),(956,p 0x14a505)] [])
theorem t1067_ok : checkTreeNode 11 72 5 [0,1,0,0,0,3,4,0,2,0] [] [] t1067 = true := by
  decide +kernel
def t1066 : CertTree := (.dual 2 [(1,p 0x2a52924cf1ce6163863105)] [])
theorem t1066_ok : checkTreeNode 11 72 5 [0,1,0,0,4,3,0,0,2,0] [] [] t1066 = true := by
  decide +kernel
def t1065 : CertTree := (.branch false t4283 [(0,t4284),(2,t4285),(4,t4286),(6,t4287),(7,t4288),(9,t4289)])
theorem t1065_ok : checkTreeNode 11 72 5 [0,1,0,4,0,3,0,0,2,0] [] [] t1065 = true := by
  dsimp only [t1065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4283_ok,t4284_ok,t4285_ok,t4286_ok,t4287_ok,t4288_ok,t4289_ok]
  decide +kernel
end Pure11L72
