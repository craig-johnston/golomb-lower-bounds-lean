import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229567 : CertTree := (.conflictDup 0 4 6 10)
theorem t229567_ok : checkTreeNode 11 72 17 [8,1,13,6,11,4,16,7,3,2] [] [] t229567 = true := by
  decide +kernel
def t229566 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229566_ok : checkTreeNode 11 72 17 [8,1,13,6,11,4,0,7,3,2] [16] [] t229566 = true := by
  decide +kernel
def t229565 : CertTree := (.conflictDup 1 4 7 10)
theorem t229565_ok : checkTreeNode 11 72 17 [9,1,14,6,7,4,8,16,3,2] [] [] t229565 = true := by
  decide +kernel
def t229564 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229564_ok : checkTreeNode 11 72 17 [9,1,14,6,7,4,8,0,3,2] [16] [] t229564 = true := by
  decide +kernel
def t227926 : CertTree := (.conflictDup 1 4 6 10)
theorem t227926_ok : checkTreeNode 11 72 16 [8,1,13,12,7,4,6,15,3,2] [] [] t227926 = true := by
  decide +kernel
def t227925 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227925_ok : checkTreeNode 11 72 16 [8,1,13,12,7,4,6,0,3,2] [15] [] t227925 = true := by
  decide +kernel
def t227924 : CertTree := (.conflictDup 1 3 7 10)
theorem t227924_ok : checkTreeNode 11 72 16 [7,1,15,12,6,4,9,11,3,2] [] [] t227924 = true := by
  decide +kernel
def t227923 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227923_ok : checkTreeNode 11 72 16 [7,1,0,12,6,4,9,11,3,2] [15] [] t227923 = true := by
  decide +kernel
def t227922 : CertTree := (.branch false t229566 [(6,t229567)])
theorem t227922_ok : checkTreeNode 11 72 16 [8,1,13,6,11,4,0,7,3,2] [] [] t227922 = true := by
  dsimp only [t227922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229566_ok,t229567_ok]
  decide +kernel
def t227921 : CertTree := (.branch false t229564 [(7,t229565)])
theorem t227921_ok : checkTreeNode 11 72 16 [9,1,14,6,7,4,8,0,3,2] [] [] t227921 = true := by
  dsimp only [t227921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229564_ok,t229565_ok]
  decide +kernel
def t227920 : CertTree := (.conflictDup 3 6 7 10)
theorem t227920_ok : checkTreeNode 11 72 16 [7,1,11,6,10,4,9,15,3,2] [] [] t227920 = true := by
  decide +kernel
def t227919 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227919_ok : checkTreeNode 11 72 16 [7,1,11,6,10,4,9,0,3,2] [15] [] t227919 = true := by
  decide +kernel
def t224761 : CertTree := (.branch false t227925 [(7,t227926)])
theorem t224761_ok : checkTreeNode 11 72 15 [8,1,13,12,7,4,6,0,3,2] [] [] t224761 = true := by
  dsimp only [t224761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227925_ok,t227926_ok]
  decide +kernel
def t224760 : CertTree := (.conflictDup 0 3 7 10)
theorem t224760_ok : checkTreeNode 11 72 15 [7,1,11,9,13,4,6,14,3,2] [] [] t224760 = true := by
  decide +kernel
def t224759 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224759_ok : checkTreeNode 11 72 15 [7,1,11,9,13,4,6,0,3,2] [14] [] t224759 = true := by
  decide +kernel
def t224758 : CertTree := (.branch false t227923 [(2,t227924)])
theorem t224758_ok : checkTreeNode 11 72 15 [7,1,0,12,6,4,9,11,3,2] [] [] t224758 = true := by
  dsimp only [t224758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227923_ok,t227924_ok]
  decide +kernel
def t224757 : CertTree := (.advance 4 6 t227922)
theorem t224757_ok : checkTreeNode 11 72 15 [8,1,13,6,11,4,0,7,3,2] [] [] t224757 = true := by
  dsimp only [t224757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227922_ok]
  decide +kernel
def t224756 : CertTree := (.conflictDup 4 7 7 10)
theorem t224756_ok : checkTreeNode 11 72 15 [9,1,0,6,7,4,8,14,3,2] [] [] t224756 = true := by
  decide +kernel
def t224755 : CertTree := (.advance 1 3 t227921)
theorem t224755_ok : checkTreeNode 11 72 15 [9,1,14,6,7,4,8,0,3,2] [] [] t224755 = true := by
  dsimp only [t224755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227921_ok]
  decide +kernel
def t224754 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224754_ok : checkTreeNode 11 72 15 [9,1,0,6,7,4,8,0,3,2] [14] [] t224754 = true := by
  decide +kernel
def t224753 : CertTree := (.branch false t227919 [(7,t227920)])
theorem t224753_ok : checkTreeNode 11 72 15 [7,1,11,6,10,4,9,0,3,2] [] [] t224753 = true := by
  dsimp only [t224753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227919_ok,t227920_ok]
  decide +kernel
def t217598 : CertTree := (.conflictDup 3 5 6 8)
theorem t217598_ok : checkTreeNode 11 72 14 [8,1,0,12,7,4,6,13,3,2] [] [] t217598 = true := by
  decide +kernel
def t217597 : CertTree := (.advance 1 3 t224761)
theorem t217597_ok : checkTreeNode 11 72 14 [8,1,13,12,7,4,6,0,3,2] [] [] t217597 = true := by
  dsimp only [t217597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224761_ok]
  decide +kernel
def t217596 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217596_ok : checkTreeNode 11 72 14 [8,1,0,12,7,4,6,0,3,2] [13] [] t217596 = true := by
  decide +kernel
def t217595 : CertTree := (.conflictDup 2 4 7 10)
theorem t217595_ok : checkTreeNode 11 72 14 [8,1,11,7,0,4,6,13,3,2] [] [] t217595 = true := by
  decide +kernel
def t217594 : CertTree := (.conflictDup 0 3 3 5)
theorem t217594_ok : checkTreeNode 11 72 14 [8,1,11,7,13,4,6,0,3,2] [] [] t217594 = true := by
  decide +kernel
def t217593 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217593_ok : checkTreeNode 11 72 14 [8,1,11,7,0,4,6,0,3,2] [13] [] t217593 = true := by
  decide +kernel
def t217592 : CertTree := (.conflictDup 0 3 6 8)
theorem t217592_ok : checkTreeNode 11 72 14 [7,1,11,9,0,4,6,13,3,2] [] [] t217592 = true := by
  decide +kernel
def t217591 : CertTree := (.branch false t224759 [(7,t224760)])
theorem t217591_ok : checkTreeNode 11 72 14 [7,1,11,9,13,4,6,0,3,2] [] [] t217591 = true := by
  dsimp only [t217591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224759_ok,t224760_ok]
  decide +kernel
def t217590 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217590_ok : checkTreeNode 11 72 14 [7,1,11,9,0,4,6,0,3,2] [13] [] t217590 = true := by
  decide +kernel
def t217589 : CertTree := (.conflictDup 3 5 7 10)
theorem t217589_ok : checkTreeNode 11 72 14 [8,1,0,12,6,4,7,13,3,2] [] [] t217589 = true := by
  decide +kernel
def t217588 : CertTree := (.conflictDup 0 3 3 6)
theorem t217588_ok : checkTreeNode 11 72 14 [8,1,13,12,6,4,7,0,3,2] [] [] t217588 = true := by
  decide +kernel
def t217587 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217587_ok : checkTreeNode 11 72 14 [8,1,0,12,6,4,7,0,3,2] [13] [] t217587 = true := by
  decide +kernel
def t217586 : CertTree := (.advance 7 9 t224758)
theorem t217586_ok : checkTreeNode 11 72 14 [7,1,0,12,6,4,9,11,3,2] [] [] t217586 = true := by
  dsimp only [t217586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224758_ok]
  decide +kernel
def t217585 : CertTree := (.conflictDup 3 5 5 7)
theorem t217585_ok : checkTreeNode 11 72 14 [8,1,0,6,11,4,13,7,3,2] [] [] t217585 = true := by
  decide +kernel
def t217584 : CertTree := (.advance 1 3 t224757)
theorem t217584_ok : checkTreeNode 11 72 14 [8,1,13,6,11,4,0,7,3,2] [] [] t217584 = true := by
  dsimp only [t217584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224757_ok]
  decide +kernel
def t217583 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t217583_ok : checkTreeNode 11 72 14 [8,1,0,6,11,4,0,7,3,2] [13] [] t217583 = true := by
  decide +kernel
def t217582 : CertTree := (.conflictDup 3 6 7 10)
theorem t217582_ok : checkTreeNode 11 72 14 [9,1,0,6,8,4,7,13,3,2] [] [] t217582 = true := by
  decide +kernel
def t217581 : CertTree := (.conflictDup 2 4 4 7)
theorem t217581_ok : checkTreeNode 11 72 14 [9,1,13,6,8,4,7,0,3,2] [] [] t217581 = true := by
  decide +kernel
def t217580 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217580_ok : checkTreeNode 11 72 14 [9,1,0,6,8,4,7,0,3,2] [13] [] t217580 = true := by
  decide +kernel
def t217579 : CertTree := (.branch false t224754 [(2,t224755),(7,t224756)])
theorem t217579_ok : checkTreeNode 11 72 14 [9,1,0,6,7,4,8,0,3,2] [] [] t217579 = true := by
  dsimp only [t217579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224754_ok,t224755_ok,t224756_ok]
  decide +kernel
def t217578 : CertTree := (.advance 4 6 t224753)
theorem t217578_ok : checkTreeNode 11 72 14 [7,1,11,6,10,4,9,0,3,2] [] [] t217578 = true := by
  dsimp only [t217578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224753_ok]
  decide +kernel
def t203059 : CertTree := (.conflictDup 4 7 7 10)
theorem t203059_ok : checkTreeNode 11 72 13 [8,1,0,0,7,4,6,12,3,2] [] [] t203059 = true := by
  decide +kernel
def t203058 : CertTree := (.branch false t217596 [(2,t217597),(7,t217598)])
theorem t203058_ok : checkTreeNode 11 72 13 [8,1,0,12,7,4,6,0,3,2] [] [] t203058 = true := by
  dsimp only [t203058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217596_ok,t217597_ok,t217598_ok]
  decide +kernel
def t203057 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t203057_ok : checkTreeNode 11 72 13 [8,1,12,0,7,4,6,0,3,2] [] [] t203057 = true := by
  decide +kernel
def t203056 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t203056_ok : checkTreeNode 11 72 13 [8,1,0,0,7,4,6,0,3,2] [12] [] t203056 = true := by
  decide +kernel
def t203055 : CertTree := (.conflictDup 4 6 7 9)
theorem t203055_ok : checkTreeNode 11 72 13 [8,1,0,7,11,4,6,12,3,2] [] [] t203055 = true := by
  decide +kernel
def t203054 : CertTree := (.conflictDup 0 3 4 7)
theorem t203054_ok : checkTreeNode 11 72 13 [8,1,12,7,11,4,6,0,3,2] [] [] t203054 = true := by
  decide +kernel
def t203053 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203053_ok : checkTreeNode 11 72 13 [8,1,0,7,11,4,6,0,3,2] [12] [] t203053 = true := by
  decide +kernel
def t203052 : CertTree := (.branch false t217593 [(4,t217594),(7,t217595)])
theorem t203052_ok : checkTreeNode 11 72 13 [8,1,11,7,0,4,6,0,3,2] [] [] t203052 = true := by
  dsimp only [t203052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217593_ok,t217594_ok,t217595_ok]
  decide +kernel
def t203051 : CertTree := (.dual 5 [(1,p 0x24418818c2)] [])
theorem t203051_ok : checkTreeNode 11 72 13 [7,1,0,11,9,4,6,12,3,2] [] [] t203051 = true := by
  decide +kernel
def t203050 : CertTree := (.conflictDup 1 3 4 6)
theorem t203050_ok : checkTreeNode 11 72 13 [7,1,12,11,9,4,6,0,3,2] [] [] t203050 = true := by
  decide +kernel
def t203049 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203049_ok : checkTreeNode 11 72 13 [7,1,0,11,9,4,6,0,3,2] [12] [] t203049 = true := by
  decide +kernel
def t203048 : CertTree := (.conflictDup 4 6 7 9)
theorem t203048_ok : checkTreeNode 11 72 13 [7,1,0,9,11,4,6,12,3,2] [] [] t203048 = true := by
  decide +kernel
def t203047 : CertTree := (.conflictDup 2 4 4 7)
theorem t203047_ok : checkTreeNode 11 72 13 [7,1,12,9,11,4,6,0,3,2] [] [] t203047 = true := by
  decide +kernel
def t203046 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203046_ok : checkTreeNode 11 72 13 [7,1,0,9,11,4,6,0,3,2] [12] [] t203046 = true := by
  decide +kernel
def t203045 : CertTree := (.branch false t217590 [(4,t217591),(7,t217592)])
theorem t203045_ok : checkTreeNode 11 72 13 [7,1,11,9,0,4,6,0,3,2] [] [] t203045 = true := by
  dsimp only [t203045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217590_ok,t217591_ok,t217592_ok]
  decide +kernel
def t203044 : CertTree := (.conflictDup 4 7 7 10)
theorem t203044_ok : checkTreeNode 11 72 13 [8,1,0,0,6,4,7,12,3,2] [] [] t203044 = true := by
  decide +kernel
def t203043 : CertTree := (.branch false t217587 [(2,t217588),(7,t217589)])
theorem t203043_ok : checkTreeNode 11 72 13 [8,1,0,12,6,4,7,0,3,2] [] [] t203043 = true := by
  dsimp only [t203043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217587_ok,t217588_ok,t217589_ok]
  decide +kernel
def t203042 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t203042_ok : checkTreeNode 11 72 13 [8,1,12,0,6,4,7,0,3,2] [] [] t203042 = true := by
  decide +kernel
def t203041 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t203041_ok : checkTreeNode 11 72 13 [8,1,0,0,6,4,7,0,3,2] [12] [] t203041 = true := by
  decide +kernel
def t203040 : CertTree := (.conflictDup 3 6 7 10)
theorem t203040_ok : checkTreeNode 11 72 13 [8,1,0,7,6,4,11,12,3,2] [] [] t203040 = true := by
  decide +kernel
def t203039 : CertTree := (.conflictDup 0 3 4 7)
theorem t203039_ok : checkTreeNode 11 72 13 [8,1,12,7,6,4,11,0,3,2] [] [] t203039 = true := by
  decide +kernel
def t203038 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203038_ok : checkTreeNode 11 72 13 [8,1,0,7,6,4,11,0,3,2] [12] [] t203038 = true := by
  decide +kernel
def t203037 : CertTree := (.advance 5 7 t217586)
theorem t203037_ok : checkTreeNode 11 72 13 [7,1,0,12,6,4,9,11,3,2] [] [] t203037 = true := by
  dsimp only [t203037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217586_ok]
  decide +kernel
def t203036 : CertTree := (.conflictDup 0 3 6 8)
theorem t203036_ok : checkTreeNode 11 72 13 [7,1,12,0,6,4,9,11,3,2] [] [] t203036 = true := by
  decide +kernel
def t203035 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t203035_ok : checkTreeNode 11 72 13 [7,1,0,0,6,4,9,11,3,2] [12] [] t203035 = true := by
  decide +kernel
def t203034 : CertTree := (.conflictDup 3 5 7 10)
theorem t203034_ok : checkTreeNode 11 72 13 [7,1,0,11,6,4,9,12,3,2] [] [] t203034 = true := by
  decide +kernel
def t203033 : CertTree := (.conflictDup 1 3 5 7)
theorem t203033_ok : checkTreeNode 11 72 13 [7,1,12,11,6,4,9,0,3,2] [] [] t203033 = true := by
  decide +kernel
def t203032 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203032_ok : checkTreeNode 11 72 13 [7,1,0,11,6,4,9,0,3,2] [12] [] t203032 = true := by
  decide +kernel
def t203031 : CertTree := (.conflictDup 5 7 7 10)
theorem t203031_ok : checkTreeNode 11 72 13 [7,1,0,9,6,4,12,11,3,2] [] [] t203031 = true := by
  decide +kernel
def t203030 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t203030_ok : checkTreeNode 11 72 13 [7,1,12,9,6,4,0,11,3,2] [] [] t203030 = true := by
  decide +kernel
def t203029 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t203029_ok : checkTreeNode 11 72 13 [7,1,0,9,6,4,0,11,3,2] [12] [] t203029 = true := by
  decide +kernel
def t203028 : CertTree := (.branch false t217583 [(2,t217584),(6,t217585)])
theorem t203028_ok : checkTreeNode 11 72 13 [8,1,0,6,11,4,0,7,3,2] [] [] t203028 = true := by
  dsimp only [t203028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217583_ok,t217584_ok,t217585_ok]
  decide +kernel
def t203027 : CertTree := (.branch false t217580 [(2,t217581),(7,t217582)])
theorem t203027_ok : checkTreeNode 11 72 13 [9,1,0,6,8,4,7,0,3,2] [] [] t203027 = true := by
  dsimp only [t203027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217580_ok,t217581_ok,t217582_ok]
  decide +kernel
def t203026 : CertTree := (.dual 5 [(1,p 0x24418818c2)] [])
theorem t203026_ok : checkTreeNode 11 72 13 [8,1,0,6,10,4,7,12,3,2] [] [] t203026 = true := by
  decide +kernel
def t203025 : CertTree := (.conflictDup 0 3 4 7)
theorem t203025_ok : checkTreeNode 11 72 13 [8,1,12,6,10,4,7,0,3,2] [] [] t203025 = true := by
  decide +kernel
def t203024 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203024_ok : checkTreeNode 11 72 13 [8,1,0,6,10,4,7,0,3,2] [12] [] t203024 = true := by
  decide +kernel
def t203023 : CertTree := (.advance 3 5 t217579)
theorem t203023_ok : checkTreeNode 11 72 13 [9,1,0,6,7,4,8,0,3,2] [] [] t203023 = true := by
  dsimp only [t203023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217579_ok]
  decide +kernel
def t203022 : CertTree := (.conflictDup 3 6 7 10)
theorem t203022_ok : checkTreeNode 11 72 13 [8,1,0,6,7,4,10,12,3,2] [] [] t203022 = true := by
  decide +kernel
def t203021 : CertTree := (.conflictDup 0 3 4 7)
theorem t203021_ok : checkTreeNode 11 72 13 [8,1,12,6,7,4,10,0,3,2] [] [] t203021 = true := by
  decide +kernel
def t203020 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203020_ok : checkTreeNode 11 72 13 [8,1,0,6,7,4,10,0,3,2] [12] [] t203020 = true := by
  decide +kernel
def t203019 : CertTree := (.advance 5 7 t217578)
theorem t203019_ok : checkTreeNode 11 72 13 [7,1,11,6,10,4,9,0,3,2] [] [] t203019 = true := by
  dsimp only [t203019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217578_ok]
  decide +kernel
def t203018 : CertTree := (.conflictDup 1 4 7 10)
theorem t203018_ok : checkTreeNode 11 72 13 [7,1,10,6,0,4,9,12,3,2] [] [] t203018 = true := by
  decide +kernel
def t203017 : CertTree := (.conflictDup 2 4 4 6)
theorem t203017_ok : checkTreeNode 11 72 13 [7,1,10,6,12,4,9,0,3,2] [] [] t203017 = true := by
  decide +kernel
def t203016 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t203016_ok : checkTreeNode 11 72 13 [7,1,10,6,0,4,9,0,3,2] [12] [] t203016 = true := by
  decide +kernel
def t176903 : CertTree := (.branch false t203056 [(2,t203057),(3,t203058),(7,t203059)])
theorem t176903_ok : checkTreeNode 11 72 12 [8,1,0,0,7,4,6,0,3,2] [] [] t176903 = true := by
  dsimp only [t176903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203056_ok,t203057_ok,t203058_ok,t203059_ok]
  decide +kernel
def t176902 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t176902_ok : checkTreeNode 11 72 12 [8,1,0,7,0,4,6,11,3,2] [] [] t176902 = true := by
  decide +kernel
def t176901 : CertTree := (.branch false t203053 [(2,t203054),(7,t203055)])
theorem t176901_ok : checkTreeNode 11 72 12 [8,1,0,7,11,4,6,0,3,2] [] [] t176901 = true := by
  dsimp only [t176901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203053_ok,t203054_ok,t203055_ok]
  decide +kernel
def t176900 : CertTree := (.advance 1 3 t203052)
theorem t176900_ok : checkTreeNode 11 72 12 [8,1,11,7,0,4,6,0,3,2] [] [] t176900 = true := by
  dsimp only [t176900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203052_ok]
  decide +kernel
def t176899 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t176899_ok : checkTreeNode 11 72 12 [8,1,0,7,0,4,6,0,3,2] [11] [] t176899 = true := by
  decide +kernel
def t176898 : CertTree := (.dual 9 [(1,p 0xb24418818c2),(2,p 0x48e18c4)] [])
theorem t176898_ok : checkTreeNode 11 72 12 [7,1,0,0,9,4,6,11,3,2] [] [] t176898 = true := by
  decide +kernel
def t176897 : CertTree := (.branch false t203049 [(2,t203050),(7,t203051)])
theorem t176897_ok : checkTreeNode 11 72 12 [7,1,0,11,9,4,6,0,3,2] [] [] t176897 = true := by
  dsimp only [t176897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203049_ok,t203050_ok,t203051_ok]
  decide +kernel
def t176896 : CertTree := (.conflictDup 0 3 4 7)
theorem t176896_ok : checkTreeNode 11 72 12 [7,1,11,0,9,4,6,0,3,2] [] [] t176896 = true := by
  decide +kernel
def t176895 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t176895_ok : checkTreeNode 11 72 12 [7,1,0,0,9,4,6,0,3,2] [11] [] t176895 = true := by
  decide +kernel
def t176894 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t176894_ok : checkTreeNode 11 72 12 [7,1,0,9,0,4,6,11,3,2] [] [] t176894 = true := by
  decide +kernel
def t176893 : CertTree := (.branch false t203046 [(2,t203047),(7,t203048)])
theorem t176893_ok : checkTreeNode 11 72 12 [7,1,0,9,11,4,6,0,3,2] [] [] t176893 = true := by
  dsimp only [t176893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203046_ok,t203047_ok,t203048_ok]
  decide +kernel
def t176892 : CertTree := (.advance 1 3 t203045)
theorem t176892_ok : checkTreeNode 11 72 12 [7,1,11,9,0,4,6,0,3,2] [] [] t176892 = true := by
  dsimp only [t176892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203045_ok]
  decide +kernel
def t176891 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t176891_ok : checkTreeNode 11 72 12 [7,1,0,9,0,4,6,0,3,2] [11] [] t176891 = true := by
  decide +kernel
def t176890 : CertTree := (.branch false t203041 [(2,t203042),(3,t203043),(7,t203044)])
theorem t176890_ok : checkTreeNode 11 72 12 [8,1,0,0,6,4,7,0,3,2] [] [] t176890 = true := by
  dsimp only [t176890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203041_ok,t203042_ok,t203043_ok,t203044_ok]
  decide +kernel
def t176889 : CertTree := (.dual 2 [(1,p 0xf1ce60e18c4)] [])
theorem t176889_ok : checkTreeNode 11 72 12 [8,1,0,7,6,4,0,11,3,2] [] [] t176889 = true := by
  decide +kernel
def t176888 : CertTree := (.branch false t203038 [(2,t203039),(7,t203040)])
theorem t176888_ok : checkTreeNode 11 72 12 [8,1,0,7,6,4,11,0,3,2] [] [] t176888 = true := by
  dsimp only [t176888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203038_ok,t203039_ok,t203040_ok]
  decide +kernel
def t176887 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t176887_ok : checkTreeNode 11 72 12 [8,1,11,7,6,4,0,0,3,2] [] [] t176887 = true := by
  decide +kernel
def t176886 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t176886_ok : checkTreeNode 11 72 12 [8,1,0,7,6,4,0,0,3,2] [11] [] t176886 = true := by
  decide +kernel
def t176885 : CertTree := (.branch false t203035 [(2,t203036),(3,t203037)])
theorem t176885_ok : checkTreeNode 11 72 12 [7,1,0,0,6,4,9,11,3,2] [] [] t176885 = true := by
  dsimp only [t176885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203035_ok,t203036_ok,t203037_ok]
  decide +kernel
def t176884 : CertTree := (.branch false t203032 [(2,t203033),(7,t203034)])
theorem t176884_ok : checkTreeNode 11 72 12 [7,1,0,11,6,4,9,0,3,2] [] [] t176884 = true := by
  dsimp only [t176884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203032_ok,t203033_ok,t203034_ok]
  decide +kernel
def t176883 : CertTree := (.conflictDup 0 3 4 7)
theorem t176883_ok : checkTreeNode 11 72 12 [7,1,11,0,6,4,9,0,3,2] [] [] t176883 = true := by
  decide +kernel
def t176882 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t176882_ok : checkTreeNode 11 72 12 [7,1,0,0,6,4,9,0,3,2] [11] [] t176882 = true := by
  decide +kernel
def t176881 : CertTree := (.branch false t203029 [(2,t203030),(6,t203031)])
theorem t176881_ok : checkTreeNode 11 72 12 [7,1,0,9,6,4,0,11,3,2] [] [] t176881 = true := by
  dsimp only [t176881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203029_ok,t203030_ok,t203031_ok]
  decide +kernel
def t176880 : CertTree := (.conflictDup 3 5 5 7)
theorem t176880_ok : checkTreeNode 11 72 12 [7,1,0,9,6,4,11,0,3,2] [] [] t176880 = true := by
  decide +kernel
def t176879 : CertTree := (.conflictDup 0 3 3 6)
theorem t176879_ok : checkTreeNode 11 72 12 [7,1,11,9,6,4,0,0,3,2] [] [] t176879 = true := by
  decide +kernel
def t176878 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t176878_ok : checkTreeNode 11 72 12 [7,1,0,9,6,4,0,0,3,2] [11] [] t176878 = true := by
  decide +kernel
def t176877 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t176877_ok : checkTreeNode 11 72 12 [8,1,0,6,0,4,11,7,3,2] [] [] t176877 = true := by
  decide +kernel
def t176876 : CertTree := (.advance 7 10 t203028)
theorem t176876_ok : checkTreeNode 11 72 12 [8,1,0,6,11,4,0,7,3,2] [] [] t176876 = true := by
  dsimp only [t176876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203028_ok]
  decide +kernel
def t176875 : CertTree := (.conflictDup 1 3 7 10)
theorem t176875_ok : checkTreeNode 11 72 12 [8,1,11,6,0,4,0,7,3,2] [] [] t176875 = true := by
  decide +kernel
def t176874 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t176874_ok : checkTreeNode 11 72 12 [8,1,0,6,0,4,0,7,3,2] [11] [] t176874 = true := by
  decide +kernel
def t176873 : CertTree := (.advance 4 6 t203027)
theorem t176873_ok : checkTreeNode 11 72 12 [9,1,0,6,8,4,7,0,3,2] [] [] t176873 = true := by
  dsimp only [t176873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203027_ok]
  decide +kernel
def t176872 : CertTree := (.branch false t203024 [(2,t203025),(7,t203026)])
theorem t176872_ok : checkTreeNode 11 72 12 [8,1,0,6,10,4,7,0,3,2] [] [] t176872 = true := by
  dsimp only [t176872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203024_ok,t203025_ok,t203026_ok]
  decide +kernel
def t176871 : CertTree := (.advance 5 7 t203023)
theorem t176871_ok : checkTreeNode 11 72 12 [9,1,0,6,7,4,8,0,3,2] [] [] t176871 = true := by
  dsimp only [t176871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203023_ok]
  decide +kernel
def t176870 : CertTree := (.branch false t203020 [(2,t203021),(7,t203022)])
theorem t176870_ok : checkTreeNode 11 72 12 [8,1,0,6,7,4,10,0,3,2] [] [] t176870 = true := by
  dsimp only [t176870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203020_ok,t203021_ok,t203022_ok]
  decide +kernel
def t176869 : CertTree := (.conflictDup 3 5 7 10)
theorem t176869_ok : checkTreeNode 11 72 12 [7,1,0,6,10,4,9,11,3,2] [] [] t176869 = true := by
  decide +kernel
def t176868 : CertTree := (.advance 1 3 t203019)
theorem t176868_ok : checkTreeNode 11 72 12 [7,1,11,6,10,4,9,0,3,2] [] [] t176868 = true := by
  dsimp only [t176868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203019_ok]
  decide +kernel
def t176867 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176867_ok : checkTreeNode 11 72 12 [7,1,0,6,10,4,9,0,3,2] [11] [] t176867 = true := by
  decide +kernel
def t176866 : CertTree := (.branch false t203016 [(4,t203017),(7,t203018)])
theorem t176866_ok : checkTreeNode 11 72 12 [7,1,10,6,0,4,9,0,3,2] [] [] t176866 = true := by
  dsimp only [t176866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203016_ok,t203017_ok,t203018_ok]
  decide +kernel
def t176865 : CertTree := (.conflictDup 5 7 7 9)
theorem t176865_ok : checkTreeNode 11 72 12 [7,1,0,6,9,4,10,11,3,2] [] [] t176865 = true := by
  decide +kernel
def t176864 : CertTree := (.conflictDup 0 3 3 6)
theorem t176864_ok : checkTreeNode 11 72 12 [7,1,11,6,9,4,10,0,3,2] [] [] t176864 = true := by
  decide +kernel
def t176863 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176863_ok : checkTreeNode 11 72 12 [7,1,0,6,9,4,10,0,3,2] [11] [] t176863 = true := by
  decide +kernel
def t176862 : CertTree := (.conflictDup 1 4 7 10)
theorem t176862_ok : checkTreeNode 11 72 12 [7,1,9,6,0,4,0,11,3,2] [] [] t176862 = true := by
  decide +kernel
def t176861 : CertTree := (.conflictDup 2 4 5 7)
theorem t176861_ok : checkTreeNode 11 72 12 [7,1,9,6,0,4,11,0,3,2] [] [] t176861 = true := by
  decide +kernel
def t176860 : CertTree := (.conflictDup 2 4 4 6)
theorem t176860_ok : checkTreeNode 11 72 12 [7,1,9,6,11,4,0,0,3,2] [] [] t176860 = true := by
  decide +kernel
def t176859 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t176859_ok : checkTreeNode 11 72 12 [7,1,9,6,0,4,0,0,3,2] [11] [] t176859 = true := by
  decide +kernel
def t142461 : CertTree := (.advance 4 6 t176903)
theorem t142461_ok : checkTreeNode 11 72 11 [8,1,0,0,7,4,6,0,3,2] [] [] t142461 = true := by
  dsimp only [t142461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176903_ok]
  decide +kernel
def t142460 : CertTree := (.branch false t176899 [(2,t176900),(4,t176901),(7,t176902)])
theorem t142460_ok : checkTreeNode 11 72 11 [8,1,0,7,0,4,6,0,3,2] [] [] t142460 = true := by
  dsimp only [t142460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176899_ok,t176900_ok,t176901_ok,t176902_ok]
  decide +kernel
def t142459 : CertTree := (.branch false t176895 [(2,t176896),(3,t176897),(7,t176898)])
theorem t142459_ok : checkTreeNode 11 72 11 [7,1,0,0,9,4,6,0,3,2] [] [] t142459 = true := by
  dsimp only [t142459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176895_ok,t176896_ok,t176897_ok,t176898_ok]
  decide +kernel
def t142458 : CertTree := (.branch false t176891 [(2,t176892),(4,t176893),(7,t176894)])
theorem t142458_ok : checkTreeNode 11 72 11 [7,1,0,9,0,4,6,0,3,2] [] [] t142458 = true := by
  dsimp only [t142458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176891_ok,t176892_ok,t176893_ok,t176894_ok]
  decide +kernel
def t142457 : CertTree := (.advance 5 7 t176890)
theorem t142457_ok : checkTreeNode 11 72 11 [8,1,0,0,6,4,7,0,3,2] [] [] t142457 = true := by
  dsimp only [t142457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176890_ok]
  decide +kernel
def t142456 : CertTree := (.branch false t176886 [(2,t176887),(6,t176888),(7,t176889)])
theorem t142456_ok : checkTreeNode 11 72 11 [8,1,0,7,6,4,0,0,3,2] [] [] t142456 = true := by
  dsimp only [t142456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176886_ok,t176887_ok,t176888_ok,t176889_ok]
  decide +kernel
def t142455 : CertTree := (.branch false t176882 [(2,t176883),(3,t176884),(7,t176885)])
theorem t142455_ok : checkTreeNode 11 72 11 [7,1,0,0,6,4,9,0,3,2] [] [] t142455 = true := by
  dsimp only [t142455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176882_ok,t176883_ok,t176884_ok,t176885_ok]
  decide +kernel
def t142454 : CertTree := (.branch false t176878 [(2,t176879),(6,t176880),(7,t176881)])
theorem t142454_ok : checkTreeNode 11 72 11 [7,1,0,9,6,4,0,0,3,2] [] [] t142454 = true := by
  dsimp only [t142454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176878_ok,t176879_ok,t176880_ok,t176881_ok]
  decide +kernel
def t142453 : CertTree := (.branch false t176874 [(2,t176875),(4,t176876),(6,t176877)])
theorem t142453_ok : checkTreeNode 11 72 11 [8,1,0,6,0,4,0,7,3,2] [] [] t142453 = true := by
  dsimp only [t142453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176874_ok,t176875_ok,t176876_ok,t176877_ok]
  decide +kernel
def t142452 : CertTree := (.advance 5 7 t176873)
theorem t142452_ok : checkTreeNode 11 72 11 [9,1,0,6,8,4,7,0,3,2] [] [] t142452 = true := by
  dsimp only [t142452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176873_ok]
  decide +kernel
def t142451 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t142451_ok : checkTreeNode 11 72 11 [8,1,0,6,0,4,7,10,3,2] [] [] t142451 = true := by
  decide +kernel
def t142450 : CertTree := (.advance 5 7 t176872)
theorem t142450_ok : checkTreeNode 11 72 11 [8,1,0,6,10,4,7,0,3,2] [] [] t142450 = true := by
  dsimp only [t142450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176872_ok]
  decide +kernel
def t142449 : CertTree := (.conflictDup 1 3 5 7)
theorem t142449_ok : checkTreeNode 11 72 11 [8,1,10,6,0,4,7,0,3,2] [] [] t142449 = true := by
  decide +kernel
def t142448 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t142448_ok : checkTreeNode 11 72 11 [8,1,0,6,0,4,7,0,3,2] [10] [] t142448 = true := by
  decide +kernel
def t142447 : CertTree := (.advance 4 6 t176871)
theorem t142447_ok : checkTreeNode 11 72 11 [9,1,0,6,7,4,8,0,3,2] [] [] t142447 = true := by
  dsimp only [t142447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176871_ok]
  decide +kernel
def t142446 : CertTree := (.conflictDup 3 5 7 9)
theorem t142446_ok : checkTreeNode 11 72 11 [8,1,0,6,7,4,0,10,3,2] [] [] t142446 = true := by
  decide +kernel
def t142445 : CertTree := (.advance 4 6 t176870)
theorem t142445_ok : checkTreeNode 11 72 11 [8,1,0,6,7,4,10,0,3,2] [] [] t142445 = true := by
  dsimp only [t142445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176870_ok]
  decide +kernel
def t142444 : CertTree := (.conflictDup 1 3 4 6)
theorem t142444_ok : checkTreeNode 11 72 11 [8,1,10,6,7,4,0,0,3,2] [] [] t142444 = true := by
  decide +kernel
def t142443 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t142443_ok : checkTreeNode 11 72 11 [8,1,0,6,7,4,0,0,3,2] [10] [] t142443 = true := by
  decide +kernel
def t142442 : CertTree := (.conflictDup 5 7 7 10)
theorem t142442_ok : checkTreeNode 11 72 11 [7,1,0,6,0,4,10,9,3,2] [] [] t142442 = true := by
  decide +kernel
def t142441 : CertTree := (.conflictDup 4 6 7 10)
theorem t142441_ok : checkTreeNode 11 72 11 [7,1,0,6,10,4,0,9,3,2] [] [] t142441 = true := by
  decide +kernel
def t142440 : CertTree := (.dual 4 [(1,p 0xf1ce61a2948),(1,p 0x3c7398294a)] [])
theorem t142440_ok : checkTreeNode 11 72 11 [7,1,10,6,0,4,0,9,3,2] [] [] t142440 = true := by
  decide +kernel
def t142439 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142439_ok : checkTreeNode 11 72 11 [7,1,0,6,0,4,0,9,3,2] [10] [] t142439 = true := by
  decide +kernel
def t142438 : CertTree := (.conflictDup 5 7 7 9)
theorem t142438_ok : checkTreeNode 11 72 11 [7,1,0,6,0,4,9,10,3,2] [] [] t142438 = true := by
  decide +kernel
def t142437 : CertTree := (.branch false t176867 [(2,t176868),(7,t176869)])
theorem t142437_ok : checkTreeNode 11 72 11 [7,1,0,6,10,4,9,0,3,2] [] [] t142437 = true := by
  dsimp only [t142437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176867_ok,t176868_ok,t176869_ok]
  decide +kernel
def t142436 : CertTree := (.advance 1 3 t176866)
theorem t142436_ok : checkTreeNode 11 72 11 [7,1,10,6,0,4,9,0,3,2] [] [] t142436 = true := by
  dsimp only [t142436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176866_ok]
  decide +kernel
def t142435 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t142435_ok : checkTreeNode 11 72 11 [7,1,0,6,0,4,9,0,3,2] [10] [] t142435 = true := by
  decide +kernel
def t142434 : CertTree := (.conflictDup 3 5 7 10)
theorem t142434_ok : checkTreeNode 11 72 11 [7,1,0,6,9,4,0,10,3,2] [] [] t142434 = true := by
  decide +kernel
def t142433 : CertTree := (.branch false t176863 [(2,t176864),(7,t176865)])
theorem t142433_ok : checkTreeNode 11 72 11 [7,1,0,6,9,4,10,0,3,2] [] [] t142433 = true := by
  dsimp only [t142433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176863_ok,t176864_ok,t176865_ok]
  decide +kernel
def t142432 : CertTree := (.dual 2 [(1,p 0x99e39cc)] [])
theorem t142432_ok : checkTreeNode 11 72 11 [7,1,10,6,9,4,0,0,3,2] [] [] t142432 = true := by
  decide +kernel
def t142431 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t142431_ok : checkTreeNode 11 72 11 [7,1,0,6,9,4,0,0,3,2] [10] [] t142431 = true := by
  decide +kernel
def t142430 : CertTree := (.branch false t176859 [(4,t176860),(6,t176861),(7,t176862)])
theorem t142430_ok : checkTreeNode 11 72 11 [7,1,9,6,0,4,0,0,3,2] [] [] t142430 = true := by
  dsimp only [t142430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176859_ok,t176860_ok,t176861_ok,t176862_ok]
  decide +kernel
def t103008 : CertTree := (.advance 5 7 t142461)
theorem t103008_ok : checkTreeNode 11 72 10 [8,1,0,0,7,4,6,0,3,2] [] [] t103008 = true := by
  dsimp only [t103008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142461_ok]
  decide +kernel
def t103007 : CertTree := (.advance 5 7 t142460)
theorem t103007_ok : checkTreeNode 11 72 10 [8,1,0,7,0,4,6,0,3,2] [] [] t103007 = true := by
  dsimp only [t103007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142460_ok]
  decide +kernel
def t103006 : CertTree := (.dual 30 [(1,p 0x44f18830a410b),(2,p 0x3cd1483084109),(2,p 0x68a4207),(1,p 0x5884205),(9,p 0x3)] [])
theorem t103006_ok : checkTreeNode 11 72 10 [0,1,7,0,0,4,6,9,3,2] [] [] t103006 = true := by
  decide +kernel
def t103005 : CertTree := (.dual 2501 [(139,p 0x2a520e290612828f18830c4109),(972,p 0x2108084205)] [])
theorem t103005_ok : checkTreeNode 11 72 10 [0,1,7,0,9,4,6,0,3,2] [] [] t103005 = true := by
  decide +kernel
def t103004 : CertTree := (.dual 16 [(1,p 0x2a520e29061e394818a30c5109),(1,p 0x15290710830f18a40a5189),(8,p 0x3)] [])
theorem t103004_ok : checkTreeNode 11 72 10 [0,1,7,9,0,4,6,0,3,2] [] [] t103004 = true := by
  decide +kernel
def t103003 : CertTree := (.conflictDup 0 2 5 7)
theorem t103003_ok : checkTreeNode 11 72 10 [9,1,7,0,0,4,6,0,3,2] [] [] t103003 = true := by
  decide +kernel
def t103002 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f18830a410b),(2,p 0x54a41c420c3cd1483084109),(2,p 0xa42068a4207),(1,p 0x5884205),(9,p 0x3)] [])
theorem t103002_ok : checkTreeNode 11 72 10 [0,1,7,0,0,4,6,0,3,2] [9] [] t103002 = true := by
  decide +kernel
def t103001 : CertTree := (.dual 5 [(1,p 0x34b1c318818c2),(1,p 0x1648e18c4),(1,p 0x162108)] [])
theorem t103001_ok : checkTreeNode 11 72 10 [7,1,0,0,0,4,6,9,3,2] [] [] t103001 = true := by
  decide +kernel
def t103000 : CertTree := (.advance 5 7 t142459)
theorem t103000_ok : checkTreeNode 11 72 10 [7,1,0,0,9,4,6,0,3,2] [] [] t103000 = true := by
  dsimp only [t103000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142459_ok]
  decide +kernel
def t102999 : CertTree := (.advance 5 7 t142458)
theorem t102999_ok : checkTreeNode 11 72 10 [7,1,0,9,0,4,6,0,3,2] [] [] t102999 = true := by
  dsimp only [t102999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142458_ok]
  decide +kernel
def t102998 : CertTree := (.conflictDup 1 3 5 7)
theorem t102998_ok : checkTreeNode 11 72 10 [7,1,9,0,0,4,6,0,3,2] [] [] t102998 = true := by
  decide +kernel
def t102997 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t102997_ok : checkTreeNode 11 72 10 [7,1,0,0,0,4,6,0,3,2] [9] [] t102997 = true := by
  decide +kernel
def t102996 : CertTree := (.advance 4 6 t142457)
theorem t102996_ok : checkTreeNode 11 72 10 [8,1,0,0,6,4,7,0,3,2] [] [] t102996 = true := by
  dsimp only [t102996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142457_ok]
  decide +kernel
def t102995 : CertTree := (.advance 4 6 t142456)
theorem t102995_ok : checkTreeNode 11 72 10 [8,1,0,7,6,4,0,0,3,2] [] [] t102995 = true := by
  dsimp only [t102995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142456_ok]
  decide +kernel
def t102994 : CertTree := (.dual 5000 [(294,p 0x1528e610728f18830a410b),(1765,p 0x1ce7084205)] [])
theorem t102994_ok : checkTreeNode 11 72 10 [0,1,7,0,6,4,0,9,3,2] [] [] t102994 = true := by
  decide +kernel
def t102993 : CertTree := (.dual 2501 [(139,p 0x2a520e290612828f18830c4109),(972,p 0x2108084205)] [])
theorem t102993_ok : checkTreeNode 11 72 10 [0,1,7,0,6,4,9,0,3,2] [] [] t102993 = true := by
  decide +kernel
def t102992 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t102992_ok : checkTreeNode 11 72 10 [0,1,7,9,6,4,0,0,3,2] [] [] t102992 = true := by
  decide +kernel
def t102991 : CertTree := (.conflictDup 0 2 4 6)
theorem t102991_ok : checkTreeNode 11 72 10 [9,1,7,0,6,4,0,0,3,2] [] [] t102991 = true := by
  decide +kernel
def t102990 : CertTree := (.dual 30 [(1,p 0x55528e610728f18830a410b),(2,p 0x55520e60e728d1483084109),(2,p 0x54f1ce60a4207),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t102990_ok : checkTreeNode 11 72 10 [0,1,7,0,6,4,0,0,3,2] [9] [] t102990 = true := by
  decide +kernel
def t102989 : CertTree := (.dual 2 [(1,p 0x3c739858e18c4)] [])
theorem t102989_ok : checkTreeNode 11 72 10 [7,1,0,0,6,4,0,9,3,2] [] [] t102989 = true := by
  decide +kernel
def t102988 : CertTree := (.advance 4 6 t142455)
theorem t102988_ok : checkTreeNode 11 72 10 [7,1,0,0,6,4,9,0,3,2] [] [] t102988 = true := by
  dsimp only [t102988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142455_ok]
  decide +kernel
def t102987 : CertTree := (.advance 4 6 t142454)
theorem t102987_ok : checkTreeNode 11 72 10 [7,1,0,9,6,4,0,0,3,2] [] [] t102987 = true := by
  dsimp only [t102987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142454_ok]
  decide +kernel
def t102986 : CertTree := (.conflictDup 1 3 4 6)
theorem t102986_ok : checkTreeNode 11 72 10 [7,1,9,0,6,4,0,0,3,2] [] [] t102986 = true := by
  decide +kernel
def t102985 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t102985_ok : checkTreeNode 11 72 10 [7,1,0,0,6,4,0,0,3,2] [9] [] t102985 = true := by
  decide +kernel
def t102984 : CertTree := (.advance 7 9 t142453)
theorem t102984_ok : checkTreeNode 11 72 10 [8,1,0,6,0,4,0,7,3,2] [] [] t102984 = true := by
  dsimp only [t102984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142453_ok]
  decide +kernel
def t102983 : CertTree := (.conflictDup 3 5 7 10)
theorem t102983_ok : checkTreeNode 11 72 10 [0,1,0,6,8,4,7,9,3,2] [] [] t102983 = true := by
  decide +kernel
def t102982 : CertTree := (.dual 30 [(1,p 0x2a520e290610828b),(2,p 0x152907108309),(2,p 0x148407),(1,p 0x5),(9,p 0x3)] [])
theorem t102982_ok : checkTreeNode 11 72 10 [0,1,9,6,8,4,7,0,3,2] [] [] t102982 = true := by
  decide +kernel
def t102981 : CertTree := (.advance 0 2 t142452)
theorem t102981_ok : checkTreeNode 11 72 10 [9,1,0,6,8,4,7,0,3,2] [] [] t102981 = true := by
  dsimp only [t102981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142452_ok]
  decide +kernel
def t102980 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t102980_ok : checkTreeNode 11 72 10 [0,1,0,6,8,4,7,0,3,2] [9] [] t102980 = true := by
  decide +kernel
def t102979 : CertTree := (.branch false t142448 [(2,t142449),(4,t142450),(7,t142451)])
theorem t102979_ok : checkTreeNode 11 72 10 [8,1,0,6,0,4,7,0,3,2] [] [] t102979 = true := by
  dsimp only [t102979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142448_ok,t142449_ok,t142450_ok,t142451_ok]
  decide +kernel
def t102978 : CertTree := (.conflictDup 5 7 7 9)
theorem t102978_ok : checkTreeNode 11 72 10 [0,1,0,6,7,4,8,9,3,2] [] [] t102978 = true := by
  decide +kernel
def t102977 : CertTree := (.dual 30 [(1,p 0x2a520e290610828b),(2,p 0x152907108309),(2,p 0x148407),(1,p 0x5),(9,p 0x3)] [])
theorem t102977_ok : checkTreeNode 11 72 10 [0,1,9,6,7,4,8,0,3,2] [] [] t102977 = true := by
  decide +kernel
def t102976 : CertTree := (.advance 0 2 t142447)
theorem t102976_ok : checkTreeNode 11 72 10 [9,1,0,6,7,4,8,0,3,2] [] [] t102976 = true := by
  dsimp only [t102976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142447_ok]
  decide +kernel
def t102975 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t102975_ok : checkTreeNode 11 72 10 [0,1,0,6,7,4,8,0,3,2] [9] [] t102975 = true := by
  decide +kernel
def t102974 : CertTree := (.branch false t142443 [(2,t142444),(6,t142445),(7,t142446)])
theorem t102974_ok : checkTreeNode 11 72 10 [8,1,0,6,7,4,0,0,3,2] [] [] t102974 = true := by
  dsimp only [t102974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142443_ok,t142444_ok,t142445_ok,t142446_ok]
  decide +kernel
def t102973 : CertTree := (.branch false t142439 [(2,t142440),(4,t142441),(6,t142442)])
theorem t102973_ok : checkTreeNode 11 72 10 [7,1,0,6,0,4,0,9,3,2] [] [] t102973 = true := by
  dsimp only [t102973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142439_ok,t142440_ok,t142441_ok,t142442_ok]
  decide +kernel
def t102972 : CertTree := (.branch false t142435 [(2,t142436),(4,t142437),(7,t142438)])
theorem t102972_ok : checkTreeNode 11 72 10 [7,1,0,6,0,4,9,0,3,2] [] [] t102972 = true := by
  dsimp only [t102972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142435_ok,t142436_ok,t142437_ok,t142438_ok]
  decide +kernel
def t102971 : CertTree := (.branch false t142431 [(2,t142432),(6,t142433),(7,t142434)])
theorem t102971_ok : checkTreeNode 11 72 10 [7,1,0,6,9,4,0,0,3,2] [] [] t102971 = true := by
  dsimp only [t102971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142431_ok,t142432_ok,t142433_ok,t142434_ok]
  decide +kernel
def t102970 : CertTree := (.advance 1 3 t142430)
theorem t102970_ok : checkTreeNode 11 72 10 [7,1,9,6,0,4,0,0,3,2] [] [] t102970 = true := by
  dsimp only [t102970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142430_ok]
  decide +kernel
def t102969 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t102969_ok : checkTreeNode 11 72 10 [7,1,0,6,0,4,0,0,3,2] [9] [] t102969 = true := by
  decide +kernel
def t63756 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t63756_ok : checkTreeNode 11 72 9 [0,1,0,7,0,4,8,6,3,2] [] [] t63756 = true := by
  decide +kernel
def t63755 : CertTree := (.dual 10001 [(1667,p 0x4c73984883105),(1666,p 0x739c3863105),(1667,p 0xe7385)] [])
theorem t63755_ok : checkTreeNode 11 72 9 [0,1,0,7,8,4,0,6,3,2] [] [] t63755 = true := by
  decide +kernel
def t63754 : CertTree := (.conflictDup 1 3 7 9)
theorem t63754_ok : checkTreeNode 11 72 9 [0,1,8,7,0,4,0,6,3,2] [] [] t63754 = true := by
  decide +kernel
def t63753 : CertTree := (.conflictDup 0 2 7 9)
theorem t63753_ok : checkTreeNode 11 72 9 [8,1,0,7,0,4,0,6,3,2] [] [] t63753 = true := by
  decide +kernel
def t63752 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t63752_ok : checkTreeNode 11 72 9 [0,1,0,7,0,4,0,6,3,2] [8] [] t63752 = true := by
  decide +kernel
def t63751 : CertTree := (.conflictDup 4 6 7 9)
theorem t63751_ok : checkTreeNode 11 72 9 [0,1,0,0,7,4,6,8,3,2] [] [] t63751 = true := by
  decide +kernel
def t63750 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t63750_ok : checkTreeNode 11 72 9 [0,1,0,8,7,4,6,0,3,2] [] [] t63750 = true := by
  decide +kernel
def t63749 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830e410b),(1429,p 0x108407),(2143,p 0x3)] [])
theorem t63749_ok : checkTreeNode 11 72 9 [0,1,8,0,7,4,6,0,3,2] [] [] t63749 = true := by
  decide +kernel
def t63748 : CertTree := (.advance 0 2 t103008)
theorem t63748_ok : checkTreeNode 11 72 9 [8,1,0,0,7,4,6,0,3,2] [] [] t63748 = true := by
  dsimp only [t63748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103008_ok]
  decide +kernel
def t63747 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e68a310b),(2,p 0x2a520e21061a5883109),(2,p 0x2908163863107),(1,p 0x84205),(9,p 0x3)] [])
theorem t63747_ok : checkTreeNode 11 72 9 [0,1,0,0,7,4,6,0,3,2] [8] [] t63747 = true := by
  decide +kernel
def t63746 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t63746_ok : checkTreeNode 11 72 9 [0,1,0,7,0,4,6,8,3,2] [] [] t63746 = true := by
  decide +kernel
def t63745 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t63745_ok : checkTreeNode 11 72 9 [0,1,0,7,8,4,6,0,3,2] [] [] t63745 = true := by
  decide +kernel
def t63744 : CertTree := (.dual 16 [(1,p 0x2a520e29061e394818a30c5109),(1,p 0x15290710830f18a40a5189),(4,p 0x5)] [])
theorem t63744_ok : checkTreeNode 11 72 9 [0,1,8,7,0,4,6,0,3,2] [] [] t63744 = true := by
  decide +kernel
def t63743 : CertTree := (.advance 0 2 t103007)
theorem t63743_ok : checkTreeNode 11 72 9 [8,1,0,7,0,4,6,0,3,2] [] [] t63743 = true := by
  dsimp only [t63743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103007_ok]
  decide +kernel
def t63742 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t63742_ok : checkTreeNode 11 72 9 [0,1,0,7,0,4,6,0,3,2] [8] [] t63742 = true := by
  decide +kernel
def t63741 : CertTree := (.branch false t103002 [(0,t103003),(3,t103004),(4,t103005),(7,t103006)])
theorem t63741_ok : checkTreeNode 11 72 9 [0,1,7,0,0,4,6,0,3,2] [] [] t63741 = true := by
  dsimp only [t63741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103002_ok,t103003_ok,t103004_ok,t103005_ok,t103006_ok]
  decide +kernel
def t63740 : CertTree := (.branch false t102997 [(2,t102998),(3,t102999),(4,t103000),(7,t103001)])
theorem t63740_ok : checkTreeNode 11 72 9 [7,1,0,0,0,4,6,0,3,2] [] [] t63740 = true := by
  dsimp only [t63740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102997_ok,t102998_ok,t102999_ok,t103000_ok,t103001_ok]
  decide +kernel
def t63739 : CertTree := (.conflictDup 5 7 7 9)
theorem t63739_ok : checkTreeNode 11 72 9 [0,1,0,0,6,4,7,8,3,2] [] [] t63739 = true := by
  decide +kernel
def t63738 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t63738_ok : checkTreeNode 11 72 9 [0,1,0,8,6,4,7,0,3,2] [] [] t63738 = true := by
  decide +kernel
def t63737 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830e410b),(1429,p 0x108407),(2143,p 0x3)] [])
theorem t63737_ok : checkTreeNode 11 72 9 [0,1,8,0,6,4,7,0,3,2] [] [] t63737 = true := by
  decide +kernel
def t63736 : CertTree := (.advance 0 2 t102996)
theorem t63736_ok : checkTreeNode 11 72 9 [8,1,0,0,6,4,7,0,3,2] [] [] t63736 = true := by
  dsimp only [t63736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102996_ok]
  decide +kernel
def t63735 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e68a310b),(2,p 0x2a520e21061a5883109),(2,p 0x2908163863107),(1,p 0x84205),(9,p 0x3)] [])
theorem t63735_ok : checkTreeNode 11 72 9 [0,1,0,0,6,4,7,0,3,2] [8] [] t63735 = true := by
  decide +kernel
def t63734 : CertTree := (.conflictDup 3 5 7 10)
theorem t63734_ok : checkTreeNode 11 72 9 [0,1,0,7,6,4,0,8,3,2] [] [] t63734 = true := by
  decide +kernel
def t63733 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t63733_ok : checkTreeNode 11 72 9 [0,1,0,7,6,4,8,0,3,2] [] [] t63733 = true := by
  decide +kernel
def t63732 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t63732_ok : checkTreeNode 11 72 9 [0,1,8,7,6,4,0,0,3,2] [] [] t63732 = true := by
  decide +kernel
def t63731 : CertTree := (.advance 0 2 t102995)
theorem t63731_ok : checkTreeNode 11 72 9 [8,1,0,7,6,4,0,0,3,2] [] [] t63731 = true := by
  dsimp only [t63731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102995_ok]
  decide +kernel
def t63730 : CertTree := (.dual 30 [(1,p 0x55528e610728739068a310b),(2,p 0x2aa9073073945883109),(2,p 0x153c73983863107),(1,p 0xe7385),(9,p 0x3)] [])
theorem t63730_ok : checkTreeNode 11 72 9 [0,1,0,7,6,4,0,0,3,2] [8] [] t63730 = true := by
  decide +kernel
def t63729 : CertTree := (.branch false t102990 [(0,t102991),(3,t102992),(6,t102993),(7,t102994)])
theorem t63729_ok : checkTreeNode 11 72 9 [0,1,7,0,6,4,0,0,3,2] [] [] t63729 = true := by
  dsimp only [t63729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102990_ok,t102991_ok,t102992_ok,t102993_ok,t102994_ok]
  decide +kernel
def t63728 : CertTree := (.branch false t102985 [(2,t102986),(3,t102987),(6,t102988),(7,t102989)])
theorem t63728_ok : checkTreeNode 11 72 9 [7,1,0,0,6,4,0,0,3,2] [] [] t63728 = true := by
  dsimp only [t63728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102985_ok,t102986_ok,t102987_ok,t102988_ok,t102989_ok]
  decide +kernel
def t63727 : CertTree := (.conflictDup 5 7 7 10)
theorem t63727_ok : checkTreeNode 11 72 9 [0,1,0,6,0,4,8,7,3,2] [] [] t63727 = true := by
  decide +kernel
def t63726 : CertTree := (.conflictDup 4 6 7 10)
theorem t63726_ok : checkTreeNode 11 72 9 [0,1,0,6,8,4,0,7,3,2] [] [] t63726 = true := by
  decide +kernel
def t63725 : CertTree := (.dual 30 [(1,p 0x1528e622394818a30a510b),(2,p 0xa90730f18a40a5189),(2,p 0x3c739868a5207),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t63725_ok : checkTreeNode 11 72 9 [0,1,8,6,0,4,0,7,3,2] [] [] t63725 = true := by
  decide +kernel
def t63724 : CertTree := (.advance 0 2 t102984)
theorem t63724_ok : checkTreeNode 11 72 9 [8,1,0,6,0,4,0,7,3,2] [] [] t63724 = true := by
  dsimp only [t63724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102984_ok]
  decide +kernel
def t63723 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t63723_ok : checkTreeNode 11 72 9 [0,1,0,6,0,4,0,7,3,2] [8] [] t63723 = true := by
  decide +kernel
def t63722 : CertTree := (.conflictDup 5 7 7 9)
theorem t63722_ok : checkTreeNode 11 72 9 [0,1,0,6,0,4,7,8,3,2] [] [] t63722 = true := by
  decide +kernel
def t63721 : CertTree := (.branch false t102980 [(0,t102981),(2,t102982),(7,t102983)])
theorem t63721_ok : checkTreeNode 11 72 9 [0,1,0,6,8,4,7,0,3,2] [] [] t63721 = true := by
  dsimp only [t63721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102980_ok,t102981_ok,t102982_ok,t102983_ok]
  decide +kernel
def t63720 : CertTree := (.dual 16 [(1,p 0x2a520e29061e394818a30c5109),(1,p 0x15290710830f18a40a5189),(4,p 0x5)] [])
theorem t63720_ok : checkTreeNode 11 72 9 [0,1,8,6,0,4,7,0,3,2] [] [] t63720 = true := by
  decide +kernel
def t63719 : CertTree := (.advance 0 2 t102979)
theorem t63719_ok : checkTreeNode 11 72 9 [8,1,0,6,0,4,7,0,3,2] [] [] t63719 = true := by
  dsimp only [t63719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102979_ok]
  decide +kernel
def t63718 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t63718_ok : checkTreeNode 11 72 9 [0,1,0,6,0,4,7,0,3,2] [8] [] t63718 = true := by
  decide +kernel
def t63717 : CertTree := (.conflictDup 3 5 7 10)
theorem t63717_ok : checkTreeNode 11 72 9 [0,1,0,6,7,4,0,8,3,2] [] [] t63717 = true := by
  decide +kernel
def t63716 : CertTree := (.branch false t102975 [(0,t102976),(2,t102977),(7,t102978)])
theorem t63716_ok : checkTreeNode 11 72 9 [0,1,0,6,7,4,8,0,3,2] [] [] t63716 = true := by
  dsimp only [t63716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102975_ok,t102976_ok,t102977_ok,t102978_ok]
  decide +kernel
def t63715 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t63715_ok : checkTreeNode 11 72 9 [0,1,8,6,7,4,0,0,3,2] [] [] t63715 = true := by
  decide +kernel
def t63714 : CertTree := (.advance 0 2 t102974)
theorem t63714_ok : checkTreeNode 11 72 9 [8,1,0,6,7,4,0,0,3,2] [] [] t63714 = true := by
  dsimp only [t63714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102974_ok]
  decide +kernel
def t63713 : CertTree := (.dual 30 [(1,p 0x55528e610728739068a310b),(2,p 0x2aa9073073945883109),(2,p 0x153c73983863107),(1,p 0xe7385),(9,p 0x3)] [])
theorem t63713_ok : checkTreeNode 11 72 9 [0,1,0,6,7,4,0,0,3,2] [8] [] t63713 = true := by
  decide +kernel
def t63712 : CertTree := (.branch false t102969 [(2,t102970),(4,t102971),(6,t102972),(7,t102973)])
theorem t63712_ok : checkTreeNode 11 72 9 [7,1,0,6,0,4,0,0,3,2] [] [] t63712 = true := by
  dsimp only [t63712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102969_ok,t102970_ok,t102971_ok,t102972_ok,t102973_ok]
  decide +kernel
def t32521 : CertTree := (.conflictDup 5 7 7 10)
theorem t32521_ok : checkTreeNode 11 72 8 [0,1,0,0,0,4,7,6,3,2] [] [] t32521 = true := by
  decide +kernel
def t32520 : CertTree := (.conflictDup 4 6 7 10)
theorem t32520_ok : checkTreeNode 11 72 8 [0,1,0,0,7,4,0,6,3,2] [] [] t32520 = true := by
  decide +kernel
def t32519 : CertTree := (.branch false t63752 [(0,t63753),(2,t63754),(4,t63755),(6,t63756)])
theorem t32519_ok : checkTreeNode 11 72 8 [0,1,0,7,0,4,0,6,3,2] [] [] t32519 = true := by
  dsimp only [t32519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63752_ok,t63753_ok,t63754_ok,t63755_ok,t63756_ok]
  decide +kernel
def t32518 : CertTree := (.dual 3 [(1,p 0x2239cc3491083084107)] [])
theorem t32518_ok : checkTreeNode 11 72 8 [0,1,7,0,0,4,0,6,3,2] [] [] t32518 = true := by
  decide +kernel
def t32517 : CertTree := (.dual 2 [(1,p 0x1ce71648e18c4),(1,p 0x1ce7162108)] [])
theorem t32517_ok : checkTreeNode 11 72 8 [7,1,0,0,0,4,0,6,3,2] [] [] t32517 = true := by
  decide +kernel
def t32516 : CertTree := (.dual 30 [(1,p 0x54a39889e68a310b),(2,p 0x54839879a5883109),(2,p 0x3c73986963863107),(1,p 0x739c5884205),(9,p 0x3)] [])
theorem t32516_ok : checkTreeNode 11 72 8 [0,1,0,0,0,4,0,6,3,2] [7] [] t32516 = true := by
  decide +kernel
def t32515 : CertTree := (.conflictDup 5 7 7 9)
theorem t32515_ok : checkTreeNode 11 72 8 [0,1,0,0,0,4,6,7,3,2] [] [] t32515 = true := by
  decide +kernel
def t32514 : CertTree := (.branch false t63747 [(0,t63748),(2,t63749),(3,t63750),(7,t63751)])
theorem t32514_ok : checkTreeNode 11 72 8 [0,1,0,0,7,4,6,0,3,2] [] [] t32514 = true := by
  dsimp only [t32514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63747_ok,t63748_ok,t63749_ok,t63750_ok,t63751_ok]
  decide +kernel
def t32513 : CertTree := (.branch false t63742 [(0,t63743),(2,t63744),(4,t63745),(7,t63746)])
theorem t32513_ok : checkTreeNode 11 72 8 [0,1,0,7,0,4,6,0,3,2] [] [] t32513 = true := by
  dsimp only [t32513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63742_ok,t63743_ok,t63744_ok,t63745_ok,t63746_ok]
  decide +kernel
def t32512 : CertTree := (.advance 1 3 t63741)
theorem t32512_ok : checkTreeNode 11 72 8 [0,1,7,0,0,4,6,0,3,2] [] [] t32512 = true := by
  dsimp only [t32512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63741_ok]
  decide +kernel
def t32511 : CertTree := (.advance 0 2 t63740)
theorem t32511_ok : checkTreeNode 11 72 8 [7,1,0,0,0,4,6,0,3,2] [] [] t32511 = true := by
  dsimp only [t32511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63740_ok]
  decide +kernel
def t32510 : CertTree := (.dual 30 [(1,p 0xa94838a41889e68a310b),(2,p 0xa94838841879a5883109),(2,p 0xa4206963863107),(1,p 0x5884205),(9,p 0x3)] [])
theorem t32510_ok : checkTreeNode 11 72 8 [0,1,0,0,0,4,6,0,3,2] [7] [] t32510 = true := by
  decide +kernel
def t32509 : CertTree := (.conflictDup 4 6 7 9)
theorem t32509_ok : checkTreeNode 11 72 8 [0,1,0,0,6,4,0,7,3,2] [] [] t32509 = true := by
  decide +kernel
def t32508 : CertTree := (.branch false t63735 [(0,t63736),(2,t63737),(3,t63738),(7,t63739)])
theorem t32508_ok : checkTreeNode 11 72 8 [0,1,0,0,6,4,7,0,3,2] [] [] t32508 = true := by
  dsimp only [t32508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63735_ok,t63736_ok,t63737_ok,t63738_ok,t63739_ok]
  decide +kernel
def t32507 : CertTree := (.branch false t63730 [(0,t63731),(2,t63732),(6,t63733),(7,t63734)])
theorem t32507_ok : checkTreeNode 11 72 8 [0,1,0,7,6,4,0,0,3,2] [] [] t32507 = true := by
  dsimp only [t32507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63730_ok,t63731_ok,t63732_ok,t63733_ok,t63734_ok]
  decide +kernel
def t32506 : CertTree := (.advance 1 3 t63729)
theorem t32506_ok : checkTreeNode 11 72 8 [0,1,7,0,6,4,0,0,3,2] [] [] t32506 = true := by
  dsimp only [t32506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63729_ok]
  decide +kernel
def t32505 : CertTree := (.advance 0 2 t63728)
theorem t32505_ok : checkTreeNode 11 72 8 [7,1,0,0,6,4,0,0,3,2] [] [] t32505 = true := by
  dsimp only [t32505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63728_ok]
  decide +kernel
def t32504 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e68a310b),(2,p 0xaaa41cc1ce51a5883109),(2,p 0x54f1ce6163863107),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t32504_ok : checkTreeNode 11 72 8 [0,1,0,0,6,4,0,0,3,2] [7] [] t32504 = true := by
  decide +kernel
def t32503 : CertTree := (.branch false t63723 [(0,t63724),(2,t63725),(4,t63726),(6,t63727)])
theorem t32503_ok : checkTreeNode 11 72 8 [0,1,0,6,0,4,0,7,3,2] [] [] t32503 = true := by
  dsimp only [t32503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63723_ok,t63724_ok,t63725_ok,t63726_ok,t63727_ok]
  decide +kernel
def t32502 : CertTree := (.branch false t63718 [(0,t63719),(2,t63720),(4,t63721),(7,t63722)])
theorem t32502_ok : checkTreeNode 11 72 8 [0,1,0,6,0,4,7,0,3,2] [] [] t32502 = true := by
  dsimp only [t32502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63718_ok,t63719_ok,t63720_ok,t63721_ok,t63722_ok]
  decide +kernel
def t32501 : CertTree := (.branch false t63713 [(0,t63714),(2,t63715),(6,t63716),(7,t63717)])
theorem t32501_ok : checkTreeNode 11 72 8 [0,1,0,6,7,4,0,0,3,2] [] [] t32501 = true := by
  dsimp only [t32501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63713_ok,t63714_ok,t63715_ok,t63716_ok,t63717_ok]
  decide +kernel
def t32500 : CertTree := (.dual 3 [(1,p 0x153c739868a5207)] [])
theorem t32500_ok : checkTreeNode 11 72 8 [0,1,7,6,0,4,0,0,3,2] [] [] t32500 = true := by
  decide +kernel
def t32499 : CertTree := (.advance 0 2 t63712)
theorem t32499_ok : checkTreeNode 11 72 8 [7,1,0,6,0,4,0,0,3,2] [] [] t32499 = true := by
  dsimp only [t32499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63712_ok]
  decide +kernel
def t32498 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t32498_ok : checkTreeNode 11 72 8 [0,1,0,6,0,4,0,0,3,2] [7] [] t32498 = true := by
  decide +kernel
def t13792 : CertTree := (.branch false t32516 [(0,t32517),(2,t32518),(3,t32519),(4,t32520),(6,t32521)])
theorem t13792_ok : checkTreeNode 11 72 7 [0,1,0,0,0,4,0,6,3,2] [] [] t13792 = true := by
  dsimp only [t13792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32516_ok,t32517_ok,t32518_ok,t32519_ok,t32520_ok,t32521_ok]
  decide +kernel
def t13791 : CertTree := (.branch false t32510 [(0,t32511),(2,t32512),(3,t32513),(4,t32514),(7,t32515)])
theorem t13791_ok : checkTreeNode 11 72 7 [0,1,0,0,0,4,6,0,3,2] [] [] t13791 = true := by
  dsimp only [t13791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32510_ok,t32511_ok,t32512_ok,t32513_ok,t32514_ok,t32515_ok]
  decide +kernel
def t13790 : CertTree := (.branch false t32504 [(0,t32505),(2,t32506),(3,t32507),(6,t32508),(7,t32509)])
theorem t13790_ok : checkTreeNode 11 72 7 [0,1,0,0,6,4,0,0,3,2] [] [] t13790 = true := by
  dsimp only [t13790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32504_ok,t32505_ok,t32506_ok,t32507_ok,t32508_ok,t32509_ok]
  decide +kernel
def t13789 : CertTree := (.branch false t32498 [(0,t32499),(2,t32500),(4,t32501),(6,t32502),(7,t32503)])
theorem t13789_ok : checkTreeNode 11 72 7 [0,1,0,6,0,4,0,0,3,2] [] [] t13789 = true := by
  dsimp only [t13789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32498_ok,t32499_ok,t32500_ok,t32501_ok,t32502_ok,t32503_ok]
  decide +kernel
end Pure11L72
