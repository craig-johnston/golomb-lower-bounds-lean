import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228179 : CertTree := (.conflictDup 3 6 7 10)
theorem t228179_ok : checkTreeNode 11 72 16 [3,6,10,1,13,8,4,15,2,5] [] [] t228179 = true := by
  decide +kernel
def t228178 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228178_ok : checkTreeNode 11 72 16 [3,6,10,1,13,8,4,0,2,5] [15] [] t228178 = true := by
  decide +kernel
def t225186 : CertTree := (.branch false t228178 [(7,t228179)])
theorem t225186_ok : checkTreeNode 11 72 15 [3,6,10,1,13,8,4,0,2,5] [] [] t225186 = true := by
  dsimp only [t225186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228178_ok,t228179_ok]
  decide +kernel
def t218814 : CertTree := (.conflictDup 3 6 6 9)
theorem t218814_ok : checkTreeNode 11 72 14 [3,6,0,1,10,8,4,13,2,5] [] [] t218814 = true := by
  decide +kernel
def t218813 : CertTree := (.conflictDup 0 3 4 7)
theorem t218813_ok : checkTreeNode 11 72 14 [3,6,13,1,10,8,4,0,2,5] [] [] t218813 = true := by
  decide +kernel
def t218812 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218812_ok : checkTreeNode 11 72 14 [3,6,0,1,10,8,4,0,2,5] [13] [] t218812 = true := by
  decide +kernel
def t218811 : CertTree := (.conflictDup 0 4 7 10)
theorem t218811_ok : checkTreeNode 11 72 14 [3,6,10,1,0,8,4,13,2,5] [] [] t218811 = true := by
  decide +kernel
def t218810 : CertTree := (.advance 3 5 t225186)
theorem t218810_ok : checkTreeNode 11 72 14 [3,6,10,1,13,8,4,0,2,5] [] [] t218810 = true := by
  dsimp only [t218810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225186_ok]
  decide +kernel
def t218809 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218809_ok : checkTreeNode 11 72 14 [3,6,10,1,0,8,4,0,2,5] [13] [] t218809 = true := by
  decide +kernel
def t204820 : CertTree := (.branch false t218812 [(2,t218813),(7,t218814)])
theorem t204820_ok : checkTreeNode 11 72 13 [3,6,0,1,10,8,4,0,2,5] [] [] t204820 = true := by
  dsimp only [t204820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218812_ok,t218813_ok,t218814_ok]
  decide +kernel
def t204819 : CertTree := (.branch false t218809 [(4,t218810),(7,t218811)])
theorem t204819_ok : checkTreeNode 11 72 13 [3,6,10,1,0,8,4,0,2,5] [] [] t204819 = true := by
  dsimp only [t204819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218809_ok,t218810_ok,t218811_ok]
  decide +kernel
def t179624 : CertTree := (.advance 5 7 t204820)
theorem t179624_ok : checkTreeNode 11 72 12 [3,6,0,1,10,8,4,0,2,5] [] [] t179624 = true := by
  dsimp only [t179624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204820_ok]
  decide +kernel
def t179623 : CertTree := (.advance 5 7 t204819)
theorem t179623_ok : checkTreeNode 11 72 12 [3,6,10,1,0,8,4,0,2,5] [] [] t179623 = true := by
  dsimp only [t179623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204819_ok]
  decide +kernel
def t145875 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145875_ok : checkTreeNode 11 72 11 [3,8,0,1,0,5,10,4,2,7] [] [] t145875 = true := by
  decide +kernel
def t145874 : CertTree := (.conflictDup 0 2 3 5)
theorem t145874_ok : checkTreeNode 11 72 11 [3,8,0,1,10,5,0,4,2,7] [] [] t145874 = true := by
  decide +kernel
def t145873 : CertTree := (.conflictDup 0 2 2 4)
theorem t145873_ok : checkTreeNode 11 72 11 [3,8,10,1,0,5,0,4,2,7] [] [] t145873 = true := by
  decide +kernel
def t145872 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145872_ok : checkTreeNode 11 72 11 [3,8,0,1,0,5,0,4,2,7] [10] [] t145872 = true := by
  decide +kernel
def t145871 : CertTree := (.conflictDup 5 7 7 9)
theorem t145871_ok : checkTreeNode 11 72 11 [3,6,0,1,0,8,4,10,2,5] [] [] t145871 = true := by
  decide +kernel
def t145870 : CertTree := (.advance 3 5 t179624)
theorem t145870_ok : checkTreeNode 11 72 11 [3,6,0,1,10,8,4,0,2,5] [] [] t145870 = true := by
  dsimp only [t145870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179624_ok]
  decide +kernel
def t145869 : CertTree := (.advance 2 4 t179623)
theorem t145869_ok : checkTreeNode 11 72 11 [3,6,10,1,0,8,4,0,2,5] [] [] t145869 = true := by
  dsimp only [t145869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179623_ok]
  decide +kernel
def t145868 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145868_ok : checkTreeNode 11 72 11 [3,6,0,1,0,8,4,0,2,5] [10] [] t145868 = true := by
  decide +kernel
def t106796 : CertTree := (.branch false t145872 [(2,t145873),(4,t145874),(6,t145875)])
theorem t106796_ok : checkTreeNode 11 72 10 [3,8,0,1,0,5,0,4,2,7] [] [] t106796 = true := by
  dsimp only [t106796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145872_ok,t145873_ok,t145874_ok,t145875_ok]
  decide +kernel
def t106795 : CertTree := (.conflictDup 0 2 7 9)
theorem t106795_ok : checkTreeNode 11 72 10 [3,8,0,1,0,6,4,9,2,5] [] [] t106795 = true := by
  decide +kernel
def t106794 : CertTree := (.conflictDup 3 5 5 7)
theorem t106794_ok : checkTreeNode 11 72 10 [3,8,0,1,9,6,4,0,2,5] [] [] t106794 = true := by
  decide +kernel
def t106793 : CertTree := (.conflictDup 2 4 5 7)
theorem t106793_ok : checkTreeNode 11 72 10 [3,8,9,1,0,6,4,0,2,5] [] [] t106793 = true := by
  decide +kernel
def t106792 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106792_ok : checkTreeNode 11 72 10 [3,8,0,1,0,6,4,0,2,5] [9] [] t106792 = true := by
  decide +kernel
def t106791 : CertTree := (.branch false t145868 [(2,t145869),(4,t145870),(7,t145871)])
theorem t106791_ok : checkTreeNode 11 72 10 [3,6,0,1,0,8,4,0,2,5] [] [] t106791 = true := by
  dsimp only [t106791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145868_ok,t145869_ok,t145870_ok,t145871_ok]
  decide +kernel
def t67493 : CertTree := (.conflictDup 5 7 7 10)
theorem t67493_ok : checkTreeNode 11 72 9 [3,0,0,1,0,5,8,4,2,7] [] [] t67493 = true := by
  decide +kernel
def t67492 : CertTree := (.conflictDup 3 5 8 10)
theorem t67492_ok : checkTreeNode 11 72 9 [3,0,0,1,8,5,0,4,2,7] [] [] t67492 = true := by
  decide +kernel
def t67491 : CertTree := (.conflictDup 2 4 8 10)
theorem t67491_ok : checkTreeNode 11 72 9 [3,0,8,1,0,5,0,4,2,7] [] [] t67491 = true := by
  decide +kernel
def t67490 : CertTree := (.advance 8 10 t106796)
theorem t67490_ok : checkTreeNode 11 72 9 [3,8,0,1,0,5,0,4,2,7] [] [] t67490 = true := by
  dsimp only [t67490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106796_ok]
  decide +kernel
def t67489 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67489_ok : checkTreeNode 11 72 9 [3,0,0,1,0,5,0,4,2,7] [8] [] t67489 = true := by
  decide +kernel
def t67488 : CertTree := (.conflictDup 5 7 7 9)
theorem t67488_ok : checkTreeNode 11 72 9 [3,0,0,1,0,6,4,8,2,5] [] [] t67488 = true := by
  decide +kernel
def t67487 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(2308,p 0x1084)] [])
theorem t67487_ok : checkTreeNode 11 72 9 [3,0,0,1,8,6,4,0,2,5] [] [] t67487 = true := by
  decide +kernel
def t67486 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394818a3122082),(2,p 0x1084)] [])
theorem t67486_ok : checkTreeNode 11 72 9 [3,0,8,1,0,6,4,0,2,5] [] [] t67486 = true := by
  decide +kernel
def t67485 : CertTree := (.branch false t106792 [(2,t106793),(4,t106794),(7,t106795)])
theorem t67485_ok : checkTreeNode 11 72 9 [3,8,0,1,0,6,4,0,2,5] [] [] t67485 = true := by
  dsimp only [t67485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106792_ok,t106793_ok,t106794_ok,t106795_ok]
  decide +kernel
def t67484 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t67484_ok : checkTreeNode 11 72 9 [3,0,0,1,0,6,4,0,2,5] [8] [] t67484 = true := by
  decide +kernel
def t67483 : CertTree := (.dual 4 [(1,p 0x44b14a41220c4),(1,p 0x6962948)] [])
theorem t67483_ok : checkTreeNode 11 72 9 [3,6,0,1,0,0,4,8,2,5] [] [] t67483 = true := by
  decide +kernel
def t67482 : CertTree := (.advance 0 2 t106791)
theorem t67482_ok : checkTreeNode 11 72 9 [3,6,0,1,0,8,4,0,2,5] [] [] t67482 = true := by
  dsimp only [t67482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106791_ok]
  decide +kernel
def t67481 : CertTree := (.conflictDup 0 2 3 5)
theorem t67481_ok : checkTreeNode 11 72 9 [3,6,0,1,8,0,4,0,2,5] [] [] t67481 = true := by
  decide +kernel
def t67480 : CertTree := (.conflictDup 0 2 2 4)
theorem t67480_ok : checkTreeNode 11 72 9 [3,6,8,1,0,0,4,0,2,5] [] [] t67480 = true := by
  decide +kernel
def t67479 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t67479_ok : checkTreeNode 11 72 9 [3,6,0,1,0,0,4,0,2,5] [8] [] t67479 = true := by
  decide +kernel
def t36083 : CertTree := (.branch false t67489 [(1,t67490),(2,t67491),(4,t67492),(6,t67493)])
theorem t36083_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,0,4,2,7] [] [] t36083 = true := by
  dsimp only [t36083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67489_ok,t67490_ok,t67491_ok,t67492_ok,t67493_ok]
  decide +kernel
def t36082 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t36082_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,7,4,2,0] [] [] t36082 = true := by
  decide +kernel
def t36081 : CertTree := (.dual 10004 [(78,p 0x15294914a41528e612728939069a2882),(310,p 0xa94a48a520a9273073945922082),(620,p 0x54a52452905493985922082),(310,p 0x54a52452905483985922082),(232,p 0x15294914a40739c48a1082),(698,p 0x2a529229480a1082),(1861,p 0x5294)] [])
theorem t36081_ok : checkTreeNode 11 72 8 [3,0,0,1,7,5,0,4,2,0] [] [] t36081 = true := by
  decide +kernel
def t36080 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t36080_ok : checkTreeNode 11 72 8 [3,0,7,1,0,5,0,4,2,0] [] [] t36080 = true := by
  decide +kernel
def t36079 : CertTree := (.dual 10000 [(339,p 0x15294914a41528e626494834618828c2),(847,p 0x15294914a41324e61a31482c418820c2),(170,p 0xa94a48a52039ce34629020c6)] [])
theorem t36079_ok : checkTreeNode 11 72 8 [3,7,0,1,0,5,0,4,2,0] [] [] t36079 = true := by
  decide +kernel
def t36078 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t36078_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,0,4,2,0] [7] [] t36078 = true := by
  decide +kernel
def t36077 : CertTree := (.branch false t67484 [(1,t67485),(2,t67486),(4,t67487),(7,t67488)])
theorem t36077_ok : checkTreeNode 11 72 8 [3,0,0,1,0,6,4,0,2,5] [] [] t36077 = true := by
  dsimp only [t36077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67484_ok,t67485_ok,t67486_ok,t67487_ok,t67488_ok]
  decide +kernel
def t36076 : CertTree := (.branch false t67479 [(2,t67480),(4,t67481),(5,t67482),(7,t67483)])
theorem t36076_ok : checkTreeNode 11 72 8 [3,6,0,1,0,0,4,0,2,5] [] [] t36076 = true := by
  dsimp only [t36076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67479_ok,t67480_ok,t67481_ok,t67482_ok,t67483_ok]
  decide +kernel
def t16626 : CertTree := (.branch false t36078 [(1,t36079),(2,t36080),(4,t36081),(6,t36082),(9,t36083)])
theorem t16626_ok : checkTreeNode 11 72 7 [3,0,0,1,0,5,0,4,2,0] [] [] t16626 = true := by
  dsimp only [t16626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36078_ok,t36079_ok,t36080_ok,t36081_ok,t36082_ok,t36083_ok]
  decide +kernel
def t16625 : CertTree := (.dual 10002 [(313,p 0x133462904922082),(625,p 0x1334629048a1082),(312,p 0x132c529048a1082),(2813,p 0xd2c529048a1082),(312,p 0x631848a1082)] [])
theorem t16625_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,4,6,2,5] [] [] t16625 = true := by
  decide +kernel
def t16624 : CertTree := (.advance 8 10 t36077)
theorem t16624_ok : checkTreeNode 11 72 7 [3,0,0,1,0,6,4,0,2,5] [] [] t16624 = true := by
  dsimp only [t16624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36077_ok]
  decide +kernel
def t16623 : CertTree := (.conflictDup 3 5 8 10)
theorem t16623_ok : checkTreeNode 11 72 7 [3,0,0,1,6,0,4,0,2,5] [] [] t16623 = true := by
  decide +kernel
def t16622 : CertTree := (.conflictDup 2 4 8 10)
theorem t16622_ok : checkTreeNode 11 72 7 [3,0,6,1,0,0,4,0,2,5] [] [] t16622 = true := by
  decide +kernel
def t16621 : CertTree := (.advance 8 10 t36076)
theorem t16621_ok : checkTreeNode 11 72 7 [3,6,0,1,0,0,4,0,2,5] [] [] t16621 = true := by
  dsimp only [t16621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36076_ok]
  decide +kernel
def t16620 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t16620_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,4,0,2,5] [6] [] t16620 = true := by
  decide +kernel
def t16619 : CertTree := (.conflictDup 0 2 8 10)
theorem t16619_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,4,0,2,6] [] [] t16619 = true := by
  decide +kernel
def t16618 : CertTree := (.conflictDup 0 2 7 9)
theorem t16618_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,4,6,2,0] [] [] t16618 = true := by
  decide +kernel
def t16617 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394834418820c2),(666,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t16617_ok : checkTreeNode 11 72 7 [3,5,0,1,0,6,4,0,2,0] [] [] t16617 = true := by
  decide +kernel
def t16616 : CertTree := (.dual 9997 [(357,p 0x1529492a520e549314498834518828c2),(714,p 0x1529492a520e44731439882c518828c2),(358,p 0x54a5244210),(714,p 0x5294)] [])
theorem t16616_ok : checkTreeNode 11 72 7 [3,5,0,1,6,0,4,0,2,0] [] [] t16616 = true := by
  decide +kernel
def t16615 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t16615_ok : checkTreeNode 11 72 7 [3,5,6,1,0,0,4,0,2,0] [] [] t16615 = true := by
  decide +kernel
def t16614 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t16614_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,4,0,2,0] [6] [] t16614 = true := by
  decide +kernel
def t5846 : CertTree := (.dual 4 [(1,p 0x4cd2c529048a1082),(1,p 0x3cd2c529048a1082),(2,p 0x318c)] [])
theorem t5846_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,0,4,2,5] [] [] t5846 = true := by
  decide +kernel
def t5845 : CertTree := (.dual 10004 [(78,p 0x2a5292294814a3954c929069a2882),(310,p 0x2a5292294814a3933c62905922082),(620,p 0x2a5292294814a3933462905922082),(310,p 0x2a5292294814a3913462905922082),(232,p 0x15294914a40d34629048a1082),(698,p 0x54a524529034b14a40a1082),(1861,p 0x5294)] [])
theorem t5845_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,5,4,2,0] [] [] t5845 = true := by
  decide +kernel
def t5844 : CertTree := (.advance 7 9 t16626)
theorem t5844_ok : checkTreeNode 11 72 6 [3,0,0,1,0,5,0,4,2,0] [] [] t5844 = true := by
  dsimp only [t5844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16626_ok]
  decide +kernel
def t5843 : CertTree := (.conflictDup 3 5 7 9)
theorem t5843_ok : checkTreeNode 11 72 6 [3,0,0,1,5,0,0,4,2,0] [] [] t5843 = true := by
  decide +kernel
def t5842 : CertTree := (.conflictDup 2 4 7 9)
theorem t5842_ok : checkTreeNode 11 72 6 [3,0,5,1,0,0,0,4,2,0] [] [] t5842 = true := by
  decide +kernel
def t5841 : CertTree := (.dual 10003 [(1429,p 0x2a529229482a99a31482c418820c2),(1428,p 0x54a5246962948),(1429,p 0x5294)] [])
theorem t5841_ok : checkTreeNode 11 72 6 [3,5,0,1,0,0,0,4,2,0] [] [] t5841 = true := by
  decide +kernel
def t5840 : CertTree := (.dual 30 [(1,p 0x54a52452905554472906962882),(2,p 0x54a52452905513c62905922082),(2,p 0x54a52452903cf34529038e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t5840_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,0,4,2,0] [5] [] t5840 = true := by
  decide +kernel
def t5839 : CertTree := (.branch false t16620 [(1,t16621),(2,t16622),(4,t16623),(5,t16624),(7,t16625)])
theorem t5839_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,4,0,2,5] [] [] t5839 = true := by
  dsimp only [t5839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16620_ok,t16621_ok,t16622_ok,t16623_ok,t16624_ok,t16625_ok]
  decide +kernel
def t5838 : CertTree := (.dual 10004 [(78,p 0x2a5292294814a3954c929069a2882),(310,p 0x2a5292294814a3933c62905922082),(620,p 0x2a5292294814a3933462905922082),(310,p 0x2a5292294814a3913462905922082),(232,p 0x15294914a40d34629048a1082),(698,p 0x54a524529034b14a40a1082),(1861,p 0x5294)] [])
theorem t5838_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,4,5,2,0] [] [] t5838 = true := by
  decide +kernel
def t5837 : CertTree := (.dual 8 [(1,p 0x2a529254a41c4a0c3c72906922082),(2,p 0xa5281084)] [])
theorem t5837_ok : checkTreeNode 11 72 6 [3,0,0,1,0,5,4,0,2,0] [] [] t5837 = true := by
  decide +kernel
def t5836 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c98e62873105962082),(666,p 0x2a529254a41c88e62873105922082),(1334,p 0xa5281084),(3333,p 0x5294)] [])
theorem t5836_ok : checkTreeNode 11 72 6 [3,0,0,1,5,0,4,0,2,0] [] [] t5836 = true := by
  decide +kernel
def t5835 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c99e39481ca3162882),(1153,p 0x2a529254941c89a314814a3122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t5835_ok : checkTreeNode 11 72 6 [3,0,5,1,0,0,4,0,2,0] [] [] t5835 = true := by
  decide +kernel
def t5834 : CertTree := (.branch false t16614 [(2,t16615),(4,t16616),(5,t16617),(7,t16618),(9,t16619)])
theorem t5834_ok : checkTreeNode 11 72 6 [3,5,0,1,0,0,4,0,2,0] [] [] t5834 = true := by
  dsimp only [t5834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16614_ok,t16615_ok,t16616_ok,t16617_ok,t16618_ok,t16619_ok]
  decide +kernel
def t5833 : CertTree := (.dual 30 [(1,p 0x54a524a9483954472906962882),(2,p 0x54a524a9483913c62905922082),(2,p 0x15294914840f34529038e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t5833_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,4,0,2,0] [5] [] t5833 = true := by
  decide +kernel
def t1626 : CertTree := (.dual 30 [(1,p 0x2aaaa88e520d2cb),(2,p 0x2aaa278c520b249),(2,p 0x2a79e68a52071c7),(1,p 0x79a294a145),(9,p 0x3)] [])
theorem t1626_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,0,0,2,3] [4] [] t1626 = true := by
  decide +kernel
def t1600 : CertTree := (.branch false t5840 [(1,t5841),(2,t5842),(4,t5843),(5,t5844),(6,t5845),(9,t5846)])
theorem t1600_ok : checkTreeNode 11 72 5 [3,0,0,1,0,0,0,4,2,0] [] [] t1600 = true := by
  dsimp only [t1600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5840_ok,t5841_ok,t5842_ok,t5843_ok,t5844_ok,t5845_ok,t5846_ok]
  decide +kernel
def t1599 : CertTree := (.branch false t5833 [(1,t5834),(2,t5835),(4,t5836),(5,t5837),(7,t5838),(9,t5839)])
theorem t1599_ok : checkTreeNode 11 72 5 [3,0,0,1,0,0,4,0,2,0] [] [] t1599 = true := by
  dsimp only [t1599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5833_ok,t5834_ok,t5835_ok,t5836_ok,t5837_ok,t5838_ok,t5839_ok]
  decide +kernel
end Pure11L72
