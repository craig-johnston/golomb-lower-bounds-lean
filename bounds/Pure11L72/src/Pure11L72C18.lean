import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203518 : CertTree := (.conflictDup 5 7 7 10)
theorem t203518_ok : checkTreeNode 11 72 13 [5,8,1,0,3,7,11,12,2,4] [] [] t203518 = true := by
  decide +kernel
def t203517 : CertTree := (.conflictDup 1 4 4 7)
theorem t203517_ok : checkTreeNode 11 72 13 [5,8,1,12,3,7,11,0,2,4] [] [] t203517 = true := by
  decide +kernel
def t203516 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203516_ok : checkTreeNode 11 72 13 [5,8,1,0,3,7,11,0,2,4] [12] [] t203516 = true := by
  decide +kernel
def t177513 : CertTree := (.conflictDup 0 2 7 9)
theorem t177513_ok : checkTreeNode 11 72 12 [5,8,1,0,3,7,0,11,2,4] [] [] t177513 = true := by
  decide +kernel
def t177512 : CertTree := (.branch false t203516 [(3,t203517),(7,t203518)])
theorem t177512_ok : checkTreeNode 11 72 12 [5,8,1,0,3,7,11,0,2,4] [] [] t177512 = true := by
  dsimp only [t177512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203516_ok,t203517_ok,t203518_ok]
  decide +kernel
def t177511 : CertTree := (.conflictDup 0 3 3 5)
theorem t177511_ok : checkTreeNode 11 72 12 [5,8,1,11,3,7,0,0,2,4] [] [] t177511 = true := by
  decide +kernel
def t177510 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t177510_ok : checkTreeNode 11 72 12 [5,8,1,0,3,7,0,0,2,4] [11] [] t177510 = true := by
  decide +kernel
def t177509 : CertTree := (.dual 7 [(1,p 0xd1883121882)] [])
theorem t177509_ok : checkTreeNode 11 72 12 [4,0,1,0,3,6,11,8,2,5] [] [] t177509 = true := by
  decide +kernel
def t177508 : CertTree := (.conflictDup 2 5 7 10)
theorem t177508_ok : checkTreeNode 11 72 12 [4,0,1,11,3,6,0,8,2,5] [] [] t177508 = true := by
  decide +kernel
def t177507 : CertTree := (.conflictDup 0 2 7 10)
theorem t177507_ok : checkTreeNode 11 72 12 [4,11,1,0,3,6,0,8,2,5] [] [] t177507 = true := by
  decide +kernel
def t177506 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t177506_ok : checkTreeNode 11 72 12 [4,0,1,0,3,6,0,8,2,5] [11] [] t177506 = true := by
  decide +kernel
def t143283 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t143283_ok : checkTreeNode 11 72 11 [5,0,1,0,3,8,10,7,2,4] [] [] t143283 = true := by
  decide +kernel
def t143282 : CertTree := (.conflictDup 3 5 7 10)
theorem t143282_ok : checkTreeNode 11 72 11 [5,0,1,10,3,8,0,7,2,4] [] [] t143282 = true := by
  decide +kernel
def t143281 : CertTree := (.conflictDup 1 3 4 6)
theorem t143281_ok : checkTreeNode 11 72 11 [5,10,1,0,3,8,0,7,2,4] [] [] t143281 = true := by
  decide +kernel
def t143280 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143280_ok : checkTreeNode 11 72 11 [5,0,1,0,3,8,0,7,2,4] [10] [] t143280 = true := by
  decide +kernel
def t143279 : CertTree := (.dual 4 [(1,p 0xf1cc5162906)] [])
theorem t143279_ok : checkTreeNode 11 72 11 [5,8,1,0,3,0,7,10,2,4] [] [] t143279 = true := by
  decide +kernel
def t143278 : CertTree := (.conflictDup 0 2 4 6)
theorem t143278_ok : checkTreeNode 11 72 11 [5,8,1,0,3,10,7,0,2,4] [] [] t143278 = true := by
  decide +kernel
def t143277 : CertTree := (.conflictDup 0 2 3 5)
theorem t143277_ok : checkTreeNode 11 72 11 [5,8,1,10,3,0,7,0,2,4] [] [] t143277 = true := by
  decide +kernel
def t143276 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143276_ok : checkTreeNode 11 72 11 [5,8,1,0,3,0,7,0,2,4] [10] [] t143276 = true := by
  decide +kernel
def t143275 : CertTree := (.branch false t177510 [(3,t177511),(6,t177512),(7,t177513)])
theorem t143275_ok : checkTreeNode 11 72 11 [5,8,1,0,3,7,0,0,2,4] [] [] t143275 = true := by
  dsimp only [t143275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177510_ok,t177511_ok,t177512_ok,t177513_ok]
  decide +kernel
def t143274 : CertTree := (.conflictDup 0 2 7 9)
theorem t143274_ok : checkTreeNode 11 72 11 [5,7,1,0,3,0,9,10,2,4] [] [] t143274 = true := by
  decide +kernel
def t143273 : CertTree := (.conflictDup 0 3 4 6)
theorem t143273_ok : checkTreeNode 11 72 11 [5,7,1,0,3,10,9,0,2,4] [] [] t143273 = true := by
  decide +kernel
def t143272 : CertTree := (.conflictDup 0 3 3 5)
theorem t143272_ok : checkTreeNode 11 72 11 [5,7,1,10,3,0,9,0,2,4] [] [] t143272 = true := by
  decide +kernel
def t143271 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143271_ok : checkTreeNode 11 72 11 [5,7,1,0,3,0,9,0,2,4] [10] [] t143271 = true := by
  decide +kernel
def t143270 : CertTree := (.conflictDup 0 2 7 9)
theorem t143270_ok : checkTreeNode 11 72 11 [4,8,1,0,3,0,6,10,2,5] [] [] t143270 = true := by
  decide +kernel
def t143269 : CertTree := (.conflictDup 0 3 4 6)
theorem t143269_ok : checkTreeNode 11 72 11 [4,8,1,0,3,10,6,0,2,5] [] [] t143269 = true := by
  decide +kernel
def t143268 : CertTree := (.conflictDup 0 3 3 5)
theorem t143268_ok : checkTreeNode 11 72 11 [4,8,1,10,3,0,6,0,2,5] [] [] t143268 = true := by
  decide +kernel
def t143267 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143267_ok : checkTreeNode 11 72 11 [4,8,1,0,3,0,6,0,2,5] [10] [] t143267 = true := by
  decide +kernel
def t143266 : CertTree := (.branch false t177506 [(1,t177507),(3,t177508),(6,t177509)])
theorem t143266_ok : checkTreeNode 11 72 11 [4,0,1,0,3,6,0,8,2,5] [] [] t143266 = true := by
  dsimp only [t143266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177506_ok,t177507_ok,t177508_ok,t177509_ok]
  decide +kernel
def t143265 : CertTree := (.conflictDup 4 7 7 10)
theorem t143265_ok : checkTreeNode 11 72 11 [4,0,1,0,3,6,8,10,2,5] [] [] t143265 = true := by
  decide +kernel
def t143264 : CertTree := (.conflictDup 2 5 5 7)
theorem t143264_ok : checkTreeNode 11 72 11 [4,0,1,10,3,6,8,0,2,5] [] [] t143264 = true := by
  decide +kernel
def t143263 : CertTree := (.conflictDup 0 2 5 7)
theorem t143263_ok : checkTreeNode 11 72 11 [4,10,1,0,3,6,8,0,2,5] [] [] t143263 = true := by
  decide +kernel
def t143262 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143262_ok : checkTreeNode 11 72 11 [4,0,1,0,3,6,8,0,2,5] [10] [] t143262 = true := by
  decide +kernel
def t103907 : CertTree := (.branch false t143280 [(1,t143281),(3,t143282),(6,t143283)])
theorem t103907_ok : checkTreeNode 11 72 10 [5,0,1,0,3,8,0,7,2,4] [] [] t103907 = true := by
  dsimp only [t103907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143280_ok,t143281_ok,t143282_ok,t143283_ok]
  decide +kernel
def t103906 : CertTree := (.conflictDup 5 7 7 10)
theorem t103906_ok : checkTreeNode 11 72 10 [5,0,1,0,3,8,7,9,2,4] [] [] t103906 = true := by
  decide +kernel
def t103905 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t103905_ok : checkTreeNode 11 72 10 [5,0,1,9,3,8,7,0,2,4] [] [] t103905 = true := by
  decide +kernel
def t103904 : CertTree := (.conflictDup 0 3 5 7)
theorem t103904_ok : checkTreeNode 11 72 10 [5,9,1,0,3,8,7,0,2,4] [] [] t103904 = true := by
  decide +kernel
def t103903 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103903_ok : checkTreeNode 11 72 10 [5,0,1,0,3,8,7,0,2,4] [9] [] t103903 = true := by
  decide +kernel
def t103902 : CertTree := (.branch false t143276 [(3,t143277),(5,t143278),(7,t143279)])
theorem t103902_ok : checkTreeNode 11 72 10 [5,8,1,0,3,0,7,0,2,4] [] [] t103902 = true := by
  dsimp only [t103902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143276_ok,t143277_ok,t143278_ok,t143279_ok]
  decide +kernel
def t103901 : CertTree := (.conflictDup 5 7 7 10)
theorem t103901_ok : checkTreeNode 11 72 10 [5,0,1,0,3,7,8,9,2,4] [] [] t103901 = true := by
  decide +kernel
def t103900 : CertTree := (.conflictDup 2 4 4 6)
theorem t103900_ok : checkTreeNode 11 72 10 [5,0,1,9,3,7,8,0,2,4] [] [] t103900 = true := by
  decide +kernel
def t103899 : CertTree := (.conflictDup 0 3 5 7)
theorem t103899_ok : checkTreeNode 11 72 10 [5,9,1,0,3,7,8,0,2,4] [] [] t103899 = true := by
  decide +kernel
def t103898 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103898_ok : checkTreeNode 11 72 10 [5,0,1,0,3,7,8,0,2,4] [9] [] t103898 = true := by
  decide +kernel
def t103897 : CertTree := (.advance 4 6 t143275)
theorem t103897_ok : checkTreeNode 11 72 10 [5,8,1,0,3,7,0,0,2,4] [] [] t103897 = true := by
  dsimp only [t103897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143275_ok]
  decide +kernel
def t103896 : CertTree := (.dual 4 [(1,p 0x44d18c5162906),(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t103896_ok : checkTreeNode 11 72 10 [5,7,1,0,3,0,0,9,2,4] [] [] t103896 = true := by
  decide +kernel
def t103895 : CertTree := (.branch false t143271 [(3,t143272),(5,t143273),(7,t143274)])
theorem t103895_ok : checkTreeNode 11 72 10 [5,7,1,0,3,0,9,0,2,4] [] [] t103895 = true := by
  dsimp only [t103895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143271_ok,t143272_ok,t143273_ok,t143274_ok]
  decide +kernel
def t103894 : CertTree := (.conflictDup 0 2 4 6)
theorem t103894_ok : checkTreeNode 11 72 10 [5,7,1,0,3,9,0,0,2,4] [] [] t103894 = true := by
  decide +kernel
def t103893 : CertTree := (.conflictDup 0 2 3 5)
theorem t103893_ok : checkTreeNode 11 72 10 [5,7,1,9,3,0,0,0,2,4] [] [] t103893 = true := by
  decide +kernel
def t103892 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t103892_ok : checkTreeNode 11 72 10 [5,7,1,0,3,0,0,0,2,4] [9] [] t103892 = true := by
  decide +kernel
def t103891 : CertTree := (.conflictDup 4 6 7 9)
theorem t103891_ok : checkTreeNode 11 72 10 [4,0,1,0,3,8,6,9,2,5] [] [] t103891 = true := by
  decide +kernel
def t103890 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t103890_ok : checkTreeNode 11 72 10 [4,0,1,9,3,8,6,0,2,5] [] [] t103890 = true := by
  decide +kernel
def t103889 : CertTree := (.conflictDup 0 3 5 7)
theorem t103889_ok : checkTreeNode 11 72 10 [4,9,1,0,3,8,6,0,2,5] [] [] t103889 = true := by
  decide +kernel
def t103888 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103888_ok : checkTreeNode 11 72 10 [4,0,1,0,3,8,6,0,2,5] [9] [] t103888 = true := by
  decide +kernel
def t103887 : CertTree := (.branch false t143267 [(3,t143268),(5,t143269),(7,t143270)])
theorem t103887_ok : checkTreeNode 11 72 10 [4,8,1,0,3,0,6,0,2,5] [] [] t103887 = true := by
  dsimp only [t103887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143267_ok,t143268_ok,t143269_ok,t143270_ok]
  decide +kernel
def t103886 : CertTree := (.advance 7 9 t143266)
theorem t103886_ok : checkTreeNode 11 72 10 [4,0,1,0,3,6,0,8,2,5] [] [] t103886 = true := by
  dsimp only [t103886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143266_ok]
  decide +kernel
def t103885 : CertTree := (.branch false t143262 [(1,t143263),(3,t143264),(7,t143265)])
theorem t103885_ok : checkTreeNode 11 72 10 [4,0,1,0,3,6,8,0,2,5] [] [] t103885 = true := by
  dsimp only [t103885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143262_ok,t143263_ok,t143264_ok,t143265_ok]
  decide +kernel
def t64870 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64870_ok : checkTreeNode 11 72 9 [5,0,1,0,3,0,8,7,2,4] [] [] t64870 = true := by
  decide +kernel
def t64869 : CertTree := (.advance 7 9 t103907)
theorem t64869_ok : checkTreeNode 11 72 9 [5,0,1,0,3,8,0,7,2,4] [] [] t64869 = true := by
  dsimp only [t64869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103907_ok]
  decide +kernel
def t64868 : CertTree := (.conflictDup 2 4 7 9)
theorem t64868_ok : checkTreeNode 11 72 9 [5,0,1,8,3,0,0,7,2,4] [] [] t64868 = true := by
  decide +kernel
def t64867 : CertTree := (.conflictDup 0 2 7 10)
theorem t64867_ok : checkTreeNode 11 72 9 [5,8,1,0,3,0,0,7,2,4] [] [] t64867 = true := by
  decide +kernel
def t64866 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t64866_ok : checkTreeNode 11 72 9 [5,0,1,0,3,0,0,7,2,4] [8] [] t64866 = true := by
  decide +kernel
def t64865 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64865_ok : checkTreeNode 11 72 9 [5,0,1,0,3,0,7,8,2,4] [] [] t64865 = true := by
  decide +kernel
def t64864 : CertTree := (.branch false t103903 [(1,t103904),(3,t103905),(7,t103906)])
theorem t64864_ok : checkTreeNode 11 72 9 [5,0,1,0,3,8,7,0,2,4] [] [] t64864 = true := by
  dsimp only [t64864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103903_ok,t103904_ok,t103905_ok,t103906_ok]
  decide +kernel
def t64863 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64863_ok : checkTreeNode 11 72 9 [5,0,1,8,3,0,7,0,2,4] [] [] t64863 = true := by
  decide +kernel
def t64862 : CertTree := (.advance 1 3 t103902)
theorem t64862_ok : checkTreeNode 11 72 9 [5,8,1,0,3,0,7,0,2,4] [] [] t64862 = true := by
  dsimp only [t64862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103902_ok]
  decide +kernel
def t64861 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64861_ok : checkTreeNode 11 72 9 [5,0,1,0,3,0,7,0,2,4] [8] [] t64861 = true := by
  decide +kernel
def t64860 : CertTree := (.conflictDup 4 6 7 9)
theorem t64860_ok : checkTreeNode 11 72 9 [5,0,1,0,3,7,0,8,2,4] [] [] t64860 = true := by
  decide +kernel
def t64859 : CertTree := (.branch false t103898 [(1,t103899),(3,t103900),(7,t103901)])
theorem t64859_ok : checkTreeNode 11 72 9 [5,0,1,0,3,7,8,0,2,4] [] [] t64859 = true := by
  dsimp only [t64859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103898_ok,t103899_ok,t103900_ok,t103901_ok]
  decide +kernel
def t64858 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t64858_ok : checkTreeNode 11 72 9 [5,0,1,8,3,7,0,0,2,4] [] [] t64858 = true := by
  decide +kernel
def t64857 : CertTree := (.advance 1 3 t103897)
theorem t64857_ok : checkTreeNode 11 72 9 [5,8,1,0,3,7,0,0,2,4] [] [] t64857 = true := by
  dsimp only [t64857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103897_ok]
  decide +kernel
def t64856 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64856_ok : checkTreeNode 11 72 9 [5,0,1,0,3,7,0,0,2,4] [8] [] t64856 = true := by
  decide +kernel
def t64855 : CertTree := (.branch false t103892 [(3,t103893),(5,t103894),(6,t103895),(7,t103896)])
theorem t64855_ok : checkTreeNode 11 72 9 [5,7,1,0,3,0,0,0,2,4] [] [] t64855 = true := by
  dsimp only [t64855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103892_ok,t103893_ok,t103894_ok,t103895_ok,t103896_ok]
  decide +kernel
def t64854 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64854_ok : checkTreeNode 11 72 9 [4,0,1,0,3,0,6,8,2,5] [] [] t64854 = true := by
  decide +kernel
def t64853 : CertTree := (.branch false t103888 [(1,t103889),(3,t103890),(7,t103891)])
theorem t64853_ok : checkTreeNode 11 72 9 [4,0,1,0,3,8,6,0,2,5] [] [] t64853 = true := by
  dsimp only [t64853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103888_ok,t103889_ok,t103890_ok,t103891_ok]
  decide +kernel
def t64852 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64852_ok : checkTreeNode 11 72 9 [4,0,1,8,3,0,6,0,2,5] [] [] t64852 = true := by
  decide +kernel
def t64851 : CertTree := (.advance 1 3 t103887)
theorem t64851_ok : checkTreeNode 11 72 9 [4,8,1,0,3,0,6,0,2,5] [] [] t64851 = true := by
  dsimp only [t64851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103887_ok]
  decide +kernel
def t64850 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64850_ok : checkTreeNode 11 72 9 [4,0,1,0,3,0,6,0,2,5] [8] [] t64850 = true := by
  decide +kernel
def t64849 : CertTree := (.advance 4 6 t103886)
theorem t64849_ok : checkTreeNode 11 72 9 [4,0,1,0,3,6,0,8,2,5] [] [] t64849 = true := by
  dsimp only [t64849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103886_ok]
  decide +kernel
def t64848 : CertTree := (.advance 4 6 t103885)
theorem t64848_ok : checkTreeNode 11 72 9 [4,0,1,0,3,6,8,0,2,5] [] [] t64848 = true := by
  dsimp only [t64848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103885_ok]
  decide +kernel
def t64847 : CertTree := (.conflictDup 2 4 4 6)
theorem t64847_ok : checkTreeNode 11 72 9 [4,0,1,8,3,6,0,0,2,5] [] [] t64847 = true := by
  decide +kernel
def t64846 : CertTree := (.conflictDup 1 3 4 6)
theorem t64846_ok : checkTreeNode 11 72 9 [4,8,1,0,3,6,0,0,2,5] [] [] t64846 = true := by
  decide +kernel
def t64845 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64845_ok : checkTreeNode 11 72 9 [4,0,1,0,3,6,0,0,2,5] [8] [] t64845 = true := by
  decide +kernel
def t33940 : CertTree := (.branch false t64866 [(1,t64867),(3,t64868),(5,t64869),(6,t64870)])
theorem t33940_ok : checkTreeNode 11 72 8 [5,0,1,0,3,0,0,7,2,4] [] [] t33940 = true := by
  dsimp only [t33940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64866_ok,t64867_ok,t64868_ok,t64869_ok,t64870_ok]
  decide +kernel
def t33939 : CertTree := (.branch false t64861 [(1,t64862),(3,t64863),(5,t64864),(7,t64865)])
theorem t33939_ok : checkTreeNode 11 72 8 [5,0,1,0,3,0,7,0,2,4] [] [] t33939 = true := by
  dsimp only [t33939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64861_ok,t64862_ok,t64863_ok,t64864_ok,t64865_ok]
  decide +kernel
def t33938 : CertTree := (.branch false t64856 [(1,t64857),(3,t64858),(6,t64859),(7,t64860)])
theorem t33938_ok : checkTreeNode 11 72 8 [5,0,1,0,3,7,0,0,2,4] [] [] t33938 = true := by
  dsimp only [t33938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64856_ok,t64857_ok,t64858_ok,t64859_ok,t64860_ok]
  decide +kernel
def t33937 : CertTree := (.dual 7 [(1,p 0x555447314318818c3162082)] [])
theorem t33937_ok : checkTreeNode 11 72 8 [5,0,1,7,3,0,0,0,2,4] [] [] t33937 = true := by
  decide +kernel
def t33936 : CertTree := (.advance 1 3 t64855)
theorem t33936_ok : checkTreeNode 11 72 8 [5,7,1,0,3,0,0,0,2,4] [] [] t33936 = true := by
  dsimp only [t33936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64855_ok]
  decide +kernel
def t33935 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33935_ok : checkTreeNode 11 72 8 [5,0,1,0,3,0,0,0,2,4] [7] [] t33935 = true := by
  decide +kernel
def t33934 : CertTree := (.branch false t64850 [(1,t64851),(3,t64852),(5,t64853),(7,t64854)])
theorem t33934_ok : checkTreeNode 11 72 8 [4,0,1,0,3,0,6,0,2,5] [] [] t33934 = true := by
  dsimp only [t33934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64850_ok,t64851_ok,t64852_ok,t64853_ok,t64854_ok]
  decide +kernel
def t33933 : CertTree := (.branch false t64845 [(1,t64846),(3,t64847),(6,t64848),(7,t64849)])
theorem t33933_ok : checkTreeNode 11 72 8 [4,0,1,0,3,6,0,0,2,5] [] [] t33933 = true := by
  dsimp only [t33933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64845_ok,t64846_ok,t64847_ok,t64848_ok,t64849_ok]
  decide +kernel
def t33932 : CertTree := (.dual 9 [(1,p 0x98e628b1483121882),(1,p 0x78c628b14830e1882)] [])
theorem t33932_ok : checkTreeNode 11 72 8 [4,0,1,0,3,0,5,7,2,6] [] [] t33932 = true := by
  decide +kernel
def t33931 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082),(2,p 0x1884)] [])
theorem t33931_ok : checkTreeNode 11 72 8 [4,0,1,0,3,7,5,0,2,6] [] [] t33931 = true := by
  decide +kernel
def t33930 : CertTree := (.conflictDup 2 4 8 10)
theorem t33930_ok : checkTreeNode 11 72 8 [4,0,1,7,3,0,5,0,2,6] [] [] t33930 = true := by
  decide +kernel
def t33929 : CertTree := (.conflictDup 1 3 8 10)
theorem t33929_ok : checkTreeNode 11 72 8 [4,7,1,0,3,0,5,0,2,6] [] [] t33929 = true := by
  decide +kernel
def t33928 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33928_ok : checkTreeNode 11 72 8 [4,0,1,0,3,0,5,0,2,6] [7] [] t33928 = true := by
  decide +kernel
def t33807 : CertTree := (.conflictDup 4 6 7 9)
theorem t33807_ok : checkTreeNode 11 72 8 [5,0,1,0,6,3,0,2,7,4] [] [] t33807 = true := by
  decide +kernel
def t33806 : CertTree := (.conflictDup 4 6 6 8)
theorem t33806_ok : checkTreeNode 11 72 8 [5,0,1,0,6,3,7,2,0,4] [] [] t33806 = true := by
  decide +kernel
def t33805 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33805_ok : checkTreeNode 11 72 8 [5,0,1,7,6,3,0,2,0,4] [] [] t33805 = true := by
  decide +kernel
def t33804 : CertTree := (.dual 11 [(1,p 0x54a4a0a94730939468c41862082902),(2,p 0x4a52)] [])
theorem t33804_ok : checkTreeNode 11 72 8 [5,7,1,0,6,3,0,2,0,4] [] [] t33804 = true := by
  decide +kernel
def t33803 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33803_ok : checkTreeNode 11 72 8 [5,0,1,0,6,3,0,2,0,4] [7] [] t33803 = true := by
  decide +kernel
def t33802 : CertTree := (.conflictDup 4 6 7 9)
theorem t33802_ok : checkTreeNode 11 72 8 [4,0,1,0,6,3,0,2,7,5] [] [] t33802 = true := by
  decide +kernel
def t33801 : CertTree := (.conflictDup 4 6 6 8)
theorem t33801_ok : checkTreeNode 11 72 8 [4,0,1,0,6,3,7,2,0,5] [] [] t33801 = true := by
  decide +kernel
def t33800 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33800_ok : checkTreeNode 11 72 8 [4,0,1,7,6,3,0,2,0,5] [] [] t33800 = true := by
  decide +kernel
def t33799 : CertTree := (.dual 11 [(1,p 0x54a4a0a94730939468c41862082902),(2,p 0x4a52)] [])
theorem t33799_ok : checkTreeNode 11 72 8 [4,7,1,0,6,3,0,2,0,5] [] [] t33799 = true := by
  decide +kernel
def t33798 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33798_ok : checkTreeNode 11 72 8 [4,0,1,0,6,3,0,2,0,5] [7] [] t33798 = true := by
  decide +kernel
def t15013 : CertTree := (.branch false t33935 [(1,t33936),(3,t33937),(5,t33938),(6,t33939),(7,t33940)])
theorem t15013_ok : checkTreeNode 11 72 7 [5,0,1,0,3,0,0,0,2,4] [] [] t15013 = true := by
  dsimp only [t15013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33935_ok,t33936_ok,t33937_ok,t33938_ok,t33939_ok,t33940_ok]
  decide +kernel
def t15012 : CertTree := (.dual 4 [(1,p 0x2678c628b14830e1882),(1,p 0x318c)] [])
theorem t15012_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,0,6,2,5] [] [] t15012 = true := by
  decide +kernel
def t15011 : CertTree := (.advance 8 10 t33934)
theorem t15011_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,6,0,2,5] [] [] t15011 = true := by
  dsimp only [t15011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33934_ok]
  decide +kernel
def t15010 : CertTree := (.advance 8 10 t33933)
theorem t15010_ok : checkTreeNode 11 72 7 [4,0,1,0,3,6,0,0,2,5] [] [] t15010 = true := by
  dsimp only [t15010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33933_ok]
  decide +kernel
def t15009 : CertTree := (.conflictDup 2 4 8 10)
theorem t15009_ok : checkTreeNode 11 72 7 [4,0,1,6,3,0,0,0,2,5] [] [] t15009 = true := by
  decide +kernel
def t15008 : CertTree := (.conflictDup 1 3 8 10)
theorem t15008_ok : checkTreeNode 11 72 7 [4,6,1,0,3,0,0,0,2,5] [] [] t15008 = true := by
  decide +kernel
def t15007 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t15007_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,0,0,2,5] [6] [] t15007 = true := by
  decide +kernel
def t15006 : CertTree := (.branch false t33928 [(1,t33929),(3,t33930),(5,t33931),(7,t33932)])
theorem t15006_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,5,0,2,6] [] [] t15006 = true := by
  dsimp only [t15006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33928_ok,t33929_ok,t33930_ok,t33931_ok,t33932_ok]
  decide +kernel
def t15005 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t15005_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,5,6,2,0] [] [] t15005 = true := by
  decide +kernel
def t15004 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t15004_ok : checkTreeNode 11 72 7 [4,0,1,0,3,6,5,0,2,0] [] [] t15004 = true := by
  decide +kernel
def t15003 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398818c3162882),(2,p 0xa94a495290722398a18c4122082),(2,p 0x15294914840f18c50e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t15003_ok : checkTreeNode 11 72 7 [4,0,1,6,3,0,5,0,2,0] [] [] t15003 = true := by
  decide +kernel
def t15002 : CertTree := (.dual 5 [(1,p 0xa94a49525071e398a2c520c2104),(1,p 0x54a524318c)] [])
theorem t15002_ok : checkTreeNode 11 72 7 [4,6,1,0,3,0,5,0,2,0] [] [] t15002 = true := by
  decide +kernel
def t15001 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t15001_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,5,0,2,0] [6] [] t15001 = true := by
  decide +kernel
def t15000 : CertTree := (.conflictDup 4 6 8 10)
theorem t15000_ok : checkTreeNode 11 72 7 [4,0,1,0,3,5,0,0,2,6] [] [] t15000 = true := by
  decide +kernel
def t14999 : CertTree := (.conflictDup 4 6 7 9)
theorem t14999_ok : checkTreeNode 11 72 7 [4,0,1,0,3,5,0,6,2,0] [] [] t14999 = true := by
  decide +kernel
def t14998 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14998_ok : checkTreeNode 11 72 7 [4,0,1,0,3,5,6,0,2,0] [] [] t14998 = true := by
  decide +kernel
def t14997 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t14997_ok : checkTreeNode 11 72 7 [4,0,1,6,3,5,0,0,2,0] [] [] t14997 = true := by
  decide +kernel
def t14996 : CertTree := (.dual 20 [(2,p 0x1529492a98e730739458a41852082102),(2,p 0xa94a4933c73982108),(3,p 0x2a52924c739c2108),(1,p 0xa94a48739c2108),(2,p 0xa52839ce)] [])
theorem t14996_ok : checkTreeNode 11 72 7 [4,6,1,0,3,5,0,0,2,0] [] [] t14996 = true := by
  decide +kernel
def t14995 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t14995_ok : checkTreeNode 11 72 7 [4,0,1,0,3,5,0,0,2,0] [6] [] t14995 = true := by
  decide +kernel
def t14887 : CertTree := (.dual 11 [(1,p 0x2a51cc44d1883162082),(1,p 0x39ce34910830e1882)] [])
theorem t14887_ok : checkTreeNode 11 72 7 [5,0,1,0,0,3,0,2,6,4] [] [] t14887 = true := by
  decide +kernel
def t14886 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14886_ok : checkTreeNode 11 72 7 [5,0,1,0,0,3,6,2,0,4] [] [] t14886 = true := by
  decide +kernel
def t14885 : CertTree := (.branch false t33803 [(1,t33804),(3,t33805),(6,t33806),(8,t33807)])
theorem t14885_ok : checkTreeNode 11 72 7 [5,0,1,0,6,3,0,2,0,4] [] [] t14885 = true := by
  dsimp only [t14885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33803_ok,t33804_ok,t33805_ok,t33806_ok,t33807_ok]
  decide +kernel
def t14884 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t14884_ok : checkTreeNode 11 72 7 [5,0,1,6,0,3,0,2,0,4] [] [] t14884 = true := by
  decide +kernel
def t14883 : CertTree := (.dual 16 [(1,p 0xa94941528e62268c41862083102),(2,p 0x2a52504473986922106)] [])
theorem t14883_ok : checkTreeNode 11 72 7 [5,6,1,0,0,3,0,2,0,4] [] [] t14883 = true := by
  decide +kernel
def t14882 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t14882_ok : checkTreeNode 11 72 7 [5,0,1,0,0,3,0,2,0,4] [6] [] t14882 = true := by
  decide +kernel
def t14881 : CertTree := (.dual 11 [(1,p 0x2a51cc44d1883162082),(1,p 0x39ce34910830e1882)] [])
theorem t14881_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,0,2,6,5] [] [] t14881 = true := by
  decide +kernel
def t14880 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14880_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,6,2,0,5] [] [] t14880 = true := by
  decide +kernel
def t14879 : CertTree := (.branch false t33798 [(1,t33799),(3,t33800),(6,t33801),(8,t33802)])
theorem t14879_ok : checkTreeNode 11 72 7 [4,0,1,0,6,3,0,2,0,5] [] [] t14879 = true := by
  dsimp only [t14879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33798_ok,t33799_ok,t33800_ok,t33801_ok,t33802_ok]
  decide +kernel
def t14878 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t14878_ok : checkTreeNode 11 72 7 [4,0,1,6,0,3,0,2,0,5] [] [] t14878 = true := by
  decide +kernel
def t14877 : CertTree := (.dual 16 [(1,p 0xa94941528e62268c41862083102),(2,p 0x2a52504473986922106)] [])
theorem t14877_ok : checkTreeNode 11 72 7 [4,6,1,0,0,3,0,2,0,5] [] [] t14877 = true := by
  decide +kernel
def t14876 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t14876_ok : checkTreeNode 11 72 7 [4,0,1,0,0,3,0,2,0,5] [6] [] t14876 = true := by
  decide +kernel
def t5103 : CertTree := (.dual 10000 [(392,p 0x55528c51a31062c9),(196,p 0x55320c51a31062c9),(1177,p 0x4cd18c51629061c7),(588,p 0x1a318a1c3)] [])
theorem t5103_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,0,5,2,4] [] [] t5103 = true := by
  decide +kernel
def t5102 : CertTree := (.dual 9999 [(294,p 0xa94839528c51e390634b),(294,p 0xa94839520c51e31062cb),(588,p 0xa94838f1cc5162906247),(1030,p 0x1c3),(4265,p 0x3)] [])
theorem t5102_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,5,0,2,4] [] [] t5102 = true := by
  decide +kernel
def t5101 : CertTree := (.dual 10002 [(562,p 0xaaa51cc28e51e390634b),(337,p 0xa9e39cc1ce51a31062c7),(1123,p 0x2639ce1c3),(338,p 0x1c3),(4719,p 0x3)] [])
theorem t5101_ok : checkTreeNode 11 72 6 [0,0,1,0,3,5,0,0,2,4] [] [] t5101 = true := by
  decide +kernel
def t5100 : CertTree := (.conflictDup 2 4 8 10)
theorem t5100_ok : checkTreeNode 11 72 6 [0,0,1,5,3,0,0,0,2,4] [] [] t5100 = true := by
  decide +kernel
def t5099 : CertTree := (.conflictDup 1 3 8 10)
theorem t5099_ok : checkTreeNode 11 72 6 [0,5,1,0,3,0,0,0,2,4] [] [] t5099 = true := by
  decide +kernel
def t5098 : CertTree := (.advance 8 10 t15013)
theorem t5098_ok : checkTreeNode 11 72 6 [5,0,1,0,3,0,0,0,2,4] [] [] t5098 = true := by
  dsimp only [t5098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15013_ok]
  decide +kernel
def t5097 : CertTree := (.dual 30 [(1,p 0x1555520c51e31062cb),(2,p 0x155511cc51a2906249),(2,p 0x54f3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t5097_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,0,0,2,4] [5] [] t5097 = true := by
  decide +kernel
def t5096 : CertTree := (.branch false t15007 [(1,t15008),(3,t15009),(5,t15010),(6,t15011),(7,t15012)])
theorem t5096_ok : checkTreeNode 11 72 6 [4,0,1,0,3,0,0,0,2,5] [] [] t5096 = true := by
  dsimp only [t5096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15007_ok,t15008_ok,t15009_ok,t15010_ok,t15011_ok,t15012_ok]
  decide +kernel
def t5095 : CertTree := (.dual 8 [(2,p 0x2a529229482678c628b14830e1882),(1,p 0x54a524318c)] [])
theorem t5095_ok : checkTreeNode 11 72 6 [4,0,1,0,3,0,0,5,2,0] [] [] t5095 = true := by
  decide +kernel
def t5094 : CertTree := (.branch false t15001 [(1,t15002),(3,t15003),(5,t15004),(7,t15005),(9,t15006)])
theorem t5094_ok : checkTreeNode 11 72 6 [4,0,1,0,3,0,5,0,2,0] [] [] t5094 = true := by
  dsimp only [t5094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15001_ok,t15002_ok,t15003_ok,t15004_ok,t15005_ok,t15006_ok]
  decide +kernel
def t5093 : CertTree := (.branch false t14995 [(1,t14996),(3,t14997),(6,t14998),(7,t14999),(9,t15000)])
theorem t5093_ok : checkTreeNode 11 72 6 [4,0,1,0,3,5,0,0,2,0] [] [] t5093 = true := by
  dsimp only [t5093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14995_ok,t14996_ok,t14997_ok,t14998_ok,t14999_ok,t15000_ok]
  decide +kernel
def t5092 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398818c3162882),(2,p 0x1529492aaa2398a18c4122082),(2,p 0xa94a4953cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t5092_ok : checkTreeNode 11 72 6 [4,0,1,5,3,0,0,0,2,0] [] [] t5092 = true := by
  decide +kernel
def t5091 : CertTree := (.dual 10002 [(476,p 0x2a52925533c731458a41852082902),(953,p 0x1529492a99e398a2c520c2104),(1428,p 0x2a52924cf3463142108),(1429,p 0x1529491e318c)] [])
theorem t5091_ok : checkTreeNode 11 72 6 [4,5,1,0,3,0,0,0,2,0] [] [] t5091 = true := by
  decide +kernel
def t5090 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t5090_ok : checkTreeNode 11 72 6 [4,0,1,0,3,0,0,0,2,0] [5] [] t5090 = true := by
  decide +kernel
def t5033 : CertTree := (.dual 10000 [(833,p 0x54a39889a3106249),(834,p 0x3c739869221061c7),(833,p 0x69221061c3)] [])
theorem t5033_ok : checkTreeNode 11 72 6 [0,0,1,0,0,3,0,2,5,4] [] [] t5033 = true := by
  decide +kernel
def t5032 : CertTree := (.dual 30 [(1,p 0x15292814938a49889e31062cb),(2,p 0xa94940a49c79a2906249),(2,p 0x1529281a29081c7),(1,p 0x2929162108145),(9,p 0x3)] [])
theorem t5032_ok : checkTreeNode 11 72 6 [0,0,1,0,0,3,5,2,0,4] [] [] t5032 = true := by
  decide +kernel
def t5031 : CertTree := (.dual 20 [(2,p 0x1529282a51cc20e51a3106349),(1,p 0x2a4a501c3),(1,p 0x4a521c3)] [])
theorem t5031_ok : checkTreeNode 11 72 6 [0,0,1,0,5,3,0,2,0,4] [] [] t5031 = true := by
  decide +kernel
def t5030 : CertTree := (.dual 9999 [(833,p 0x1529282a49cc3c629031462c9),(417,p 0x1529282641cc3462903146249),(208,p 0x1529282239cc3452902946249),(209,p 0xa4a439ce1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t5030_ok : checkTreeNode 11 72 6 [0,0,1,5,0,3,0,2,0,4] [] [] t5030 = true := by
  decide +kernel
def t5029 : CertTree := (.dual 10004 [(758,p 0x1529282a51cc44d18830c4109),(606,p 0x1529282241cc3491083084107),(303,p 0x1529281a4884187),(303,p 0x25290c5283),(3939,p 0x3)] [])
theorem t5029_ok : checkTreeNode 11 72 6 [0,5,1,0,0,3,0,2,0,4] [] [] t5029 = true := by
  decide +kernel
def t5028 : CertTree := (.branch false t14882 [(1,t14883),(3,t14884),(4,t14885),(6,t14886),(8,t14887)])
theorem t5028_ok : checkTreeNode 11 72 6 [5,0,1,0,0,3,0,2,0,4] [] [] t5028 = true := by
  dsimp only [t5028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14882_ok,t14883_ok,t14884_ok,t14885_ok,t14886_ok,t14887_ok]
  decide +kernel
def t5027 : CertTree := (.dual 30 [(1,p 0x2a525054a39889e31062cb),(2,p 0x2a525054839879a2906249),(2,p 0xa94940f1ce61a29081c7),(1,p 0x52521ce7162108145),(9,p 0x3)] [])
theorem t5027_ok : checkTreeNode 11 72 6 [0,0,1,0,0,3,0,2,0,4] [5] [] t5027 = true := by
  decide +kernel
def t5026 : CertTree := (.branch false t14876 [(1,t14877),(3,t14878),(4,t14879),(6,t14880),(8,t14881)])
theorem t5026_ok : checkTreeNode 11 72 6 [4,0,1,0,0,3,0,2,0,5] [] [] t5026 = true := by
  dsimp only [t5026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14876_ok,t14877_ok,t14878_ok,t14879_ok,t14880_ok,t14881_ok]
  decide +kernel
def t5025 : CertTree := (.dual 20 [(2,p 0x2a529229482a49cc44d1883122082),(1,p 0xa94a48a52041ce34910830e1882),(1,p 0x54a524529034910830e1882)] [])
theorem t5025_ok : checkTreeNode 11 72 6 [4,0,1,0,0,3,0,2,5,0] [] [] t5025 = true := by
  decide +kernel
def t5024 : CertTree := (.dual 30 [(1,p 0x2aa94940a49c524c44f1883162882),(2,p 0x1554a4a0524e3cd1483122082),(2,p 0x2aa94940d14840e1882),(1,p 0xa94948b10840a1082),(9,p 0x5294)] [])
theorem t5024_ok : checkTreeNode 11 72 6 [4,0,1,0,0,3,5,2,0,0] [] [] t5024 = true := by
  decide +kernel
def t5023 : CertTree := (.dual 11 [(1,p 0x2aa94941528e612728d18831a2882),(1,p 0x154c94a01884)] [])
theorem t5023_ok : checkTreeNode 11 72 6 [4,0,1,0,5,3,0,2,0,0] [] [] t5023 = true := by
  decide +kernel
def t5022 : CertTree := (.dual 10002 [(833,p 0x2aa94941524e61a314818a3122082),(834,p 0x2aa94941320e61a314814a3122082)] [])
theorem t5022_ok : checkTreeNode 11 72 6 [4,0,1,5,0,3,0,2,0,0] [] [] t5022 = true := by
  decide +kernel
def t5021 : CertTree := (.dual 10001 [(91,p 0x2aa94941324e62268c41852082902),(1454,p 0x2aa94941120e61a58841842082102),(819,p 0xaaa52504483986922106),(181,p 0xaa64a501ce71a2108),(2728,p 0xa528294a)] [])
theorem t5021_ok : checkTreeNode 11 72 6 [4,5,1,0,0,3,0,2,0,0] [] [] t5021 = true := by
  decide +kernel
def t5020 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f1883162882),(2,p 0x55529282a41cc3cd1483122082),(2,p 0x1554a4a078e730d14840e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t5020_ok : checkTreeNode 11 72 6 [4,0,1,0,0,3,0,2,0,0] [5] [] t5020 = true := by
  decide +kernel
def t1335 : CertTree := (.branch false t5097 [(0,t5098),(1,t5099),(3,t5100),(5,t5101),(6,t5102),(7,t5103)])
theorem t1335_ok : checkTreeNode 11 72 5 [0,0,1,0,3,0,0,0,2,4] [] [] t1335 = true := by
  dsimp only [t1335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5097_ok,t5098_ok,t5099_ok,t5100_ok,t5101_ok,t5102_ok,t5103_ok]
  decide +kernel
def t1334 : CertTree := (.dual 10000 [(652,p 0x54a524529055524c51a31062cb),(435,p 0x54a52452904cf18c51629061c7),(326,p 0x54a524529044d18c51629061c7),(109,p 0x54a52452903cd18c51629061c7),(326,p 0xa94a48a52079a318a1c7),(3152,p 0x14a503)] [])
theorem t1334_ok : checkTreeNode 11 72 5 [0,0,1,0,3,0,0,4,2,0] [] [] t1334 = true := by
  decide +kernel
def t1333 : CertTree := (.dual 10003 [(417,p 0x54a524a94839524c51e390634b),(277,p 0x54a524a9483911cc5162906247),(417,p 0x54a524a92838f1cc5162906247),(278,p 0x54a524a92838f1cc51629061c7),(833,p 0x2a52921c3),(3056,p 0x14a503)] [])
theorem t1333_ok : checkTreeNode 11 72 5 [0,0,1,0,3,0,4,0,2,0] [] [] t1333 = true := by
  decide +kernel
def t1332 : CertTree := (.dual 10000 [(714,p 0x54a524aaa51cc28e51e390634d),(715,p 0x54a5244a101c7),(3571,p 0x14a503)] [])
theorem t1332_ok : checkTreeNode 11 72 5 [0,0,1,0,3,4,0,0,2,0] [] [] t1332 = true := by
  decide +kernel
def t1331 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628731031862cb),(2,p 0x2a52925554473143188249),(2,p 0x1529492a79e318a1c7),(1,p 0x1529491e318c145),(9,p 0x14a503)] [])
theorem t1331_ok : checkTreeNode 11 72 5 [0,0,1,4,3,0,0,0,2,0] [] [] t1331 = true := by
  decide +kernel
def t1330 : CertTree := (.dual 10001 [(667,p 0x54a524aaa890628d14830a410b),(666,p 0x54a524aa678e628b14830a4107),(1334,p 0x54a52489e68c6287),(666,p 0x14a503)] [])
theorem t1330_ok : checkTreeNode 11 72 5 [0,4,1,0,3,0,0,0,2,0] [] [] t1330 = true := by
  decide +kernel
def t1329 : CertTree := (.branch false t5090 [(1,t5091),(3,t5092),(5,t5093),(6,t5094),(7,t5095),(9,t5096)])
theorem t1329_ok : checkTreeNode 11 72 5 [4,0,1,0,3,0,0,0,2,0] [] [] t1329 = true := by
  dsimp only [t1329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5090_ok,t5091_ok,t5092_ok,t5093_ok,t5094_ok,t5095_ok,t5096_ok]
  decide +kernel
def t1328 : CertTree := (.dual 30 [(1,p 0xa94a49555520c51e31062cb),(2,p 0xa94a4955511cc51a2906249),(2,p 0x2a529254f3c631429081c7),(1,p 0x2a52923c63182108145),(9,p 0x14a503)] [])
theorem t1328_ok : checkTreeNode 11 72 5 [0,0,1,0,3,0,0,0,2,0] [4] [] t1328 = true := by
  decide +kernel
def t1311 : CertTree := (.branch false t5027 [(0,t5028),(1,t5029),(3,t5030),(4,t5031),(6,t5032),(8,t5033)])
theorem t1311_ok : checkTreeNode 11 72 5 [0,0,1,0,0,3,0,2,0,4] [] [] t1311 = true := by
  dsimp only [t1311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5027_ok,t5028_ok,t5029_ok,t5030_ok,t5031_ok,t5032_ok,t5033_ok]
  decide +kernel
def t1310 : CertTree := (.dual 10001 [(667,p 0x54a524529054a39899a3106249),(222,p 0x54a52452904c939869a3106249),(111,p 0x54a524529044839869a3106249),(222,p 0x54a524529044839869221061c7),(778,p 0xa94a48a52069221061c7),(2667,p 0x14a503)] [])
theorem t1310_ok : checkTreeNode 11 72 5 [0,0,1,0,0,3,0,2,4,0] [] [] t1310 = true := by
  decide +kernel
def t1309 : CertTree := (.dual 30 [(1,p 0x555292814938a49889e31062cb),(2,p 0x2aa94940a49c79a2906249),(2,p 0x55529281a29081c7),(1,p 0x152929162108145),(9,p 0x14a503)] [])
theorem t1309_ok : checkTreeNode 11 72 5 [0,0,1,0,0,3,4,2,0,0] [] [] t1309 = true := by
  decide +kernel
def t1308 : CertTree := (.dual 10000 [(714,p 0x55529282a51cc28e51e390634d),(715,p 0xaaa4a501c7),(3571,p 0x14a503)] [])
theorem t1308_ok : checkTreeNode 11 72 5 [0,0,1,0,4,3,0,2,0,0] [] [] t1308 = true := by
  decide +kernel
def t1307 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44729031462cb),(2,p 0x55529282a41cc3c62902946249),(2,p 0x2aa94940f1ce61a29481c7),(1,p 0xa94948739c294a145),(9,p 0x14a503)] [])
theorem t1307_ok : checkTreeNode 11 72 5 [0,0,1,4,0,3,0,2,0,0] [] [] t1307 = true := by
  decide +kernel
def t1306 : CertTree := (.dual 16 [(1,p 0x55529282649cc3cd18830c4109),(1,p 0x55529282241cc3c91083084107),(1,p 0x55529281e39cc3491083084107),(1,p 0xa94948f1ce60c5287),(3,p 0x14a503),(2,p 0x5294)] [])
theorem t1306_ok : checkTreeNode 11 72 5 [0,4,1,0,0,3,0,2,0,0] [] [] t1306 = true := by
  decide +kernel
def t1305 : CertTree := (.branch false t5020 [(1,t5021),(3,t5022),(4,t5023),(6,t5024),(8,t5025),(9,t5026)])
theorem t1305_ok : checkTreeNode 11 72 5 [4,0,1,0,0,3,0,2,0,0] [] [] t1305 = true := by
  dsimp only [t1305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5020_ok,t5021_ok,t5022_ok,t5023_ok,t5024_ok,t5025_ok,t5026_ok]
  decide +kernel
def t1304 : CertTree := (.dual 30 [(1,p 0xaaa525054a39889e31062cb),(2,p 0xaaa525054839879a2906249),(2,p 0x2aa94940f1ce61a29081c7),(1,p 0x2a52521ce7162108145),(9,p 0x14a503)] [])
theorem t1304_ok : checkTreeNode 11 72 5 [0,0,1,0,0,3,0,2,0,0] [4] [] t1304 = true := by
  decide +kernel
def t243 : CertTree := (.branch false t1328 [(0,t1329),(1,t1330),(3,t1331),(5,t1332),(6,t1333),(7,t1334),(9,t1335)])
theorem t243_ok : checkTreeNode 11 72 4 [0,0,1,0,3,0,0,0,2,0] [] [] t243 = true := by
  dsimp only [t243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1328_ok,t1329_ok,t1330_ok,t1331_ok,t1332_ok,t1333_ok,t1334_ok,t1335_ok]
  decide +kernel
def t242 : CertTree := (.dual 10003 [(53,p 0xa94a4955533c7290394634d),(263,p 0xa94a4955513c62903146249),(947,p 0xa94a4955513c62902946249),(53,p 0xa94a4954d13c62902946249),(263,p 0xa94a4953cf3462902946249),(158,p 0x54a52479a294a145),(316,p 0x294a0c6303),(2947,p 0x14a503)] [])
theorem t242_ok : checkTreeNode 11 72 4 [0,0,1,3,0,0,0,0,2,0] [] [] t242 = true := by
  decide +kernel
def t241 : CertTree := (.dual 10000 [(294,p 0xa94a49554f3cb14830a4109),(1471,p 0xa94a49544f3cb1083084107),(588,p 0xa94a4953cf3491083084107),(294,p 0x1529492679a5884207),(882,p 0x1529491e68a5285)] [])
theorem t241_ok : checkTreeNode 11 72 4 [0,3,1,0,0,0,0,0,2,0] [] [] t241 = true := by
  decide +kernel
def t239 : CertTree := (.dual 30 [(1,p 0x1529492aaaa89e31062cb),(2,p 0x1529492aaa279a2906249),(2,p 0x54a524a9e79a29081c7),(1,p 0x1529491e6962108145),(9,p 0x14a503)] [])
theorem t239_ok : checkTreeNode 11 72 4 [0,0,1,0,0,0,0,0,2,0] [3] [] t239 = true := by
  decide +kernel
def t237 : CertTree := (.dual 10002 [(417,p 0xa94a48a520aa669a3106249),(625,p 0xa94a48a520aa269629061c7),(833,p 0xa94a48a52099a69629061c7),(417,p 0xa94a48a52089a69221061c7),(833,p 0xa52868a5283),(1250,p 0x294a0c6303)] [])
theorem t237_ok : checkTreeNode 11 72 4 [0,0,1,0,0,0,0,2,3,0] [] [] t237 = true := by
  decide +kernel
def t236 : CertTree := (.dual 10003 [(196,p 0xaaa525029272a99a2906249),(1177,p 0xaaa525029272279a2906249),(196,p 0xaaa525029272279221061c7),(3529,p 0x14a503)] [])
theorem t236_ok : checkTreeNode 11 72 4 [0,0,1,0,0,0,3,2,0,0] [] [] t236 = true := by
  decide +kernel
def t235 : CertTree := (.branch false t1304 [(0,t1305),(1,t1306),(3,t1307),(4,t1308),(6,t1309),(8,t1310),(9,t1311)])
theorem t235_ok : checkTreeNode 11 72 4 [0,0,1,0,0,3,0,2,0,0] [] [] t235 = true := by
  dsimp only [t235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1304_ok,t1305_ok,t1306_ok,t1307_ok,t1308_ok,t1309_ok,t1310_ok,t1311_ok]
  decide +kernel
end Pure11L72
