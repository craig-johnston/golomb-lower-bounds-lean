import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t196789 : CertTree := (.conflictDup 4 6 6 10)
theorem t196789_ok : checkTreeNode 11 72 13 [1,6,0,4,12,10,9,8,3,2] [] [] t196789 = true := by
  decide +kernel
def t196788 : CertTree := (.conflictDup 1 4 6 10)
theorem t196788_ok : checkTreeNode 11 72 13 [1,6,12,4,0,10,9,8,3,2] [] [] t196788 = true := by
  decide +kernel
def t196787 : CertTree := (.dual 1 [(1,p 0x529418c6)] [])
theorem t196787_ok : checkTreeNode 11 72 13 [1,6,0,4,0,10,9,8,3,2] [12] [] t196787 = true := by
  decide +kernel
def t196786 : CertTree := (.conflictDup 4 6 6 10)
theorem t196786_ok : checkTreeNode 11 72 13 [1,6,0,4,10,12,9,8,3,2] [] [] t196786 = true := by
  decide +kernel
def t196785 : CertTree := (.conflictDup 1 4 6 10)
theorem t196785_ok : checkTreeNode 11 72 13 [1,6,12,4,10,0,9,8,3,2] [] [] t196785 = true := by
  decide +kernel
def t196784 : CertTree := (.dual 4 [(1,p 0x18c61220c4),(3,p 0x318c)] [])
theorem t196784_ok : checkTreeNode 11 72 13 [1,6,0,4,10,0,9,8,3,2] [12] [] t196784 = true := by
  decide +kernel
def t196783 : CertTree := (.conflictDup 4 6 6 9)
theorem t196783_ok : checkTreeNode 11 72 13 [1,6,0,4,12,9,10,8,3,2] [] [] t196783 = true := by
  decide +kernel
def t196782 : CertTree := (.conflictDup 0 4 6 10)
theorem t196782_ok : checkTreeNode 11 72 13 [1,6,12,4,0,9,10,8,3,2] [] [] t196782 = true := by
  decide +kernel
def t196781 : CertTree := (.dual 1 [(1,p 0x529418c6)] [])
theorem t196781_ok : checkTreeNode 11 72 13 [1,6,0,4,0,9,10,8,3,2] [12] [] t196781 = true := by
  decide +kernel
def t196780 : CertTree := (.conflictDup 3 6 6 9)
theorem t196780_ok : checkTreeNode 11 72 13 [1,6,0,4,10,9,12,8,3,2] [] [] t196780 = true := by
  decide +kernel
def t196779 : CertTree := (.conflictDup 0 3 4 6)
theorem t196779_ok : checkTreeNode 11 72 13 [1,6,12,4,10,9,0,8,3,2] [] [] t196779 = true := by
  decide +kernel
def t196778 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t196778_ok : checkTreeNode 11 72 13 [1,6,0,4,10,9,0,8,3,2] [12] [] t196778 = true := by
  decide +kernel
def t196777 : CertTree := (.conflictDup 1 4 6 8)
theorem t196777_ok : checkTreeNode 11 72 13 [1,6,10,4,0,9,12,8,3,2] [] [] t196777 = true := by
  decide +kernel
def t196776 : CertTree := (.conflictDup 0 4 4 6)
theorem t196776_ok : checkTreeNode 11 72 13 [1,6,10,4,12,9,0,8,3,2] [] [] t196776 = true := by
  decide +kernel
def t196775 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t196775_ok : checkTreeNode 11 72 13 [1,6,10,4,0,9,0,8,3,2] [12] [] t196775 = true := by
  decide +kernel
def t168447 : CertTree := (.branch false t196787 [(2,t196788),(4,t196789)])
theorem t168447_ok : checkTreeNode 11 72 12 [1,6,0,4,0,10,9,8,3,2] [] [] t168447 = true := by
  dsimp only [t168447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196787_ok,t196788_ok,t196789_ok]
  decide +kernel
def t168446 : CertTree := (.branch false t196784 [(2,t196785),(5,t196786)])
theorem t168446_ok : checkTreeNode 11 72 12 [1,6,0,4,10,0,9,8,3,2] [] [] t168446 = true := by
  dsimp only [t168446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196784_ok,t196785_ok,t196786_ok]
  decide +kernel
def t168445 : CertTree := (.branch false t196781 [(2,t196782),(4,t196783)])
theorem t168445_ok : checkTreeNode 11 72 12 [1,6,0,4,0,9,10,8,3,2] [] [] t168445 = true := by
  dsimp only [t168445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196781_ok,t196782_ok,t196783_ok]
  decide +kernel
def t168444 : CertTree := (.branch false t196778 [(2,t196779),(6,t196780)])
theorem t168444_ok : checkTreeNode 11 72 12 [1,6,0,4,10,9,0,8,3,2] [] [] t168444 = true := by
  dsimp only [t168444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196778_ok,t196779_ok,t196780_ok]
  decide +kernel
def t168443 : CertTree := (.branch false t196775 [(4,t196776),(6,t196777)])
theorem t168443_ok : checkTreeNode 11 72 12 [1,6,10,4,0,9,0,8,3,2] [] [] t168443 = true := by
  dsimp only [t168443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196775_ok,t196776_ok,t196777_ok]
  decide +kernel
def t131927 : CertTree := (.advance 7 9 t168447)
theorem t131927_ok : checkTreeNode 11 72 11 [1,6,0,4,0,10,9,8,3,2] [] [] t131927 = true := by
  dsimp only [t131927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168447_ok]
  decide +kernel
def t131926 : CertTree := (.advance 7 9 t168446)
theorem t131926_ok : checkTreeNode 11 72 11 [1,6,0,4,10,0,9,8,3,2] [] [] t131926 = true := by
  dsimp only [t131926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168446_ok]
  decide +kernel
def t131925 : CertTree := (.conflictDup 1 4 6 9)
theorem t131925_ok : checkTreeNode 11 72 11 [1,6,10,4,0,0,9,8,3,2] [] [] t131925 = true := by
  decide +kernel
def t131924 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t131924_ok : checkTreeNode 11 72 11 [1,6,0,4,0,0,9,8,3,2] [10] [] t131924 = true := by
  decide +kernel
def t131923 : CertTree := (.advance 7 9 t168445)
theorem t131923_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,10,8,3,2] [] [] t131923 = true := by
  dsimp only [t131923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168445_ok]
  decide +kernel
def t131922 : CertTree := (.advance 7 9 t168444)
theorem t131922_ok : checkTreeNode 11 72 11 [1,6,0,4,10,9,0,8,3,2] [] [] t131922 = true := by
  dsimp only [t131922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168444_ok]
  decide +kernel
def t131921 : CertTree := (.advance 7 9 t168443)
theorem t131921_ok : checkTreeNode 11 72 11 [1,6,10,4,0,9,0,8,3,2] [] [] t131921 = true := by
  dsimp only [t131921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168443_ok]
  decide +kernel
def t131920 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t131920_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,0,8,3,2] [10] [] t131920 = true := by
  decide +kernel
def t92244 : CertTree := (.branch false t131924 [(2,t131925),(4,t131926),(5,t131927)])
theorem t92244_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,9,8,3,2] [] [] t92244 = true := by
  dsimp only [t92244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131924_ok,t131925_ok,t131926_ok,t131927_ok]
  decide +kernel
def t92243 : CertTree := (.branch false t131920 [(2,t131921),(4,t131922),(6,t131923)])
theorem t92243_ok : checkTreeNode 11 72 10 [1,6,0,4,0,9,0,8,3,2] [] [] t92243 = true := by
  dsimp only [t92243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131920_ok,t131921_ok,t131922_ok,t131923_ok]
  decide +kernel
def t92242 : CertTree := (.conflictDup 3 5 7 10)
theorem t92242_ok : checkTreeNode 11 72 10 [1,6,0,4,9,0,0,8,3,2] [] [] t92242 = true := by
  decide +kernel
def t92241 : CertTree := (.conflictDup 2 4 7 10)
theorem t92241_ok : checkTreeNode 11 72 10 [1,6,9,4,0,0,0,8,3,2] [] [] t92241 = true := by
  decide +kernel
def t92240 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t92240_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,0,8,3,2] [9] [] t92240 = true := by
  decide +kernel
def t55832 : CertTree := (.branch false t92240 [(2,t92241),(4,t92242),(5,t92243),(6,t92244)])
theorem t55832_ok : checkTreeNode 11 72 9 [1,6,0,4,0,0,0,8,3,2] [] [] t55832 = true := by
  dsimp only [t55832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92240_ok,t92241_ok,t92242_ok,t92243_ok,t92244_ok]
  decide +kernel
end Pure11L72
