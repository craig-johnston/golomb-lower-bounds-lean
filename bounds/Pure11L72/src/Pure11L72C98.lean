import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230368 : CertTree := (.conflictDup 1 3 7 10)
theorem t230368_ok : checkTreeNode 11 72 19 [1,7,18,4,2,9,5,12,10,3] [] [] t230368 = true := by
  decide +kernel
def t230367 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230367_ok : checkTreeNode 11 72 19 [1,7,0,4,2,9,5,12,10,3] [18] [] t230367 = true := by
  decide +kernel
def t229905 : CertTree := (.branch false t230367 [(2,t230368)])
theorem t229905_ok : checkTreeNode 11 72 18 [1,7,0,4,2,9,5,12,10,3] [] [] t229905 = true := by
  dsimp only [t229905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230367_ok,t230368_ok]
  decide +kernel
def t228652 : CertTree := (.conflictDup 0 4 6 10)
theorem t228652_ok : checkTreeNode 11 72 17 [1,8,16,4,2,11,14,5,7,3] [] [] t228652 = true := by
  decide +kernel
def t228651 : CertTree := (.dual 1 [] [])
theorem t228651_ok : checkTreeNode 11 72 17 [1,8,0,4,2,11,14,5,7,3] [16] [] t228651 = true := by
  decide +kernel
def t228650 : CertTree := (.conflictDup 2 6 6 10)
theorem t228650_ok : checkTreeNode 11 72 17 [1,8,14,4,2,11,16,5,7,3] [] [] t228650 = true := by
  decide +kernel
def t228649 : CertTree := (.dual 1 [] [])
theorem t228649_ok : checkTreeNode 11 72 17 [1,8,14,4,2,11,0,5,7,3] [16] [] t228649 = true := by
  decide +kernel
def t228648 : CertTree := (.advance 6 8 t229905)
theorem t228648_ok : checkTreeNode 11 72 17 [1,7,0,4,2,9,5,12,10,3] [] [] t228648 = true := by
  dsimp only [t228648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229905_ok]
  decide +kernel
def t226147 : CertTree := (.branch false t228651 [(2,t228652)])
theorem t226147_ok : checkTreeNode 11 72 16 [1,8,0,4,2,11,14,5,7,3] [] [] t226147 = true := by
  dsimp only [t226147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228651_ok,t228652_ok]
  decide +kernel
def t226146 : CertTree := (.branch false t228649 [(6,t228650)])
theorem t226146_ok : checkTreeNode 11 72 16 [1,8,14,4,2,11,0,5,7,3] [] [] t226146 = true := by
  dsimp only [t226146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228649_ok,t228650_ok]
  decide +kernel
def t226145 : CertTree := (.advance 4 7 t228648)
theorem t226145_ok : checkTreeNode 11 72 16 [1,7,0,4,2,9,5,12,10,3] [] [] t226145 = true := by
  dsimp only [t226145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228648_ok]
  decide +kernel
def t221041 : CertTree := (.advance 7 10 t226147)
theorem t221041_ok : checkTreeNode 11 72 15 [1,8,0,4,2,11,14,5,7,3] [] [] t221041 = true := by
  dsimp only [t221041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226147_ok]
  decide +kernel
def t221040 : CertTree := (.advance 7 10 t226146)
theorem t221040_ok : checkTreeNode 11 72 15 [1,8,14,4,2,11,0,5,7,3] [] [] t221040 = true := by
  dsimp only [t221040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226146_ok]
  decide +kernel
def t221039 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t221039_ok : checkTreeNode 11 72 15 [1,8,0,4,2,11,0,5,7,3] [14] [] t221039 = true := by
  decide +kernel
def t221038 : CertTree := (.conflictDup 4 6 7 10)
theorem t221038_ok : checkTreeNode 11 72 15 [1,9,0,4,2,14,7,5,8,3] [] [] t221038 = true := by
  decide +kernel
def t221037 : CertTree := (.conflictDup 1 3 6 10)
theorem t221037_ok : checkTreeNode 11 72 15 [1,9,14,4,2,0,7,5,8,3] [] [] t221037 = true := by
  decide +kernel
def t221036 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t221036_ok : checkTreeNode 11 72 15 [1,9,0,4,2,0,7,5,8,3] [14] [] t221036 = true := by
  decide +kernel
def t221035 : CertTree := (.advance 3 6 t226145)
theorem t221035_ok : checkTreeNode 11 72 15 [1,7,0,4,2,9,5,12,10,3] [] [] t221035 = true := by
  dsimp only [t221035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226145_ok]
  decide +kernel
def t209291 : CertTree := (.conflictDup 4 6 7 10)
theorem t209291_ok : checkTreeNode 11 72 14 [1,10,0,4,2,13,9,7,5,3] [] [] t209291 = true := by
  decide +kernel
def t209290 : CertTree := (.conflictDup 0 3 6 10)
theorem t209290_ok : checkTreeNode 11 72 14 [1,10,13,4,2,0,9,7,5,3] [] [] t209290 = true := by
  decide +kernel
def t209289 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t209289_ok : checkTreeNode 11 72 14 [1,10,0,4,2,0,9,7,5,3] [13] [] t209289 = true := by
  decide +kernel
def t209288 : CertTree := (.conflictDup 4 6 7 10)
theorem t209288_ok : checkTreeNode 11 72 14 [1,9,0,4,2,13,11,7,5,3] [] [] t209288 = true := by
  decide +kernel
def t209287 : CertTree := (.conflictDup 1 4 6 10)
theorem t209287_ok : checkTreeNode 11 72 14 [1,9,13,4,2,0,11,7,5,3] [] [] t209287 = true := by
  decide +kernel
def t209286 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t209286_ok : checkTreeNode 11 72 14 [1,9,0,4,2,0,11,7,5,3] [13] [] t209286 = true := by
  decide +kernel
def t209285 : CertTree := (.conflictDup 4 6 7 10)
theorem t209285_ok : checkTreeNode 11 72 14 [1,8,0,4,2,13,11,5,7,3] [] [] t209285 = true := by
  decide +kernel
def t209284 : CertTree := (.conflictDup 0 4 6 10)
theorem t209284_ok : checkTreeNode 11 72 14 [1,8,13,4,2,0,11,5,7,3] [] [] t209284 = true := by
  decide +kernel
def t209283 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t209283_ok : checkTreeNode 11 72 14 [1,8,0,4,2,0,11,5,7,3] [13] [] t209283 = true := by
  decide +kernel
def t209282 : CertTree := (.branch false t221039 [(2,t221040),(6,t221041)])
theorem t209282_ok : checkTreeNode 11 72 14 [1,8,0,4,2,11,0,5,7,3] [] [] t209282 = true := by
  dsimp only [t209282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221039_ok,t221040_ok,t221041_ok]
  decide +kernel
def t209281 : CertTree := (.branch false t221036 [(2,t221037),(5,t221038)])
theorem t209281_ok : checkTreeNode 11 72 14 [1,9,0,4,2,0,7,5,8,3] [] [] t209281 = true := by
  dsimp only [t209281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221036_ok,t221037_ok,t221038_ok]
  decide +kernel
def t209280 : CertTree := (.conflictDup 5 7 7 10)
theorem t209280_ok : checkTreeNode 11 72 14 [1,9,0,4,2,13,5,7,8,3] [] [] t209280 = true := by
  decide +kernel
def t209279 : CertTree := (.conflictDup 0 3 6 10)
theorem t209279_ok : checkTreeNode 11 72 14 [1,9,13,4,2,0,5,7,8,3] [] [] t209279 = true := by
  decide +kernel
def t209278 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t209278_ok : checkTreeNode 11 72 14 [1,9,0,4,2,0,5,7,8,3] [13] [] t209278 = true := by
  decide +kernel
def t209277 : CertTree := (.advance 5 7 t221035)
theorem t209277_ok : checkTreeNode 11 72 14 [1,7,0,4,2,9,5,12,10,3] [] [] t209277 = true := by
  dsimp only [t209277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221035_ok]
  decide +kernel
def t186809 : CertTree := (.branch false t209289 [(2,t209290),(5,t209291)])
theorem t186809_ok : checkTreeNode 11 72 13 [1,10,0,4,2,0,9,7,5,3] [] [] t186809 = true := by
  dsimp only [t186809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209289_ok,t209290_ok,t209291_ok]
  decide +kernel
def t186808 : CertTree := (.branch false t209286 [(2,t209287),(5,t209288)])
theorem t186808_ok : checkTreeNode 11 72 13 [1,9,0,4,2,0,11,7,5,3] [] [] t186808 = true := by
  dsimp only [t186808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209286_ok,t209287_ok,t209288_ok]
  decide +kernel
def t186807 : CertTree := (.conflictDup 4 6 7 9)
theorem t186807_ok : checkTreeNode 11 72 13 [1,10,0,4,2,12,7,9,5,3] [] [] t186807 = true := by
  decide +kernel
def t186806 : CertTree := (.conflictDup 2 4 6 8)
theorem t186806_ok : checkTreeNode 11 72 13 [1,10,12,4,2,0,7,9,5,3] [] [] t186806 = true := by
  decide +kernel
def t186805 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186805_ok : checkTreeNode 11 72 13 [1,10,0,4,2,0,7,9,5,3] [12] [] t186805 = true := by
  decide +kernel
def t186804 : CertTree := (.conflictDup 5 7 7 10)
theorem t186804_ok : checkTreeNode 11 72 13 [1,9,0,4,2,12,7,11,5,3] [] [] t186804 = true := by
  decide +kernel
def t186803 : CertTree := (.conflictDup 2 4 7 9)
theorem t186803_ok : checkTreeNode 11 72 13 [1,9,12,4,2,0,7,11,5,3] [] [] t186803 = true := by
  decide +kernel
def t186802 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186802_ok : checkTreeNode 11 72 13 [1,9,0,4,2,0,7,11,5,3] [12] [] t186802 = true := by
  decide +kernel
def t186801 : CertTree := (.conflictDup 4 7 7 10)
theorem t186801_ok : checkTreeNode 11 72 13 [1,9,0,4,2,11,7,12,5,3] [] [] t186801 = true := by
  decide +kernel
def t186800 : CertTree := (.conflictDup 2 5 5 7)
theorem t186800_ok : checkTreeNode 11 72 13 [1,9,12,4,2,11,7,0,5,3] [] [] t186800 = true := by
  decide +kernel
def t186799 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t186799_ok : checkTreeNode 11 72 13 [1,9,0,4,2,11,7,0,5,3] [12] [] t186799 = true := by
  decide +kernel
def t186798 : CertTree := (.conflictDup 1 3 7 10)
theorem t186798_ok : checkTreeNode 11 72 13 [1,9,11,4,2,0,7,12,5,3] [] [] t186798 = true := by
  decide +kernel
def t186797 : CertTree := (.conflictDup 0 3 4 7)
theorem t186797_ok : checkTreeNode 11 72 13 [1,9,11,4,2,12,7,0,5,3] [] [] t186797 = true := by
  decide +kernel
def t186796 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t186796_ok : checkTreeNode 11 72 13 [1,9,11,4,2,0,7,0,5,3] [12] [] t186796 = true := by
  decide +kernel
def t186795 : CertTree := (.conflictDup 4 6 7 9)
theorem t186795_ok : checkTreeNode 11 72 13 [1,0,7,4,2,12,10,9,5,3] [] [] t186795 = true := by
  decide +kernel
def t186794 : CertTree := (.conflictDup 0 4 6 9)
theorem t186794_ok : checkTreeNode 11 72 13 [1,12,7,4,2,0,10,9,5,3] [] [] t186794 = true := by
  decide +kernel
def t186793 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t186793_ok : checkTreeNode 11 72 13 [1,0,7,4,2,0,10,9,5,3] [12] [] t186793 = true := by
  decide +kernel
def t186792 : CertTree := (.conflictDup 3 6 7 10)
theorem t186792_ok : checkTreeNode 11 72 13 [1,0,7,4,2,12,9,10,5,3] [] [] t186792 = true := by
  decide +kernel
def t186791 : CertTree := (.conflictDup 0 4 6 9)
theorem t186791_ok : checkTreeNode 11 72 13 [1,12,7,4,2,0,9,10,5,3] [] [] t186791 = true := by
  decide +kernel
def t186790 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t186790_ok : checkTreeNode 11 72 13 [1,0,7,4,2,0,9,10,5,3] [12] [] t186790 = true := by
  decide +kernel
def t186789 : CertTree := (.branch false t209283 [(2,t209284),(5,t209285)])
theorem t186789_ok : checkTreeNode 11 72 13 [1,8,0,4,2,0,11,5,7,3] [] [] t186789 = true := by
  dsimp only [t186789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209283_ok,t209284_ok,t209285_ok]
  decide +kernel
def t186788 : CertTree := (.advance 4 6 t209282)
theorem t186788_ok : checkTreeNode 11 72 13 [1,8,0,4,2,11,0,5,7,3] [] [] t186788 = true := by
  dsimp only [t186788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209282_ok]
  decide +kernel
def t186787 : CertTree := (.advance 7 9 t209281)
theorem t186787_ok : checkTreeNode 11 72 13 [1,9,0,4,2,0,7,5,8,3] [] [] t186787 = true := by
  dsimp only [t186787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209281_ok]
  decide +kernel
def t186786 : CertTree := (.conflictDup 3 6 7 9)
theorem t186786_ok : checkTreeNode 11 72 13 [1,8,0,4,2,12,5,11,7,3] [] [] t186786 = true := by
  decide +kernel
def t186785 : CertTree := (.conflictDup 0 3 7 10)
theorem t186785_ok : checkTreeNode 11 72 13 [1,8,12,4,2,0,5,11,7,3] [] [] t186785 = true := by
  decide +kernel
def t186784 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186784_ok : checkTreeNode 11 72 13 [1,8,0,4,2,0,5,11,7,3] [12] [] t186784 = true := by
  decide +kernel
def t186783 : CertTree := (.conflictDup 3 7 7 10)
theorem t186783_ok : checkTreeNode 11 72 13 [1,8,0,4,2,11,5,12,7,3] [] [] t186783 = true := by
  decide +kernel
def t186782 : CertTree := (.conflictDup 2 4 5 7)
theorem t186782_ok : checkTreeNode 11 72 13 [1,8,12,4,2,11,5,0,7,3] [] [] t186782 = true := by
  decide +kernel
def t186781 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t186781_ok : checkTreeNode 11 72 13 [1,8,0,4,2,11,5,0,7,3] [12] [] t186781 = true := by
  decide +kernel
def t186780 : CertTree := (.branch false t209278 [(2,t209279),(5,t209280)])
theorem t186780_ok : checkTreeNode 11 72 13 [1,9,0,4,2,0,5,7,8,3] [] [] t186780 = true := by
  dsimp only [t186780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209278_ok,t209279_ok,t209280_ok]
  decide +kernel
def t186779 : CertTree := (.advance 8 10 t209277)
theorem t186779_ok : checkTreeNode 11 72 13 [1,7,0,4,2,9,5,12,10,3] [] [] t186779 = true := by
  dsimp only [t186779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209277_ok]
  decide +kernel
def t186778 : CertTree := (.conflictDup 2 4 4 7)
theorem t186778_ok : checkTreeNode 11 72 13 [1,7,12,4,2,9,5,0,10,3] [] [] t186778 = true := by
  decide +kernel
def t186777 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t186777_ok : checkTreeNode 11 72 13 [1,7,0,4,2,9,5,0,10,3] [12] [] t186777 = true := by
  decide +kernel
def t155578 : CertTree := (.advance 7 9 t186809)
theorem t155578_ok : checkTreeNode 11 72 12 [1,10,0,4,2,0,9,7,5,3] [] [] t155578 = true := by
  dsimp only [t155578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186809_ok]
  decide +kernel
def t155577 : CertTree := (.advance 7 9 t186808)
theorem t155577_ok : checkTreeNode 11 72 12 [1,9,0,4,2,0,11,7,5,3] [] [] t155577 = true := by
  dsimp only [t155577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186808_ok]
  decide +kernel
def t155576 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t155576_ok : checkTreeNode 11 72 12 [1,9,0,4,2,11,0,7,5,3] [] [] t155576 = true := by
  decide +kernel
def t155575 : CertTree := (.conflictDup 2 4 7 10)
theorem t155575_ok : checkTreeNode 11 72 12 [1,9,11,4,2,0,0,7,5,3] [] [] t155575 = true := by
  decide +kernel
def t155574 : CertTree := (.dual 8 [(1,p 0x1544731431882c418820c2),(1,p 0xf34631418c6)] [])
theorem t155574_ok : checkTreeNode 11 72 12 [1,9,0,4,2,0,0,7,5,3] [11] [] t155574 = true := by
  decide +kernel
def t155573 : CertTree := (.branch false t186805 [(2,t186806),(5,t186807)])
theorem t155573_ok : checkTreeNode 11 72 12 [1,10,0,4,2,0,7,9,5,3] [] [] t155573 = true := by
  dsimp only [t155573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186805_ok,t186806_ok,t186807_ok]
  decide +kernel
def t155572 : CertTree := (.branch false t186802 [(2,t186803),(5,t186804)])
theorem t155572_ok : checkTreeNode 11 72 12 [1,9,0,4,2,0,7,11,5,3] [] [] t155572 = true := by
  dsimp only [t155572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186802_ok,t186803_ok,t186804_ok]
  decide +kernel
def t155571 : CertTree := (.branch false t186799 [(2,t186800),(7,t186801)])
theorem t155571_ok : checkTreeNode 11 72 12 [1,9,0,4,2,11,7,0,5,3] [] [] t155571 = true := by
  dsimp only [t155571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186799_ok,t186800_ok,t186801_ok]
  decide +kernel
def t155570 : CertTree := (.branch false t186796 [(5,t186797),(7,t186798)])
theorem t155570_ok : checkTreeNode 11 72 12 [1,9,11,4,2,0,7,0,5,3] [] [] t155570 = true := by
  dsimp only [t155570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186796_ok,t186797_ok,t186798_ok]
  decide +kernel
def t155569 : CertTree := (.dual 9998 [(833,p 0x2a520e3c731439882c518828c2),(2500,p 0x421034631418c6)] [])
theorem t155569_ok : checkTreeNode 11 72 12 [1,9,0,4,2,0,7,0,5,3] [11] [] t155569 = true := by
  decide +kernel
def t155568 : CertTree := (.conflictDup 5 7 7 10)
theorem t155568_ok : checkTreeNode 11 72 12 [1,0,0,4,2,7,11,10,5,3] [] [] t155568 = true := by
  decide +kernel
def t155567 : CertTree := (.conflictDup 2 4 7 9)
theorem t155567_ok : checkTreeNode 11 72 12 [1,0,11,4,2,7,0,10,5,3] [] [] t155567 = true := by
  decide +kernel
def t155566 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t155566_ok : checkTreeNode 11 72 12 [1,11,0,4,2,7,0,10,5,3] [] [] t155566 = true := by
  decide +kernel
def t155565 : CertTree := (.dual 20 [(1,p 0x1528e61472883906962882),(6,p 0x739c38a1082)] [])
theorem t155565_ok : checkTreeNode 11 72 12 [1,0,0,4,2,7,0,10,5,3] [11] [] t155565 = true := by
  decide +kernel
def t155564 : CertTree := (.conflictDup 4 7 7 10)
theorem t155564_ok : checkTreeNode 11 72 12 [1,0,0,4,2,7,10,11,5,3] [] [] t155564 = true := by
  decide +kernel
def t155563 : CertTree := (.conflictDup 2 5 5 7)
theorem t155563_ok : checkTreeNode 11 72 12 [1,0,11,4,2,7,10,0,5,3] [] [] t155563 = true := by
  decide +kernel
def t155562 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t155562_ok : checkTreeNode 11 72 12 [1,11,0,4,2,7,10,0,5,3] [] [] t155562 = true := by
  decide +kernel
def t155561 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t155561_ok : checkTreeNode 11 72 12 [1,0,0,4,2,7,10,0,5,3] [11] [] t155561 = true := by
  decide +kernel
def t155560 : CertTree := (.branch false t186793 [(1,t186794),(5,t186795)])
theorem t155560_ok : checkTreeNode 11 72 12 [1,0,7,4,2,0,10,9,5,3] [] [] t155560 = true := by
  dsimp only [t155560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186793_ok,t186794_ok,t186795_ok]
  decide +kernel
def t155559 : CertTree := (.branch false t186790 [(1,t186791),(5,t186792)])
theorem t155559_ok : checkTreeNode 11 72 12 [1,0,7,4,2,0,9,10,5,3] [] [] t155559 = true := by
  dsimp only [t155559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186790_ok,t186791_ok,t186792_ok]
  decide +kernel
def t155558 : CertTree := (.advance 7 9 t186789)
theorem t155558_ok : checkTreeNode 11 72 12 [1,8,0,4,2,0,11,5,7,3] [] [] t155558 = true := by
  dsimp only [t155558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186789_ok]
  decide +kernel
def t155557 : CertTree := (.advance 7 9 t186788)
theorem t155557_ok : checkTreeNode 11 72 12 [1,8,0,4,2,11,0,5,7,3] [] [] t155557 = true := by
  dsimp only [t155557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186788_ok]
  decide +kernel
def t155556 : CertTree := (.conflictDup 2 4 7 10)
theorem t155556_ok : checkTreeNode 11 72 12 [1,8,11,4,2,0,0,5,7,3] [] [] t155556 = true := by
  decide +kernel
def t155555 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t155555_ok : checkTreeNode 11 72 12 [1,8,0,4,2,0,0,5,7,3] [11] [] t155555 = true := by
  decide +kernel
def t155554 : CertTree := (.advance 6 8 t186787)
theorem t155554_ok : checkTreeNode 11 72 12 [1,9,0,4,2,0,7,5,8,3] [] [] t155554 = true := by
  dsimp only [t155554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186787_ok]
  decide +kernel
def t155553 : CertTree := (.conflictDup 4 6 8 10)
theorem t155553_ok : checkTreeNode 11 72 12 [1,8,0,4,2,11,7,5,10,3] [] [] t155553 = true := by
  decide +kernel
def t155552 : CertTree := (.conflictDup 2 4 7 9)
theorem t155552_ok : checkTreeNode 11 72 12 [1,8,11,4,2,0,7,5,10,3] [] [] t155552 = true := by
  decide +kernel
def t155551 : CertTree := (.dual 9998 [(833,p 0x3c731439882c518828c2),(2500,p 0x34631418c6)] [])
theorem t155551_ok : checkTreeNode 11 72 12 [1,8,0,4,2,0,7,5,10,3] [11] [] t155551 = true := by
  decide +kernel
def t155550 : CertTree := (.conflictDup 3 6 7 10)
theorem t155550_ok : checkTreeNode 11 72 12 [1,7,0,4,2,11,10,5,9,3] [] [] t155550 = true := by
  decide +kernel
def t155549 : CertTree := (.conflictDup 2 5 7 10)
theorem t155549_ok : checkTreeNode 11 72 12 [1,7,11,4,2,0,10,5,9,3] [] [] t155549 = true := by
  decide +kernel
def t155548 : CertTree := (.dual 9998 [(833,p 0x3c731439882c518828c2),(2500,p 0x34631418c6)] [])
theorem t155548_ok : checkTreeNode 11 72 12 [1,7,0,4,2,0,10,5,9,3] [11] [] t155548 = true := by
  decide +kernel
def t155547 : CertTree := (.conflictDup 4 6 8 10)
theorem t155547_ok : checkTreeNode 11 72 12 [1,7,0,4,2,11,9,5,10,3] [] [] t155547 = true := by
  decide +kernel
def t155546 : CertTree := (.conflictDup 1 3 7 10)
theorem t155546_ok : checkTreeNode 11 72 12 [1,7,11,4,2,0,9,5,10,3] [] [] t155546 = true := by
  decide +kernel
def t155545 : CertTree := (.dual 9998 [(833,p 0x3c731439882c518828c2),(2500,p 0x34631418c6)] [])
theorem t155545_ok : checkTreeNode 11 72 12 [1,7,0,4,2,0,9,5,10,3] [11] [] t155545 = true := by
  decide +kernel
def t155544 : CertTree := (.conflictDup 6 8 8 10)
theorem t155544_ok : checkTreeNode 11 72 12 [1,7,0,4,2,10,9,5,11,3] [] [] t155544 = true := by
  decide +kernel
def t155543 : CertTree := (.conflictDup 1 5 5 8)
theorem t155543_ok : checkTreeNode 11 72 12 [1,7,11,4,2,10,9,5,0,3] [] [] t155543 = true := by
  decide +kernel
def t155542 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t155542_ok : checkTreeNode 11 72 12 [1,7,0,4,2,10,9,5,0,3] [11] [] t155542 = true := by
  decide +kernel
def t155541 : CertTree := (.branch false t186784 [(2,t186785),(5,t186786)])
theorem t155541_ok : checkTreeNode 11 72 12 [1,8,0,4,2,0,5,11,7,3] [] [] t155541 = true := by
  dsimp only [t155541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186784_ok,t186785_ok,t186786_ok]
  decide +kernel
def t155540 : CertTree := (.branch false t186781 [(2,t186782),(7,t186783)])
theorem t155540_ok : checkTreeNode 11 72 12 [1,8,0,4,2,11,5,0,7,3] [] [] t155540 = true := by
  dsimp only [t155540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186781_ok,t186782_ok,t186783_ok]
  decide +kernel
def t155539 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t155539_ok : checkTreeNode 11 72 12 [1,8,11,4,2,0,5,0,7,3] [] [] t155539 = true := by
  decide +kernel
def t155538 : CertTree := (.dual 9998 [(833,p 0x2a520e3c731439882c518828c2),(2500,p 0x421034631418c6)] [])
theorem t155538_ok : checkTreeNode 11 72 12 [1,8,0,4,2,0,5,0,7,3] [11] [] t155538 = true := by
  decide +kernel
def t155537 : CertTree := (.advance 6 8 t186780)
theorem t155537_ok : checkTreeNode 11 72 12 [1,9,0,4,2,0,5,7,8,3] [] [] t155537 = true := by
  dsimp only [t155537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186780_ok]
  decide +kernel
def t155536 : CertTree := (.conflictDup 4 6 8 10)
theorem t155536_ok : checkTreeNode 11 72 12 [1,8,0,4,2,11,5,7,10,3] [] [] t155536 = true := by
  decide +kernel
def t155535 : CertTree := (.conflictDup 0 3 7 10)
theorem t155535_ok : checkTreeNode 11 72 12 [1,8,11,4,2,0,5,7,10,3] [] [] t155535 = true := by
  decide +kernel
def t155534 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t155534_ok : checkTreeNode 11 72 12 [1,8,0,4,2,0,5,7,10,3] [11] [] t155534 = true := by
  decide +kernel
def t155533 : CertTree := (.conflictDup 3 7 7 10)
theorem t155533_ok : checkTreeNode 11 72 12 [1,7,0,4,2,11,5,10,9,3] [] [] t155533 = true := by
  decide +kernel
def t155532 : CertTree := (.conflictDup 1 4 7 10)
theorem t155532_ok : checkTreeNode 11 72 12 [1,7,11,4,2,0,5,10,9,3] [] [] t155532 = true := by
  decide +kernel
def t155531 : CertTree := (.dual 9 [(1,p 0x3c731439882c518828c2)] [])
theorem t155531_ok : checkTreeNode 11 72 12 [1,7,0,4,2,0,5,10,9,3] [11] [] t155531 = true := by
  decide +kernel
def t155530 : CertTree := (.conflictDup 4 6 8 10)
theorem t155530_ok : checkTreeNode 11 72 12 [1,7,0,4,2,11,5,9,10,3] [] [] t155530 = true := by
  decide +kernel
def t155529 : CertTree := (.conflictDup 1 4 7 10)
theorem t155529_ok : checkTreeNode 11 72 12 [1,7,11,4,2,0,5,9,10,3] [] [] t155529 = true := by
  decide +kernel
def t155528 : CertTree := (.dual 9 [(1,p 0x3c731439882c518828c2)] [])
theorem t155528_ok : checkTreeNode 11 72 12 [1,7,0,4,2,0,5,9,10,3] [11] [] t155528 = true := by
  decide +kernel
def t155527 : CertTree := (.conflictDup 6 8 8 10)
theorem t155527_ok : checkTreeNode 11 72 12 [1,7,0,4,2,10,5,9,11,3] [] [] t155527 = true := by
  decide +kernel
def t155526 : CertTree := (.conflictDup 1 5 5 8)
theorem t155526_ok : checkTreeNode 11 72 12 [1,7,11,4,2,10,5,9,0,3] [] [] t155526 = true := by
  decide +kernel
def t155525 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t155525_ok : checkTreeNode 11 72 12 [1,7,0,4,2,10,5,9,0,3] [11] [] t155525 = true := by
  decide +kernel
def t155524 : CertTree := (.branch false t186777 [(2,t186778),(7,t186779)])
theorem t155524_ok : checkTreeNode 11 72 12 [1,7,0,4,2,9,5,0,10,3] [] [] t155524 = true := by
  dsimp only [t155524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186777_ok,t186778_ok,t186779_ok]
  decide +kernel
def t118117 : CertTree := (.conflictDup 4 6 7 9)
theorem t118117_ok : checkTreeNode 11 72 11 [1,0,0,4,2,10,9,7,5,3] [] [] t118117 = true := by
  decide +kernel
def t118116 : CertTree := (.conflictDup 2 5 6 8)
theorem t118116_ok : checkTreeNode 11 72 11 [1,0,10,4,2,0,9,7,5,3] [] [] t118116 = true := by
  decide +kernel
def t118115 : CertTree := (.advance 0 2 t155578)
theorem t118115_ok : checkTreeNode 11 72 11 [1,10,0,4,2,0,9,7,5,3] [] [] t118115 = true := by
  dsimp only [t118115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155578_ok]
  decide +kernel
def t118114 : CertTree := (.dual 9999 [(667,p 0x98e62873105962082),(666,p 0x88e62873105922082),(1334,p 0x1084)] [])
theorem t118114_ok : checkTreeNode 11 72 11 [1,0,0,4,2,0,9,7,5,3] [10] [] t118114 = true := by
  decide +kernel
def t118113 : CertTree := (.branch false t155574 [(2,t155575),(5,t155576),(6,t155577)])
theorem t118113_ok : checkTreeNode 11 72 11 [1,9,0,4,2,0,0,7,5,3] [] [] t118113 = true := by
  dsimp only [t118113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155574_ok,t155575_ok,t155576_ok,t155577_ok]
  decide +kernel
def t118112 : CertTree := (.conflictDup 5 7 7 10)
theorem t118112_ok : checkTreeNode 11 72 11 [1,0,0,4,2,10,7,9,5,3] [] [] t118112 = true := by
  decide +kernel
def t118111 : CertTree := (.conflictDup 2 4 7 9)
theorem t118111_ok : checkTreeNode 11 72 11 [1,0,10,4,2,0,7,9,5,3] [] [] t118111 = true := by
  decide +kernel
def t118110 : CertTree := (.advance 0 2 t155573)
theorem t118110_ok : checkTreeNode 11 72 11 [1,10,0,4,2,0,7,9,5,3] [] [] t118110 = true := by
  dsimp only [t118110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155573_ok]
  decide +kernel
def t118109 : CertTree := (.dual 9999 [(667,p 0x98e62873105962082),(666,p 0x88e62873105922082),(1334,p 0x1084)] [])
theorem t118109_ok : checkTreeNode 11 72 11 [1,0,0,4,2,0,7,9,5,3] [10] [] t118109 = true := by
  decide +kernel
def t118108 : CertTree := (.conflictDup 4 7 7 10)
theorem t118108_ok : checkTreeNode 11 72 11 [1,0,0,4,2,9,7,10,5,3] [] [] t118108 = true := by
  decide +kernel
def t118107 : CertTree := (.conflictDup 2 5 5 7)
theorem t118107_ok : checkTreeNode 11 72 11 [1,0,10,4,2,9,7,0,5,3] [] [] t118107 = true := by
  decide +kernel
def t118106 : CertTree := (.conflictDup 0 2 4 6)
theorem t118106_ok : checkTreeNode 11 72 11 [1,10,0,4,2,9,7,0,5,3] [] [] t118106 = true := by
  decide +kernel
def t118105 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t118105_ok : checkTreeNode 11 72 11 [1,0,0,4,2,9,7,0,5,3] [10] [] t118105 = true := by
  decide +kernel
def t118104 : CertTree := (.conflictDup 2 5 7 9)
theorem t118104_ok : checkTreeNode 11 72 11 [1,0,9,4,2,0,7,10,5,3] [] [] t118104 = true := by
  decide +kernel
def t118103 : CertTree := (.dual 8 [(1,p 0x54a41c420c2105162882)] [])
theorem t118103_ok : checkTreeNode 11 72 11 [1,0,9,4,2,10,7,0,5,3] [] [] t118103 = true := by
  decide +kernel
def t118102 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t118102_ok : checkTreeNode 11 72 11 [1,10,9,4,2,0,7,0,5,3] [] [] t118102 = true := by
  decide +kernel
def t118101 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t118101_ok : checkTreeNode 11 72 11 [1,0,9,4,2,0,7,0,5,3] [10] [] t118101 = true := by
  decide +kernel
def t118100 : CertTree := (.branch false t155569 [(2,t155570),(5,t155571),(7,t155572)])
theorem t118100_ok : checkTreeNode 11 72 11 [1,9,0,4,2,0,7,0,5,3] [] [] t118100 = true := by
  dsimp only [t118100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155569_ok,t155570_ok,t155571_ok,t155572_ok]
  decide +kernel
def t118099 : CertTree := (.branch false t155565 [(1,t155566),(2,t155567),(6,t155568)])
theorem t118099_ok : checkTreeNode 11 72 11 [1,0,0,4,2,7,0,10,5,3] [] [] t118099 = true := by
  dsimp only [t118099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155565_ok,t155566_ok,t155567_ok,t155568_ok]
  decide +kernel
def t118098 : CertTree := (.branch false t155561 [(1,t155562),(2,t155563),(7,t155564)])
theorem t118098_ok : checkTreeNode 11 72 11 [1,0,0,4,2,7,10,0,5,3] [] [] t118098 = true := by
  dsimp only [t118098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155561_ok,t155562_ok,t155563_ok,t155564_ok]
  decide +kernel
def t118097 : CertTree := (.dual 10006 [(556,p 0x2aa94730939441c81ce31a3082),(1111,p 0x131ce70a1082),(1111,p 0x111ce70a1082)] [])
theorem t118097_ok : checkTreeNode 11 72 11 [1,0,10,4,2,7,0,0,5,3] [] [] t118097 = true := by
  decide +kernel
def t118096 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t118096_ok : checkTreeNode 11 72 11 [1,10,0,4,2,7,0,0,5,3] [] [] t118096 = true := by
  decide +kernel
def t118095 : CertTree := (.dual 8 [(1,p 0x2aa9073073945922082),(1,p 0x44739c38a1082)] [])
theorem t118095_ok : checkTreeNode 11 72 11 [1,0,0,4,2,7,0,0,5,3] [10] [] t118095 = true := by
  decide +kernel
def t118094 : CertTree := (.advance 2 4 t155560)
theorem t118094_ok : checkTreeNode 11 72 11 [1,0,7,4,2,0,10,9,5,3] [] [] t118094 = true := by
  dsimp only [t118094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155560_ok]
  decide +kernel
def t118093 : CertTree := (.dual 20 [(1,p 0xa94730a39441c81ce31a3082),(5,p 0x1ce70a1082)] [])
theorem t118093_ok : checkTreeNode 11 72 11 [1,0,7,4,2,10,0,9,5,3] [] [] t118093 = true := by
  decide +kernel
def t118092 : CertTree := (.conflictDup 1 3 7 10)
theorem t118092_ok : checkTreeNode 11 72 11 [1,10,7,4,2,0,0,9,5,3] [] [] t118092 = true := by
  decide +kernel
def t118091 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t118091_ok : checkTreeNode 11 72 11 [1,0,7,4,2,0,0,9,5,3] [10] [] t118091 = true := by
  decide +kernel
def t118090 : CertTree := (.advance 2 4 t155559)
theorem t118090_ok : checkTreeNode 11 72 11 [1,0,7,4,2,0,9,10,5,3] [] [] t118090 = true := by
  dsimp only [t118090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155559_ok]
  decide +kernel
def t118089 : CertTree := (.dual 8 [(1,p 0x54a41c420c2105162882)] [])
theorem t118089_ok : checkTreeNode 11 72 11 [1,0,7,4,2,10,9,0,5,3] [] [] t118089 = true := by
  decide +kernel
def t118088 : CertTree := (.conflictDup 0 2 2 4)
theorem t118088_ok : checkTreeNode 11 72 11 [1,10,7,4,2,0,9,0,5,3] [] [] t118088 = true := by
  decide +kernel
def t118087 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t118087_ok : checkTreeNode 11 72 11 [1,0,7,4,2,0,9,0,5,3] [10] [] t118087 = true := by
  decide +kernel
def t118086 : CertTree := (.branch false t155555 [(2,t155556),(5,t155557),(6,t155558)])
theorem t118086_ok : checkTreeNode 11 72 11 [1,8,0,4,2,0,0,5,7,3] [] [] t118086 = true := by
  dsimp only [t118086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155555_ok,t155556_ok,t155557_ok,t155558_ok]
  decide +kernel
def t118085 : CertTree := (.advance 8 10 t155554)
theorem t118085_ok : checkTreeNode 11 72 11 [1,9,0,4,2,0,7,5,8,3] [] [] t118085 = true := by
  dsimp only [t118085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155554_ok]
  decide +kernel
def t118084 : CertTree := (.branch false t155551 [(2,t155552),(5,t155553)])
theorem t118084_ok : checkTreeNode 11 72 11 [1,8,0,4,2,0,7,5,10,3] [] [] t118084 = true := by
  dsimp only [t118084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155551_ok,t155552_ok,t155553_ok]
  decide +kernel
def t118083 : CertTree := (.conflictDup 4 6 6 8)
theorem t118083_ok : checkTreeNode 11 72 11 [1,8,0,4,2,10,7,5,0,3] [] [] t118083 = true := by
  decide +kernel
def t118082 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t118082_ok : checkTreeNode 11 72 11 [1,8,10,4,2,0,7,5,0,3] [] [] t118082 = true := by
  decide +kernel
def t118081 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t118081_ok : checkTreeNode 11 72 11 [1,8,0,4,2,0,7,5,0,3] [10] [] t118081 = true := by
  decide +kernel
def t118080 : CertTree := (.branch false t155548 [(2,t155549),(5,t155550)])
theorem t118080_ok : checkTreeNode 11 72 11 [1,7,0,4,2,0,10,5,9,3] [] [] t118080 = true := by
  dsimp only [t118080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155548_ok,t155549_ok,t155550_ok]
  decide +kernel
def t118079 : CertTree := (.conflictDup 4 6 8 10)
theorem t118079_ok : checkTreeNode 11 72 11 [1,7,0,4,2,10,0,5,9,3] [] [] t118079 = true := by
  decide +kernel
def t118078 : CertTree := (.conflictDup 1 3 7 10)
theorem t118078_ok : checkTreeNode 11 72 11 [1,7,10,4,2,0,0,5,9,3] [] [] t118078 = true := by
  decide +kernel
def t118077 : CertTree := (.dual 9998 [(833,p 0x153c731439882c518828c2),(2500,p 0xf34631418c6),(1667,p 0x39ce)] [])
theorem t118077_ok : checkTreeNode 11 72 11 [1,7,0,4,2,0,0,5,9,3] [10] [] t118077 = true := by
  decide +kernel
def t118076 : CertTree := (.branch false t155545 [(2,t155546),(5,t155547)])
theorem t118076_ok : checkTreeNode 11 72 11 [1,7,0,4,2,0,9,5,10,3] [] [] t118076 = true := by
  dsimp only [t118076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155545_ok,t155546_ok,t155547_ok]
  decide +kernel
def t118075 : CertTree := (.branch false t155542 [(2,t155543),(8,t155544)])
theorem t118075_ok : checkTreeNode 11 72 11 [1,7,0,4,2,10,9,5,0,3] [] [] t118075 = true := by
  dsimp only [t118075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155542_ok,t155543_ok,t155544_ok]
  decide +kernel
def t118074 : CertTree := (.conflictDup 2 4 6 8)
theorem t118074_ok : checkTreeNode 11 72 11 [1,7,10,4,2,0,9,5,0,3] [] [] t118074 = true := by
  decide +kernel
def t118073 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t118073_ok : checkTreeNode 11 72 11 [1,7,0,4,2,0,9,5,0,3] [10] [] t118073 = true := by
  decide +kernel
def t118072 : CertTree := (.conflictDup 3 6 7 9)
theorem t118072_ok : checkTreeNode 11 72 11 [1,7,0,4,2,9,0,5,10,3] [] [] t118072 = true := by
  decide +kernel
def t118071 : CertTree := (.conflictDup 3 6 6 8)
theorem t118071_ok : checkTreeNode 11 72 11 [1,7,0,4,2,9,10,5,0,3] [] [] t118071 = true := by
  decide +kernel
def t118070 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t118070_ok : checkTreeNode 11 72 11 [1,7,10,4,2,9,0,5,0,3] [] [] t118070 = true := by
  decide +kernel
def t118069 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t118069_ok : checkTreeNode 11 72 11 [1,7,0,4,2,9,0,5,0,3] [10] [] t118069 = true := by
  decide +kernel
def t118068 : CertTree := (.branch false t155538 [(2,t155539),(5,t155540),(7,t155541)])
theorem t118068_ok : checkTreeNode 11 72 11 [1,8,0,4,2,0,5,0,7,3] [] [] t118068 = true := by
  dsimp only [t118068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155538_ok,t155539_ok,t155540_ok,t155541_ok]
  decide +kernel
def t118067 : CertTree := (.advance 8 10 t155537)
theorem t118067_ok : checkTreeNode 11 72 11 [1,9,0,4,2,0,5,7,8,3] [] [] t118067 = true := by
  dsimp only [t118067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155537_ok]
  decide +kernel
def t118066 : CertTree := (.branch false t155534 [(2,t155535),(5,t155536)])
theorem t118066_ok : checkTreeNode 11 72 11 [1,8,0,4,2,0,5,7,10,3] [] [] t118066 = true := by
  dsimp only [t118066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155534_ok,t155535_ok,t155536_ok]
  decide +kernel
def t118065 : CertTree := (.conflictDup 4 6 6 8)
theorem t118065_ok : checkTreeNode 11 72 11 [1,8,0,4,2,10,5,7,0,3] [] [] t118065 = true := by
  decide +kernel
def t118064 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t118064_ok : checkTreeNode 11 72 11 [1,8,10,4,2,0,5,7,0,3] [] [] t118064 = true := by
  decide +kernel
def t118063 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t118063_ok : checkTreeNode 11 72 11 [1,8,0,4,2,0,5,7,0,3] [10] [] t118063 = true := by
  decide +kernel
def t118062 : CertTree := (.branch false t155531 [(2,t155532),(5,t155533)])
theorem t118062_ok : checkTreeNode 11 72 11 [1,7,0,4,2,0,5,10,9,3] [] [] t118062 = true := by
  dsimp only [t118062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155531_ok,t155532_ok,t155533_ok]
  decide +kernel
def t118061 : CertTree := (.conflictDup 4 6 8 10)
theorem t118061_ok : checkTreeNode 11 72 11 [1,7,0,4,2,10,5,0,9,3] [] [] t118061 = true := by
  decide +kernel
def t118060 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t118060_ok : checkTreeNode 11 72 11 [1,7,10,4,2,0,5,0,9,3] [] [] t118060 = true := by
  decide +kernel
def t118059 : CertTree := (.dual 10 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x421034631418c6)] [])
theorem t118059_ok : checkTreeNode 11 72 11 [1,7,0,4,2,0,5,0,9,3] [10] [] t118059 = true := by
  decide +kernel
def t118058 : CertTree := (.branch false t155528 [(2,t155529),(5,t155530)])
theorem t118058_ok : checkTreeNode 11 72 11 [1,7,0,4,2,0,5,9,10,3] [] [] t118058 = true := by
  dsimp only [t118058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155528_ok,t155529_ok,t155530_ok]
  decide +kernel
def t118057 : CertTree := (.branch false t155525 [(2,t155526),(8,t155527)])
theorem t118057_ok : checkTreeNode 11 72 11 [1,7,0,4,2,10,5,9,0,3] [] [] t118057 = true := by
  dsimp only [t118057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155525_ok,t155526_ok,t155527_ok]
  decide +kernel
def t118056 : CertTree := (.conflictDup 2 4 6 8)
theorem t118056_ok : checkTreeNode 11 72 11 [1,7,10,4,2,0,5,9,0,3] [] [] t118056 = true := by
  decide +kernel
def t118055 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t118055_ok : checkTreeNode 11 72 11 [1,7,0,4,2,0,5,9,0,3] [10] [] t118055 = true := by
  decide +kernel
def t118054 : CertTree := (.advance 4 6 t155524)
theorem t118054_ok : checkTreeNode 11 72 11 [1,7,0,4,2,9,5,0,10,3] [] [] t118054 = true := by
  dsimp only [t118054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155524_ok]
  decide +kernel
def t118053 : CertTree := (.conflictDup 3 6 6 8)
theorem t118053_ok : checkTreeNode 11 72 11 [1,7,0,4,2,9,5,10,0,3] [] [] t118053 = true := by
  decide +kernel
def t118052 : CertTree := (.conflictDup 2 4 5 7)
theorem t118052_ok : checkTreeNode 11 72 11 [1,7,10,4,2,9,5,0,0,3] [] [] t118052 = true := by
  decide +kernel
def t118051 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t118051_ok : checkTreeNode 11 72 11 [1,7,0,4,2,9,5,0,0,3] [10] [] t118051 = true := by
  decide +kernel
def t79581 : CertTree := (.branch false t118114 [(1,t118115),(2,t118116),(5,t118117)])
theorem t79581_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,9,7,5,3] [] [] t79581 = true := by
  dsimp only [t79581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118114_ok,t118115_ok,t118116_ok,t118117_ok]
  decide +kernel
def t79580 : CertTree := (.conflictDup 3 6 7 10)
theorem t79580_ok : checkTreeNode 11 72 10 [1,0,0,4,2,9,0,7,5,3] [] [] t79580 = true := by
  decide +kernel
def t79579 : CertTree := (.conflictDup 2 5 7 10)
theorem t79579_ok : checkTreeNode 11 72 10 [1,0,9,4,2,0,0,7,5,3] [] [] t79579 = true := by
  decide +kernel
def t79578 : CertTree := (.advance 0 2 t118113)
theorem t79578_ok : checkTreeNode 11 72 10 [1,9,0,4,2,0,0,7,5,3] [] [] t79578 = true := by
  dsimp only [t79578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118113_ok]
  decide +kernel
def t79577 : CertTree := (.dual 8 [(1,p 0x2a88e62863105922082),(1,p 0xf34631438a1082)] [])
theorem t79577_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,0,7,5,3] [9] [] t79577 = true := by
  decide +kernel
def t79576 : CertTree := (.branch false t118109 [(1,t118110),(2,t118111),(5,t118112)])
theorem t79576_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,7,9,5,3] [] [] t79576 = true := by
  dsimp only [t79576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118109_ok,t118110_ok,t118111_ok,t118112_ok]
  decide +kernel
def t79575 : CertTree := (.branch false t118105 [(1,t118106),(2,t118107),(7,t118108)])
theorem t79575_ok : checkTreeNode 11 72 10 [1,0,0,4,2,9,7,0,5,3] [] [] t79575 = true := by
  dsimp only [t79575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118105_ok,t118106_ok,t118107_ok,t118108_ok]
  decide +kernel
def t79574 : CertTree := (.branch false t118101 [(1,t118102),(5,t118103),(7,t118104)])
theorem t79574_ok : checkTreeNode 11 72 10 [1,0,9,4,2,0,7,0,5,3] [] [] t79574 = true := by
  dsimp only [t79574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118101_ok,t118102_ok,t118103_ok,t118104_ok]
  decide +kernel
def t79573 : CertTree := (.advance 0 2 t118100)
theorem t79573_ok : checkTreeNode 11 72 10 [1,9,0,4,2,0,7,0,5,3] [] [] t79573 = true := by
  dsimp only [t79573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118100_ok]
  decide +kernel
def t79572 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t79572_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,7,0,5,3] [9] [] t79572 = true := by
  decide +kernel
def t79571 : CertTree := (.branch false t118095 [(1,t118096),(2,t118097),(6,t118098),(7,t118099)])
theorem t79571_ok : checkTreeNode 11 72 10 [1,0,0,4,2,7,0,0,5,3] [] [] t79571 = true := by
  dsimp only [t79571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118095_ok,t118096_ok,t118097_ok,t118098_ok,t118099_ok]
  decide +kernel
def t79570 : CertTree := (.branch false t118091 [(1,t118092),(5,t118093),(6,t118094)])
theorem t79570_ok : checkTreeNode 11 72 10 [1,0,7,4,2,0,0,9,5,3] [] [] t79570 = true := by
  dsimp only [t79570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118091_ok,t118092_ok,t118093_ok,t118094_ok]
  decide +kernel
def t79569 : CertTree := (.branch false t118087 [(1,t118088),(5,t118089),(7,t118090)])
theorem t79569_ok : checkTreeNode 11 72 10 [1,0,7,4,2,0,9,0,5,3] [] [] t79569 = true := by
  dsimp only [t79569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118087_ok,t118088_ok,t118089_ok,t118090_ok]
  decide +kernel
def t79568 : CertTree := (.conflictDup 2 4 4 6)
theorem t79568_ok : checkTreeNode 11 72 10 [1,0,7,4,2,9,0,0,5,3] [] [] t79568 = true := by
  decide +kernel
def t79567 : CertTree := (.dual 5 [(1,p 0x2a79e318a),(1,p 0x2679a318a)] [])
theorem t79567_ok : checkTreeNode 11 72 10 [1,9,7,4,2,0,0,0,5,3] [] [] t79567 = true := by
  decide +kernel
def t79566 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t79566_ok : checkTreeNode 11 72 10 [1,0,7,4,2,0,0,0,5,3] [9] [] t79566 = true := by
  decide +kernel
def t79565 : CertTree := (.conflictDup 3 6 7 10)
theorem t79565_ok : checkTreeNode 11 72 10 [1,0,0,4,2,9,8,5,7,3] [] [] t79565 = true := by
  decide +kernel
def t79564 : CertTree := (.conflictDup 2 5 7 10)
theorem t79564_ok : checkTreeNode 11 72 10 [1,0,9,4,2,0,8,5,7,3] [] [] t79564 = true := by
  decide +kernel
def t79563 : CertTree := (.conflictDup 0 2 8 10)
theorem t79563_ok : checkTreeNode 11 72 10 [1,9,0,4,2,0,8,5,7,3] [] [] t79563 = true := by
  decide +kernel
def t79562 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t79562_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,8,5,7,3] [9] [] t79562 = true := by
  decide +kernel
def t79561 : CertTree := (.advance 8 10 t118086)
theorem t79561_ok : checkTreeNode 11 72 10 [1,8,0,4,2,0,0,5,7,3] [] [] t79561 = true := by
  dsimp only [t79561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118086_ok]
  decide +kernel
def t79560 : CertTree := (.conflictDup 4 6 8 10)
theorem t79560_ok : checkTreeNode 11 72 10 [1,0,0,4,2,9,7,5,8,3] [] [] t79560 = true := by
  decide +kernel
def t79559 : CertTree := (.conflictDup 2 4 7 9)
theorem t79559_ok : checkTreeNode 11 72 10 [1,0,9,4,2,0,7,5,8,3] [] [] t79559 = true := by
  decide +kernel
def t79558 : CertTree := (.advance 0 2 t118085)
theorem t79558_ok : checkTreeNode 11 72 10 [1,9,0,4,2,0,7,5,8,3] [] [] t79558 = true := by
  dsimp only [t79558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118085_ok]
  decide +kernel
def t79557 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t79557_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,7,5,8,3] [9] [] t79557 = true := by
  decide +kernel
def t79556 : CertTree := (.branch false t118081 [(2,t118082),(5,t118083),(8,t118084)])
theorem t79556_ok : checkTreeNode 11 72 10 [1,8,0,4,2,0,7,5,0,3] [] [] t79556 = true := by
  dsimp only [t79556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118081_ok,t118082_ok,t118083_ok,t118084_ok]
  decide +kernel
def t79555 : CertTree := (.branch false t118077 [(2,t118078),(5,t118079),(6,t118080)])
theorem t79555_ok : checkTreeNode 11 72 10 [1,7,0,4,2,0,0,5,9,3] [] [] t79555 = true := by
  dsimp only [t79555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118077_ok,t118078_ok,t118079_ok,t118080_ok]
  decide +kernel
def t79554 : CertTree := (.branch false t118073 [(2,t118074),(5,t118075),(8,t118076)])
theorem t79554_ok : checkTreeNode 11 72 10 [1,7,0,4,2,0,9,5,0,3] [] [] t79554 = true := by
  dsimp only [t79554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118073_ok,t118074_ok,t118075_ok,t118076_ok]
  decide +kernel
def t79553 : CertTree := (.branch false t118069 [(2,t118070),(6,t118071),(8,t118072)])
theorem t79553_ok : checkTreeNode 11 72 10 [1,7,0,4,2,9,0,5,0,3] [] [] t79553 = true := by
  dsimp only [t79553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118069_ok,t118070_ok,t118071_ok,t118072_ok]
  decide +kernel
def t79552 : CertTree := (.dual 9999 [(278,p 0x1529282a88e62863103186),(833,p 0xa9494154473143188),(278,p 0xa9494113c73143188),(555,p 0x54a4a079e318a)] [])
theorem t79552_ok : checkTreeNode 11 72 10 [1,7,9,4,2,0,0,5,0,3] [] [] t79552 = true := by
  decide +kernel
def t79551 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t79551_ok : checkTreeNode 11 72 10 [1,7,0,4,2,0,0,5,0,3] [9] [] t79551 = true := by
  decide +kernel
def t79550 : CertTree := (.conflictDup 3 6 7 9)
theorem t79550_ok : checkTreeNode 11 72 10 [1,0,0,4,2,9,5,8,7,3] [] [] t79550 = true := by
  decide +kernel
def t79549 : CertTree := (.conflictDup 2 5 7 9)
theorem t79549_ok : checkTreeNode 11 72 10 [1,0,9,4,2,0,5,8,7,3] [] [] t79549 = true := by
  decide +kernel
def t79548 : CertTree := (.conflictDup 0 2 8 10)
theorem t79548_ok : checkTreeNode 11 72 10 [1,9,0,4,2,0,5,8,7,3] [] [] t79548 = true := by
  decide +kernel
def t79547 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t79547_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,5,8,7,3] [9] [] t79547 = true := by
  decide +kernel
def t79546 : CertTree := (.conflictDup 2 5 6 8)
theorem t79546_ok : checkTreeNode 11 72 10 [1,0,8,4,2,0,5,9,7,3] [] [] t79546 = true := by
  decide +kernel
def t79545 : CertTree := (.conflictDup 2 5 5 7)
theorem t79545_ok : checkTreeNode 11 72 10 [1,0,8,4,2,9,5,0,7,3] [] [] t79545 = true := by
  decide +kernel
def t79544 : CertTree := (.conflictDup 0 2 8 10)
theorem t79544_ok : checkTreeNode 11 72 10 [1,9,8,4,2,0,5,0,7,3] [] [] t79544 = true := by
  decide +kernel
def t79543 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t79543_ok : checkTreeNode 11 72 10 [1,0,8,4,2,0,5,0,7,3] [9] [] t79543 = true := by
  decide +kernel
def t79542 : CertTree := (.advance 8 10 t118068)
theorem t79542_ok : checkTreeNode 11 72 10 [1,8,0,4,2,0,5,0,7,3] [] [] t79542 = true := by
  dsimp only [t79542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118068_ok]
  decide +kernel
def t79541 : CertTree := (.conflictDup 4 6 8 10)
theorem t79541_ok : checkTreeNode 11 72 10 [1,0,0,4,2,9,5,7,8,3] [] [] t79541 = true := by
  decide +kernel
def t79540 : CertTree := (.conflictDup 2 5 7 9)
theorem t79540_ok : checkTreeNode 11 72 10 [1,0,9,4,2,0,5,7,8,3] [] [] t79540 = true := by
  decide +kernel
def t79539 : CertTree := (.advance 0 2 t118067)
theorem t79539_ok : checkTreeNode 11 72 10 [1,9,0,4,2,0,5,7,8,3] [] [] t79539 = true := by
  dsimp only [t79539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118067_ok]
  decide +kernel
def t79538 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t79538_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,5,7,8,3] [9] [] t79538 = true := by
  decide +kernel
def t79537 : CertTree := (.branch false t118063 [(2,t118064),(5,t118065),(8,t118066)])
theorem t79537_ok : checkTreeNode 11 72 10 [1,8,0,4,2,0,5,7,0,3] [] [] t79537 = true := by
  dsimp only [t79537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118063_ok,t118064_ok,t118065_ok,t118066_ok]
  decide +kernel
def t79536 : CertTree := (.branch false t118059 [(2,t118060),(5,t118061),(7,t118062)])
theorem t79536_ok : checkTreeNode 11 72 10 [1,7,0,4,2,0,5,0,9,3] [] [] t79536 = true := by
  dsimp only [t79536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118059_ok,t118060_ok,t118061_ok,t118062_ok]
  decide +kernel
def t79535 : CertTree := (.branch false t118055 [(2,t118056),(5,t118057),(8,t118058)])
theorem t79535_ok : checkTreeNode 11 72 10 [1,7,0,4,2,0,5,9,0,3] [] [] t79535 = true := by
  dsimp only [t79535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118055_ok,t118056_ok,t118057_ok,t118058_ok]
  decide +kernel
def t79534 : CertTree := (.branch false t118051 [(2,t118052),(7,t118053),(8,t118054)])
theorem t79534_ok : checkTreeNode 11 72 10 [1,7,0,4,2,9,5,0,0,3] [] [] t79534 = true := by
  dsimp only [t79534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118051_ok,t118052_ok,t118053_ok,t118054_ok]
  decide +kernel
def t79533 : CertTree := (.dual 5 [(1,p 0xaaa420e3c73143188)] [])
theorem t79533_ok : checkTreeNode 11 72 10 [1,7,9,4,2,0,5,0,0,3] [] [] t79533 = true := by
  decide +kernel
def t79532 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t79532_ok : checkTreeNode 11 72 10 [1,7,0,4,2,0,5,0,0,3] [9] [] t79532 = true := by
  decide +kernel
def t46094 : CertTree := (.branch false t79577 [(1,t79578),(2,t79579),(5,t79580),(6,t79581)])
theorem t46094_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,0,7,5,3] [] [] t46094 = true := by
  dsimp only [t46094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79577_ok,t79578_ok,t79579_ok,t79580_ok,t79581_ok]
  decide +kernel
def t46093 : CertTree := (.branch false t79572 [(1,t79573),(2,t79574),(5,t79575),(7,t79576)])
theorem t46093_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,7,0,5,3] [] [] t46093 = true := by
  dsimp only [t46093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79572_ok,t79573_ok,t79574_ok,t79575_ok,t79576_ok]
  decide +kernel
def t46092 : CertTree := (.advance 4 6 t79571)
theorem t46092_ok : checkTreeNode 11 72 9 [1,0,0,4,2,7,0,0,5,3] [] [] t46092 = true := by
  dsimp only [t46092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79571_ok]
  decide +kernel
def t46091 : CertTree := (.branch false t79566 [(1,t79567),(5,t79568),(6,t79569),(7,t79570)])
theorem t46091_ok : checkTreeNode 11 72 9 [1,0,7,4,2,0,0,0,5,3] [] [] t46091 = true := by
  dsimp only [t46091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79566_ok,t79567_ok,t79568_ok,t79569_ok,t79570_ok]
  decide +kernel
def t46090 : CertTree := (.branch false t79562 [(1,t79563),(2,t79564),(5,t79565)])
theorem t46090_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,8,5,7,3] [] [] t46090 = true := by
  dsimp only [t46090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79562_ok,t79563_ok,t79564_ok,t79565_ok]
  decide +kernel
def t46089 : CertTree := (.conflictDup 4 6 8 10)
theorem t46089_ok : checkTreeNode 11 72 9 [1,0,0,4,2,8,0,5,7,3] [] [] t46089 = true := by
  decide +kernel
def t46088 : CertTree := (.conflictDup 2 4 7 9)
theorem t46088_ok : checkTreeNode 11 72 9 [1,0,8,4,2,0,0,5,7,3] [] [] t46088 = true := by
  decide +kernel
def t46087 : CertTree := (.advance 0 2 t79561)
theorem t46087_ok : checkTreeNode 11 72 9 [1,8,0,4,2,0,0,5,7,3] [] [] t46087 = true := by
  dsimp only [t46087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79561_ok]
  decide +kernel
def t46086 : CertTree := (.dual 8 [(1,p 0x2a88e62863105922082),(1,p 0xf34631438a1082)] [])
theorem t46086_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,0,5,7,3] [8] [] t46086 = true := by
  decide +kernel
def t46085 : CertTree := (.branch false t79557 [(1,t79558),(2,t79559),(5,t79560)])
theorem t46085_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,7,5,8,3] [] [] t46085 = true := by
  dsimp only [t46085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79557_ok,t79558_ok,t79559_ok,t79560_ok]
  decide +kernel
def t46084 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t46084_ok : checkTreeNode 11 72 9 [1,0,0,4,2,8,7,5,0,3] [] [] t46084 = true := by
  decide +kernel
def t46083 : CertTree := (.conflictDup 2 4 6 8)
theorem t46083_ok : checkTreeNode 11 72 9 [1,0,8,4,2,0,7,5,0,3] [] [] t46083 = true := by
  decide +kernel
def t46082 : CertTree := (.advance 0 2 t79556)
theorem t46082_ok : checkTreeNode 11 72 9 [1,8,0,4,2,0,7,5,0,3] [] [] t46082 = true := by
  dsimp only [t46082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79556_ok]
  decide +kernel
def t46081 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t46081_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,7,5,0,3] [8] [] t46081 = true := by
  decide +kernel
def t46080 : CertTree := (.conflictDup 3 6 7 9)
theorem t46080_ok : checkTreeNode 11 72 9 [1,0,0,4,2,7,0,5,8,3] [] [] t46080 = true := by
  decide +kernel
def t46079 : CertTree := (.conflictDup 3 6 6 8)
theorem t46079_ok : checkTreeNode 11 72 9 [1,0,0,4,2,7,8,5,0,3] [] [] t46079 = true := by
  decide +kernel
def t46078 : CertTree := (.dual 10000 [(714,p 0x54a4a0a92730839441c81ce31a3082),(1072,p 0x2a52501ce70a1082),(357,p 0x52521ce70a1082)] [])
theorem t46078_ok : checkTreeNode 11 72 9 [1,0,8,4,2,7,0,5,0,3] [] [] t46078 = true := by
  decide +kernel
def t46077 : CertTree := (.conflictDup 0 2 4 6)
theorem t46077_ok : checkTreeNode 11 72 9 [1,8,0,4,2,7,0,5,0,3] [] [] t46077 = true := by
  decide +kernel
def t46076 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t46076_ok : checkTreeNode 11 72 9 [1,0,0,4,2,7,0,5,0,3] [8] [] t46076 = true := by
  decide +kernel
def t46075 : CertTree := (.conflictDup 2 4 8 10)
theorem t46075_ok : checkTreeNode 11 72 9 [1,0,7,4,2,0,0,5,8,3] [] [] t46075 = true := by
  decide +kernel
def t46074 : CertTree := (.conflictDup 2 5 6 8)
theorem t46074_ok : checkTreeNode 11 72 9 [1,0,7,4,2,0,8,5,0,3] [] [] t46074 = true := by
  decide +kernel
def t46073 : CertTree := (.dual 10000 [(714,p 0x54a4a0a92730839441c81ce31a3082),(1072,p 0x2a52501ce70a1082),(357,p 0x52521ce70a1082)] [])
theorem t46073_ok : checkTreeNode 11 72 9 [1,0,7,4,2,8,0,5,0,3] [] [] t46073 = true := by
  decide +kernel
def t46072 : CertTree := (.dual 4 [(1,p 0xa9494113c63143188)] [])
theorem t46072_ok : checkTreeNode 11 72 9 [1,8,7,4,2,0,0,5,0,3] [] [] t46072 = true := by
  decide +kernel
def t46071 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t46071_ok : checkTreeNode 11 72 9 [1,0,7,4,2,0,0,5,0,3] [8] [] t46071 = true := by
  decide +kernel
def t46070 : CertTree := (.branch false t79551 [(2,t79552),(5,t79553),(6,t79554),(8,t79555)])
theorem t46070_ok : checkTreeNode 11 72 9 [1,7,0,4,2,0,0,5,0,3] [] [] t46070 = true := by
  dsimp only [t46070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79551_ok,t79552_ok,t79553_ok,t79554_ok,t79555_ok]
  decide +kernel
def t46069 : CertTree := (.branch false t79547 [(1,t79548),(2,t79549),(5,t79550)])
theorem t46069_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,5,8,7,3] [] [] t46069 = true := by
  dsimp only [t46069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79547_ok,t79548_ok,t79549_ok,t79550_ok]
  decide +kernel
def t46068 : CertTree := (.conflictDup 4 6 8 10)
theorem t46068_ok : checkTreeNode 11 72 9 [1,0,0,4,2,8,5,0,7,3] [] [] t46068 = true := by
  decide +kernel
def t46067 : CertTree := (.branch false t79543 [(1,t79544),(5,t79545),(7,t79546)])
theorem t46067_ok : checkTreeNode 11 72 9 [1,0,8,4,2,0,5,0,7,3] [] [] t46067 = true := by
  dsimp only [t46067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79543_ok,t79544_ok,t79545_ok,t79546_ok]
  decide +kernel
def t46066 : CertTree := (.advance 0 2 t79542)
theorem t46066_ok : checkTreeNode 11 72 9 [1,8,0,4,2,0,5,0,7,3] [] [] t46066 = true := by
  dsimp only [t46066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79542_ok]
  decide +kernel
def t46065 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t46065_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,5,0,7,3] [8] [] t46065 = true := by
  decide +kernel
def t46064 : CertTree := (.branch false t79538 [(1,t79539),(2,t79540),(5,t79541)])
theorem t46064_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,5,7,8,3] [] [] t46064 = true := by
  dsimp only [t46064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79538_ok,t79539_ok,t79540_ok,t79541_ok]
  decide +kernel
def t46063 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t46063_ok : checkTreeNode 11 72 9 [1,0,0,4,2,8,5,7,0,3] [] [] t46063 = true := by
  decide +kernel
def t46062 : CertTree := (.conflictDup 2 4 6 8)
theorem t46062_ok : checkTreeNode 11 72 9 [1,0,8,4,2,0,5,7,0,3] [] [] t46062 = true := by
  decide +kernel
def t46061 : CertTree := (.advance 0 2 t79537)
theorem t46061_ok : checkTreeNode 11 72 9 [1,8,0,4,2,0,5,7,0,3] [] [] t46061 = true := by
  dsimp only [t46061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79537_ok]
  decide +kernel
def t46060 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t46060_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,5,7,0,3] [8] [] t46060 = true := by
  decide +kernel
def t46059 : CertTree := (.branch false t79532 [(2,t79533),(5,t79534),(7,t79535),(8,t79536)])
theorem t46059_ok : checkTreeNode 11 72 9 [1,7,0,4,2,0,5,0,0,3] [] [] t46059 = true := by
  dsimp only [t46059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79532_ok,t79533_ok,t79534_ok,t79535_ok,t79536_ok]
  decide +kernel
def t22871 : CertTree := (.advance 8 10 t46094)
theorem t22871_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,0,7,5,3] [] [] t22871 = true := by
  dsimp only [t22871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46094_ok]
  decide +kernel
def t22870 : CertTree := (.advance 8 10 t46093)
theorem t22870_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,7,0,5,3] [] [] t22870 = true := by
  dsimp only [t22870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46093_ok]
  decide +kernel
def t22869 : CertTree := (.advance 8 10 t46092)
theorem t22869_ok : checkTreeNode 11 72 8 [1,0,0,4,2,7,0,0,5,3] [] [] t22869 = true := by
  dsimp only [t22869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46092_ok]
  decide +kernel
def t22868 : CertTree := (.advance 8 10 t46091)
theorem t22868_ok : checkTreeNode 11 72 8 [1,0,7,4,2,0,0,0,5,3] [] [] t22868 = true := by
  dsimp only [t22868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46091_ok]
  decide +kernel
def t22867 : CertTree := (.conflictDup 0 2 8 10)
theorem t22867_ok : checkTreeNode 11 72 8 [1,7,0,4,2,0,0,0,5,3] [] [] t22867 = true := by
  decide +kernel
def t22866 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t22866_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,0,0,5,3] [7] [] t22866 = true := by
  decide +kernel
def t22865 : CertTree := (.branch false t46086 [(1,t46087),(2,t46088),(5,t46089),(6,t46090)])
theorem t22865_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,0,5,7,3] [] [] t22865 = true := by
  dsimp only [t22865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46086_ok,t46087_ok,t46088_ok,t46089_ok,t46090_ok]
  decide +kernel
def t22864 : CertTree := (.branch false t46081 [(1,t46082),(2,t46083),(5,t46084),(8,t46085)])
theorem t22864_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,7,5,0,3] [] [] t22864 = true := by
  dsimp only [t22864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46081_ok,t46082_ok,t46083_ok,t46084_ok,t46085_ok]
  decide +kernel
def t22863 : CertTree := (.branch false t46076 [(1,t46077),(2,t46078),(6,t46079),(8,t46080)])
theorem t22863_ok : checkTreeNode 11 72 8 [1,0,0,4,2,7,0,5,0,3] [] [] t22863 = true := by
  dsimp only [t22863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46076_ok,t46077_ok,t46078_ok,t46079_ok,t46080_ok]
  decide +kernel
def t22862 : CertTree := (.branch false t46071 [(1,t46072),(5,t46073),(6,t46074),(8,t46075)])
theorem t22862_ok : checkTreeNode 11 72 8 [1,0,7,4,2,0,0,5,0,3] [] [] t22862 = true := by
  dsimp only [t22862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46071_ok,t46072_ok,t46073_ok,t46074_ok,t46075_ok]
  decide +kernel
def t22861 : CertTree := (.advance 0 2 t46070)
theorem t22861_ok : checkTreeNode 11 72 8 [1,7,0,4,2,0,0,5,0,3] [] [] t22861 = true := by
  dsimp only [t22861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46070_ok]
  decide +kernel
def t22860 : CertTree := (.dual 8 [(1,p 0x1529282a88e62863105922082),(1,p 0x14948f34631438a1082)] [])
theorem t22860_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,0,5,0,3] [7] [] t22860 = true := by
  decide +kernel
def t22859 : CertTree := (.branch false t46065 [(1,t46066),(2,t46067),(5,t46068),(7,t46069)])
theorem t22859_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,5,0,7,3] [] [] t22859 = true := by
  dsimp only [t22859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46065_ok,t46066_ok,t46067_ok,t46068_ok,t46069_ok]
  decide +kernel
def t22858 : CertTree := (.branch false t46060 [(1,t46061),(2,t46062),(5,t46063),(8,t46064)])
theorem t22858_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,5,7,0,3] [] [] t22858 = true := by
  dsimp only [t22858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46060_ok,t46061_ok,t46062_ok,t46063_ok,t46064_ok]
  decide +kernel
def t22857 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t22857_ok : checkTreeNode 11 72 8 [1,0,0,4,2,7,5,0,0,3] [] [] t22857 = true := by
  decide +kernel
def t22856 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210)] [])
theorem t22856_ok : checkTreeNode 11 72 8 [1,0,7,4,2,0,5,0,0,3] [] [] t22856 = true := by
  decide +kernel
def t22855 : CertTree := (.advance 0 2 t46059)
theorem t22855_ok : checkTreeNode 11 72 8 [1,7,0,4,2,0,5,0,0,3] [] [] t22855 = true := by
  dsimp only [t22855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46059_ok]
  decide +kernel
def t22854 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t22854_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,5,0,0,3] [7] [] t22854 = true := by
  decide +kernel
def t8806 : CertTree := (.branch false t22866 [(1,t22867),(2,t22868),(5,t22869),(6,t22870),(7,t22871)])
theorem t8806_ok : checkTreeNode 11 72 7 [1,0,0,4,2,0,0,0,5,3] [] [] t8806 = true := by
  dsimp only [t8806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22866_ok,t22867_ok,t22868_ok,t22869_ok,t22870_ok,t22871_ok]
  decide +kernel
def t8805 : CertTree := (.branch false t22860 [(1,t22861),(2,t22862),(5,t22863),(6,t22864),(8,t22865)])
theorem t8805_ok : checkTreeNode 11 72 7 [1,0,0,4,2,0,0,5,0,3] [] [] t8805 = true := by
  dsimp only [t8805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22860_ok,t22861_ok,t22862_ok,t22863_ok,t22864_ok,t22865_ok]
  decide +kernel
def t8804 : CertTree := (.branch false t22854 [(1,t22855),(2,t22856),(5,t22857),(7,t22858),(8,t22859)])
theorem t8804_ok : checkTreeNode 11 72 7 [1,0,0,4,2,0,5,0,0,3] [] [] t8804 = true := by
  dsimp only [t8804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22854_ok,t22855_ok,t22856_ok,t22857_ok,t22858_ok,t22859_ok]
  decide +kernel
def t2655 : CertTree := (.advance 3 5 t8806)
theorem t2655_ok : checkTreeNode 11 72 6 [1,0,0,4,2,0,0,0,5,3] [] [] t2655 = true := by
  dsimp only [t2655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8806_ok]
  decide +kernel
def t2654 : CertTree := (.advance 3 5 t8805)
theorem t2654_ok : checkTreeNode 11 72 6 [1,0,0,4,2,0,0,5,0,3] [] [] t2654 = true := by
  dsimp only [t2654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8805_ok]
  decide +kernel
def t2653 : CertTree := (.advance 3 5 t8804)
theorem t2653_ok : checkTreeNode 11 72 6 [1,0,0,4,2,0,5,0,0,3] [] [] t2653 = true := by
  dsimp only [t2653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8804_ok]
  decide +kernel
def t2652 : CertTree := (.dual 16 [(1,p 0x1555528e612728839079a3082),(1,p 0x154c739c38a1082),(1,p 0x1544739c38a1082),(1,p 0x54842038a1082)] [])
theorem t2652_ok : checkTreeNode 11 72 6 [1,0,0,4,2,5,0,0,0,3] [] [] t2652 = true := by
  decide +kernel
def t2651 : CertTree := (.dual 10001 [(114,p 0x155554c831439881cc3162882),(1136,p 0x155553c7314398818c3162882),(795,p 0x2a99e318c)] [])
theorem t2651_ok : checkTreeNode 11 72 6 [1,0,5,4,2,0,0,0,0,3] [] [] t2651 = true := by
  decide +kernel
def t2650 : CertTree := (.conflictDup 0 2 3 5)
theorem t2650_ok : checkTreeNode 11 72 6 [1,5,0,4,2,0,0,0,0,3] [] [] t2650 = true := by
  decide +kernel
def t2649 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873106962882),(2,p 0x2aaaa88e62863105922082),(2,p 0x1554f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t2649_ok : checkTreeNode 11 72 6 [1,0,0,4,2,0,0,0,0,3] [5] [] t2649 = true := by
  decide +kernel
def t557 : CertTree := (.branch false t2649 [(1,t2650),(2,t2651),(5,t2652),(6,t2653),(7,t2654),(8,t2655)])
theorem t557_ok : checkTreeNode 11 72 5 [1,0,0,4,2,0,0,0,0,3] [] [] t557 = true := by
  dsimp only [t557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2649_ok,t2650_ok,t2651_ok,t2652_ok,t2653_ok,t2654_ok,t2655_ok]
  decide +kernel
end Pure11L72
