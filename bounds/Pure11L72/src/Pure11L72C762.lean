import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229161 : CertTree := (.conflictDup 1 6 6 10)
theorem t229161_ok : checkTreeNode 11 72 17 [1,4,9,12,3,7,16,11,6,2] [] [] t229161 = true := by
  decide +kernel
def t229160 : CertTree := (.dual 1 [] [])
theorem t229160_ok : checkTreeNode 11 72 17 [1,4,9,12,3,7,0,11,6,2] [16] [] t229160 = true := by
  decide +kernel
def t227038 : CertTree := (.conflictDup 3 6 7 10)
theorem t227038_ok : checkTreeNode 11 72 16 [1,4,13,11,3,9,7,15,6,2] [10] [] t227038 = true := by
  decide +kernel
def t227037 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227037_ok : checkTreeNode 11 72 16 [1,4,13,11,3,9,7,0,6,2] [15,10] [] t227037 = true := by
  decide +kernel
def t227036 : CertTree := (.conflictDup 2 4 7 10)
theorem t227036_ok : checkTreeNode 11 72 16 [1,4,14,9,3,10,7,15,6,2] [11] [] t227036 = true := by
  decide +kernel
def t227035 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227035_ok : checkTreeNode 11 72 16 [1,4,14,9,3,10,7,0,6,2] [15,11] [] t227035 = true := by
  decide +kernel
def t227034 : CertTree := (.conflictDup 4 7 7 9)
theorem t227034_ok : checkTreeNode 11 72 16 [1,4,12,10,3,11,7,15,6,2] [9] [] t227034 = true := by
  decide +kernel
def t227033 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227033_ok : checkTreeNode 11 72 16 [1,4,12,10,3,11,7,0,6,2] [15,9] [] t227033 = true := by
  decide +kernel
def t227032 : CertTree := (.conflictDup 3 6 7 9)
theorem t227032_ok : checkTreeNode 11 72 16 [1,4,13,11,3,7,9,15,6,2] [12] [] t227032 = true := by
  decide +kernel
def t227031 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227031_ok : checkTreeNode 11 72 16 [1,4,13,11,3,7,9,0,6,2] [15,12] [] t227031 = true := by
  decide +kernel
def t227030 : CertTree := (.branch false t229160 [(6,t229161)])
theorem t227030_ok : checkTreeNode 11 72 16 [1,4,9,12,3,7,0,11,6,2] [] [] t227030 = true := by
  dsimp only [t227030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229160_ok,t229161_ok]
  decide +kernel
def t227029 : CertTree := (.conflictDup 2 4 7 9)
theorem t227029_ok : checkTreeNode 11 72 16 [1,4,7,14,3,10,9,15,6,2] [] [] t227029 = true := by
  decide +kernel
def t227028 : CertTree := (.dual 1 [] [])
theorem t227028_ok : checkTreeNode 11 72 16 [1,4,7,14,3,10,9,0,6,2] [15] [] t227028 = true := by
  decide +kernel
def t223003 : CertTree := (.conflictDup 3 6 7 10)
theorem t223003_ok : checkTreeNode 11 72 15 [1,4,0,10,3,9,7,14,6,2] [11] [] t223003 = true := by
  decide +kernel
def t223002 : CertTree := (.conflictDup 0 3 4 7)
theorem t223002_ok : checkTreeNode 11 72 15 [1,4,14,10,3,9,7,0,6,2] [11] [] t223002 = true := by
  decide +kernel
def t223001 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223001_ok : checkTreeNode 11 72 15 [1,4,0,10,3,9,7,0,6,2] [14,11] [] t223001 = true := by
  decide +kernel
def t223000 : CertTree := (.branch false t227037 [(7,t227038)])
theorem t223000_ok : checkTreeNode 11 72 15 [1,4,13,11,3,9,7,0,6,2] [10] [] t223000 = true := by
  dsimp only [t223000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227037_ok,t227038_ok]
  decide +kernel
def t222999 : CertTree := (.conflictDup 3 6 7 10)
theorem t222999_ok : checkTreeNode 11 72 15 [1,4,0,9,3,10,7,14,6,2] [11] [] t222999 = true := by
  decide +kernel
def t222998 : CertTree := (.branch false t227035 [(7,t227036)])
theorem t222998_ok : checkTreeNode 11 72 15 [1,4,14,9,3,10,7,0,6,2] [11] [] t222998 = true := by
  dsimp only [t222998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227035_ok,t227036_ok]
  decide +kernel
def t222997 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222997_ok : checkTreeNode 11 72 15 [1,4,0,9,3,10,7,0,6,2] [14,11] [] t222997 = true := by
  decide +kernel
def t222996 : CertTree := (.conflictDup 0 3 7 10)
theorem t222996_ok : checkTreeNode 11 72 15 [1,4,14,9,3,13,7,11,6,2] [10] [] t222996 = true := by
  decide +kernel
def t222995 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222995_ok : checkTreeNode 11 72 15 [1,4,0,9,3,13,7,11,6,2] [14,10] [] t222995 = true := by
  decide +kernel
def t222994 : CertTree := (.branch false t227033 [(7,t227034)])
theorem t222994_ok : checkTreeNode 11 72 15 [1,4,12,10,3,11,7,0,6,2] [9] [] t222994 = true := by
  dsimp only [t222994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227033_ok,t227034_ok]
  decide +kernel
def t222993 : CertTree := (.branch false t227031 [(7,t227032)])
theorem t222993_ok : checkTreeNode 11 72 15 [1,4,13,11,3,7,9,0,6,2] [12] [] t222993 = true := by
  dsimp only [t222993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227031_ok,t227032_ok]
  decide +kernel
def t222992 : CertTree := (.conflictDup 3 6 7 10)
theorem t222992_ok : checkTreeNode 11 72 15 [1,4,13,12,3,7,9,14,6,2] [11] [] t222992 = true := by
  decide +kernel
def t222991 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222991_ok : checkTreeNode 11 72 15 [1,4,13,12,3,7,9,0,6,2] [14,11] [] t222991 = true := by
  decide +kernel
def t222990 : CertTree := (.advance 3 5 t227030)
theorem t222990_ok : checkTreeNode 11 72 15 [1,4,9,12,3,7,0,11,6,2] [] [] t222990 = true := by
  dsimp only [t222990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227030_ok]
  decide +kernel
def t222989 : CertTree := (.conflictDup 1 5 6 10)
theorem t222989_ok : checkTreeNode 11 72 15 [1,4,14,7,3,13,11,9,6,2] [12] [] t222989 = true := by
  decide +kernel
def t222988 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222988_ok : checkTreeNode 11 72 15 [1,4,0,7,3,13,11,9,6,2] [14,12] [] t222988 = true := by
  decide +kernel
def t222987 : CertTree := (.conflictDup 0 5 6 10)
theorem t222987_ok : checkTreeNode 11 72 15 [1,4,14,7,3,13,12,9,6,2] [11] [] t222987 = true := by
  decide +kernel
def t222986 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222986_ok : checkTreeNode 11 72 15 [1,4,0,7,3,13,12,9,6,2] [14,11] [] t222986 = true := by
  decide +kernel
def t222985 : CertTree := (.conflictDup 0 3 7 10)
theorem t222985_ok : checkTreeNode 11 72 15 [1,4,14,7,3,12,9,11,6,2] [13] [] t222985 = true := by
  decide +kernel
def t222984 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222984_ok : checkTreeNode 11 72 15 [1,4,0,7,3,12,9,11,6,2] [14,13] [] t222984 = true := by
  decide +kernel
def t222983 : CertTree := (.conflictDup 0 3 7 10)
theorem t222983_ok : checkTreeNode 11 72 15 [1,4,14,7,3,13,9,11,6,2] [12] [] t222983 = true := by
  decide +kernel
def t222982 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222982_ok : checkTreeNode 11 72 15 [1,4,0,7,3,13,9,11,6,2] [14,12] [] t222982 = true := by
  decide +kernel
def t222981 : CertTree := (.conflictDup 1 3 7 9)
theorem t222981_ok : checkTreeNode 11 72 15 [1,4,14,7,3,13,9,12,6,2] [11] [] t222981 = true := by
  decide +kernel
def t222980 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222980_ok : checkTreeNode 11 72 15 [1,4,0,7,3,13,9,12,6,2] [14,11] [] t222980 = true := by
  decide +kernel
def t222979 : CertTree := (.conflictDup 3 5 7 10)
theorem t222979_ok : checkTreeNode 11 72 15 [1,4,7,14,3,13,10,9,6,2] [] [] t222979 = true := by
  decide +kernel
def t222978 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t222978_ok : checkTreeNode 11 72 15 [1,4,7,0,3,13,10,9,6,2] [14] [] t222978 = true := by
  decide +kernel
def t222977 : CertTree := (.conflictDup 4 7 7 10)
theorem t222977_ok : checkTreeNode 11 72 15 [1,4,7,0,3,10,9,14,6,2] [] [] t222977 = true := by
  decide +kernel
def t222976 : CertTree := (.branch false t227028 [(7,t227029)])
theorem t222976_ok : checkTreeNode 11 72 15 [1,4,7,14,3,10,9,0,6,2] [] [] t222976 = true := by
  dsimp only [t222976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227028_ok,t227029_ok]
  decide +kernel
def t222975 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t222975_ok : checkTreeNode 11 72 15 [1,4,7,0,3,10,9,0,6,2] [14] [] t222975 = true := by
  decide +kernel
def t222974 : CertTree := (.conflictDup 0 4 7 10)
theorem t222974_ok : checkTreeNode 11 72 15 [1,4,7,10,3,0,9,14,6,2] [] [] t222974 = true := by
  decide +kernel
def t222973 : CertTree := (.conflictDup 2 4 4 6)
theorem t222973_ok : checkTreeNode 11 72 15 [1,4,7,10,3,14,9,0,6,2] [] [] t222973 = true := by
  decide +kernel
def t222972 : CertTree := (.dual 1 [] [])
theorem t222972_ok : checkTreeNode 11 72 15 [1,4,7,10,3,0,9,0,6,2] [14] [] t222972 = true := by
  decide +kernel
def t213558 : CertTree := (.branch false t223001 [(2,t223002),(7,t223003)])
theorem t213558_ok : checkTreeNode 11 72 14 [1,4,0,10,3,9,7,0,6,2] [11] [] t213558 = true := by
  dsimp only [t213558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223001_ok,t223002_ok,t223003_ok]
  decide +kernel
def t213557 : CertTree := (.conflictDup 4 7 7 9)
theorem t213557_ok : checkTreeNode 11 72 14 [1,4,0,11,3,9,7,13,6,2] [10] [] t213557 = true := by
  decide +kernel
def t213556 : CertTree := (.advance 3 5 t223000)
theorem t213556_ok : checkTreeNode 11 72 14 [1,4,13,11,3,9,7,0,6,2] [10] [] t213556 = true := by
  dsimp only [t213556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223000_ok]
  decide +kernel
def t213555 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213555_ok : checkTreeNode 11 72 14 [1,4,0,11,3,9,7,0,6,2] [13,10] [] t213555 = true := by
  decide +kernel
def t213554 : CertTree := (.conflictDup 4 6 7 9)
theorem t213554_ok : checkTreeNode 11 72 14 [1,4,0,9,3,13,7,10,6,2] [11] [] t213554 = true := by
  decide +kernel
def t213553 : CertTree := (.conflictDup 0 3 7 10)
theorem t213553_ok : checkTreeNode 11 72 14 [1,4,13,9,3,0,7,10,6,2] [11] [] t213553 = true := by
  decide +kernel
def t213552 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213552_ok : checkTreeNode 11 72 14 [1,4,0,9,3,0,7,10,6,2] [13,11] [] t213552 = true := by
  decide +kernel
def t213551 : CertTree := (.branch false t222997 [(2,t222998),(7,t222999)])
theorem t213551_ok : checkTreeNode 11 72 14 [1,4,0,9,3,10,7,0,6,2] [11] [] t213551 = true := by
  dsimp only [t213551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222997_ok,t222998_ok,t222999_ok]
  decide +kernel
def t213550 : CertTree := (.branch false t222995 [(2,t222996)])
theorem t213550_ok : checkTreeNode 11 72 14 [1,4,0,9,3,13,7,11,6,2] [10] [] t213550 = true := by
  dsimp only [t213550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222995_ok,t222996_ok]
  decide +kernel
def t213549 : CertTree := (.conflictDup 1 3 7 9)
theorem t213549_ok : checkTreeNode 11 72 14 [1,4,13,9,3,0,7,11,6,2] [10] [] t213549 = true := by
  decide +kernel
def t213548 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213548_ok : checkTreeNode 11 72 14 [1,4,0,9,3,0,7,11,6,2] [13,10] [] t213548 = true := by
  decide +kernel
def t213547 : CertTree := (.conflictDup 4 7 7 10)
theorem t213547_ok : checkTreeNode 11 72 14 [1,4,0,9,3,11,7,13,6,2] [10] [] t213547 = true := by
  decide +kernel
def t213546 : CertTree := (.conflictDup 0 3 5 7)
theorem t213546_ok : checkTreeNode 11 72 14 [1,4,13,9,3,11,7,0,6,2] [10] [] t213546 = true := by
  decide +kernel
def t213545 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213545_ok : checkTreeNode 11 72 14 [1,4,0,9,3,11,7,0,6,2] [13,10] [] t213545 = true := by
  decide +kernel
def t213544 : CertTree := (.conflictDup 0 3 7 10)
theorem t213544_ok : checkTreeNode 11 72 14 [1,4,13,11,3,12,7,10,6,2] [9] [] t213544 = true := by
  decide +kernel
def t213543 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t213543_ok : checkTreeNode 11 72 14 [1,4,0,11,3,12,7,10,6,2] [13,9] [] t213543 = true := by
  decide +kernel
def t213542 : CertTree := (.advance 4 6 t222994)
theorem t213542_ok : checkTreeNode 11 72 14 [1,4,12,10,3,11,7,0,6,2] [9] [] t213542 = true := by
  dsimp only [t213542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222994_ok]
  decide +kernel
def t213541 : CertTree := (.conflictDup 3 6 7 10)
theorem t213541_ok : checkTreeNode 11 72 14 [1,4,0,11,3,7,9,13,6,2] [12] [] t213541 = true := by
  decide +kernel
def t213540 : CertTree := (.advance 3 5 t222993)
theorem t213540_ok : checkTreeNode 11 72 14 [1,4,13,11,3,7,9,0,6,2] [12] [] t213540 = true := by
  dsimp only [t213540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222993_ok]
  decide +kernel
def t213539 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213539_ok : checkTreeNode 11 72 14 [1,4,0,11,3,7,9,0,6,2] [13,12] [] t213539 = true := by
  decide +kernel
def t213538 : CertTree := (.conflictDup 4 7 7 9)
theorem t213538_ok : checkTreeNode 11 72 14 [1,4,0,12,3,7,9,13,6,2] [11] [] t213538 = true := by
  decide +kernel
def t213537 : CertTree := (.branch false t222991 [(7,t222992)])
theorem t213537_ok : checkTreeNode 11 72 14 [1,4,13,12,3,7,9,0,6,2] [11] [] t213537 = true := by
  dsimp only [t213537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222991_ok,t222992_ok]
  decide +kernel
def t213536 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213536_ok : checkTreeNode 11 72 14 [1,4,0,12,3,7,9,0,6,2] [13,11] [] t213536 = true := by
  decide +kernel
def t213535 : CertTree := (.conflictDup 4 7 7 10)
theorem t213535_ok : checkTreeNode 11 72 14 [1,4,0,9,3,7,11,13,6,2] [] [] t213535 = true := by
  decide +kernel
def t213534 : CertTree := (.conflictDup 0 3 5 7)
theorem t213534_ok : checkTreeNode 11 72 14 [1,4,13,9,3,7,11,0,6,2] [] [] t213534 = true := by
  decide +kernel
def t213533 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t213533_ok : checkTreeNode 11 72 14 [1,4,0,9,3,7,11,0,6,2] [13] [] t213533 = true := by
  decide +kernel
def t213532 : CertTree := (.conflictDup 3 6 7 9)
theorem t213532_ok : checkTreeNode 11 72 14 [1,4,11,9,3,7,0,13,6,2] [] [] t213532 = true := by
  decide +kernel
def t213531 : CertTree := (.conflictDup 2 4 5 7)
theorem t213531_ok : checkTreeNode 11 72 14 [1,4,11,9,3,7,13,0,6,2] [] [] t213531 = true := by
  decide +kernel
def t213530 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t213530_ok : checkTreeNode 11 72 14 [1,4,11,9,3,7,0,0,6,2] [13] [] t213530 = true := by
  decide +kernel
def t213529 : CertTree := (.advance 0 3 t222990)
theorem t213529_ok : checkTreeNode 11 72 14 [1,4,9,12,3,7,0,11,6,2] [] [] t213529 = true := by
  dsimp only [t213529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222990_ok]
  decide +kernel
def t213528 : CertTree := (.branch false t222988 [(2,t222989)])
theorem t213528_ok : checkTreeNode 11 72 14 [1,4,0,7,3,13,11,9,6,2] [12] [] t213528 = true := by
  dsimp only [t213528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222988_ok,t222989_ok]
  decide +kernel
def t213527 : CertTree := (.conflictDup 1 3 7 10)
theorem t213527_ok : checkTreeNode 11 72 14 [1,4,13,7,3,0,11,9,6,2] [12] [] t213527 = true := by
  decide +kernel
def t213526 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213526_ok : checkTreeNode 11 72 14 [1,4,0,7,3,0,11,9,6,2] [13,12] [] t213526 = true := by
  decide +kernel
def t213525 : CertTree := (.branch false t222986 [(2,t222987)])
theorem t213525_ok : checkTreeNode 11 72 14 [1,4,0,7,3,13,12,9,6,2] [11] [] t213525 = true := by
  dsimp only [t213525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222986_ok,t222987_ok]
  decide +kernel
def t213524 : CertTree := (.conflictDup 1 3 7 10)
theorem t213524_ok : checkTreeNode 11 72 14 [1,4,13,7,3,0,12,9,6,2] [11] [] t213524 = true := by
  decide +kernel
def t213523 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213523_ok : checkTreeNode 11 72 14 [1,4,0,7,3,0,12,9,6,2] [13,11] [] t213523 = true := by
  decide +kernel
def t213522 : CertTree := (.conflictDup 1 3 7 9)
theorem t213522_ok : checkTreeNode 11 72 14 [1,4,13,7,3,12,9,11,6,2] [] [] t213522 = true := by
  decide +kernel
def t213521 : CertTree := (.branch false t222984 [(2,t222985)])
theorem t213521_ok : checkTreeNode 11 72 14 [1,4,0,7,3,12,9,11,6,2] [13] [] t213521 = true := by
  dsimp only [t213521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222984_ok,t222985_ok]
  decide +kernel
def t213520 : CertTree := (.branch false t222982 [(2,t222983)])
theorem t213520_ok : checkTreeNode 11 72 14 [1,4,0,7,3,13,9,11,6,2] [12] [] t213520 = true := by
  dsimp only [t213520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222982_ok,t222983_ok]
  decide +kernel
def t213519 : CertTree := (.conflictDup 1 3 7 9)
theorem t213519_ok : checkTreeNode 11 72 14 [1,4,13,7,3,0,9,11,6,2] [12] [] t213519 = true := by
  decide +kernel
def t213518 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213518_ok : checkTreeNode 11 72 14 [1,4,0,7,3,0,9,11,6,2] [13,12] [] t213518 = true := by
  decide +kernel
def t213517 : CertTree := (.conflictDup 3 6 7 10)
theorem t213517_ok : checkTreeNode 11 72 14 [1,4,0,7,3,11,9,13,6,2] [12] [] t213517 = true := by
  decide +kernel
def t213516 : CertTree := (.conflictDup 2 4 5 7)
theorem t213516_ok : checkTreeNode 11 72 14 [1,4,13,7,3,11,9,0,6,2] [12] [] t213516 = true := by
  decide +kernel
def t213515 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213515_ok : checkTreeNode 11 72 14 [1,4,0,7,3,11,9,0,6,2] [13,12] [] t213515 = true := by
  decide +kernel
def t213514 : CertTree := (.branch false t222980 [(2,t222981)])
theorem t213514_ok : checkTreeNode 11 72 14 [1,4,0,7,3,13,9,12,6,2] [11] [] t213514 = true := by
  dsimp only [t213514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222980_ok,t222981_ok]
  decide +kernel
def t213513 : CertTree := (.conflictDup 2 4 7 10)
theorem t213513_ok : checkTreeNode 11 72 14 [1,4,13,7,3,0,9,12,6,2] [11] [] t213513 = true := by
  decide +kernel
def t213512 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213512_ok : checkTreeNode 11 72 14 [1,4,0,7,3,0,9,12,6,2] [13,11] [] t213512 = true := by
  decide +kernel
def t213511 : CertTree := (.conflictDup 5 7 7 10)
theorem t213511_ok : checkTreeNode 11 72 14 [1,4,0,7,3,12,9,13,6,2] [11] [] t213511 = true := by
  decide +kernel
def t213510 : CertTree := (.conflictDup 1 4 4 7)
theorem t213510_ok : checkTreeNode 11 72 14 [1,4,13,7,3,12,9,0,6,2] [11] [] t213510 = true := by
  decide +kernel
def t213509 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213509_ok : checkTreeNode 11 72 14 [1,4,0,7,3,12,9,0,6,2] [13,11] [] t213509 = true := by
  decide +kernel
def t213508 : CertTree := (.conflictDup 3 6 7 9)
theorem t213508_ok : checkTreeNode 11 72 14 [1,4,0,7,3,9,11,13,6,2] [] [] t213508 = true := by
  decide +kernel
def t213507 : CertTree := (.conflictDup 2 4 5 7)
theorem t213507_ok : checkTreeNode 11 72 14 [1,4,13,7,3,9,11,0,6,2] [] [] t213507 = true := by
  decide +kernel
def t213506 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t213506_ok : checkTreeNode 11 72 14 [1,4,0,7,3,9,11,0,6,2] [13] [] t213506 = true := by
  decide +kernel
def t213505 : CertTree := (.conflictDup 2 5 7 10)
theorem t213505_ok : checkTreeNode 11 72 14 [1,4,11,7,3,9,0,13,6,2] [] [] t213505 = true := by
  decide +kernel
def t213504 : CertTree := (.conflictDup 1 4 5 7)
theorem t213504_ok : checkTreeNode 11 72 14 [1,4,11,7,3,9,13,0,6,2] [] [] t213504 = true := by
  decide +kernel
def t213503 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t213503_ok : checkTreeNode 11 72 14 [1,4,11,7,3,9,0,0,6,2] [13] [] t213503 = true := by
  decide +kernel
def t213502 : CertTree := (.branch false t222978 [(3,t222979)])
theorem t213502_ok : checkTreeNode 11 72 14 [1,4,7,0,3,13,10,9,6,2] [] [] t213502 = true := by
  dsimp only [t213502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222978_ok,t222979_ok]
  decide +kernel
def t213501 : CertTree := (.conflictDup 1 5 6 10)
theorem t213501_ok : checkTreeNode 11 72 14 [1,4,7,13,3,0,10,9,6,2] [] [] t213501 = true := by
  decide +kernel
def t213500 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t213500_ok : checkTreeNode 11 72 14 [1,4,7,0,3,0,10,9,6,2] [13] [] t213500 = true := by
  decide +kernel
def t213499 : CertTree := (.conflictDup 4 6 7 9)
theorem t213499_ok : checkTreeNode 11 72 14 [1,4,7,0,3,13,9,10,6,2] [] [] t213499 = true := by
  decide +kernel
def t213498 : CertTree := (.conflictDup 3 5 7 9)
theorem t213498_ok : checkTreeNode 11 72 14 [1,4,7,13,3,0,9,10,6,2] [] [] t213498 = true := by
  decide +kernel
def t213497 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t213497_ok : checkTreeNode 11 72 14 [1,4,7,0,3,0,9,10,6,2] [13] [] t213497 = true := by
  decide +kernel
def t213496 : CertTree := (.branch false t222975 [(3,t222976),(7,t222977)])
theorem t213496_ok : checkTreeNode 11 72 14 [1,4,7,0,3,10,9,0,6,2] [] [] t213496 = true := by
  dsimp only [t213496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222975_ok,t222976_ok,t222977_ok]
  decide +kernel
def t213495 : CertTree := (.branch false t222972 [(5,t222973),(7,t222974)])
theorem t213495_ok : checkTreeNode 11 72 14 [1,4,7,10,3,0,9,0,6,2] [] [] t213495 = true := by
  dsimp only [t213495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222972_ok,t222973_ok,t222974_ok]
  decide +kernel
def t194717 : CertTree := (.conflictDup 4 6 7 9)
theorem t194717_ok : checkTreeNode 11 72 13 [1,4,0,10,3,12,7,9,6,2] [11] [] t194717 = true := by
  decide +kernel
def t194716 : CertTree := (.conflictDup 0 3 7 10)
theorem t194716_ok : checkTreeNode 11 72 13 [1,4,12,10,3,0,7,9,6,2] [11] [] t194716 = true := by
  decide +kernel
def t194715 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194715_ok : checkTreeNode 11 72 13 [1,4,0,10,3,0,7,9,6,2] [12,11] [] t194715 = true := by
  decide +kernel
def t194714 : CertTree := (.conflictDup 4 6 7 9)
theorem t194714_ok : checkTreeNode 11 72 13 [1,4,0,11,3,12,7,9,6,2] [10] [] t194714 = true := by
  decide +kernel
def t194713 : CertTree := (.conflictDup 0 3 7 10)
theorem t194713_ok : checkTreeNode 11 72 13 [1,4,12,11,3,0,7,9,6,2] [10] [] t194713 = true := by
  decide +kernel
def t194712 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194712_ok : checkTreeNode 11 72 13 [1,4,0,11,3,0,7,9,6,2] [12,10] [] t194712 = true := by
  decide +kernel
def t194711 : CertTree := (.advance 3 5 t213558)
theorem t194711_ok : checkTreeNode 11 72 13 [1,4,0,10,3,9,7,0,6,2] [11] [] t194711 = true := by
  dsimp only [t194711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213558_ok]
  decide +kernel
def t194710 : CertTree := (.branch false t213555 [(2,t213556),(7,t213557)])
theorem t194710_ok : checkTreeNode 11 72 13 [1,4,0,11,3,9,7,0,6,2] [10] [] t194710 = true := by
  dsimp only [t194710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213555_ok,t213556_ok,t213557_ok]
  decide +kernel
def t194709 : CertTree := (.branch false t213552 [(2,t213553),(5,t213554)])
theorem t194709_ok : checkTreeNode 11 72 13 [1,4,0,9,3,0,7,10,6,2] [11] [] t194709 = true := by
  dsimp only [t194709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213552_ok,t213553_ok,t213554_ok]
  decide +kernel
def t194708 : CertTree := (.advance 4 6 t213551)
theorem t194708_ok : checkTreeNode 11 72 13 [1,4,0,9,3,10,7,0,6,2] [11] [] t194708 = true := by
  dsimp only [t194708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213551_ok]
  decide +kernel
def t194707 : CertTree := (.branch false t213548 [(2,t213549),(5,t213550)])
theorem t194707_ok : checkTreeNode 11 72 13 [1,4,0,9,3,0,7,11,6,2] [10] [] t194707 = true := by
  dsimp only [t194707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213548_ok,t213549_ok,t213550_ok]
  decide +kernel
def t194706 : CertTree := (.branch false t213545 [(2,t213546),(7,t213547)])
theorem t194706_ok : checkTreeNode 11 72 13 [1,4,0,9,3,11,7,0,6,2] [10] [] t194706 = true := by
  dsimp only [t194706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213545_ok,t213546_ok,t213547_ok]
  decide +kernel
def t194705 : CertTree := (.branch false t213543 [(2,t213544)])
theorem t194705_ok : checkTreeNode 11 72 13 [1,4,0,11,3,12,7,10,6,2] [9] [] t194705 = true := by
  dsimp only [t194705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213543_ok,t213544_ok]
  decide +kernel
def t194704 : CertTree := (.conflictDup 1 3 7 9)
theorem t194704_ok : checkTreeNode 11 72 13 [1,4,12,11,3,0,7,10,6,2] [9] [] t194704 = true := by
  decide +kernel
def t194703 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194703_ok : checkTreeNode 11 72 13 [1,4,0,11,3,0,7,10,6,2] [12,9] [] t194703 = true := by
  decide +kernel
def t194702 : CertTree := (.conflictDup 4 7 7 10)
theorem t194702_ok : checkTreeNode 11 72 13 [1,4,0,11,3,10,7,12,6,2] [9] [] t194702 = true := by
  decide +kernel
def t194701 : CertTree := (.conflictDup 0 3 5 7)
theorem t194701_ok : checkTreeNode 11 72 13 [1,4,12,11,3,10,7,0,6,2] [9] [] t194701 = true := by
  decide +kernel
def t194700 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194700_ok : checkTreeNode 11 72 13 [1,4,0,11,3,10,7,0,6,2] [12,9] [] t194700 = true := by
  decide +kernel
def t194699 : CertTree := (.conflictDup 5 7 7 10)
theorem t194699_ok : checkTreeNode 11 72 13 [1,4,0,10,3,12,7,11,6,2] [9] [] t194699 = true := by
  decide +kernel
def t194698 : CertTree := (.conflictDup 0 3 7 9)
theorem t194698_ok : checkTreeNode 11 72 13 [1,4,12,10,3,0,7,11,6,2] [9] [] t194698 = true := by
  decide +kernel
def t194697 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194697_ok : checkTreeNode 11 72 13 [1,4,0,10,3,0,7,11,6,2] [12,9] [] t194697 = true := by
  decide +kernel
def t194696 : CertTree := (.conflictDup 5 7 7 9)
theorem t194696_ok : checkTreeNode 11 72 13 [1,4,0,10,3,11,7,12,6,2] [9] [] t194696 = true := by
  decide +kernel
def t194695 : CertTree := (.advance 3 5 t213542)
theorem t194695_ok : checkTreeNode 11 72 13 [1,4,12,10,3,11,7,0,6,2] [9] [] t194695 = true := by
  dsimp only [t194695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213542_ok]
  decide +kernel
def t194694 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194694_ok : checkTreeNode 11 72 13 [1,4,0,10,3,11,7,0,6,2] [12,9] [] t194694 = true := by
  decide +kernel
def t194693 : CertTree := (.conflictDup 3 5 7 9)
theorem t194693_ok : checkTreeNode 11 72 13 [1,4,0,12,3,7,11,9,6,2] [] [] t194693 = true := by
  decide +kernel
def t194692 : CertTree := (.conflictDup 0 3 7 10)
theorem t194692_ok : checkTreeNode 11 72 13 [1,4,12,0,3,7,11,9,6,2] [] [] t194692 = true := by
  decide +kernel
def t194691 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t194691_ok : checkTreeNode 11 72 13 [1,4,0,0,3,7,11,9,6,2] [12] [] t194691 = true := by
  decide +kernel
def t194690 : CertTree := (.conflictDup 3 6 6 8)
theorem t194690_ok : checkTreeNode 11 72 13 [1,4,0,11,3,7,12,9,6,2] [] [] t194690 = true := by
  decide +kernel
def t194689 : CertTree := (.conflictDup 0 3 7 10)
theorem t194689_ok : checkTreeNode 11 72 13 [1,4,12,11,3,7,0,9,6,2] [] [] t194689 = true := by
  decide +kernel
def t194688 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t194688_ok : checkTreeNode 11 72 13 [1,4,0,11,3,7,0,9,6,2] [12] [] t194688 = true := by
  decide +kernel
def t194687 : CertTree := (.conflictDup 3 6 6 8)
theorem t194687_ok : checkTreeNode 11 72 13 [1,4,0,11,3,7,9,12,6,2] [] [] t194687 = true := by
  decide +kernel
def t194686 : CertTree := (.conflictDup 1 3 5 7)
theorem t194686_ok : checkTreeNode 11 72 13 [1,4,12,11,3,7,9,0,6,2] [] [] t194686 = true := by
  decide +kernel
def t194685 : CertTree := (.branch false t213539 [(2,t213540),(7,t213541)])
theorem t194685_ok : checkTreeNode 11 72 13 [1,4,0,11,3,7,9,0,6,2] [12] [] t194685 = true := by
  dsimp only [t194685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213539_ok,t213540_ok,t213541_ok]
  decide +kernel
def t194684 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t194684_ok : checkTreeNode 11 72 13 [1,4,0,0,3,7,9,12,6,2] [11] [] t194684 = true := by
  decide +kernel
def t194683 : CertTree := (.branch false t213536 [(2,t213537),(7,t213538)])
theorem t194683_ok : checkTreeNode 11 72 13 [1,4,0,12,3,7,9,0,6,2] [11] [] t194683 = true := by
  dsimp only [t194683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213536_ok,t213537_ok,t213538_ok]
  decide +kernel
def t194682 : CertTree := (.conflictDup 1 3 5 7)
theorem t194682_ok : checkTreeNode 11 72 13 [1,4,12,0,3,7,9,0,6,2] [11] [] t194682 = true := by
  decide +kernel
def t194681 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t194681_ok : checkTreeNode 11 72 13 [1,4,0,0,3,7,9,0,6,2] [12,11] [] t194681 = true := by
  decide +kernel
def t194680 : CertTree := (.branch false t213533 [(2,t213534),(7,t213535)])
theorem t194680_ok : checkTreeNode 11 72 13 [1,4,0,9,3,7,11,0,6,2] [] [] t194680 = true := by
  dsimp only [t194680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213533_ok,t213534_ok,t213535_ok]
  decide +kernel
def t194679 : CertTree := (.branch false t213530 [(6,t213531),(7,t213532)])
theorem t194679_ok : checkTreeNode 11 72 13 [1,4,11,9,3,7,0,0,6,2] [] [] t194679 = true := by
  dsimp only [t194679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213530_ok,t213531_ok,t213532_ok]
  decide +kernel
def t194678 : CertTree := (.conflictDup 5 7 7 10)
theorem t194678_ok : checkTreeNode 11 72 13 [1,4,9,0,3,7,12,11,6,2] [] [] t194678 = true := by
  decide +kernel
def t194677 : CertTree := (.advance 1 3 t213529)
theorem t194677_ok : checkTreeNode 11 72 13 [1,4,9,12,3,7,0,11,6,2] [] [] t194677 = true := by
  dsimp only [t194677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213529_ok]
  decide +kernel
def t194676 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t194676_ok : checkTreeNode 11 72 13 [1,4,9,0,3,7,0,11,6,2] [12] [] t194676 = true := by
  decide +kernel
def t194675 : CertTree := (.conflictDup 5 7 7 9)
theorem t194675_ok : checkTreeNode 11 72 13 [1,4,9,0,3,7,11,12,6,2] [] [] t194675 = true := by
  decide +kernel
def t194674 : CertTree := (.conflictDup 2 4 4 7)
theorem t194674_ok : checkTreeNode 11 72 13 [1,4,9,12,3,7,11,0,6,2] [] [] t194674 = true := by
  decide +kernel
def t194673 : CertTree := (.dual 10000 [(3333,p 0xa4202908),(3334,p 0x2108)] [])
theorem t194673_ok : checkTreeNode 11 72 13 [1,4,9,0,3,7,11,0,6,2] [12] [] t194673 = true := by
  decide +kernel
def t194672 : CertTree := (.conflictDup 4 6 7 9)
theorem t194672_ok : checkTreeNode 11 72 13 [1,4,0,7,3,12,11,9,6,2] [] [] t194672 = true := by
  decide +kernel
def t194671 : CertTree := (.conflictDup 0 3 7 10)
theorem t194671_ok : checkTreeNode 11 72 13 [1,4,12,7,3,0,11,9,6,2] [] [] t194671 = true := by
  decide +kernel
def t194670 : CertTree := (.branch false t213526 [(2,t213527),(5,t213528)])
theorem t194670_ok : checkTreeNode 11 72 13 [1,4,0,7,3,0,11,9,6,2] [12] [] t194670 = true := by
  dsimp only [t194670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213526_ok,t213527_ok,t213528_ok]
  decide +kernel
def t194669 : CertTree := (.conflictDup 3 6 6 8)
theorem t194669_ok : checkTreeNode 11 72 13 [1,4,0,7,3,11,12,9,6,2] [] [] t194669 = true := by
  decide +kernel
def t194668 : CertTree := (.conflictDup 0 3 7 10)
theorem t194668_ok : checkTreeNode 11 72 13 [1,4,12,7,3,11,0,9,6,2] [] [] t194668 = true := by
  decide +kernel
def t194667 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t194667_ok : checkTreeNode 11 72 13 [1,4,0,7,3,11,0,9,6,2] [12] [] t194667 = true := by
  decide +kernel
def t194666 : CertTree := (.branch false t213523 [(2,t213524),(5,t213525)])
theorem t194666_ok : checkTreeNode 11 72 13 [1,4,0,7,3,0,12,9,6,2] [11] [] t194666 = true := by
  dsimp only [t194666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213523_ok,t213524_ok,t213525_ok]
  decide +kernel
def t194665 : CertTree := (.conflictDup 4 6 7 9)
theorem t194665_ok : checkTreeNode 11 72 13 [1,4,0,7,3,12,0,9,6,2] [11] [] t194665 = true := by
  decide +kernel
def t194664 : CertTree := (.conflictDup 0 3 7 10)
theorem t194664_ok : checkTreeNode 11 72 13 [1,4,12,7,3,0,0,9,6,2] [11] [] t194664 = true := by
  decide +kernel
def t194663 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t194663_ok : checkTreeNode 11 72 13 [1,4,0,7,3,0,0,9,6,2] [12,11] [] t194663 = true := by
  decide +kernel
def t194662 : CertTree := (.branch false t213521 [(2,t213522)])
theorem t194662_ok : checkTreeNode 11 72 13 [1,4,0,7,3,12,9,11,6,2] [] [] t194662 = true := by
  dsimp only [t194662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213521_ok,t213522_ok]
  decide +kernel
def t194661 : CertTree := (.conflictDup 2 4 7 10)
theorem t194661_ok : checkTreeNode 11 72 13 [1,4,12,7,3,0,9,11,6,2] [] [] t194661 = true := by
  decide +kernel
def t194660 : CertTree := (.branch false t213518 [(2,t213519),(5,t213520)])
theorem t194660_ok : checkTreeNode 11 72 13 [1,4,0,7,3,0,9,11,6,2] [12] [] t194660 = true := by
  dsimp only [t194660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213518_ok,t213519_ok,t213520_ok]
  decide +kernel
def t194659 : CertTree := (.conflictDup 5 7 7 10)
theorem t194659_ok : checkTreeNode 11 72 13 [1,4,0,7,3,11,9,12,6,2] [] [] t194659 = true := by
  decide +kernel
def t194658 : CertTree := (.conflictDup 1 4 4 7)
theorem t194658_ok : checkTreeNode 11 72 13 [1,4,12,7,3,11,9,0,6,2] [] [] t194658 = true := by
  decide +kernel
def t194657 : CertTree := (.branch false t213515 [(2,t213516),(7,t213517)])
theorem t194657_ok : checkTreeNode 11 72 13 [1,4,0,7,3,11,9,0,6,2] [12] [] t194657 = true := by
  dsimp only [t194657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213515_ok,t213516_ok,t213517_ok]
  decide +kernel
def t194656 : CertTree := (.conflictDup 2 4 7 9)
theorem t194656_ok : checkTreeNode 11 72 13 [1,4,11,7,3,0,9,12,6,2] [] [] t194656 = true := by
  decide +kernel
def t194655 : CertTree := (.conflictDup 2 5 5 7)
theorem t194655_ok : checkTreeNode 11 72 13 [1,4,11,7,3,12,9,0,6,2] [] [] t194655 = true := by
  decide +kernel
def t194654 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t194654_ok : checkTreeNode 11 72 13 [1,4,11,7,3,0,9,0,6,2] [12] [] t194654 = true := by
  decide +kernel
def t194653 : CertTree := (.branch false t213512 [(2,t213513),(5,t213514)])
theorem t194653_ok : checkTreeNode 11 72 13 [1,4,0,7,3,0,9,12,6,2] [11] [] t194653 = true := by
  dsimp only [t194653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213512_ok,t213513_ok,t213514_ok]
  decide +kernel
def t194652 : CertTree := (.branch false t213509 [(2,t213510),(7,t213511)])
theorem t194652_ok : checkTreeNode 11 72 13 [1,4,0,7,3,12,9,0,6,2] [11] [] t194652 = true := by
  dsimp only [t194652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213509_ok,t213510_ok,t213511_ok]
  decide +kernel
def t194651 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t194651_ok : checkTreeNode 11 72 13 [1,4,12,7,3,0,9,0,6,2] [11] [] t194651 = true := by
  decide +kernel
def t194650 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t194650_ok : checkTreeNode 11 72 13 [1,4,0,7,3,0,9,0,6,2] [12,11] [] t194650 = true := by
  decide +kernel
def t194649 : CertTree := (.branch false t213506 [(2,t213507),(7,t213508)])
theorem t194649_ok : checkTreeNode 11 72 13 [1,4,0,7,3,9,11,0,6,2] [] [] t194649 = true := by
  dsimp only [t194649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213506_ok,t213507_ok,t213508_ok]
  decide +kernel
def t194648 : CertTree := (.branch false t213503 [(6,t213504),(7,t213505)])
theorem t194648_ok : checkTreeNode 11 72 13 [1,4,11,7,3,9,0,0,6,2] [] [] t194648 = true := by
  dsimp only [t194648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213503_ok,t213504_ok,t213505_ok]
  decide +kernel
def t194647 : CertTree := (.branch false t213500 [(3,t213501),(5,t213502)])
theorem t194647_ok : checkTreeNode 11 72 13 [1,4,7,0,3,0,10,9,6,2] [] [] t194647 = true := by
  dsimp only [t194647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213500_ok,t213501_ok,t213502_ok]
  decide +kernel
def t194646 : CertTree := (.branch false t213497 [(3,t213498),(5,t213499)])
theorem t194646_ok : checkTreeNode 11 72 13 [1,4,7,0,3,0,9,10,6,2] [] [] t194646 = true := by
  dsimp only [t194646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213497_ok,t213498_ok,t213499_ok]
  decide +kernel
def t194645 : CertTree := (.advance 4 6 t213496)
theorem t194645_ok : checkTreeNode 11 72 13 [1,4,7,0,3,10,9,0,6,2] [] [] t194645 = true := by
  dsimp only [t194645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213496_ok]
  decide +kernel
def t194644 : CertTree := (.advance 3 5 t213495)
theorem t194644_ok : checkTreeNode 11 72 13 [1,4,7,10,3,0,9,0,6,2] [] [] t194644 = true := by
  dsimp only [t194644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213495_ok]
  decide +kernel
def t165921 : CertTree := (.conflictDup 3 6 6 9)
theorem t165921_ok : checkTreeNode 11 72 12 [1,4,0,11,3,9,10,7,6,2] [] [] t165921 = true := by
  decide +kernel
def t165920 : CertTree := (.conflictDup 1 3 7 10)
theorem t165920_ok : checkTreeNode 11 72 12 [1,4,11,0,3,9,10,7,6,2] [] [] t165920 = true := by
  decide +kernel
def t165919 : CertTree := (.dual 10 [(2,p 0xd1c318818c2),(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t165919_ok : checkTreeNode 11 72 12 [1,4,0,0,3,9,10,7,6,2] [11] [] t165919 = true := by
  decide +kernel
def t165918 : CertTree := (.conflictDup 3 6 6 9)
theorem t165918_ok : checkTreeNode 11 72 12 [1,4,0,9,3,11,10,7,6,2] [] [] t165918 = true := by
  decide +kernel
def t165917 : CertTree := (.conflictDup 1 3 7 10)
theorem t165917_ok : checkTreeNode 11 72 12 [1,4,11,9,3,0,10,7,6,2] [] [] t165917 = true := by
  decide +kernel
def t165916 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t165916_ok : checkTreeNode 11 72 12 [1,4,0,9,3,0,10,7,6,2] [11] [] t165916 = true := by
  decide +kernel
def t165915 : CertTree := (.conflictDup 3 6 6 10)
theorem t165915_ok : checkTreeNode 11 72 12 [1,4,0,10,3,11,7,9,6,2] [] [] t165915 = true := by
  decide +kernel
def t165914 : CertTree := (.conflictDup 1 3 7 9)
theorem t165914_ok : checkTreeNode 11 72 12 [1,4,11,10,3,0,7,9,6,2] [] [] t165914 = true := by
  decide +kernel
def t165913 : CertTree := (.branch false t194715 [(2,t194716),(5,t194717)])
theorem t165913_ok : checkTreeNode 11 72 12 [1,4,0,10,3,0,7,9,6,2] [11] [] t165913 = true := by
  dsimp only [t165913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194715_ok,t194716_ok,t194717_ok]
  decide +kernel
def t165912 : CertTree := (.dual 10 [(2,p 0xd1c318818c2),(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t165912_ok : checkTreeNode 11 72 12 [1,4,0,0,3,11,7,9,6,2] [10] [] t165912 = true := by
  decide +kernel
def t165911 : CertTree := (.branch false t194712 [(2,t194713),(5,t194714)])
theorem t165911_ok : checkTreeNode 11 72 12 [1,4,0,11,3,0,7,9,6,2] [10] [] t165911 = true := by
  dsimp only [t165911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194712_ok,t194713_ok,t194714_ok]
  decide +kernel
def t165910 : CertTree := (.conflictDup 1 3 7 9)
theorem t165910_ok : checkTreeNode 11 72 12 [1,4,11,0,3,0,7,9,6,2] [10] [] t165910 = true := by
  decide +kernel
def t165909 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t165909_ok : checkTreeNode 11 72 12 [1,4,0,0,3,0,7,9,6,2] [11,10] [] t165909 = true := by
  decide +kernel
def t165908 : CertTree := (.conflictDup 4 7 7 10)
theorem t165908_ok : checkTreeNode 11 72 12 [1,4,0,10,3,9,7,11,6,2] [] [] t165908 = true := by
  decide +kernel
def t165907 : CertTree := (.conflictDup 0 3 5 7)
theorem t165907_ok : checkTreeNode 11 72 12 [1,4,11,10,3,9,7,0,6,2] [] [] t165907 = true := by
  decide +kernel
def t165906 : CertTree := (.advance 4 6 t194711)
theorem t165906_ok : checkTreeNode 11 72 12 [1,4,0,10,3,9,7,0,6,2] [11] [] t165906 = true := by
  dsimp only [t165906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194711_ok]
  decide +kernel
def t165905 : CertTree := (.conflictDup 4 7 7 10)
theorem t165905_ok : checkTreeNode 11 72 12 [1,4,10,0,3,9,7,11,6,2] [] [] t165905 = true := by
  decide +kernel
def t165904 : CertTree := (.conflictDup 1 3 3 5)
theorem t165904_ok : checkTreeNode 11 72 12 [1,4,10,11,3,9,7,0,6,2] [] [] t165904 = true := by
  decide +kernel
def t165903 : CertTree := (.dual 10001 [(1667,p 0x54841c2908),(3333,p 0x84202908)] [])
theorem t165903_ok : checkTreeNode 11 72 12 [1,4,10,0,3,9,7,0,6,2] [11] [] t165903 = true := by
  decide +kernel
def t165902 : CertTree := (.conflictDup 4 7 7 10)
theorem t165902_ok : checkTreeNode 11 72 12 [1,4,0,0,3,9,7,11,6,2] [10] [] t165902 = true := by
  decide +kernel
def t165901 : CertTree := (.advance 4 6 t194710)
theorem t165901_ok : checkTreeNode 11 72 12 [1,4,0,11,3,9,7,0,6,2] [10] [] t165901 = true := by
  dsimp only [t165901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194710_ok]
  decide +kernel
def t165900 : CertTree := (.conflictDup 0 3 5 7)
theorem t165900_ok : checkTreeNode 11 72 12 [1,4,11,0,3,9,7,0,6,2] [10] [] t165900 = true := by
  decide +kernel
def t165899 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t165899_ok : checkTreeNode 11 72 12 [1,4,0,0,3,9,7,0,6,2] [11,10] [] t165899 = true := by
  decide +kernel
def t165898 : CertTree := (.conflictDup 5 7 7 10)
theorem t165898_ok : checkTreeNode 11 72 12 [1,4,0,9,3,11,7,10,6,2] [] [] t165898 = true := by
  decide +kernel
def t165897 : CertTree := (.conflictDup 0 3 7 9)
theorem t165897_ok : checkTreeNode 11 72 12 [1,4,11,9,3,0,7,10,6,2] [] [] t165897 = true := by
  decide +kernel
def t165896 : CertTree := (.advance 3 5 t194709)
theorem t165896_ok : checkTreeNode 11 72 12 [1,4,0,9,3,0,7,10,6,2] [11] [] t165896 = true := by
  dsimp only [t165896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194709_ok]
  decide +kernel
def t165895 : CertTree := (.conflictDup 5 7 7 9)
theorem t165895_ok : checkTreeNode 11 72 12 [1,4,0,9,3,10,7,11,6,2] [] [] t165895 = true := by
  decide +kernel
def t165894 : CertTree := (.conflictDup 2 4 4 7)
theorem t165894_ok : checkTreeNode 11 72 12 [1,4,11,9,3,10,7,0,6,2] [] [] t165894 = true := by
  decide +kernel
def t165893 : CertTree := (.advance 3 5 t194708)
theorem t165893_ok : checkTreeNode 11 72 12 [1,4,0,9,3,10,7,0,6,2] [11] [] t165893 = true := by
  dsimp only [t165893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194708_ok]
  decide +kernel
def t165892 : CertTree := (.conflictDup 2 4 7 10)
theorem t165892_ok : checkTreeNode 11 72 12 [1,4,10,9,3,0,7,11,6,2] [] [] t165892 = true := by
  decide +kernel
def t165891 : CertTree := (.conflictDup 1 3 4 6)
theorem t165891_ok : checkTreeNode 11 72 12 [1,4,10,9,3,11,7,0,6,2] [] [] t165891 = true := by
  decide +kernel
def t165890 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t165890_ok : checkTreeNode 11 72 12 [1,4,10,9,3,0,7,0,6,2] [11] [] t165890 = true := by
  decide +kernel
def t165889 : CertTree := (.advance 3 5 t194707)
theorem t165889_ok : checkTreeNode 11 72 12 [1,4,0,9,3,0,7,11,6,2] [10] [] t165889 = true := by
  dsimp only [t165889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194707_ok]
  decide +kernel
def t165888 : CertTree := (.advance 3 5 t194706)
theorem t165888_ok : checkTreeNode 11 72 12 [1,4,0,9,3,11,7,0,6,2] [10] [] t165888 = true := by
  dsimp only [t165888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194706_ok]
  decide +kernel
def t165887 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t165887_ok : checkTreeNode 11 72 12 [1,4,11,9,3,0,7,0,6,2] [10] [] t165887 = true := by
  decide +kernel
def t165886 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t165886_ok : checkTreeNode 11 72 12 [1,4,0,9,3,0,7,0,6,2] [11,10] [] t165886 = true := by
  decide +kernel
def t165885 : CertTree := (.conflictDup 5 7 7 10)
theorem t165885_ok : checkTreeNode 11 72 12 [1,4,9,0,3,11,7,10,6,2] [] [] t165885 = true := by
  decide +kernel
def t165884 : CertTree := (.conflictDup 0 4 6 10)
theorem t165884_ok : checkTreeNode 11 72 12 [1,4,9,11,3,0,7,10,6,2] [] [] t165884 = true := by
  decide +kernel
def t165883 : CertTree := (.dual 16 [(1,p 0x3c731458a41852082902),(4,p 0x3c63142908)] [])
theorem t165883_ok : checkTreeNode 11 72 12 [1,4,9,0,3,0,7,10,6,2] [11] [] t165883 = true := by
  decide +kernel
def t165882 : CertTree := (.dual 5 [(1,p 0xf18c5162106),(1,p 0x3463142908)] [])
theorem t165882_ok : checkTreeNode 11 72 12 [1,4,9,0,3,0,7,11,6,2] [10] [] t165882 = true := by
  decide +kernel
def t165881 : CertTree := (.conflictDup 0 3 4 6)
theorem t165881_ok : checkTreeNode 11 72 12 [1,4,9,0,3,11,7,0,6,2] [10] [] t165881 = true := by
  decide +kernel
def t165880 : CertTree := (.conflictDup 0 3 3 5)
theorem t165880_ok : checkTreeNode 11 72 12 [1,4,9,11,3,0,7,0,6,2] [10] [] t165880 = true := by
  decide +kernel
def t165879 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t165879_ok : checkTreeNode 11 72 12 [1,4,9,0,3,0,7,0,6,2] [11,10] [] t165879 = true := by
  decide +kernel
def t165878 : CertTree := (.conflictDup 5 7 7 10)
theorem t165878_ok : checkTreeNode 11 72 12 [1,4,0,0,3,11,7,10,6,2] [9] [] t165878 = true := by
  decide +kernel
def t165877 : CertTree := (.branch false t194703 [(2,t194704),(5,t194705)])
theorem t165877_ok : checkTreeNode 11 72 12 [1,4,0,11,3,0,7,10,6,2] [9] [] t165877 = true := by
  dsimp only [t165877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194703_ok,t194704_ok,t194705_ok]
  decide +kernel
def t165876 : CertTree := (.conflictDup 0 3 7 9)
theorem t165876_ok : checkTreeNode 11 72 12 [1,4,11,0,3,0,7,10,6,2] [9] [] t165876 = true := by
  decide +kernel
def t165875 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t165875_ok : checkTreeNode 11 72 12 [1,4,0,0,3,0,7,10,6,2] [11,9] [] t165875 = true := by
  decide +kernel
def t165874 : CertTree := (.conflictDup 5 7 7 9)
theorem t165874_ok : checkTreeNode 11 72 12 [1,4,0,0,3,10,7,11,6,2] [9] [] t165874 = true := by
  decide +kernel
def t165873 : CertTree := (.branch false t194700 [(2,t194701),(7,t194702)])
theorem t165873_ok : checkTreeNode 11 72 12 [1,4,0,11,3,10,7,0,6,2] [9] [] t165873 = true := by
  dsimp only [t165873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194700_ok,t194701_ok,t194702_ok]
  decide +kernel
def t165872 : CertTree := (.dual 10001 [(1667,p 0x54841c2908),(3333,p 0x84202908)] [])
theorem t165872_ok : checkTreeNode 11 72 12 [1,4,11,0,3,10,7,0,6,2] [9] [] t165872 = true := by
  decide +kernel
def t165871 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t165871_ok : checkTreeNode 11 72 12 [1,4,0,0,3,10,7,0,6,2] [11,9] [] t165871 = true := by
  decide +kernel
def t165870 : CertTree := (.branch false t194697 [(2,t194698),(5,t194699)])
theorem t165870_ok : checkTreeNode 11 72 12 [1,4,0,10,3,0,7,11,6,2] [9] [] t165870 = true := by
  dsimp only [t165870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194697_ok,t194698_ok,t194699_ok]
  decide +kernel
def t165869 : CertTree := (.branch false t194694 [(2,t194695),(7,t194696)])
theorem t165869_ok : checkTreeNode 11 72 12 [1,4,0,10,3,11,7,0,6,2] [9] [] t165869 = true := by
  dsimp only [t165869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194694_ok,t194695_ok,t194696_ok]
  decide +kernel
def t165868 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t165868_ok : checkTreeNode 11 72 12 [1,4,11,10,3,0,7,0,6,2] [9] [] t165868 = true := by
  decide +kernel
def t165867 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t165867_ok : checkTreeNode 11 72 12 [1,4,0,10,3,0,7,0,6,2] [11,9] [] t165867 = true := by
  decide +kernel
def t165866 : CertTree := (.dual 5 [(1,p 0xf18c5162106),(1,p 0x3463142908)] [])
theorem t165866_ok : checkTreeNode 11 72 12 [1,4,10,0,3,0,7,11,6,2] [9] [] t165866 = true := by
  decide +kernel
def t165865 : CertTree := (.conflictDup 1 3 4 6)
theorem t165865_ok : checkTreeNode 11 72 12 [1,4,10,0,3,11,7,0,6,2] [9] [] t165865 = true := by
  decide +kernel
def t165864 : CertTree := (.conflictDup 1 3 3 5)
theorem t165864_ok : checkTreeNode 11 72 12 [1,4,10,11,3,0,7,0,6,2] [9] [] t165864 = true := by
  decide +kernel
def t165863 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t165863_ok : checkTreeNode 11 72 12 [1,4,10,0,3,0,7,0,6,2] [11,9] [] t165863 = true := by
  decide +kernel
def t165862 : CertTree := (.branch false t194691 [(2,t194692),(3,t194693)])
theorem t165862_ok : checkTreeNode 11 72 12 [1,4,0,0,3,7,11,9,6,2] [] [] t165862 = true := by
  dsimp only [t165862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194691_ok,t194692_ok,t194693_ok]
  decide +kernel
def t165861 : CertTree := (.branch false t194688 [(2,t194689),(6,t194690)])
theorem t165861_ok : checkTreeNode 11 72 12 [1,4,0,11,3,7,0,9,6,2] [] [] t165861 = true := by
  dsimp only [t165861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194688_ok,t194689_ok,t194690_ok]
  decide +kernel
def t165860 : CertTree := (.conflictDup 1 3 7 9)
theorem t165860_ok : checkTreeNode 11 72 12 [1,4,11,0,3,7,0,9,6,2] [] [] t165860 = true := by
  decide +kernel
def t165859 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2)] [])
theorem t165859_ok : checkTreeNode 11 72 12 [1,4,0,0,3,7,0,9,6,2] [11] [] t165859 = true := by
  decide +kernel
def t165858 : CertTree := (.conflictDup 4 7 7 10)
theorem t165858_ok : checkTreeNode 11 72 12 [1,4,0,0,3,7,9,11,6,2] [] [] t165858 = true := by
  decide +kernel
def t165857 : CertTree := (.branch false t194685 [(2,t194686),(7,t194687)])
theorem t165857_ok : checkTreeNode 11 72 12 [1,4,0,11,3,7,9,0,6,2] [] [] t165857 = true := by
  dsimp only [t165857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194685_ok,t194686_ok,t194687_ok]
  decide +kernel
def t165856 : CertTree := (.conflictDup 0 3 5 7)
theorem t165856_ok : checkTreeNode 11 72 12 [1,4,11,0,3,7,9,0,6,2] [] [] t165856 = true := by
  decide +kernel
def t165855 : CertTree := (.branch false t194681 [(2,t194682),(3,t194683),(7,t194684)])
theorem t165855_ok : checkTreeNode 11 72 12 [1,4,0,0,3,7,9,0,6,2] [11] [] t165855 = true := by
  dsimp only [t165855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194681_ok,t194682_ok,t194683_ok,t194684_ok]
  decide +kernel
def t165854 : CertTree := (.conflictDup 3 6 7 10)
theorem t165854_ok : checkTreeNode 11 72 12 [1,4,0,9,3,7,0,11,6,2] [] [] t165854 = true := by
  decide +kernel
def t165853 : CertTree := (.advance 3 5 t194680)
theorem t165853_ok : checkTreeNode 11 72 12 [1,4,0,9,3,7,11,0,6,2] [] [] t165853 = true := by
  dsimp only [t165853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194680_ok]
  decide +kernel
def t165852 : CertTree := (.advance 3 5 t194679)
theorem t165852_ok : checkTreeNode 11 72 12 [1,4,11,9,3,7,0,0,6,2] [] [] t165852 = true := by
  dsimp only [t165852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194679_ok]
  decide +kernel
def t165851 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t165851_ok : checkTreeNode 11 72 12 [1,4,0,9,3,7,0,0,6,2] [11] [] t165851 = true := by
  decide +kernel
def t165850 : CertTree := (.branch false t194676 [(3,t194677),(6,t194678)])
theorem t165850_ok : checkTreeNode 11 72 12 [1,4,9,0,3,7,0,11,6,2] [] [] t165850 = true := by
  dsimp only [t165850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194676_ok,t194677_ok,t194678_ok]
  decide +kernel
def t165849 : CertTree := (.branch false t194673 [(3,t194674),(7,t194675)])
theorem t165849_ok : checkTreeNode 11 72 12 [1,4,9,0,3,7,11,0,6,2] [] [] t165849 = true := by
  dsimp only [t165849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194673_ok,t194674_ok,t194675_ok]
  decide +kernel
def t165848 : CertTree := (.conflictDup 0 3 3 5)
theorem t165848_ok : checkTreeNode 11 72 12 [1,4,9,11,3,7,0,0,6,2] [] [] t165848 = true := by
  decide +kernel
def t165847 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t165847_ok : checkTreeNode 11 72 12 [1,4,9,0,3,7,0,0,6,2] [11] [] t165847 = true := by
  decide +kernel
def t165846 : CertTree := (.branch false t194670 [(2,t194671),(5,t194672)])
theorem t165846_ok : checkTreeNode 11 72 12 [1,4,0,7,3,0,11,9,6,2] [] [] t165846 = true := by
  dsimp only [t165846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194670_ok,t194671_ok,t194672_ok]
  decide +kernel
def t165845 : CertTree := (.branch false t194667 [(2,t194668),(6,t194669)])
theorem t165845_ok : checkTreeNode 11 72 12 [1,4,0,7,3,11,0,9,6,2] [] [] t165845 = true := by
  dsimp only [t165845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194667_ok,t194668_ok,t194669_ok]
  decide +kernel
def t165844 : CertTree := (.conflictDup 1 3 7 9)
theorem t165844_ok : checkTreeNode 11 72 12 [1,4,11,7,3,0,0,9,6,2] [] [] t165844 = true := by
  decide +kernel
def t165843 : CertTree := (.branch false t194663 [(2,t194664),(5,t194665),(6,t194666)])
theorem t165843_ok : checkTreeNode 11 72 12 [1,4,0,7,3,0,0,9,6,2] [11] [] t165843 = true := by
  dsimp only [t165843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194663_ok,t194664_ok,t194665_ok,t194666_ok]
  decide +kernel
def t165842 : CertTree := (.branch false t194660 [(2,t194661),(5,t194662)])
theorem t165842_ok : checkTreeNode 11 72 12 [1,4,0,7,3,0,9,11,6,2] [] [] t165842 = true := by
  dsimp only [t165842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194660_ok,t194661_ok,t194662_ok]
  decide +kernel
def t165841 : CertTree := (.branch false t194657 [(2,t194658),(7,t194659)])
theorem t165841_ok : checkTreeNode 11 72 12 [1,4,0,7,3,11,9,0,6,2] [] [] t165841 = true := by
  dsimp only [t165841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194657_ok,t194658_ok,t194659_ok]
  decide +kernel
def t165840 : CertTree := (.branch false t194654 [(5,t194655),(7,t194656)])
theorem t165840_ok : checkTreeNode 11 72 12 [1,4,11,7,3,0,9,0,6,2] [] [] t165840 = true := by
  dsimp only [t165840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194654_ok,t194655_ok,t194656_ok]
  decide +kernel
def t165839 : CertTree := (.branch false t194650 [(2,t194651),(5,t194652),(7,t194653)])
theorem t165839_ok : checkTreeNode 11 72 12 [1,4,0,7,3,0,9,0,6,2] [11] [] t165839 = true := by
  dsimp only [t165839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194650_ok,t194651_ok,t194652_ok,t194653_ok]
  decide +kernel
def t165838 : CertTree := (.conflictDup 3 6 7 10)
theorem t165838_ok : checkTreeNode 11 72 12 [1,4,0,7,3,9,0,11,6,2] [] [] t165838 = true := by
  decide +kernel
def t165837 : CertTree := (.advance 4 6 t194649)
theorem t165837_ok : checkTreeNode 11 72 12 [1,4,0,7,3,9,11,0,6,2] [] [] t165837 = true := by
  dsimp only [t165837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194649_ok]
  decide +kernel
def t165836 : CertTree := (.advance 4 6 t194648)
theorem t165836_ok : checkTreeNode 11 72 12 [1,4,11,7,3,9,0,0,6,2] [] [] t165836 = true := by
  dsimp only [t165836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194648_ok]
  decide +kernel
def t165835 : CertTree := (.dual 10003 [(1429,p 0xaa239cc2c418820c2),(4285,p 0x2239ce)] [])
theorem t165835_ok : checkTreeNode 11 72 12 [1,4,0,7,3,9,0,0,6,2] [11] [] t165835 = true := by
  decide +kernel
def t165834 : CertTree := (.advance 0 3 t194647)
theorem t165834_ok : checkTreeNode 11 72 12 [1,4,7,0,3,0,10,9,6,2] [] [] t165834 = true := by
  dsimp only [t165834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194647_ok]
  decide +kernel
def t165833 : CertTree := (.advance 0 3 t194646)
theorem t165833_ok : checkTreeNode 11 72 12 [1,4,7,0,3,0,9,10,6,2] [] [] t165833 = true := by
  dsimp only [t165833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194646_ok]
  decide +kernel
def t165832 : CertTree := (.advance 0 3 t194645)
theorem t165832_ok : checkTreeNode 11 72 12 [1,4,7,0,3,10,9,0,6,2] [] [] t165832 = true := by
  dsimp only [t165832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194645_ok]
  decide +kernel
def t165831 : CertTree := (.advance 0 3 t194644)
theorem t165831_ok : checkTreeNode 11 72 12 [1,4,7,10,3,0,9,0,6,2] [] [] t165831 = true := by
  dsimp only [t165831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194644_ok]
  decide +kernel
def t129283 : CertTree := (.conflictDup 4 6 7 9)
theorem t129283_ok : checkTreeNode 11 72 11 [1,4,0,0,3,10,9,7,6,2] [] [] t129283 = true := by
  decide +kernel
def t129282 : CertTree := (.conflictDup 3 5 7 9)
theorem t129282_ok : checkTreeNode 11 72 11 [1,4,0,10,3,0,9,7,6,2] [] [] t129282 = true := by
  decide +kernel
def t129281 : CertTree := (.conflictDup 0 3 7 10)
theorem t129281_ok : checkTreeNode 11 72 11 [1,4,10,0,3,0,9,7,6,2] [] [] t129281 = true := by
  decide +kernel
def t129280 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t129280_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,9,7,6,2] [10] [] t129280 = true := by
  decide +kernel
def t129279 : CertTree := (.branch false t165919 [(2,t165920),(3,t165921)])
theorem t129279_ok : checkTreeNode 11 72 11 [1,4,0,0,3,9,10,7,6,2] [] [] t129279 = true := by
  dsimp only [t129279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165919_ok,t165920_ok,t165921_ok]
  decide +kernel
def t129278 : CertTree := (.conflictDup 3 5 7 9)
theorem t129278_ok : checkTreeNode 11 72 11 [1,4,0,10,3,9,0,7,6,2] [] [] t129278 = true := by
  decide +kernel
def t129277 : CertTree := (.conflictDup 0 3 7 10)
theorem t129277_ok : checkTreeNode 11 72 11 [1,4,10,0,3,9,0,7,6,2] [] [] t129277 = true := by
  decide +kernel
def t129276 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t129276_ok : checkTreeNode 11 72 11 [1,4,0,0,3,9,0,7,6,2] [10] [] t129276 = true := by
  decide +kernel
def t129275 : CertTree := (.branch false t165916 [(2,t165917),(5,t165918)])
theorem t129275_ok : checkTreeNode 11 72 11 [1,4,0,9,3,0,10,7,6,2] [] [] t129275 = true := by
  dsimp only [t129275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165916_ok,t165917_ok,t165918_ok]
  decide +kernel
def t129274 : CertTree := (.conflictDup 4 6 7 9)
theorem t129274_ok : checkTreeNode 11 72 11 [1,4,0,9,3,10,0,7,6,2] [] [] t129274 = true := by
  decide +kernel
def t129273 : CertTree := (.conflictDup 0 3 7 10)
theorem t129273_ok : checkTreeNode 11 72 11 [1,4,10,9,3,0,0,7,6,2] [] [] t129273 = true := by
  decide +kernel
def t129272 : CertTree := (.dual 10000 [(3333,p 0x79a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t129272_ok : checkTreeNode 11 72 11 [1,4,0,9,3,0,0,7,6,2] [10] [] t129272 = true := by
  decide +kernel
def t129271 : CertTree := (.conflictDup 5 7 7 10)
theorem t129271_ok : checkTreeNode 11 72 11 [1,4,0,0,3,10,7,9,6,2] [] [] t129271 = true := by
  decide +kernel
def t129270 : CertTree := (.branch false t165913 [(2,t165914),(5,t165915)])
theorem t129270_ok : checkTreeNode 11 72 11 [1,4,0,10,3,0,7,9,6,2] [] [] t129270 = true := by
  dsimp only [t129270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165913_ok,t165914_ok,t165915_ok]
  decide +kernel
def t129269 : CertTree := (.conflictDup 0 3 7 9)
theorem t129269_ok : checkTreeNode 11 72 11 [1,4,10,0,3,0,7,9,6,2] [] [] t129269 = true := by
  decide +kernel
def t129268 : CertTree := (.branch false t165909 [(2,t165910),(3,t165911),(5,t165912)])
theorem t129268_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,7,9,6,2] [10] [] t129268 = true := by
  dsimp only [t129268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165909_ok,t165910_ok,t165911_ok,t165912_ok]
  decide +kernel
def t129267 : CertTree := (.conflictDup 5 7 7 9)
theorem t129267_ok : checkTreeNode 11 72 11 [1,4,0,0,3,9,7,10,6,2] [] [] t129267 = true := by
  decide +kernel
def t129266 : CertTree := (.branch false t165906 [(2,t165907),(7,t165908)])
theorem t129266_ok : checkTreeNode 11 72 11 [1,4,0,10,3,9,7,0,6,2] [] [] t129266 = true := by
  dsimp only [t129266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165906_ok,t165907_ok,t165908_ok]
  decide +kernel
def t129265 : CertTree := (.branch false t165903 [(3,t165904),(7,t165905)])
theorem t129265_ok : checkTreeNode 11 72 11 [1,4,10,0,3,9,7,0,6,2] [] [] t129265 = true := by
  dsimp only [t129265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165903_ok,t165904_ok,t165905_ok]
  decide +kernel
def t129264 : CertTree := (.branch false t165899 [(2,t165900),(3,t165901),(7,t165902)])
theorem t129264_ok : checkTreeNode 11 72 11 [1,4,0,0,3,9,7,0,6,2] [10] [] t129264 = true := by
  dsimp only [t129264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165899_ok,t165900_ok,t165901_ok,t165902_ok]
  decide +kernel
def t129263 : CertTree := (.branch false t165896 [(2,t165897),(5,t165898)])
theorem t129263_ok : checkTreeNode 11 72 11 [1,4,0,9,3,0,7,10,6,2] [] [] t129263 = true := by
  dsimp only [t129263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165896_ok,t165897_ok,t165898_ok]
  decide +kernel
def t129262 : CertTree := (.branch false t165893 [(2,t165894),(7,t165895)])
theorem t129262_ok : checkTreeNode 11 72 11 [1,4,0,9,3,10,7,0,6,2] [] [] t129262 = true := by
  dsimp only [t129262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165893_ok,t165894_ok,t165895_ok]
  decide +kernel
def t129261 : CertTree := (.branch false t165890 [(5,t165891),(7,t165892)])
theorem t129261_ok : checkTreeNode 11 72 11 [1,4,10,9,3,0,7,0,6,2] [] [] t129261 = true := by
  dsimp only [t129261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165890_ok,t165891_ok,t165892_ok]
  decide +kernel
def t129260 : CertTree := (.branch false t165886 [(2,t165887),(5,t165888),(7,t165889)])
theorem t129260_ok : checkTreeNode 11 72 11 [1,4,0,9,3,0,7,0,6,2] [10] [] t129260 = true := by
  dsimp only [t129260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165886_ok,t165887_ok,t165888_ok,t165889_ok]
  decide +kernel
def t129259 : CertTree := (.branch false t165883 [(3,t165884),(5,t165885)])
theorem t129259_ok : checkTreeNode 11 72 11 [1,4,9,0,3,0,7,10,6,2] [] [] t129259 = true := by
  dsimp only [t129259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165883_ok,t165884_ok,t165885_ok]
  decide +kernel
def t129258 : CertTree := (.conflictDup 1 3 4 6)
theorem t129258_ok : checkTreeNode 11 72 11 [1,4,9,0,3,10,7,0,6,2] [] [] t129258 = true := by
  decide +kernel
def t129257 : CertTree := (.conflictDup 1 3 3 5)
theorem t129257_ok : checkTreeNode 11 72 11 [1,4,9,10,3,0,7,0,6,2] [] [] t129257 = true := by
  decide +kernel
def t129256 : CertTree := (.branch false t165879 [(3,t165880),(5,t165881),(7,t165882)])
theorem t129256_ok : checkTreeNode 11 72 11 [1,4,9,0,3,0,7,0,6,2] [10] [] t129256 = true := by
  dsimp only [t129256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165879_ok,t165880_ok,t165881_ok,t165882_ok]
  decide +kernel
def t129255 : CertTree := (.branch false t165875 [(2,t165876),(3,t165877),(5,t165878)])
theorem t129255_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,7,10,6,2] [9] [] t129255 = true := by
  dsimp only [t129255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165875_ok,t165876_ok,t165877_ok,t165878_ok]
  decide +kernel
def t129254 : CertTree := (.branch false t165871 [(2,t165872),(3,t165873),(7,t165874)])
theorem t129254_ok : checkTreeNode 11 72 11 [1,4,0,0,3,10,7,0,6,2] [9] [] t129254 = true := by
  dsimp only [t129254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165871_ok,t165872_ok,t165873_ok,t165874_ok]
  decide +kernel
def t129253 : CertTree := (.branch false t165867 [(2,t165868),(5,t165869),(7,t165870)])
theorem t129253_ok : checkTreeNode 11 72 11 [1,4,0,10,3,0,7,0,6,2] [9] [] t129253 = true := by
  dsimp only [t129253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165867_ok,t165868_ok,t165869_ok,t165870_ok]
  decide +kernel
def t129252 : CertTree := (.branch false t165863 [(3,t165864),(5,t165865),(7,t165866)])
theorem t129252_ok : checkTreeNode 11 72 11 [1,4,10,0,3,0,7,0,6,2] [9] [] t129252 = true := by
  dsimp only [t129252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165863_ok,t165864_ok,t165865_ok,t165866_ok]
  decide +kernel
def t129251 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t129251_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,7,0,6,2] [10,9] [] t129251 = true := by
  decide +kernel
def t129250 : CertTree := (.branch false t165859 [(2,t165860),(3,t165861),(6,t165862)])
theorem t129250_ok : checkTreeNode 11 72 11 [1,4,0,0,3,7,0,9,6,2] [] [] t129250 = true := by
  dsimp only [t129250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165859_ok,t165860_ok,t165861_ok,t165862_ok]
  decide +kernel
def t129249 : CertTree := (.branch false t165855 [(2,t165856),(3,t165857),(7,t165858)])
theorem t129249_ok : checkTreeNode 11 72 11 [1,4,0,0,3,7,9,0,6,2] [] [] t129249 = true := by
  dsimp only [t129249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165855_ok,t165856_ok,t165857_ok,t165858_ok]
  decide +kernel
def t129248 : CertTree := (.branch false t165851 [(2,t165852),(6,t165853),(7,t165854)])
theorem t129248_ok : checkTreeNode 11 72 11 [1,4,0,9,3,7,0,0,6,2] [] [] t129248 = true := by
  dsimp only [t129248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165851_ok,t165852_ok,t165853_ok,t165854_ok]
  decide +kernel
def t129247 : CertTree := (.branch false t165847 [(3,t165848),(6,t165849),(7,t165850)])
theorem t129247_ok : checkTreeNode 11 72 11 [1,4,9,0,3,7,0,0,6,2] [] [] t129247 = true := by
  dsimp only [t129247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165847_ok,t165848_ok,t165849_ok,t165850_ok]
  decide +kernel
def t129246 : CertTree := (.branch false t165843 [(2,t165844),(5,t165845),(6,t165846)])
theorem t129246_ok : checkTreeNode 11 72 11 [1,4,0,7,3,0,0,9,6,2] [] [] t129246 = true := by
  dsimp only [t129246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165843_ok,t165844_ok,t165845_ok,t165846_ok]
  decide +kernel
def t129245 : CertTree := (.branch false t165839 [(2,t165840),(5,t165841),(7,t165842)])
theorem t129245_ok : checkTreeNode 11 72 11 [1,4,0,7,3,0,9,0,6,2] [] [] t129245 = true := by
  dsimp only [t129245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165839_ok,t165840_ok,t165841_ok,t165842_ok]
  decide +kernel
def t129244 : CertTree := (.branch false t165835 [(2,t165836),(6,t165837),(7,t165838)])
theorem t129244_ok : checkTreeNode 11 72 11 [1,4,0,7,3,9,0,0,6,2] [] [] t129244 = true := by
  dsimp only [t129244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165835_ok,t165836_ok,t165837_ok,t165838_ok]
  decide +kernel
def t129243 : CertTree := (.advance 1 3 t165834)
theorem t129243_ok : checkTreeNode 11 72 11 [1,4,7,0,3,0,10,9,6,2] [] [] t129243 = true := by
  dsimp only [t129243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165834_ok]
  decide +kernel
def t129242 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t129242_ok : checkTreeNode 11 72 11 [1,4,7,0,3,10,0,9,6,2] [] [] t129242 = true := by
  decide +kernel
def t129241 : CertTree := (.conflictDup 2 4 7 10)
theorem t129241_ok : checkTreeNode 11 72 11 [1,4,7,10,3,0,0,9,6,2] [] [] t129241 = true := by
  decide +kernel
def t129240 : CertTree := (.dual 8 [(1,p 0x113c631458a41842082102),(1,p 0x44f18c5122106),(2,p 0x1e318c)] [])
theorem t129240_ok : checkTreeNode 11 72 11 [1,4,7,0,3,0,0,9,6,2] [10] [] t129240 = true := by
  decide +kernel
def t129239 : CertTree := (.advance 1 3 t165833)
theorem t129239_ok : checkTreeNode 11 72 11 [1,4,7,0,3,0,9,10,6,2] [] [] t129239 = true := by
  dsimp only [t129239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165833_ok]
  decide +kernel
def t129238 : CertTree := (.advance 1 3 t165832)
theorem t129238_ok : checkTreeNode 11 72 11 [1,4,7,0,3,10,9,0,6,2] [] [] t129238 = true := by
  dsimp only [t129238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165832_ok]
  decide +kernel
def t129237 : CertTree := (.advance 1 3 t165831)
theorem t129237_ok : checkTreeNode 11 72 11 [1,4,7,10,3,0,9,0,6,2] [] [] t129237 = true := by
  dsimp only [t129237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165831_ok]
  decide +kernel
def t129236 : CertTree := (.dual 8 [(1,p 0x2a520e3c731458a41842082102),(2,p 0x1084063182108),(2,p 0x318c)] [])
theorem t129236_ok : checkTreeNode 11 72 11 [1,4,7,0,3,0,9,0,6,2] [10] [] t129236 = true := by
  decide +kernel
def t89714 : CertTree := (.branch false t129280 [(2,t129281),(3,t129282),(5,t129283)])
theorem t89714_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,9,7,6,2] [] [] t89714 = true := by
  dsimp only [t89714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129280_ok,t129281_ok,t129282_ok,t129283_ok]
  decide +kernel
def t89713 : CertTree := (.branch false t129276 [(2,t129277),(3,t129278),(6,t129279)])
theorem t89713_ok : checkTreeNode 11 72 10 [1,4,0,0,3,9,0,7,6,2] [] [] t89713 = true := by
  dsimp only [t89713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129276_ok,t129277_ok,t129278_ok,t129279_ok]
  decide +kernel
def t89712 : CertTree := (.branch false t129272 [(2,t129273),(5,t129274),(6,t129275)])
theorem t89712_ok : checkTreeNode 11 72 10 [1,4,0,9,3,0,0,7,6,2] [] [] t89712 = true := by
  dsimp only [t89712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129272_ok,t129273_ok,t129274_ok,t129275_ok]
  decide +kernel
def t89711 : CertTree := (.conflictDup 1 3 7 9)
theorem t89711_ok : checkTreeNode 11 72 10 [1,4,9,0,3,0,0,7,6,2] [] [] t89711 = true := by
  decide +kernel
def t89710 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t89710_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,0,7,6,2] [9] [] t89710 = true := by
  decide +kernel
def t89709 : CertTree := (.branch false t129268 [(2,t129269),(3,t129270),(5,t129271)])
theorem t89709_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,7,9,6,2] [] [] t89709 = true := by
  dsimp only [t89709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129268_ok,t129269_ok,t129270_ok,t129271_ok]
  decide +kernel
def t89708 : CertTree := (.branch false t129264 [(2,t129265),(3,t129266),(7,t129267)])
theorem t89708_ok : checkTreeNode 11 72 10 [1,4,0,0,3,9,7,0,6,2] [] [] t89708 = true := by
  dsimp only [t89708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129264_ok,t129265_ok,t129266_ok,t129267_ok]
  decide +kernel
def t89707 : CertTree := (.branch false t129260 [(2,t129261),(5,t129262),(7,t129263)])
theorem t89707_ok : checkTreeNode 11 72 10 [1,4,0,9,3,0,7,0,6,2] [] [] t89707 = true := by
  dsimp only [t89707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129260_ok,t129261_ok,t129262_ok,t129263_ok]
  decide +kernel
def t89706 : CertTree := (.branch false t129256 [(3,t129257),(5,t129258),(7,t129259)])
theorem t89706_ok : checkTreeNode 11 72 10 [1,4,9,0,3,0,7,0,6,2] [] [] t89706 = true := by
  dsimp only [t89706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129256_ok,t129257_ok,t129258_ok,t129259_ok]
  decide +kernel
def t89705 : CertTree := (.branch false t129251 [(2,t129252),(3,t129253),(5,t129254),(7,t129255)])
theorem t89705_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,7,0,6,2] [9] [] t89705 = true := by
  dsimp only [t89705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129251_ok,t129252_ok,t129253_ok,t129254_ok,t129255_ok]
  decide +kernel
def t89704 : CertTree := (.advance 4 6 t129250)
theorem t89704_ok : checkTreeNode 11 72 10 [1,4,0,0,3,7,0,9,6,2] [] [] t89704 = true := by
  dsimp only [t89704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129250_ok]
  decide +kernel
def t89703 : CertTree := (.advance 4 6 t129249)
theorem t89703_ok : checkTreeNode 11 72 10 [1,4,0,0,3,7,9,0,6,2] [] [] t89703 = true := by
  dsimp only [t89703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129249_ok]
  decide +kernel
def t89702 : CertTree := (.advance 4 6 t129248)
theorem t89702_ok : checkTreeNode 11 72 10 [1,4,0,9,3,7,0,0,6,2] [] [] t89702 = true := by
  dsimp only [t89702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129248_ok]
  decide +kernel
def t89701 : CertTree := (.advance 4 6 t129247)
theorem t89701_ok : checkTreeNode 11 72 10 [1,4,9,0,3,7,0,0,6,2] [] [] t89701 = true := by
  dsimp only [t89701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129247_ok]
  decide +kernel
def t89700 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t89700_ok : checkTreeNode 11 72 10 [1,4,0,0,3,7,0,0,6,2] [9] [] t89700 = true := by
  decide +kernel
def t89699 : CertTree := (.advance 3 5 t129246)
theorem t89699_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,0,9,6,2] [] [] t89699 = true := by
  dsimp only [t89699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129246_ok]
  decide +kernel
def t89698 : CertTree := (.advance 3 5 t129245)
theorem t89698_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,9,0,6,2] [] [] t89698 = true := by
  dsimp only [t89698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129245_ok]
  decide +kernel
def t89697 : CertTree := (.advance 3 5 t129244)
theorem t89697_ok : checkTreeNode 11 72 10 [1,4,0,7,3,9,0,0,6,2] [] [] t89697 = true := by
  dsimp only [t89697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129244_ok]
  decide +kernel
def t89696 : CertTree := (.dual 4 [(1,p 0x5513c63143188),(1,p 0x39ce)] [])
theorem t89696_ok : checkTreeNode 11 72 10 [1,4,9,7,3,0,0,0,6,2] [] [] t89696 = true := by
  decide +kernel
def t89695 : CertTree := (.dual 1 [(1,p 0x113c631818c6)] [])
theorem t89695_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,0,0,6,2] [9] [] t89695 = true := by
  decide +kernel
def t89694 : CertTree := (.branch false t129240 [(3,t129241),(5,t129242),(6,t129243)])
theorem t89694_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,0,9,6,2] [] [] t89694 = true := by
  dsimp only [t89694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129240_ok,t129241_ok,t129242_ok,t129243_ok]
  decide +kernel
def t89693 : CertTree := (.branch false t129236 [(3,t129237),(5,t129238),(7,t129239)])
theorem t89693_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,9,0,6,2] [] [] t89693 = true := by
  dsimp only [t89693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129236_ok,t129237_ok,t129238_ok,t129239_ok]
  decide +kernel
def t89692 : CertTree := (.conflictDup 0 3 4 6)
theorem t89692_ok : checkTreeNode 11 72 10 [1,4,7,0,3,9,0,0,6,2] [] [] t89692 = true := by
  decide +kernel
def t89691 : CertTree := (.conflictDup 0 3 3 5)
theorem t89691_ok : checkTreeNode 11 72 10 [1,4,7,9,3,0,0,0,6,2] [] [] t89691 = true := by
  decide +kernel
def t89690 : CertTree := (.dual 2 [(1,p 0x44f18c6122106),(1,p 0x89e318c)] [])
theorem t89690_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,0,0,6,2] [9] [] t89690 = true := by
  decide +kernel
def t53962 : CertTree := (.branch false t89710 [(2,t89711),(3,t89712),(5,t89713),(6,t89714)])
theorem t53962_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,0,7,6,2] [] [] t53962 = true := by
  dsimp only [t53962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89710_ok,t89711_ok,t89712_ok,t89713_ok,t89714_ok]
  decide +kernel
def t53961 : CertTree := (.branch false t89705 [(2,t89706),(3,t89707),(5,t89708),(7,t89709)])
theorem t53961_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,7,0,6,2] [] [] t53961 = true := by
  dsimp only [t53961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89705_ok,t89706_ok,t89707_ok,t89708_ok,t89709_ok]
  decide +kernel
def t53960 : CertTree := (.branch false t89700 [(2,t89701),(3,t89702),(6,t89703),(7,t89704)])
theorem t53960_ok : checkTreeNode 11 72 9 [1,4,0,0,3,7,0,0,6,2] [] [] t53960 = true := by
  dsimp only [t53960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89700_ok,t89701_ok,t89702_ok,t89703_ok,t89704_ok]
  decide +kernel
def t53959 : CertTree := (.branch false t89695 [(2,t89696),(5,t89697),(6,t89698),(7,t89699)])
theorem t53959_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,0,0,6,2] [] [] t53959 = true := by
  dsimp only [t53959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89695_ok,t89696_ok,t89697_ok,t89698_ok,t89699_ok]
  decide +kernel
def t53958 : CertTree := (.branch false t89690 [(3,t89691),(5,t89692),(6,t89693),(7,t89694)])
theorem t53958_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,0,0,6,2] [] [] t53958 = true := by
  dsimp only [t53958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89690_ok,t89691_ok,t89692_ok,t89693_ok,t89694_ok]
  decide +kernel
def t27697 : CertTree := (.advance 8 10 t53962)
theorem t27697_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,0,7,6,2] [] [] t27697 = true := by
  dsimp only [t27697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53962_ok]
  decide +kernel
def t27696 : CertTree := (.advance 8 10 t53961)
theorem t27696_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,7,0,6,2] [] [] t27696 = true := by
  dsimp only [t27696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53961_ok]
  decide +kernel
def t27695 : CertTree := (.advance 8 10 t53960)
theorem t27695_ok : checkTreeNode 11 72 8 [1,4,0,0,3,7,0,0,6,2] [] [] t27695 = true := by
  dsimp only [t27695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53960_ok]
  decide +kernel
def t27694 : CertTree := (.advance 8 10 t53959)
theorem t27694_ok : checkTreeNode 11 72 8 [1,4,0,7,3,0,0,0,6,2] [] [] t27694 = true := by
  dsimp only [t27694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53959_ok]
  decide +kernel
def t27693 : CertTree := (.advance 8 10 t53958)
theorem t27693_ok : checkTreeNode 11 72 8 [1,4,7,0,3,0,0,0,6,2] [] [] t27693 = true := by
  dsimp only [t27693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53958_ok]
  decide +kernel
def t27692 : CertTree := (.dual 4 [(1,p 0xa9e68c628b1c318818c2),(1,p 0x113cd18c51618c6),(2,p 0x39ce)] [])
theorem t27692_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,0,0,6,2] [7] [] t27692 = true := by
  decide +kernel
def t11577 : CertTree := (.dual 16 [(2,p 0x2aaa241cc3cd24418820c2),(1,p 0x2aaa239cc34b1c318818c2),(1,p 0x5513c739869218c6),(1,p 0x5511ce7162108)] [])
theorem t11577_ok : checkTreeNode 11 72 7 [1,4,0,0,0,3,0,0,0,2] [6] [] t11577 = true := by
  decide +kernel
def t11428 : CertTree := (.branch false t27692 [(2,t27693),(3,t27694),(5,t27695),(6,t27696),(7,t27697)])
theorem t11428_ok : checkTreeNode 11 72 7 [1,4,0,0,3,0,0,0,6,2] [] [] t11428 = true := by
  dsimp only [t11428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27692_ok,t27693_ok,t27694_ok,t27695_ok,t27696_ok,t27697_ok]
  decide +kernel
end Pure11L72
