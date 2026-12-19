import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210663 : CertTree := (.conflictDup 2 5 5 8)
theorem t210663_ok : checkTreeNode 11 72 14 [1,0,8,4,10,7,13,2,3,6] [] [] t210663 = true := by
  decide +kernel
def t210662 : CertTree := (.conflictDup 1 3 3 6)
theorem t210662_ok : checkTreeNode 11 72 14 [1,13,8,4,10,7,0,2,3,6] [] [] t210662 = true := by
  decide +kernel
def t210661 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t210661_ok : checkTreeNode 11 72 14 [1,0,8,4,10,7,0,2,3,6] [13] [] t210661 = true := by
  decide +kernel
def t210660 : CertTree := (.conflictDup 3 5 6 8)
theorem t210660_ok : checkTreeNode 11 72 14 [1,8,0,4,11,6,13,2,3,7] [] [] t210660 = true := by
  decide +kernel
def t210659 : CertTree := (.conflictDup 2 4 4 6)
theorem t210659_ok : checkTreeNode 11 72 14 [1,8,13,4,11,6,0,2,3,7] [] [] t210659 = true := by
  decide +kernel
def t210658 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t210658_ok : checkTreeNode 11 72 14 [1,8,0,4,11,6,0,2,3,7] [13] [] t210658 = true := by
  decide +kernel
def t210657 : CertTree := (.conflictDup 2 4 6 8)
theorem t210657_ok : checkTreeNode 11 72 14 [1,8,11,4,0,6,13,2,3,7] [] [] t210657 = true := by
  decide +kernel
def t210656 : CertTree := (.conflictDup 1 3 4 6)
theorem t210656_ok : checkTreeNode 11 72 14 [1,8,11,4,13,6,0,2,3,7] [] [] t210656 = true := by
  decide +kernel
def t210655 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t210655_ok : checkTreeNode 11 72 14 [1,8,11,4,0,6,0,2,3,7] [13] [] t210655 = true := by
  decide +kernel
def t210654 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t210654_ok : checkTreeNode 11 72 14 [1,7,0,4,6,11,13,2,3,9] [] [] t210654 = true := by
  decide +kernel
def t210653 : CertTree := (.conflictDup 2 4 4 6)
theorem t210653_ok : checkTreeNode 11 72 14 [1,7,13,4,6,11,0,2,3,9] [] [] t210653 = true := by
  decide +kernel
def t210652 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t210652_ok : checkTreeNode 11 72 14 [1,7,0,4,6,11,0,2,3,9] [13] [] t210652 = true := by
  decide +kernel
def t210651 : CertTree := (.conflictDup 3 5 6 9)
theorem t210651_ok : checkTreeNode 11 72 14 [1,0,4,8,10,7,13,2,3,6] [] [] t210651 = true := by
  decide +kernel
def t210650 : CertTree := (.conflictDup 1 3 4 6)
theorem t210650_ok : checkTreeNode 11 72 14 [1,13,4,8,10,7,0,2,3,6] [] [] t210650 = true := by
  decide +kernel
def t210649 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t210649_ok : checkTreeNode 11 72 14 [1,0,4,8,10,7,0,2,3,6] [13] [] t210649 = true := by
  decide +kernel
def t189318 : CertTree := (.branch false t210661 [(1,t210662),(6,t210663)])
theorem t189318_ok : checkTreeNode 11 72 13 [1,0,8,4,10,7,0,2,3,6] [] [] t189318 = true := by
  dsimp only [t189318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210661_ok,t210662_ok,t210663_ok]
  decide +kernel
def t189317 : CertTree := (.branch false t210658 [(2,t210659),(6,t210660)])
theorem t189317_ok : checkTreeNode 11 72 13 [1,8,0,4,11,6,0,2,3,7] [] [] t189317 = true := by
  dsimp only [t189317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210658_ok,t210659_ok,t210660_ok]
  decide +kernel
def t189316 : CertTree := (.branch false t210655 [(4,t210656),(6,t210657)])
theorem t189316_ok : checkTreeNode 11 72 13 [1,8,11,4,0,6,0,2,3,7] [] [] t189316 = true := by
  dsimp only [t189316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210655_ok,t210656_ok,t210657_ok]
  decide +kernel
def t189315 : CertTree := (.branch false t210652 [(2,t210653),(6,t210654)])
theorem t189315_ok : checkTreeNode 11 72 13 [1,7,0,4,6,11,0,2,3,9] [] [] t189315 = true := by
  dsimp only [t189315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210652_ok,t210653_ok,t210654_ok]
  decide +kernel
def t189314 : CertTree := (.conflictDup 3 5 6 8)
theorem t189314_ok : checkTreeNode 11 72 13 [1,6,0,4,10,9,12,2,3,8] [] [] t189314 = true := by
  decide +kernel
def t189313 : CertTree := (.conflictDup 0 3 4 6)
theorem t189313_ok : checkTreeNode 11 72 13 [1,6,12,4,10,9,0,2,3,8] [] [] t189313 = true := by
  decide +kernel
def t189312 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t189312_ok : checkTreeNode 11 72 13 [1,6,0,4,10,9,0,2,3,8] [12] [] t189312 = true := by
  decide +kernel
def t189311 : CertTree := (.conflictDup 2 4 6 8)
theorem t189311_ok : checkTreeNode 11 72 13 [1,0,4,10,8,7,12,2,3,6] [] [] t189311 = true := by
  decide +kernel
def t189310 : CertTree := (.dual 2 [(1,p 0x41ce)] [])
theorem t189310_ok : checkTreeNode 11 72 13 [1,12,4,10,8,7,0,2,3,6] [] [] t189310 = true := by
  decide +kernel
def t189309 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189309_ok : checkTreeNode 11 72 13 [1,0,4,10,8,7,0,2,3,6] [12] [] t189309 = true := by
  decide +kernel
def t189308 : CertTree := (.branch false t210649 [(1,t210650),(6,t210651)])
theorem t189308_ok : checkTreeNode 11 72 13 [1,0,4,8,10,7,0,2,3,6] [] [] t189308 = true := by
  dsimp only [t189308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210649_ok,t210650_ok,t210651_ok]
  decide +kernel
def t189307 : CertTree := (.conflictDup 3 5 6 9)
theorem t189307_ok : checkTreeNode 11 72 13 [1,0,4,10,7,8,12,2,3,6] [] [] t189307 = true := by
  decide +kernel
def t189306 : CertTree := (.conflictDup 0 3 3 5)
theorem t189306_ok : checkTreeNode 11 72 13 [1,12,4,10,7,8,0,2,3,6] [] [] t189306 = true := by
  decide +kernel
def t189305 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189305_ok : checkTreeNode 11 72 13 [1,0,4,10,7,8,0,2,3,6] [12] [] t189305 = true := by
  decide +kernel
def t159127 : CertTree := (.advance 2 4 t189318)
theorem t159127_ok : checkTreeNode 11 72 12 [1,0,8,4,10,7,0,2,3,6] [] [] t159127 = true := by
  dsimp only [t159127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189318_ok]
  decide +kernel
def t159126 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t159126_ok : checkTreeNode 11 72 12 [1,8,0,4,0,6,11,2,3,7] [] [] t159126 = true := by
  decide +kernel
def t159125 : CertTree := (.advance 7 10 t189317)
theorem t159125_ok : checkTreeNode 11 72 12 [1,8,0,4,11,6,0,2,3,7] [] [] t159125 = true := by
  dsimp only [t159125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189317_ok]
  decide +kernel
def t159124 : CertTree := (.advance 7 10 t189316)
theorem t159124_ok : checkTreeNode 11 72 12 [1,8,11,4,0,6,0,2,3,7] [] [] t159124 = true := by
  dsimp only [t159124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189316_ok]
  decide +kernel
def t159123 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t159123_ok : checkTreeNode 11 72 12 [1,8,0,4,0,6,0,2,3,7] [11] [] t159123 = true := by
  decide +kernel
def t159122 : CertTree := (.dual 2 [(1,p 0x34631418c6),(1,p 0x18c6)] [])
theorem t159122_ok : checkTreeNode 11 72 12 [1,7,0,4,6,0,11,2,3,9] [] [] t159122 = true := by
  decide +kernel
def t159121 : CertTree := (.advance 8 10 t189315)
theorem t159121_ok : checkTreeNode 11 72 12 [1,7,0,4,6,11,0,2,3,9] [] [] t159121 = true := by
  dsimp only [t159121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189315_ok]
  decide +kernel
def t159120 : CertTree := (.dual 2 [(1,p 0x89a318a)] [])
theorem t159120_ok : checkTreeNode 11 72 12 [1,7,11,4,6,0,0,2,3,9] [] [] t159120 = true := by
  decide +kernel
def t159119 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t159119_ok : checkTreeNode 11 72 12 [1,7,0,4,6,0,0,2,3,9] [11] [] t159119 = true := by
  decide +kernel
def t159118 : CertTree := (.branch false t189312 [(2,t189313),(6,t189314)])
theorem t159118_ok : checkTreeNode 11 72 12 [1,6,0,4,10,9,0,2,3,8] [] [] t159118 = true := by
  dsimp only [t159118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189312_ok,t189313_ok,t189314_ok]
  decide +kernel
def t159117 : CertTree := (.conflictDup 6 8 8 10)
theorem t159117_ok : checkTreeNode 11 72 12 [1,6,0,4,8,9,11,2,3,10] [] [] t159117 = true := by
  decide +kernel
def t159116 : CertTree := (.conflictDup 2 4 7 10)
theorem t159116_ok : checkTreeNode 11 72 12 [1,6,11,4,8,9,0,2,3,10] [] [] t159116 = true := by
  decide +kernel
def t159115 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t159115_ok : checkTreeNode 11 72 12 [1,6,0,4,8,9,0,2,3,10] [11] [] t159115 = true := by
  decide +kernel
def t159114 : CertTree := (.branch false t189309 [(1,t189310),(6,t189311)])
theorem t159114_ok : checkTreeNode 11 72 12 [1,0,4,10,8,7,0,2,3,6] [] [] t159114 = true := by
  dsimp only [t159114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189309_ok,t189310_ok,t189311_ok]
  decide +kernel
def t159113 : CertTree := (.advance 2 4 t189308)
theorem t159113_ok : checkTreeNode 11 72 12 [1,0,4,8,10,7,0,2,3,6] [] [] t159113 = true := by
  dsimp only [t159113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189308_ok]
  decide +kernel
def t159112 : CertTree := (.branch false t189305 [(1,t189306),(6,t189307)])
theorem t159112_ok : checkTreeNode 11 72 12 [1,0,4,10,7,8,0,2,3,6] [] [] t159112 = true := by
  dsimp only [t159112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189305_ok,t189306_ok,t189307_ok]
  decide +kernel
def t159111 : CertTree := (.conflictDup 3 6 6 10)
theorem t159111_ok : checkTreeNode 11 72 12 [1,0,4,9,8,6,11,2,3,7] [] [] t159111 = true := by
  decide +kernel
def t159110 : CertTree := (.conflictDup 0 2 7 10)
theorem t159110_ok : checkTreeNode 11 72 12 [1,11,4,9,8,6,0,2,3,7] [] [] t159110 = true := by
  decide +kernel
def t159109 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t159109_ok : checkTreeNode 11 72 12 [1,0,4,9,8,6,0,2,3,7] [11] [] t159109 = true := by
  decide +kernel
def t159108 : CertTree := (.conflictDup 3 6 6 10)
theorem t159108_ok : checkTreeNode 11 72 12 [1,0,4,9,6,8,11,2,3,7] [] [] t159108 = true := by
  decide +kernel
def t159107 : CertTree := (.conflictDup 0 2 7 10)
theorem t159107_ok : checkTreeNode 11 72 12 [1,11,4,9,6,8,0,2,3,7] [] [] t159107 = true := by
  decide +kernel
def t159106 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t159106_ok : checkTreeNode 11 72 12 [1,0,4,9,6,8,0,2,3,7] [11] [] t159106 = true := by
  decide +kernel
def t122648 : CertTree := (.conflictDup 2 4 6 8)
theorem t122648_ok : checkTreeNode 11 72 11 [1,0,8,4,0,7,10,2,3,6] [] [] t122648 = true := by
  decide +kernel
def t122647 : CertTree := (.advance 7 10 t159127)
theorem t122647_ok : checkTreeNode 11 72 11 [1,0,8,4,10,7,0,2,3,6] [] [] t122647 = true := by
  dsimp only [t122647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159127_ok]
  decide +kernel
def t122646 : CertTree := (.conflictDup 0 2 7 10)
theorem t122646_ok : checkTreeNode 11 72 11 [1,10,8,4,0,7,0,2,3,6] [] [] t122646 = true := by
  decide +kernel
def t122645 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t122645_ok : checkTreeNode 11 72 11 [1,0,8,4,0,7,0,2,3,6] [10] [] t122645 = true := by
  decide +kernel
def t122644 : CertTree := (.branch false t159123 [(2,t159124),(4,t159125),(6,t159126)])
theorem t122644_ok : checkTreeNode 11 72 11 [1,8,0,4,0,6,0,2,3,7] [] [] t122644 = true := by
  dsimp only [t122644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159123_ok,t159124_ok,t159125_ok,t159126_ok]
  decide +kernel
def t122643 : CertTree := (.conflictDup 6 8 8 10)
theorem t122643_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,10,2,3,9] [] [] t122643 = true := by
  decide +kernel
def t122642 : CertTree := (.conflictDup 3 5 7 10)
theorem t122642_ok : checkTreeNode 11 72 11 [1,7,0,4,10,6,0,2,3,9] [] [] t122642 = true := by
  decide +kernel
def t122641 : CertTree := (.conflictDup 2 4 7 10)
theorem t122641_ok : checkTreeNode 11 72 11 [1,7,10,4,0,6,0,2,3,9] [] [] t122641 = true := by
  decide +kernel
def t122640 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122640_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,0,2,3,9] [10] [] t122640 = true := by
  decide +kernel
def t122639 : CertTree := (.branch false t159119 [(2,t159120),(5,t159121),(6,t159122)])
theorem t122639_ok : checkTreeNode 11 72 11 [1,7,0,4,6,0,0,2,3,9] [] [] t122639 = true := by
  dsimp only [t122639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159119_ok,t159120_ok,t159121_ok,t159122_ok]
  decide +kernel
def t122638 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t122638_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,10,2,3,8] [] [] t122638 = true := by
  decide +kernel
def t122637 : CertTree := (.advance 8 10 t159118)
theorem t122637_ok : checkTreeNode 11 72 11 [1,6,0,4,10,9,0,2,3,8] [] [] t122637 = true := by
  dsimp only [t122637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159118_ok]
  decide +kernel
def t122636 : CertTree := (.dual 10001 [(769,p 0x2641cc3462902946),(769,p 0x1320e61a3148),(770,p 0x111ce61a3148)] [])
theorem t122636_ok : checkTreeNode 11 72 11 [1,6,10,4,0,9,0,2,3,8] [] [] t122636 = true := by
  decide +kernel
def t122635 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122635_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,0,2,3,8] [10] [] t122635 = true := by
  decide +kernel
def t122634 : CertTree := (.conflictDup 6 8 8 10)
theorem t122634_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,10,2,3,9] [] [] t122634 = true := by
  decide +kernel
def t122633 : CertTree := (.conflictDup 3 5 7 10)
theorem t122633_ok : checkTreeNode 11 72 11 [1,6,0,4,10,8,0,2,3,9] [] [] t122633 = true := by
  decide +kernel
def t122632 : CertTree := (.conflictDup 2 4 7 10)
theorem t122632_ok : checkTreeNode 11 72 11 [1,6,10,4,0,8,0,2,3,9] [] [] t122632 = true := by
  decide +kernel
def t122631 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122631_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,0,2,3,9] [10] [] t122631 = true := by
  decide +kernel
def t122630 : CertTree := (.branch false t159115 [(2,t159116),(6,t159117)])
theorem t122630_ok : checkTreeNode 11 72 11 [1,6,0,4,8,9,0,2,3,10] [] [] t122630 = true := by
  dsimp only [t122630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159115_ok,t159116_ok,t159117_ok]
  decide +kernel
def t122629 : CertTree := (.conflictDup 3 5 6 8)
theorem t122629_ok : checkTreeNode 11 72 11 [1,6,0,4,8,9,10,2,3,0] [] [] t122629 = true := by
  decide +kernel
def t122628 : CertTree := (.conflictDup 0 3 4 6)
theorem t122628_ok : checkTreeNode 11 72 11 [1,6,10,4,8,9,0,2,3,0] [] [] t122628 = true := by
  decide +kernel
def t122627 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t122627_ok : checkTreeNode 11 72 11 [1,6,0,4,8,9,0,2,3,0] [10] [] t122627 = true := by
  decide +kernel
def t122626 : CertTree := (.conflictDup 4 6 6 9)
theorem t122626_ok : checkTreeNode 11 72 11 [1,0,4,0,8,7,10,2,3,6] [] [] t122626 = true := by
  decide +kernel
def t122625 : CertTree := (.advance 7 10 t159114)
theorem t122625_ok : checkTreeNode 11 72 11 [1,0,4,10,8,7,0,2,3,6] [] [] t122625 = true := by
  dsimp only [t122625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159114_ok]
  decide +kernel
def t122624 : CertTree := (.conflictDup 0 2 7 10)
theorem t122624_ok : checkTreeNode 11 72 11 [1,10,4,0,8,7,0,2,3,6] [] [] t122624 = true := by
  decide +kernel
def t122623 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122623_ok : checkTreeNode 11 72 11 [1,0,4,0,8,7,0,2,3,6] [10] [] t122623 = true := by
  decide +kernel
def t122622 : CertTree := (.conflictDup 2 4 6 8)
theorem t122622_ok : checkTreeNode 11 72 11 [1,0,4,8,0,7,10,2,3,6] [] [] t122622 = true := by
  decide +kernel
def t122621 : CertTree := (.advance 7 10 t159113)
theorem t122621_ok : checkTreeNode 11 72 11 [1,0,4,8,10,7,0,2,3,6] [] [] t122621 = true := by
  dsimp only [t122621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159113_ok]
  decide +kernel
def t122620 : CertTree := (.conflictDup 0 2 7 10)
theorem t122620_ok : checkTreeNode 11 72 11 [1,10,4,8,0,7,0,2,3,6] [] [] t122620 = true := by
  decide +kernel
def t122619 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t122619_ok : checkTreeNode 11 72 11 [1,0,4,8,0,7,0,2,3,6] [10] [] t122619 = true := by
  decide +kernel
def t122618 : CertTree := (.conflictDup 4 6 6 9)
theorem t122618_ok : checkTreeNode 11 72 11 [1,0,4,0,7,8,10,2,3,6] [] [] t122618 = true := by
  decide +kernel
def t122617 : CertTree := (.advance 7 10 t159112)
theorem t122617_ok : checkTreeNode 11 72 11 [1,0,4,10,7,8,0,2,3,6] [] [] t122617 = true := by
  dsimp only [t122617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159112_ok]
  decide +kernel
def t122616 : CertTree := (.conflictDup 0 2 7 10)
theorem t122616_ok : checkTreeNode 11 72 11 [1,10,4,0,7,8,0,2,3,6] [] [] t122616 = true := by
  decide +kernel
def t122615 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122615_ok : checkTreeNode 11 72 11 [1,0,4,0,7,8,0,2,3,6] [10] [] t122615 = true := by
  decide +kernel
def t122614 : CertTree := (.branch false t159109 [(1,t159110),(6,t159111)])
theorem t122614_ok : checkTreeNode 11 72 11 [1,0,4,9,8,6,0,2,3,7] [] [] t122614 = true := by
  dsimp only [t122614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159109_ok,t159110_ok,t159111_ok]
  decide +kernel
def t122613 : CertTree := (.branch false t159106 [(1,t159107),(6,t159108)])
theorem t122613_ok : checkTreeNode 11 72 11 [1,0,4,9,6,8,0,2,3,7] [] [] t122613 = true := by
  dsimp only [t122613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159106_ok,t159107_ok,t159108_ok]
  decide +kernel
def t83976 : CertTree := (.branch false t122645 [(1,t122646),(4,t122647),(6,t122648)])
theorem t83976_ok : checkTreeNode 11 72 10 [1,0,8,4,0,7,0,2,3,6] [] [] t83976 = true := by
  dsimp only [t83976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122645_ok,t122646_ok,t122647_ok,t122648_ok]
  decide +kernel
def t83975 : CertTree := (.advance 8 10 t122644)
theorem t83975_ok : checkTreeNode 11 72 10 [1,8,0,4,0,6,0,2,3,7] [] [] t83975 = true := by
  dsimp only [t83975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122644_ok]
  decide +kernel
def t83974 : CertTree := (.branch false t122640 [(2,t122641),(4,t122642),(6,t122643)])
theorem t83974_ok : checkTreeNode 11 72 10 [1,7,0,4,0,6,0,2,3,9] [] [] t83974 = true := by
  dsimp only [t83974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122640_ok,t122641_ok,t122642_ok,t122643_ok]
  decide +kernel
def t83973 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t83973_ok : checkTreeNode 11 72 10 [1,7,0,4,0,6,9,2,3,0] [] [] t83973 = true := by
  decide +kernel
def t83972 : CertTree := (.dual 10001 [(323,p 0xa94a48a520a94730939441c834518828c2),(967,p 0x2a529229482649cc2c418820c2)] [])
theorem t83972_ok : checkTreeNode 11 72 10 [1,7,0,4,9,6,0,2,3,0] [] [] t83972 = true := by
  decide +kernel
def t83971 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t83971_ok : checkTreeNode 11 72 10 [1,7,9,4,0,6,0,2,3,0] [] [] t83971 = true := by
  decide +kernel
def t83970 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t83970_ok : checkTreeNode 11 72 10 [1,7,0,4,0,6,0,2,3,0] [9] [] t83970 = true := by
  decide +kernel
def t83969 : CertTree := (.advance 3 5 t122639)
theorem t83969_ok : checkTreeNode 11 72 10 [1,7,0,4,6,0,0,2,3,9] [] [] t83969 = true := by
  dsimp only [t83969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122639_ok]
  decide +kernel
def t83968 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t83968_ok : checkTreeNode 11 72 10 [1,7,0,4,6,0,9,2,3,0] [] [] t83968 = true := by
  decide +kernel
def t83967 : CertTree := (.dual 9999 [(769,p 0xa94a48a520a94730939441c834618830c2),(769,p 0xa52818c6),(5385,p 0x5294)] [])
theorem t83967_ok : checkTreeNode 11 72 10 [1,7,0,4,6,9,0,2,3,0] [] [] t83967 = true := by
  decide +kernel
def t83966 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t83966_ok : checkTreeNode 11 72 10 [1,7,9,4,6,0,0,2,3,0] [] [] t83966 = true := by
  decide +kernel
def t83965 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t83965_ok : checkTreeNode 11 72 10 [1,7,0,4,6,0,0,2,3,0] [9] [] t83965 = true := by
  decide +kernel
def t83964 : CertTree := (.conflictDup 6 8 8 10)
theorem t83964_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,9,2,3,8] [] [] t83964 = true := by
  decide +kernel
def t83963 : CertTree := (.branch false t122635 [(2,t122636),(4,t122637),(6,t122638)])
theorem t83963_ok : checkTreeNode 11 72 10 [1,6,0,4,0,9,0,2,3,8] [] [] t83963 = true := by
  dsimp only [t83963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122635_ok,t122636_ok,t122637_ok,t122638_ok]
  decide +kernel
def t83962 : CertTree := (.conflictDup 3 5 7 10)
theorem t83962_ok : checkTreeNode 11 72 10 [1,6,0,4,9,0,0,2,3,8] [] [] t83962 = true := by
  decide +kernel
def t83961 : CertTree := (.conflictDup 2 4 7 10)
theorem t83961_ok : checkTreeNode 11 72 10 [1,6,9,4,0,0,0,2,3,8] [] [] t83961 = true := by
  decide +kernel
def t83960 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t83960_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,0,2,3,8] [9] [] t83960 = true := by
  decide +kernel
def t83959 : CertTree := (.branch false t122631 [(2,t122632),(4,t122633),(6,t122634)])
theorem t83959_ok : checkTreeNode 11 72 10 [1,6,0,4,0,8,0,2,3,9] [] [] t83959 = true := by
  dsimp only [t83959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122631_ok,t122632_ok,t122633_ok,t122634_ok]
  decide +kernel
def t83958 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t83958_ok : checkTreeNode 11 72 10 [1,6,0,4,0,8,9,2,3,0] [] [] t83958 = true := by
  decide +kernel
def t83957 : CertTree := (.dual 7 [(1,p 0x2a529229482a49cc2c418820c2)] [])
theorem t83957_ok : checkTreeNode 11 72 10 [1,6,0,4,9,8,0,2,3,0] [] [] t83957 = true := by
  decide +kernel
def t83956 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t83956_ok : checkTreeNode 11 72 10 [1,6,9,4,0,8,0,2,3,0] [] [] t83956 = true := by
  decide +kernel
def t83955 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t83955_ok : checkTreeNode 11 72 10 [1,6,0,4,0,8,0,2,3,0] [9] [] t83955 = true := by
  decide +kernel
def t83954 : CertTree := (.conflictDup 3 5 8 10)
theorem t83954_ok : checkTreeNode 11 72 10 [1,6,0,4,8,0,0,2,3,9] [] [] t83954 = true := by
  decide +kernel
def t83953 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c831431882c518828c2),(1,p 0xa94a48a520528e4c831431882c418820c2)] [])
theorem t83953_ok : checkTreeNode 11 72 10 [1,6,0,4,8,0,9,2,3,0] [] [] t83953 = true := by
  decide +kernel
def t83952 : CertTree := (.branch false t122627 [(2,t122628),(6,t122629),(9,t122630)])
theorem t83952_ok : checkTreeNode 11 72 10 [1,6,0,4,8,9,0,2,3,0] [] [] t83952 = true := by
  dsimp only [t83952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122627_ok,t122628_ok,t122629_ok,t122630_ok]
  decide +kernel
def t83951 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t83951_ok : checkTreeNode 11 72 10 [1,6,9,4,8,0,0,2,3,0] [] [] t83951 = true := by
  decide +kernel
def t83950 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t83950_ok : checkTreeNode 11 72 10 [1,6,0,4,8,0,0,2,3,0] [9] [] t83950 = true := by
  decide +kernel
def t83949 : CertTree := (.branch false t122623 [(1,t122624),(3,t122625),(6,t122626)])
theorem t83949_ok : checkTreeNode 11 72 10 [1,0,4,0,8,7,0,2,3,6] [] [] t83949 = true := by
  dsimp only [t83949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122623_ok,t122624_ok,t122625_ok,t122626_ok]
  decide +kernel
def t83948 : CertTree := (.branch false t122619 [(1,t122620),(4,t122621),(6,t122622)])
theorem t83948_ok : checkTreeNode 11 72 10 [1,0,4,8,0,7,0,2,3,6] [] [] t83948 = true := by
  dsimp only [t83948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122619_ok,t122620_ok,t122621_ok,t122622_ok]
  decide +kernel
def t83947 : CertTree := (.branch false t122615 [(1,t122616),(3,t122617),(6,t122618)])
theorem t83947_ok : checkTreeNode 11 72 10 [1,0,4,0,7,8,0,2,3,6] [] [] t83947 = true := by
  dsimp only [t83947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122615_ok,t122616_ok,t122617_ok,t122618_ok]
  decide +kernel
def t83946 : CertTree := (.conflictDup 4 6 6 9)
theorem t83946_ok : checkTreeNode 11 72 10 [1,0,4,0,8,6,9,2,3,7] [] [] t83946 = true := by
  decide +kernel
def t83945 : CertTree := (.advance 8 10 t122614)
theorem t83945_ok : checkTreeNode 11 72 10 [1,0,4,9,8,6,0,2,3,7] [] [] t83945 = true := by
  dsimp only [t83945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122614_ok]
  decide +kernel
def t83944 : CertTree := (.conflictDup 0 2 8 10)
theorem t83944_ok : checkTreeNode 11 72 10 [1,9,4,0,8,6,0,2,3,7] [] [] t83944 = true := by
  decide +kernel
def t83943 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t83943_ok : checkTreeNode 11 72 10 [1,0,4,0,8,6,0,2,3,7] [9] [] t83943 = true := by
  decide +kernel
def t83942 : CertTree := (.conflictDup 4 6 6 9)
theorem t83942_ok : checkTreeNode 11 72 10 [1,0,4,0,6,8,9,2,3,7] [] [] t83942 = true := by
  decide +kernel
def t83941 : CertTree := (.advance 8 10 t122613)
theorem t83941_ok : checkTreeNode 11 72 10 [1,0,4,9,6,8,0,2,3,7] [] [] t83941 = true := by
  dsimp only [t83941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122613_ok]
  decide +kernel
def t83940 : CertTree := (.conflictDup 0 2 8 10)
theorem t83940_ok : checkTreeNode 11 72 10 [1,9,4,0,6,8,0,2,3,7] [] [] t83940 = true := by
  decide +kernel
def t83939 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t83939_ok : checkTreeNode 11 72 10 [1,0,4,0,6,8,0,2,3,7] [9] [] t83939 = true := by
  decide +kernel
def t49943 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t49943_ok : checkTreeNode 11 72 9 [1,0,0,4,0,7,8,2,3,6] [] [] t49943 = true := by
  decide +kernel
def t49942 : CertTree := (.dual 2 [(1,p 0x839c48a1082)] [])
theorem t49942_ok : checkTreeNode 11 72 9 [1,0,0,4,8,7,0,2,3,6] [] [] t49942 = true := by
  decide +kernel
def t49941 : CertTree := (.advance 8 10 t83976)
theorem t49941_ok : checkTreeNode 11 72 9 [1,0,8,4,0,7,0,2,3,6] [] [] t49941 = true := by
  dsimp only [t49941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83976_ok]
  decide +kernel
def t49940 : CertTree := (.conflictDup 0 2 8 10)
theorem t49940_ok : checkTreeNode 11 72 9 [1,8,0,4,0,7,0,2,3,6] [] [] t49940 = true := by
  decide +kernel
def t49939 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t49939_ok : checkTreeNode 11 72 9 [1,0,0,4,0,7,0,2,3,6] [8] [] t49939 = true := by
  decide +kernel
def t49938 : CertTree := (.conflictDup 6 8 8 10)
theorem t49938_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,8,2,3,7] [] [] t49938 = true := by
  decide +kernel
def t49937 : CertTree := (.conflictDup 3 5 7 10)
theorem t49937_ok : checkTreeNode 11 72 9 [1,0,0,4,8,6,0,2,3,7] [] [] t49937 = true := by
  decide +kernel
def t49936 : CertTree := (.conflictDup 2 4 7 10)
theorem t49936_ok : checkTreeNode 11 72 9 [1,0,8,4,0,6,0,2,3,7] [] [] t49936 = true := by
  decide +kernel
def t49935 : CertTree := (.advance 0 2 t83975)
theorem t49935_ok : checkTreeNode 11 72 9 [1,8,0,4,0,6,0,2,3,7] [] [] t49935 = true := by
  dsimp only [t49935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83975_ok]
  decide +kernel
def t49934 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t49934_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,0,2,3,7] [8] [] t49934 = true := by
  decide +kernel
def t49933 : CertTree := (.branch false t83970 [(2,t83971),(4,t83972),(6,t83973),(9,t83974)])
theorem t49933_ok : checkTreeNode 11 72 9 [1,7,0,4,0,6,0,2,3,0] [] [] t49933 = true := by
  dsimp only [t49933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83970_ok,t83971_ok,t83972_ok,t83973_ok,t83974_ok]
  decide +kernel
def t49932 : CertTree := (.branch false t83965 [(2,t83966),(5,t83967),(6,t83968),(9,t83969)])
theorem t49932_ok : checkTreeNode 11 72 9 [1,7,0,4,6,0,0,2,3,0] [] [] t49932 = true := by
  dsimp only [t49932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83965_ok,t83966_ok,t83967_ok,t83968_ok,t83969_ok]
  decide +kernel
def t49931 : CertTree := (.branch false t83960 [(2,t83961),(4,t83962),(5,t83963),(6,t83964)])
theorem t49931_ok : checkTreeNode 11 72 9 [1,6,0,4,0,0,0,2,3,8] [] [] t49931 = true := by
  dsimp only [t49931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83960_ok,t83961_ok,t83962_ok,t83963_ok,t83964_ok]
  decide +kernel
def t49930 : CertTree := (.dual 6 [(1,p 0x15294914a40a51c99a314824418820c2)] [])
theorem t49930_ok : checkTreeNode 11 72 9 [1,6,0,4,0,0,8,2,3,0] [] [] t49930 = true := by
  decide +kernel
def t49929 : CertTree := (.branch false t83955 [(2,t83956),(4,t83957),(6,t83958),(9,t83959)])
theorem t49929_ok : checkTreeNode 11 72 9 [1,6,0,4,0,8,0,2,3,0] [] [] t49929 = true := by
  dsimp only [t49929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83955_ok,t83956_ok,t83957_ok,t83958_ok,t83959_ok]
  decide +kernel
def t49928 : CertTree := (.branch false t83950 [(2,t83951),(5,t83952),(6,t83953),(9,t83954)])
theorem t49928_ok : checkTreeNode 11 72 9 [1,6,0,4,8,0,0,2,3,0] [] [] t49928 = true := by
  dsimp only [t49928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83950_ok,t83951_ok,t83952_ok,t83953_ok,t83954_ok]
  decide +kernel
def t49927 : CertTree := (.dual 10001 [(833,p 0x54a52452905533462903146),(834,p 0x54a52452904d13462902946)] [])
theorem t49927_ok : checkTreeNode 11 72 9 [1,6,8,4,0,0,0,2,3,0] [] [] t49927 = true := by
  decide +kernel
def t49926 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t49926_ok : checkTreeNode 11 72 9 [1,6,0,4,0,0,0,2,3,0] [8] [] t49926 = true := by
  decide +kernel
def t49925 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t49925_ok : checkTreeNode 11 72 9 [1,0,4,0,0,7,8,2,3,6] [] [] t49925 = true := by
  decide +kernel
def t49924 : CertTree := (.advance 8 10 t83949)
theorem t49924_ok : checkTreeNode 11 72 9 [1,0,4,0,8,7,0,2,3,6] [] [] t49924 = true := by
  dsimp only [t49924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83949_ok]
  decide +kernel
def t49923 : CertTree := (.advance 8 10 t83948)
theorem t49923_ok : checkTreeNode 11 72 9 [1,0,4,8,0,7,0,2,3,6] [] [] t49923 = true := by
  dsimp only [t49923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83948_ok]
  decide +kernel
def t49922 : CertTree := (.conflictDup 0 2 8 10)
theorem t49922_ok : checkTreeNode 11 72 9 [1,8,4,0,0,7,0,2,3,6] [] [] t49922 = true := by
  decide +kernel
def t49921 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t49921_ok : checkTreeNode 11 72 9 [1,0,4,0,0,7,0,2,3,6] [8] [] t49921 = true := by
  decide +kernel
def t49920 : CertTree := (.dual 10000 [(714,p 0x88e628d1483122082),(715,p 0x78e628b14830e1882),(714,p 0x78e628b10830e1882)] [])
theorem t49920_ok : checkTreeNode 11 72 9 [1,0,4,0,7,0,8,2,3,6] [] [] t49920 = true := by
  decide +kernel
def t49919 : CertTree := (.advance 8 10 t83947)
theorem t49919_ok : checkTreeNode 11 72 9 [1,0,4,0,7,8,0,2,3,6] [] [] t49919 = true := by
  dsimp only [t49919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83947_ok]
  decide +kernel
def t49918 : CertTree := (.dual 10000 [(833,p 0xaa2318a18c40e1882),(1667,p 0x4cd18c50e1882),(2500,p 0x318c)] [])
theorem t49918_ok : checkTreeNode 11 72 9 [1,0,4,8,7,0,0,2,3,6] [] [] t49918 = true := by
  decide +kernel
def t49917 : CertTree := (.conflictDup 0 2 8 10)
theorem t49917_ok : checkTreeNode 11 72 9 [1,8,4,0,7,0,0,2,3,6] [] [] t49917 = true := by
  decide +kernel
def t49916 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t49916_ok : checkTreeNode 11 72 9 [1,0,4,0,7,0,0,2,3,6] [8] [] t49916 = true := by
  decide +kernel
def t49915 : CertTree := (.conflictDup 6 8 8 10)
theorem t49915_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,8,2,3,7] [] [] t49915 = true := by
  decide +kernel
def t49914 : CertTree := (.branch false t83943 [(1,t83944),(3,t83945),(6,t83946)])
theorem t49914_ok : checkTreeNode 11 72 9 [1,0,4,0,8,6,0,2,3,7] [] [] t49914 = true := by
  dsimp only [t49914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83943_ok,t83944_ok,t83945_ok,t83946_ok]
  decide +kernel
def t49913 : CertTree := (.conflictDup 2 4 7 10)
theorem t49913_ok : checkTreeNode 11 72 9 [1,0,4,8,0,6,0,2,3,7] [] [] t49913 = true := by
  decide +kernel
def t49912 : CertTree := (.conflictDup 1 3 7 10)
theorem t49912_ok : checkTreeNode 11 72 9 [1,8,4,0,0,6,0,2,3,7] [] [] t49912 = true := by
  decide +kernel
def t49911 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t49911_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,0,2,3,7] [8] [] t49911 = true := by
  decide +kernel
def t49910 : CertTree := (.conflictDup 4 6 7 10)
theorem t49910_ok : checkTreeNode 11 72 9 [1,0,4,0,7,6,0,2,3,8] [] [] t49910 = true := by
  decide +kernel
def t49909 : CertTree := (.conflictDup 4 6 6 9)
theorem t49909_ok : checkTreeNode 11 72 9 [1,0,4,0,7,6,8,2,3,0] [] [] t49909 = true := by
  decide +kernel
def t49908 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e6122082),(834,p 0x15294914a41320e6122082)] [])
theorem t49908_ok : checkTreeNode 11 72 9 [1,0,4,8,7,6,0,2,3,0] [] [] t49908 = true := by
  decide +kernel
def t49907 : CertTree := (.conflictDup 0 3 4 6)
theorem t49907_ok : checkTreeNode 11 72 9 [1,8,4,0,7,6,0,2,3,0] [] [] t49907 = true := by
  decide +kernel
def t49906 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t49906_ok : checkTreeNode 11 72 9 [1,0,4,0,7,6,0,2,3,0] [8] [] t49906 = true := by
  decide +kernel
def t49905 : CertTree := (.conflictDup 6 8 8 10)
theorem t49905_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,8,2,3,7] [] [] t49905 = true := by
  decide +kernel
def t49904 : CertTree := (.branch false t83939 [(1,t83940),(3,t83941),(6,t83942)])
theorem t49904_ok : checkTreeNode 11 72 9 [1,0,4,0,6,8,0,2,3,7] [] [] t49904 = true := by
  dsimp only [t49904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83939_ok,t83940_ok,t83941_ok,t83942_ok]
  decide +kernel
def t49903 : CertTree := (.conflictDup 2 4 7 10)
theorem t49903_ok : checkTreeNode 11 72 9 [1,0,4,8,6,0,0,2,3,7] [] [] t49903 = true := by
  decide +kernel
def t49902 : CertTree := (.conflictDup 1 3 7 10)
theorem t49902_ok : checkTreeNode 11 72 9 [1,8,4,0,6,0,0,2,3,7] [] [] t49902 = true := by
  decide +kernel
def t49901 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t49901_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,0,2,3,7] [8] [] t49901 = true := by
  decide +kernel
def t49900 : CertTree := (.conflictDup 4 6 7 10)
theorem t49900_ok : checkTreeNode 11 72 9 [1,0,4,0,6,7,0,2,3,8] [] [] t49900 = true := by
  decide +kernel
def t49899 : CertTree := (.conflictDup 4 6 6 9)
theorem t49899_ok : checkTreeNode 11 72 9 [1,0,4,0,6,7,8,2,3,0] [] [] t49899 = true := by
  decide +kernel
def t49898 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e6122082),(834,p 0x15294914a41320e6122082)] [])
theorem t49898_ok : checkTreeNode 11 72 9 [1,0,4,8,6,7,0,2,3,0] [] [] t49898 = true := by
  decide +kernel
def t49897 : CertTree := (.conflictDup 0 3 4 6)
theorem t49897_ok : checkTreeNode 11 72 9 [1,8,4,0,6,7,0,2,3,0] [] [] t49897 = true := by
  decide +kernel
def t49896 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t49896_ok : checkTreeNode 11 72 9 [1,0,4,0,6,7,0,2,3,0] [8] [] t49896 = true := by
  decide +kernel
def t25520 : CertTree := (.conflictDup 6 8 8 10)
theorem t25520_ok : checkTreeNode 11 72 8 [1,0,0,4,0,0,7,2,3,6] [] [] t25520 = true := by
  decide +kernel
def t25519 : CertTree := (.branch false t49939 [(1,t49940),(2,t49941),(4,t49942),(6,t49943)])
theorem t25519_ok : checkTreeNode 11 72 8 [1,0,0,4,0,7,0,2,3,6] [] [] t25519 = true := by
  dsimp only [t25519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49939_ok,t49940_ok,t49941_ok,t49942_ok,t49943_ok]
  decide +kernel
def t25518 : CertTree := (.conflictDup 3 5 7 10)
theorem t25518_ok : checkTreeNode 11 72 8 [1,0,0,4,7,0,0,2,3,6] [] [] t25518 = true := by
  decide +kernel
def t25517 : CertTree := (.conflictDup 2 4 7 10)
theorem t25517_ok : checkTreeNode 11 72 8 [1,0,7,4,0,0,0,2,3,6] [] [] t25517 = true := by
  decide +kernel
def t25516 : CertTree := (.dual 2 [(1,p 0x44d2c529020c6),(1,p 0x318c)] [])
theorem t25516_ok : checkTreeNode 11 72 8 [1,7,0,4,0,0,0,2,3,6] [] [] t25516 = true := by
  decide +kernel
def t25515 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t25515_ok : checkTreeNode 11 72 8 [1,0,0,4,0,0,0,2,3,6] [7] [] t25515 = true := by
  decide +kernel
def t25514 : CertTree := (.branch false t49934 [(1,t49935),(2,t49936),(4,t49937),(6,t49938)])
theorem t25514_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,0,2,3,7] [] [] t25514 = true := by
  dsimp only [t25514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49934_ok,t49935_ok,t49936_ok,t49937_ok,t49938_ok]
  decide +kernel
def t25513 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t25513_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,7,2,3,0] [] [] t25513 = true := by
  decide +kernel
def t25512 : CertTree := (.dual 20 [(1,p 0x15294914a41528e612728939069a3082),(3,p 0x15294914a40839c48a1082),(2,p 0xa94a48a52038a1082)] [])
theorem t25512_ok : checkTreeNode 11 72 8 [1,0,0,4,7,6,0,2,3,0] [] [] t25512 = true := by
  decide +kernel
def t25511 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t25511_ok : checkTreeNode 11 72 8 [1,0,7,4,0,6,0,2,3,0] [] [] t25511 = true := by
  decide +kernel
def t25510 : CertTree := (.advance 0 2 t49933)
theorem t25510_ok : checkTreeNode 11 72 8 [1,7,0,4,0,6,0,2,3,0] [] [] t25510 = true := by
  dsimp only [t25510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49933_ok]
  decide +kernel
def t25509 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t25509_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,0,2,3,0] [7] [] t25509 = true := by
  decide +kernel
def t25508 : CertTree := (.conflictDup 3 5 8 10)
theorem t25508_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,0,2,3,7] [] [] t25508 = true := by
  decide +kernel
def t25507 : CertTree := (.dual 20 [(1,p 0x15294914a40a51c99262883105962882),(1,p 0x15294914a40a51c99062873105962882),(2,p 0x54a52438a1082)] [])
theorem t25507_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,7,2,3,0] [] [] t25507 = true := by
  decide +kernel
def t25506 : CertTree := (.dual 10004 [(667,p 0x15294914a41528e612728939069a3082),(666,p 0x15294914a40739c48a1082),(334,p 0xa94a48a52048a1082),(666,p 0x1529490a1082)] [])
theorem t25506_ok : checkTreeNode 11 72 8 [1,0,0,4,6,7,0,2,3,0] [] [] t25506 = true := by
  decide +kernel
def t25505 : CertTree := (.dual 10002 [(833,p 0x15294914a4154c6314318818c3122082),(834,p 0xa94a48a5209a2318a18c4122082)] [])
theorem t25505_ok : checkTreeNode 11 72 8 [1,0,7,4,6,0,0,2,3,0] [] [] t25505 = true := by
  decide +kernel
def t25504 : CertTree := (.advance 0 2 t49932)
theorem t25504_ok : checkTreeNode 11 72 8 [1,7,0,4,6,0,0,2,3,0] [] [] t25504 = true := by
  dsimp only [t25504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49932_ok]
  decide +kernel
def t25503 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873106962882),(2,p 0x2a529229482a88e62863105922082),(2,p 0x15294914a40f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t25503_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,0,2,3,0] [7] [] t25503 = true := by
  decide +kernel
def t25502 : CertTree := (.branch false t49926 [(2,t49927),(4,t49928),(5,t49929),(6,t49930),(9,t49931)])
theorem t25502_ok : checkTreeNode 11 72 8 [1,6,0,4,0,0,0,2,3,0] [] [] t25502 = true := by
  dsimp only [t25502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49926_ok,t49927_ok,t49928_ok,t49929_ok,t49930_ok,t49931_ok]
  decide +kernel
def t25501 : CertTree := (.conflictDup 6 8 8 10)
theorem t25501_ok : checkTreeNode 11 72 8 [1,0,4,0,0,0,7,2,3,6] [] [] t25501 = true := by
  decide +kernel
def t25500 : CertTree := (.branch false t49921 [(1,t49922),(3,t49923),(4,t49924),(6,t49925)])
theorem t25500_ok : checkTreeNode 11 72 8 [1,0,4,0,0,7,0,2,3,6] [] [] t25500 = true := by
  dsimp only [t25500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49921_ok,t49922_ok,t49923_ok,t49924_ok,t49925_ok]
  decide +kernel
def t25499 : CertTree := (.branch false t49916 [(1,t49917),(3,t49918),(5,t49919),(6,t49920)])
theorem t25499_ok : checkTreeNode 11 72 8 [1,0,4,0,7,0,0,2,3,6] [] [] t25499 = true := by
  dsimp only [t25499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49916_ok,t49917_ok,t49918_ok,t49919_ok,t49920_ok]
  decide +kernel
def t25498 : CertTree := (.conflictDup 2 4 7 10)
theorem t25498_ok : checkTreeNode 11 72 8 [1,0,4,7,0,0,0,2,3,6] [] [] t25498 = true := by
  decide +kernel
def t25497 : CertTree := (.conflictDup 1 3 7 10)
theorem t25497_ok : checkTreeNode 11 72 8 [1,7,4,0,0,0,0,2,3,6] [] [] t25497 = true := by
  decide +kernel
def t25496 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t25496_ok : checkTreeNode 11 72 8 [1,0,4,0,0,0,0,2,3,6] [7] [] t25496 = true := by
  decide +kernel
def t25495 : CertTree := (.branch false t49911 [(1,t49912),(3,t49913),(4,t49914),(6,t49915)])
theorem t25495_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,0,2,3,7] [] [] t25495 = true := by
  dsimp only [t25495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49911_ok,t49912_ok,t49913_ok,t49914_ok,t49915_ok]
  decide +kernel
def t25494 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t25494_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,7,2,3,0] [] [] t25494 = true := by
  decide +kernel
def t25493 : CertTree := (.branch false t49906 [(1,t49907),(3,t49908),(6,t49909),(9,t49910)])
theorem t25493_ok : checkTreeNode 11 72 8 [1,0,4,0,7,6,0,2,3,0] [] [] t25493 = true := by
  dsimp only [t25493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49906_ok,t49907_ok,t49908_ok,t49909_ok,t49910_ok]
  decide +kernel
def t25492 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t25492_ok : checkTreeNode 11 72 8 [1,0,4,7,0,6,0,2,3,0] [] [] t25492 = true := by
  decide +kernel
def t25491 : CertTree := (.dual 10002 [(556,p 0x15294914a41324e62268c41842082102),(1388,p 0x54a52452904473986922106),(1389,p 0x15294914a40739c6922106)] [])
theorem t25491_ok : checkTreeNode 11 72 8 [1,7,4,0,0,6,0,2,3,0] [] [] t25491 = true := by
  decide +kernel
def t25490 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t25490_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,0,2,3,0] [7] [] t25490 = true := by
  decide +kernel
def t25489 : CertTree := (.branch false t49901 [(1,t49902),(3,t49903),(5,t49904),(6,t49905)])
theorem t25489_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,0,2,3,7] [] [] t25489 = true := by
  dsimp only [t25489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49901_ok,t49902_ok,t49903_ok,t49904_ok,t49905_ok]
  decide +kernel
def t25488 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t25488_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,7,2,3,0] [] [] t25488 = true := by
  decide +kernel
def t25487 : CertTree := (.branch false t49896 [(1,t49897),(3,t49898),(6,t49899),(9,t49900)])
theorem t25487_ok : checkTreeNode 11 72 8 [1,0,4,0,6,7,0,2,3,0] [] [] t25487 = true := by
  dsimp only [t25487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49896_ok,t49897_ok,t49898_ok,t49899_ok,t49900_ok]
  decide +kernel
def t25486 : CertTree := (.dual 10002 [(833,p 0x15294914a4154c6314318818c3122082),(834,p 0xa94a48a5209a2318a18c4122082)] [])
theorem t25486_ok : checkTreeNode 11 72 8 [1,0,4,7,6,0,0,2,3,0] [] [] t25486 = true := by
  decide +kernel
def t25485 : CertTree := (.dual 20 [(1,p 0x15294914a4134c831468a41852082902),(5,p 0x15294914a4113463142908),(1,p 0xa94a4913463142108)] [])
theorem t25485_ok : checkTreeNode 11 72 8 [1,7,4,0,6,0,0,2,3,0] [] [] t25485 = true := by
  decide +kernel
def t25484 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t25484_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,0,2,3,0] [7] [] t25484 = true := by
  decide +kernel
def t10351 : CertTree := (.branch false t25515 [(1,t25516),(2,t25517),(4,t25518),(5,t25519),(6,t25520)])
theorem t10351_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,0,2,3,6] [] [] t10351 = true := by
  dsimp only [t10351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25515_ok,t25516_ok,t25517_ok,t25518_ok,t25519_ok,t25520_ok]
  decide +kernel
def t10350 : CertTree := (.dual 10004 [(78,p 0x2a5292294814a3954c929069a2882),(310,p 0x2a5292294814a3933c62905922082),(620,p 0x2a5292294814a3933462905922082),(310,p 0x2a5292294814a3913462905922082),(232,p 0x15294914a40d34629048a1082),(698,p 0x54a524529034b14a40a1082),(1861,p 0x5294)] [])
theorem t10350_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,6,2,3,0] [] [] t10350 = true := by
  decide +kernel
def t10349 : CertTree := (.branch false t25509 [(1,t25510),(2,t25511),(4,t25512),(6,t25513),(9,t25514)])
theorem t10349_ok : checkTreeNode 11 72 7 [1,0,0,4,0,6,0,2,3,0] [] [] t10349 = true := by
  dsimp only [t10349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25509_ok,t25510_ok,t25511_ok,t25512_ok,t25513_ok,t25514_ok]
  decide +kernel
def t10348 : CertTree := (.branch false t25503 [(1,t25504),(2,t25505),(5,t25506),(6,t25507),(9,t25508)])
theorem t10348_ok : checkTreeNode 11 72 7 [1,0,0,4,6,0,0,2,3,0] [] [] t10348 = true := by
  dsimp only [t10348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25503_ok,t25504_ok,t25505_ok,t25506_ok,t25507_ok,t25508_ok]
  decide +kernel
def t10347 : CertTree := (.dual 10002 [(833,p 0x2a529229482a99a314818a3122082),(834,p 0x2a529229482689a314814a3122082)] [])
theorem t10347_ok : checkTreeNode 11 72 7 [1,0,6,4,0,0,0,2,3,0] [] [] t10347 = true := by
  decide +kernel
def t10346 : CertTree := (.advance 0 2 t25502)
theorem t10346_ok : checkTreeNode 11 72 7 [1,6,0,4,0,0,0,2,3,0] [] [] t10346 = true := by
  dsimp only [t10346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25502_ok]
  decide +kernel
def t10345 : CertTree := (.dual 30 [(1,p 0x54a52452905554472906962882),(2,p 0x54a52452905513c62905922082),(2,p 0x54a52452903cf34529038e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t10345_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,0,2,3,0] [6] [] t10345 = true := by
  decide +kernel
def t10344 : CertTree := (.branch false t25496 [(1,t25497),(3,t25498),(4,t25499),(5,t25500),(6,t25501)])
theorem t10344_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,0,2,3,6] [] [] t10344 = true := by
  dsimp only [t10344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25496_ok,t25497_ok,t25498_ok,t25499_ok,t25500_ok,t25501_ok]
  decide +kernel
def t10343 : CertTree := (.dual 9998 [(247,p 0x2a5292294814a39344d1483162882),(185,p 0x2a5292294814a39344b1483162882),(617,p 0x2a5292294814a39344b1483122082),(247,p 0x2a5292294814a39144b1483122082),(185,p 0x2a5292294814a3913cb1483122082),(62,p 0x529414a50e1882)] [])
theorem t10343_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,6,2,3,0] [] [] t10343 = true := by
  decide +kernel
def t10342 : CertTree := (.branch false t25490 [(1,t25491),(3,t25492),(4,t25493),(6,t25494),(9,t25495)])
theorem t10342_ok : checkTreeNode 11 72 7 [1,0,4,0,0,6,0,2,3,0] [] [] t10342 = true := by
  dsimp only [t10342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25490_ok,t25491_ok,t25492_ok,t25493_ok,t25494_ok,t25495_ok]
  decide +kernel
def t10341 : CertTree := (.branch false t25484 [(1,t25485),(3,t25486),(5,t25487),(6,t25488),(9,t25489)])
theorem t10341_ok : checkTreeNode 11 72 7 [1,0,4,0,6,0,0,2,3,0] [] [] t10341 = true := by
  dsimp only [t10341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25484_ok,t25485_ok,t25486_ok,t25487_ok,t25488_ok,t25489_ok]
  decide +kernel
def t10340 : CertTree := (.dual 10002 [(833,p 0x2a529229482a99a314818a3122082),(834,p 0x2a529229482689a314814a3122082)] [])
theorem t10340_ok : checkTreeNode 11 72 7 [1,0,4,6,0,0,0,2,3,0] [] [] t10340 = true := by
  decide +kernel
def t10339 : CertTree := (.dual 10002 [(417,p 0x2a529229482a99a68c41842082102),(625,p 0xa94a48a520aa26962906),(833,p 0xa94a48a52099a6962906),(417,p 0xa94a48a52089a6922106),(833,p 0x294a1a294a),(1250,p 0xa528318c)] [])
theorem t10339_ok : checkTreeNode 11 72 7 [1,6,4,0,0,0,0,2,3,0] [] [] t10339 = true := by
  decide +kernel
def t10338 : CertTree := (.dual 30 [(1,p 0x54a524529055544f1883162882),(2,p 0x54a52452905513cd1483122082),(2,p 0x15294914a40f3cd14840e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t10338_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,0,2,3,0] [6] [] t10338 = true := by
  decide +kernel
def t3257 : CertTree := (.branch false t10345 [(1,t10346),(2,t10347),(4,t10348),(5,t10349),(6,t10350),(9,t10351)])
theorem t3257_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,0,2,3,0] [] [] t3257 = true := by
  dsimp only [t3257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10345_ok,t10346_ok,t10347_ok,t10348_ok,t10349_ok,t10350_ok,t10351_ok]
  decide +kernel
def t3256 : CertTree := (.branch false t10338 [(1,t10339),(3,t10340),(4,t10341),(5,t10342),(6,t10343),(9,t10344)])
theorem t3256_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,0,2,3,0] [] [] t3256 = true := by
  dsimp only [t3256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10338_ok,t10339_ok,t10340_ok,t10341_ok,t10342_ok,t10343_ok,t10344_ok]
  decide +kernel
def t720 : CertTree := (.advance 7 9 t3257)
theorem t720_ok : checkTreeNode 11 72 5 [1,0,0,4,0,0,0,2,3,0] [] [] t720 = true := by
  dsimp only [t720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3257_ok]
  decide +kernel
def t719 : CertTree := (.advance 7 9 t3256)
theorem t719_ok : checkTreeNode 11 72 5 [1,0,4,0,0,0,0,2,3,0] [] [] t719 = true := by
  dsimp only [t719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3256_ok]
  decide +kernel
end Pure11L72
