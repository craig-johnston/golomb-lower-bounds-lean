import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226007 : CertTree := (.conflictDup 1 4 6 10)
theorem t226007_ok : checkTreeNode 11 72 16 [1,9,15,2,11,6,14,4,3,5] [] [] t226007 = true := by
  decide +kernel
def t226006 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t226006_ok : checkTreeNode 11 72 16 [1,9,0,2,11,6,14,4,3,5] [15] [] t226006 = true := by
  decide +kernel
def t226005 : CertTree := (.conflictDup 2 5 6 10)
theorem t226005_ok : checkTreeNode 11 72 16 [1,9,14,2,11,6,15,4,3,5] [] [] t226005 = true := by
  decide +kernel
def t226004 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t226004_ok : checkTreeNode 11 72 16 [1,9,14,2,11,6,0,4,3,5] [15] [] t226004 = true := by
  decide +kernel
def t220665 : CertTree := (.branch false t226006 [(2,t226007)])
theorem t220665_ok : checkTreeNode 11 72 15 [1,9,0,2,11,6,14,4,3,5] [] [] t220665 = true := by
  dsimp only [t220665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226006_ok,t226007_ok]
  decide +kernel
def t220664 : CertTree := (.branch false t226004 [(6,t226005)])
theorem t220664_ok : checkTreeNode 11 72 15 [1,9,14,2,11,6,0,4,3,5] [] [] t220664 = true := by
  dsimp only [t220664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226004_ok,t226005_ok]
  decide +kernel
def t220663 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t220663_ok : checkTreeNode 11 72 15 [1,9,0,2,11,6,0,4,3,5] [14] [] t220663 = true := by
  decide +kernel
def t220662 : CertTree := (.conflictDup 0 3 6 9)
theorem t220662_ok : checkTreeNode 11 72 15 [1,9,11,2,0,6,14,4,3,5] [] [] t220662 = true := by
  decide +kernel
def t220661 : CertTree := (.conflictDup 1 3 4 6)
theorem t220661_ok : checkTreeNode 11 72 15 [1,9,11,2,14,6,0,4,3,5] [] [] t220661 = true := by
  decide +kernel
def t220660 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t220660_ok : checkTreeNode 11 72 15 [1,9,11,2,0,6,0,4,3,5] [14] [] t220660 = true := by
  decide +kernel
def t220659 : CertTree := (.conflictDup 0 3 6 9)
theorem t220659_ok : checkTreeNode 11 72 15 [1,5,14,2,10,9,13,4,3,8] [] [] t220659 = true := by
  decide +kernel
def t220658 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220658_ok : checkTreeNode 11 72 15 [1,5,0,2,10,9,13,4,3,8] [14] [] t220658 = true := by
  decide +kernel
def t220657 : CertTree := (.conflictDup 2 4 7 10)
theorem t220657_ok : checkTreeNode 11 72 15 [1,5,14,2,8,13,11,4,3,9] [] [] t220657 = true := by
  decide +kernel
def t220656 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220656_ok : checkTreeNode 11 72 15 [1,5,0,2,8,13,11,4,3,9] [14] [] t220656 = true := by
  decide +kernel
def t220655 : CertTree := (.conflictDup 2 4 7 10)
theorem t220655_ok : checkTreeNode 11 72 15 [1,5,14,2,8,11,13,4,3,9] [] [] t220655 = true := by
  decide +kernel
def t220654 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220654_ok : checkTreeNode 11 72 15 [1,5,0,2,8,11,13,4,3,9] [14] [] t220654 = true := by
  decide +kernel
def t208503 : CertTree := (.conflictDup 3 5 6 8)
theorem t208503_ok : checkTreeNode 11 72 14 [1,9,0,2,13,6,11,4,3,5] [] [] t208503 = true := by
  decide +kernel
def t208502 : CertTree := (.conflictDup 0 3 6 10)
theorem t208502_ok : checkTreeNode 11 72 14 [1,9,13,2,0,6,11,4,3,5] [] [] t208502 = true := by
  decide +kernel
def t208501 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t208501_ok : checkTreeNode 11 72 14 [1,9,0,2,0,6,11,4,3,5] [13] [] t208501 = true := by
  decide +kernel
def t208500 : CertTree := (.branch false t220663 [(2,t220664),(6,t220665)])
theorem t208500_ok : checkTreeNode 11 72 14 [1,9,0,2,11,6,0,4,3,5] [] [] t208500 = true := by
  dsimp only [t208500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220663_ok,t220664_ok,t220665_ok]
  decide +kernel
def t208499 : CertTree := (.branch false t220660 [(4,t220661),(6,t220662)])
theorem t208499_ok : checkTreeNode 11 72 14 [1,9,11,2,0,6,0,4,3,5] [] [] t208499 = true := by
  dsimp only [t208499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220660_ok,t220661_ok,t220662_ok]
  decide +kernel
def t208498 : CertTree := (.branch false t220658 [(2,t220659)])
theorem t208498_ok : checkTreeNode 11 72 14 [1,5,0,2,10,9,13,4,3,8] [] [] t208498 = true := by
  dsimp only [t208498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220658_ok,t220659_ok]
  decide +kernel
def t208497 : CertTree := (.conflictDup 2 4 7 10)
theorem t208497_ok : checkTreeNode 11 72 14 [1,5,13,2,10,9,0,4,3,8] [] [] t208497 = true := by
  decide +kernel
def t208496 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t208496_ok : checkTreeNode 11 72 14 [1,5,0,2,10,9,0,4,3,8] [13] [] t208496 = true := by
  decide +kernel
def t208495 : CertTree := (.branch false t220656 [(2,t220657)])
theorem t208495_ok : checkTreeNode 11 72 14 [1,5,0,2,8,13,11,4,3,9] [] [] t208495 = true := by
  dsimp only [t208495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220656_ok,t220657_ok]
  decide +kernel
def t208494 : CertTree := (.conflictDup 1 3 6 9)
theorem t208494_ok : checkTreeNode 11 72 14 [1,5,13,2,8,0,11,4,3,9] [] [] t208494 = true := by
  decide +kernel
def t208493 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t208493_ok : checkTreeNode 11 72 14 [1,5,0,2,8,0,11,4,3,9] [13] [] t208493 = true := by
  decide +kernel
def t208492 : CertTree := (.branch false t220654 [(2,t220655)])
theorem t208492_ok : checkTreeNode 11 72 14 [1,5,0,2,8,11,13,4,3,9] [] [] t208492 = true := by
  dsimp only [t208492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220654_ok,t220655_ok]
  decide +kernel
def t208491 : CertTree := (.conflictDup 0 3 4 6)
theorem t208491_ok : checkTreeNode 11 72 14 [1,5,13,2,8,11,0,4,3,9] [] [] t208491 = true := by
  decide +kernel
def t208490 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t208490_ok : checkTreeNode 11 72 14 [1,5,0,2,8,11,0,4,3,9] [13] [] t208490 = true := by
  decide +kernel
def t185485 : CertTree := (.branch false t208501 [(2,t208502),(4,t208503)])
theorem t185485_ok : checkTreeNode 11 72 13 [1,9,0,2,0,6,11,4,3,5] [] [] t185485 = true := by
  dsimp only [t185485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208501_ok,t208502_ok,t208503_ok]
  decide +kernel
def t185484 : CertTree := (.advance 3 5 t208500)
theorem t185484_ok : checkTreeNode 11 72 13 [1,9,0,2,11,6,0,4,3,5] [] [] t185484 = true := by
  dsimp only [t185484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208500_ok]
  decide +kernel
def t185483 : CertTree := (.advance 2 4 t208499)
theorem t185483_ok : checkTreeNode 11 72 13 [1,9,11,2,0,6,0,4,3,5] [] [] t185483 = true := by
  dsimp only [t185483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208499_ok]
  decide +kernel
def t185482 : CertTree := (.branch false t208496 [(2,t208497),(6,t208498)])
theorem t185482_ok : checkTreeNode 11 72 13 [1,5,0,2,10,9,0,4,3,8] [] [] t185482 = true := by
  dsimp only [t185482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208496_ok,t208497_ok,t208498_ok]
  decide +kernel
def t185481 : CertTree := (.branch false t208493 [(2,t208494),(5,t208495)])
theorem t185481_ok : checkTreeNode 11 72 13 [1,5,0,2,8,0,11,4,3,9] [] [] t185481 = true := by
  dsimp only [t185481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208493_ok,t208494_ok,t208495_ok]
  decide +kernel
def t185480 : CertTree := (.branch false t208490 [(2,t208491),(6,t208492)])
theorem t185480_ok : checkTreeNode 11 72 13 [1,5,0,2,8,11,0,4,3,9] [] [] t185480 = true := by
  dsimp only [t185480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208490_ok,t208491_ok,t208492_ok]
  decide +kernel
def t153729 : CertTree := (.advance 7 10 t185485)
theorem t153729_ok : checkTreeNode 11 72 12 [1,9,0,2,0,6,11,4,3,5] [] [] t153729 = true := by
  dsimp only [t153729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185485_ok]
  decide +kernel
def t153728 : CertTree := (.advance 7 10 t185484)
theorem t153728_ok : checkTreeNode 11 72 12 [1,9,0,2,11,6,0,4,3,5] [] [] t153728 = true := by
  dsimp only [t153728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185484_ok]
  decide +kernel
def t153727 : CertTree := (.advance 7 10 t185483)
theorem t153727_ok : checkTreeNode 11 72 12 [1,9,11,2,0,6,0,4,3,5] [] [] t153727 = true := by
  dsimp only [t153727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185483_ok]
  decide +kernel
def t153726 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t153726_ok : checkTreeNode 11 72 12 [1,9,0,2,0,6,0,4,3,5] [11] [] t153726 = true := by
  decide +kernel
def t153725 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t153725_ok : checkTreeNode 11 72 12 [1,0,8,2,0,5,11,4,3,6] [] [] t153725 = true := by
  decide +kernel
def t153724 : CertTree := (.conflictDup 3 5 7 10)
theorem t153724_ok : checkTreeNode 11 72 12 [1,0,8,2,11,5,0,4,3,6] [] [] t153724 = true := by
  decide +kernel
def t153723 : CertTree := (.dual 5 [(1,p 0x2641cc3462902946)] [])
theorem t153723_ok : checkTreeNode 11 72 12 [1,11,8,2,0,5,0,4,3,6] [] [] t153723 = true := by
  decide +kernel
def t153722 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t153722_ok : checkTreeNode 11 72 12 [1,0,8,2,0,5,0,4,3,6] [11] [] t153722 = true := by
  decide +kernel
def t153721 : CertTree := (.advance 3 5 t185482)
theorem t153721_ok : checkTreeNode 11 72 12 [1,5,0,2,10,9,0,4,3,8] [] [] t153721 = true := by
  dsimp only [t153721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185482_ok]
  decide +kernel
def t153720 : CertTree := (.advance 8 10 t185481)
theorem t153720_ok : checkTreeNode 11 72 12 [1,5,0,2,8,0,11,4,3,9] [] [] t153720 = true := by
  dsimp only [t153720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185481_ok]
  decide +kernel
def t153719 : CertTree := (.advance 8 10 t185480)
theorem t153719_ok : checkTreeNode 11 72 12 [1,5,0,2,8,11,0,4,3,9] [] [] t153719 = true := by
  dsimp only [t153719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185480_ok]
  decide +kernel
def t153718 : CertTree := (.conflictDup 1 3 7 10)
theorem t153718_ok : checkTreeNode 11 72 12 [1,5,11,2,8,0,0,4,3,9] [] [] t153718 = true := by
  decide +kernel
def t153717 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t153717_ok : checkTreeNode 11 72 12 [1,5,0,2,8,0,0,4,3,9] [11] [] t153717 = true := by
  decide +kernel
def t115974 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t115974_ok : checkTreeNode 11 72 11 [1,0,9,2,0,6,10,4,3,5] [] [] t115974 = true := by
  decide +kernel
def t115973 : CertTree := (.conflictDup 3 5 7 10)
theorem t115973_ok : checkTreeNode 11 72 11 [1,0,9,2,10,6,0,4,3,5] [] [] t115973 = true := by
  decide +kernel
def t115972 : CertTree := (.conflictDup 0 2 2 4)
theorem t115972_ok : checkTreeNode 11 72 11 [1,10,9,2,0,6,0,4,3,5] [] [] t115972 = true := by
  decide +kernel
def t115971 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t115971_ok : checkTreeNode 11 72 11 [1,0,9,2,0,6,0,4,3,5] [10] [] t115971 = true := by
  decide +kernel
def t115970 : CertTree := (.branch false t153726 [(2,t153727),(4,t153728),(6,t153729)])
theorem t115970_ok : checkTreeNode 11 72 11 [1,9,0,2,0,6,0,4,3,5] [] [] t115970 = true := by
  dsimp only [t115970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153726_ok,t153727_ok,t153728_ok,t153729_ok]
  decide +kernel
def t115969 : CertTree := (.branch false t153722 [(1,t153723),(4,t153724),(6,t153725)])
theorem t115969_ok : checkTreeNode 11 72 11 [1,0,8,2,0,5,0,4,3,6] [] [] t115969 = true := by
  dsimp only [t115969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153722_ok,t153723_ok,t153724_ok,t153725_ok]
  decide +kernel
def t115968 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t115968_ok : checkTreeNode 11 72 11 [1,5,0,2,0,9,10,4,3,8] [] [] t115968 = true := by
  decide +kernel
def t115967 : CertTree := (.advance 8 10 t153721)
theorem t115967_ok : checkTreeNode 11 72 11 [1,5,0,2,10,9,0,4,3,8] [] [] t115967 = true := by
  dsimp only [t115967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153721_ok]
  decide +kernel
def t115966 : CertTree := (.conflictDup 1 3 7 10)
theorem t115966_ok : checkTreeNode 11 72 11 [1,5,10,2,0,9,0,4,3,8] [] [] t115966 = true := by
  decide +kernel
def t115965 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115965_ok : checkTreeNode 11 72 11 [1,5,0,2,0,9,0,4,3,8] [10] [] t115965 = true := by
  decide +kernel
def t115964 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(1666,p 0x162948)] [])
theorem t115964_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,10,4,3,9] [] [] t115964 = true := by
  decide +kernel
def t115963 : CertTree := (.conflictDup 3 5 8 10)
theorem t115963_ok : checkTreeNode 11 72 11 [1,5,0,2,10,8,0,4,3,9] [] [] t115963 = true := by
  decide +kernel
def t115962 : CertTree := (.conflictDup 2 4 8 10)
theorem t115962_ok : checkTreeNode 11 72 11 [1,5,10,2,0,8,0,4,3,9] [] [] t115962 = true := by
  decide +kernel
def t115961 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115961_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,0,4,3,9] [10] [] t115961 = true := by
  decide +kernel
def t115960 : CertTree := (.conflictDup 4 6 7 10)
theorem t115960_ok : checkTreeNode 11 72 11 [1,5,0,2,9,8,0,4,3,10] [] [] t115960 = true := by
  decide +kernel
def t115959 : CertTree := (.conflictDup 4 6 6 9)
theorem t115959_ok : checkTreeNode 11 72 11 [1,5,0,2,9,8,10,4,3,0] [] [] t115959 = true := by
  decide +kernel
def t115958 : CertTree := (.conflictDup 1 4 4 6)
theorem t115958_ok : checkTreeNode 11 72 11 [1,5,10,2,9,8,0,4,3,0] [] [] t115958 = true := by
  decide +kernel
def t115957 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t115957_ok : checkTreeNode 11 72 11 [1,5,0,2,9,8,0,4,3,0] [10] [] t115957 = true := by
  decide +kernel
def t115956 : CertTree := (.branch false t153717 [(2,t153718),(5,t153719),(6,t153720)])
theorem t115956_ok : checkTreeNode 11 72 11 [1,5,0,2,8,0,0,4,3,9] [] [] t115956 = true := by
  dsimp only [t115956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153717_ok,t153718_ok,t153719_ok,t153720_ok]
  decide +kernel
def t77514 : CertTree := (.dual 10004 [(78,p 0x4c929069a2882),(310,p 0x3c62905922082),(930,p 0x3462905922082),(232,p 0x34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t77514_ok : checkTreeNode 11 72 10 [1,0,0,2,0,6,9,4,3,5] [] [] t77514 = true := by
  decide +kernel
def t77513 : CertTree := (.dual 10001 [(1667,p 0x4c739848a1082),(3333,p 0x739c48a1082)] [])
theorem t77513_ok : checkTreeNode 11 72 10 [1,0,0,2,9,6,0,4,3,5] [] [] t77513 = true := by
  decide +kernel
def t77512 : CertTree := (.branch false t115971 [(1,t115972),(4,t115973),(6,t115974)])
theorem t77512_ok : checkTreeNode 11 72 10 [1,0,9,2,0,6,0,4,3,5] [] [] t77512 = true := by
  dsimp only [t77512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115971_ok,t115972_ok,t115973_ok,t115974_ok]
  decide +kernel
def t77511 : CertTree := (.advance 0 2 t115970)
theorem t77511_ok : checkTreeNode 11 72 10 [1,9,0,2,0,6,0,4,3,5] [] [] t77511 = true := by
  dsimp only [t77511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115970_ok]
  decide +kernel
def t77510 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t77510_ok : checkTreeNode 11 72 10 [1,0,0,2,0,6,0,4,3,5] [9] [] t77510 = true := by
  decide +kernel
def t77509 : CertTree := (.advance 2 4 t115969)
theorem t77509_ok : checkTreeNode 11 72 10 [1,0,8,2,0,5,0,4,3,6] [] [] t77509 = true := by
  dsimp only [t77509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115969_ok]
  decide +kernel
def t77508 : CertTree := (.dual 8 [(1,p 0x99a314824418820c2),(2,p 0xd2c529018c6)] [])
theorem t77508_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,9,4,3,8] [] [] t77508 = true := by
  decide +kernel
def t77507 : CertTree := (.branch false t115965 [(2,t115966),(4,t115967),(6,t115968)])
theorem t77507_ok : checkTreeNode 11 72 10 [1,5,0,2,0,9,0,4,3,8] [] [] t77507 = true := by
  dsimp only [t77507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115965_ok,t115966_ok,t115967_ok,t115968_ok]
  decide +kernel
def t77506 : CertTree := (.conflictDup 3 5 8 10)
theorem t77506_ok : checkTreeNode 11 72 10 [1,5,0,2,9,0,0,4,3,8] [] [] t77506 = true := by
  decide +kernel
def t77505 : CertTree := (.conflictDup 2 4 8 10)
theorem t77505_ok : checkTreeNode 11 72 10 [1,5,9,2,0,0,0,4,3,8] [] [] t77505 = true := by
  decide +kernel
def t77504 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t77504_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,0,4,3,8] [9] [] t77504 = true := by
  decide +kernel
def t77503 : CertTree := (.branch false t115961 [(2,t115962),(4,t115963),(6,t115964)])
theorem t77503_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,0,4,3,9] [] [] t77503 = true := by
  dsimp only [t77503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115961_ok,t115962_ok,t115963_ok,t115964_ok]
  decide +kernel
def t77502 : CertTree := (.dual 10004 [(78,p 0xa94a48a520528e294626494834618828c2),(310,p 0x54a524529029471e31482c418820c2),(930,p 0x54a524529029471a31482c418820c2),(232,p 0x54a524529034629020c6),(698,p 0x2a52922948162948),(1861,p 0x5294)] [])
theorem t77502_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,9,4,3,0] [] [] t77502 = true := by
  decide +kernel
def t77501 : CertTree := (.branch false t115957 [(2,t115958),(6,t115959),(9,t115960)])
theorem t77501_ok : checkTreeNode 11 72 10 [1,5,0,2,9,8,0,4,3,0] [] [] t77501 = true := by
  dsimp only [t77501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115957_ok,t115958_ok,t115959_ok,t115960_ok]
  decide +kernel
def t77500 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t77500_ok : checkTreeNode 11 72 10 [1,5,9,2,0,8,0,4,3,0] [] [] t77500 = true := by
  decide +kernel
def t77499 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t77499_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,0,4,3,0] [9] [] t77499 = true := by
  decide +kernel
def t77498 : CertTree := (.advance 3 5 t115956)
theorem t77498_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,0,4,3,9] [] [] t77498 = true := by
  dsimp only [t77498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115956_ok]
  decide +kernel
def t77497 : CertTree := (.dual 10004 [(78,p 0xa94a48a520528e549314498834618828c2),(310,p 0xa94a48a520528e4c731431882c418820c2),(620,p 0xa94a48a520528e4c631431882c418820c2),(310,p 0xa94a48a520528e44631431882c418820c2),(232,p 0xa94a48a52068c628631020c6),(698,p 0xa94a48a520318c),(1861,p 0x5294)] [])
theorem t77497_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,9,4,3,0] [] [] t77497 = true := by
  decide +kernel
def t77496 : CertTree := (.dual 10 [(1,p 0xa94a48a520a92730839439c834518828c2),(6,p 0x5294)] [])
theorem t77496_ok : checkTreeNode 11 72 10 [1,5,0,2,8,9,0,4,3,0] [] [] t77496 = true := by
  decide +kernel
def t77495 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t77495_ok : checkTreeNode 11 72 10 [1,5,9,2,8,0,0,4,3,0] [] [] t77495 = true := by
  decide +kernel
def t77494 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t77494_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,0,4,3,0] [9] [] t77494 = true := by
  decide +kernel
def t44385 : CertTree := (.branch false t77510 [(1,t77511),(2,t77512),(4,t77513),(6,t77514)])
theorem t44385_ok : checkTreeNode 11 72 9 [1,0,0,2,0,6,0,4,3,5] [] [] t44385 = true := by
  dsimp only [t44385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77510_ok,t77511_ok,t77512_ok,t77513_ok,t77514_ok]
  decide +kernel
def t44384 : CertTree := (.conflictDup 5 7 7 10)
theorem t44384_ok : checkTreeNode 11 72 9 [1,0,0,2,0,5,8,4,3,6] [] [] t44384 = true := by
  decide +kernel
def t44383 : CertTree := (.conflictDup 4 6 7 10)
theorem t44383_ok : checkTreeNode 11 72 9 [1,0,0,2,8,5,0,4,3,6] [] [] t44383 = true := by
  decide +kernel
def t44382 : CertTree := (.advance 8 10 t77509)
theorem t44382_ok : checkTreeNode 11 72 9 [1,0,8,2,0,5,0,4,3,6] [] [] t44382 = true := by
  dsimp only [t44382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77509_ok]
  decide +kernel
def t44381 : CertTree := (.conflictDup 0 2 8 10)
theorem t44381_ok : checkTreeNode 11 72 9 [1,8,0,2,0,5,0,4,3,6] [] [] t44381 = true := by
  decide +kernel
def t44380 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t44380_ok : checkTreeNode 11 72 9 [1,0,0,2,0,5,0,4,3,6] [8] [] t44380 = true := by
  decide +kernel
def t44379 : CertTree := (.branch false t77504 [(2,t77505),(4,t77506),(5,t77507),(6,t77508)])
theorem t44379_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,0,4,3,8] [] [] t44379 = true := by
  dsimp only [t44379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77504_ok,t77505_ok,t77506_ok,t77507_ok,t77508_ok]
  decide +kernel
def t44378 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c99a314824418820c2),(3333,p 0xa528294a)] [])
theorem t44378_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,8,4,3,0] [] [] t44378 = true := by
  decide +kernel
def t44377 : CertTree := (.branch false t77499 [(2,t77500),(4,t77501),(6,t77502),(9,t77503)])
theorem t44377_ok : checkTreeNode 11 72 9 [1,5,0,2,0,8,0,4,3,0] [] [] t44377 = true := by
  dsimp only [t44377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77499_ok,t77500_ok,t77501_ok,t77502_ok,t77503_ok]
  decide +kernel
def t44376 : CertTree := (.branch false t77494 [(2,t77495),(5,t77496),(6,t77497),(9,t77498)])
theorem t44376_ok : checkTreeNode 11 72 9 [1,5,0,2,8,0,0,4,3,0] [] [] t44376 = true := by
  dsimp only [t44376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77494_ok,t77495_ok,t77496_ok,t77497_ok,t77498_ok]
  decide +kernel
def t44375 : CertTree := (.dual 30 [(1,p 0x15294914a4155511ca40c51852882942),(2,p 0x54a52452905513c62902946),(2,p 0x2a529229481e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t44375_ok : checkTreeNode 11 72 9 [1,5,8,2,0,0,0,4,3,0] [] [] t44375 = true := by
  decide +kernel
def t44374 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t44374_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,0,4,3,0] [8] [] t44374 = true := by
  decide +kernel
def t21751 : CertTree := (.advance 8 10 t44385)
theorem t21751_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,0,4,3,5] [] [] t21751 = true := by
  dsimp only [t21751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44385_ok]
  decide +kernel
def t21750 : CertTree := (.branch false t44380 [(1,t44381),(2,t44382),(4,t44383),(6,t44384)])
theorem t21750_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,0,4,3,6] [] [] t21750 = true := by
  dsimp only [t21750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44380_ok,t44381_ok,t44382_ok,t44383_ok,t44384_ok]
  decide +kernel
def t21749 : CertTree := (.branch false t44374 [(2,t44375),(4,t44376),(5,t44377),(6,t44378),(9,t44379)])
theorem t21749_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,0,4,3,0] [] [] t21749 = true := by
  dsimp only [t21749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44374_ok,t44375_ok,t44376_ok,t44377_ok,t44378_ok,t44379_ok]
  decide +kernel
def t8211 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t8211_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,6,4,3,5] [] [] t8211 = true := by
  decide +kernel
def t8210 : CertTree := (.advance 7 9 t21751)
theorem t8210_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,0,4,3,5] [] [] t8210 = true := by
  dsimp only [t8210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21751_ok]
  decide +kernel
def t8209 : CertTree := (.conflictDup 3 5 8 10)
theorem t8209_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,0,4,3,5] [] [] t8209 = true := by
  decide +kernel
def t8208 : CertTree := (.conflictDup 2 4 8 10)
theorem t8208_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,0,4,3,5] [] [] t8208 = true := by
  decide +kernel
def t8207 : CertTree := (.conflictDup 0 2 7 9)
theorem t8207_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,0,4,3,5] [] [] t8207 = true := by
  decide +kernel
def t8206 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t8206_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,0,4,3,5] [6] [] t8206 = true := by
  decide +kernel
def t8205 : CertTree := (.advance 7 9 t21750)
theorem t8205_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,0,4,3,6] [] [] t8205 = true := by
  dsimp only [t8205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21750_ok]
  decide +kernel
def t8204 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t8204_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,6,4,3,0] [] [] t8204 = true := by
  decide +kernel
def t8203 : CertTree := (.dual 9996 [(789,p 0x15294914a41524e612728839069a3082),(527,p 0xa94a48739c38a1082),(526,p 0x1529490a1082)] [])
theorem t8203_ok : checkTreeNode 11 72 7 [1,0,0,2,6,5,0,4,3,0] [] [] t8203 = true := by
  decide +kernel
def t8202 : CertTree := (.dual 10001 [(294,p 0x15294914a41528e626494818a31a2882),(882,p 0x15294914a41324e61a314814a3122082),(295,p 0x2a5292294810738d18a40a1082),(1470,p 0xa5281084),(3530,p 0x5294)] [])
theorem t8202_ok : checkTreeNode 11 72 7 [1,0,6,2,0,5,0,4,3,0] [] [] t8202 = true := by
  decide +kernel
def t8201 : CertTree := (.conflictDup 0 2 7 9)
theorem t8201_ok : checkTreeNode 11 72 7 [1,6,0,2,0,5,0,4,3,0] [] [] t8201 = true := by
  decide +kernel
def t8200 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t8200_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,0,4,3,0] [6] [] t8200 = true := by
  decide +kernel
def t8199 : CertTree := (.advance 7 9 t21749)
theorem t8199_ok : checkTreeNode 11 72 7 [1,5,0,2,0,0,0,4,3,0] [] [] t8199 = true := by
  dsimp only [t8199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21749_ok]
  decide +kernel
def t2418 : CertTree := (.branch false t8206 [(1,t8207),(2,t8208),(4,t8209),(5,t8210),(6,t8211)])
theorem t2418_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,0,4,3,5] [] [] t2418 = true := by
  dsimp only [t2418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8206_ok,t8207_ok,t8208_ok,t8209_ok,t8210_ok,t8211_ok]
  decide +kernel
def t2417 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t2417_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,5,4,3,0] [] [] t2417 = true := by
  decide +kernel
def t2416 : CertTree := (.branch false t8200 [(1,t8201),(2,t8202),(4,t8203),(6,t8204),(9,t8205)])
theorem t2416_ok : checkTreeNode 11 72 6 [1,0,0,2,0,5,0,4,3,0] [] [] t2416 = true := by
  dsimp only [t2416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8200_ok,t8201_ok,t8202_ok,t8203_ok,t8204_ok,t8205_ok]
  decide +kernel
def t2415 : CertTree := (.conflictDup 3 5 7 9)
theorem t2415_ok : checkTreeNode 11 72 6 [1,0,0,2,5,0,0,4,3,0] [] [] t2415 = true := by
  decide +kernel
def t2414 : CertTree := (.conflictDup 2 4 7 9)
theorem t2414_ok : checkTreeNode 11 72 6 [1,0,5,2,0,0,0,4,3,0] [] [] t2414 = true := by
  decide +kernel
def t2413 : CertTree := (.advance 0 2 t8199)
theorem t2413_ok : checkTreeNode 11 72 6 [1,5,0,2,0,0,0,4,3,0] [] [] t2413 = true := by
  dsimp only [t2413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8199_ok]
  decide +kernel
def t2412 : CertTree := (.dual 30 [(1,p 0x54a52452905554472906962882),(2,p 0x54a52452905513c62905922082),(2,p 0x54a52452903cf34529038e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t2412_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,0,4,3,0] [5] [] t2412 = true := by
  decide +kernel
def t497 : CertTree := (.dual 30 [(1,p 0x5555554472906962882),(2,p 0x5555513c62905922082),(2,p 0x5553cf34529038e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t497_ok : checkTreeNode 11 72 5 [1,0,0,2,0,0,0,0,0,3] [4] [] t497 = true := by
  decide +kernel
def t495 : CertTree := (.branch false t2412 [(1,t2413),(2,t2414),(4,t2415),(5,t2416),(6,t2417),(9,t2418)])
theorem t495_ok : checkTreeNode 11 72 5 [1,0,0,2,0,0,0,4,3,0] [] [] t495 = true := by
  dsimp only [t495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2412_ok,t2413_ok,t2414_ok,t2415_ok,t2416_ok,t2417_ok,t2418_ok]
  decide +kernel
end Pure11L72
