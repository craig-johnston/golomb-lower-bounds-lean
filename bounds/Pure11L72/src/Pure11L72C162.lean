import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t222024 : CertTree := (.conflictDup 1 5 6 10)
theorem t222024_ok : checkTreeNode 11 72 15 [1,5,12,13,3,4,14,9,2,8] [] [] t222024 = true := by
  decide +kernel
def t222023 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t222023_ok : checkTreeNode 11 72 15 [1,5,12,13,3,4,0,9,2,8] [14] [] t222023 = true := by
  decide +kernel
def t222022 : CertTree := (.conflictDup 1 5 6 10)
theorem t222022_ok : checkTreeNode 11 72 15 [1,5,12,13,3,4,14,8,2,9] [] [] t222022 = true := by
  decide +kernel
def t222021 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t222021_ok : checkTreeNode 11 72 15 [1,5,12,13,3,4,0,8,2,9] [14] [] t222021 = true := by
  decide +kernel
def t222020 : CertTree := (.conflictDup 1 3 7 10)
theorem t222020_ok : checkTreeNode 11 72 15 [1,5,14,4,3,13,12,9,2,8] [] [] t222020 = true := by
  decide +kernel
def t222019 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222019_ok : checkTreeNode 11 72 15 [1,5,0,4,3,13,12,9,2,8] [14] [] t222019 = true := by
  decide +kernel
def t211401 : CertTree := (.conflictDup 1 3 5 7)
theorem t211401_ok : checkTreeNode 11 72 14 [1,5,12,0,3,4,13,9,2,8] [] [] t211401 = true := by
  decide +kernel
def t211400 : CertTree := (.branch false t222023 [(6,t222024)])
theorem t211400_ok : checkTreeNode 11 72 14 [1,5,12,13,3,4,0,9,2,8] [] [] t211400 = true := by
  dsimp only [t211400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222023_ok,t222024_ok]
  decide +kernel
def t211399 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t211399_ok : checkTreeNode 11 72 14 [1,5,12,0,3,4,0,9,2,8] [13] [] t211399 = true := by
  decide +kernel
def t211398 : CertTree := (.conflictDup 5 7 7 9)
theorem t211398_ok : checkTreeNode 11 72 14 [1,5,0,9,3,4,11,13,2,8] [] [] t211398 = true := by
  decide +kernel
def t211397 : CertTree := (.conflictDup 1 3 4 7)
theorem t211397_ok : checkTreeNode 11 72 14 [1,5,13,9,3,4,11,0,2,8] [] [] t211397 = true := by
  decide +kernel
def t211396 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211396_ok : checkTreeNode 11 72 14 [1,5,0,9,3,4,11,0,2,8] [13] [] t211396 = true := by
  decide +kernel
def t211395 : CertTree := (.conflictDup 1 3 5 7)
theorem t211395_ok : checkTreeNode 11 72 14 [1,5,12,0,3,4,13,8,2,9] [] [] t211395 = true := by
  decide +kernel
def t211394 : CertTree := (.branch false t222021 [(6,t222022)])
theorem t211394_ok : checkTreeNode 11 72 14 [1,5,12,13,3,4,0,8,2,9] [] [] t211394 = true := by
  dsimp only [t211394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222021_ok,t222022_ok]
  decide +kernel
def t211393 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t211393_ok : checkTreeNode 11 72 14 [1,5,12,0,3,4,0,8,2,9] [13] [] t211393 = true := by
  decide +kernel
def t211392 : CertTree := (.branch false t222019 [(2,t222020)])
theorem t211392_ok : checkTreeNode 11 72 14 [1,5,0,4,3,13,12,9,2,8] [] [] t211392 = true := by
  dsimp only [t211392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222019_ok,t222020_ok]
  decide +kernel
def t211391 : CertTree := (.conflictDup 0 3 7 10)
theorem t211391_ok : checkTreeNode 11 72 14 [1,5,13,4,3,0,12,9,2,8] [] [] t211391 = true := by
  decide +kernel
def t211390 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t211390_ok : checkTreeNode 11 72 14 [1,5,0,4,3,0,12,9,2,8] [13] [] t211390 = true := by
  decide +kernel
def t211389 : CertTree := (.conflictDup 4 7 7 10)
theorem t211389_ok : checkTreeNode 11 72 14 [1,5,0,4,3,9,11,13,2,8] [] [] t211389 = true := by
  decide +kernel
def t211388 : CertTree := (.conflictDup 2 5 5 7)
theorem t211388_ok : checkTreeNode 11 72 14 [1,5,13,4,3,9,11,0,2,8] [] [] t211388 = true := by
  decide +kernel
def t211387 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211387_ok : checkTreeNode 11 72 14 [1,5,0,4,3,9,11,0,2,8] [13] [] t211387 = true := by
  decide +kernel
def t211386 : CertTree := (.conflictDup 5 7 7 10)
theorem t211386_ok : checkTreeNode 11 72 14 [1,5,0,4,3,13,8,10,2,9] [] [] t211386 = true := by
  decide +kernel
def t211385 : CertTree := (.conflictDup 2 5 6 9)
theorem t211385_ok : checkTreeNode 11 72 14 [1,5,13,4,3,0,8,10,2,9] [] [] t211385 = true := by
  decide +kernel
def t211384 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t211384_ok : checkTreeNode 11 72 14 [1,5,0,4,3,0,8,10,2,9] [13] [] t211384 = true := by
  decide +kernel
def t190553 : CertTree := (.conflictDup 4 7 7 10)
theorem t190553_ok : checkTreeNode 11 72 13 [1,9,5,0,3,4,12,11,2,6] [] [] t190553 = true := by
  decide +kernel
def t190552 : CertTree := (.conflictDup 3 6 7 10)
theorem t190552_ok : checkTreeNode 11 72 13 [1,9,5,12,3,4,0,11,2,6] [] [] t190552 = true := by
  decide +kernel
def t190551 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t190551_ok : checkTreeNode 11 72 13 [1,9,5,0,3,4,0,11,2,6] [12] [] t190551 = true := by
  decide +kernel
def t190550 : CertTree := (.conflictDup 4 7 7 10)
theorem t190550_ok : checkTreeNode 11 72 13 [1,5,0,0,3,4,12,9,2,8] [] [] t190550 = true := by
  decide +kernel
def t190549 : CertTree := (.conflictDup 3 6 7 10)
theorem t190549_ok : checkTreeNode 11 72 13 [1,5,0,12,3,4,0,9,2,8] [] [] t190549 = true := by
  decide +kernel
def t190548 : CertTree := (.branch false t211399 [(3,t211400),(6,t211401)])
theorem t190548_ok : checkTreeNode 11 72 13 [1,5,12,0,3,4,0,9,2,8] [] [] t190548 = true := by
  dsimp only [t190548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211399_ok,t211400_ok,t211401_ok]
  decide +kernel
def t190547 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t190547_ok : checkTreeNode 11 72 13 [1,5,0,0,3,4,0,9,2,8] [12] [] t190547 = true := by
  decide +kernel
def t190546 : CertTree := (.conflictDup 3 5 7 9)
theorem t190546_ok : checkTreeNode 11 72 13 [1,5,0,11,3,4,9,12,2,8] [] [] t190546 = true := by
  decide +kernel
def t190545 : CertTree := (.conflictDup 0 3 3 6)
theorem t190545_ok : checkTreeNode 11 72 13 [1,5,12,11,3,4,9,0,2,8] [] [] t190545 = true := by
  decide +kernel
def t190544 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190544_ok : checkTreeNode 11 72 13 [1,5,0,11,3,4,9,0,2,8] [12] [] t190544 = true := by
  decide +kernel
def t190543 : CertTree := (.branch false t211396 [(2,t211397),(7,t211398)])
theorem t190543_ok : checkTreeNode 11 72 13 [1,5,0,9,3,4,11,0,2,8] [] [] t190543 = true := by
  dsimp only [t190543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211396_ok,t211397_ok,t211398_ok]
  decide +kernel
def t190542 : CertTree := (.dual 10000 [(3333,p 0x2908),(3334,p 0x2108)] [])
theorem t190542_ok : checkTreeNode 11 72 13 [1,5,9,0,3,4,12,11,2,8] [] [] t190542 = true := by
  decide +kernel
def t190541 : CertTree := (.conflictDup 2 4 7 10)
theorem t190541_ok : checkTreeNode 11 72 13 [1,5,9,12,3,4,0,11,2,8] [] [] t190541 = true := by
  decide +kernel
def t190540 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t190540_ok : checkTreeNode 11 72 13 [1,5,9,0,3,4,0,11,2,8] [12] [] t190540 = true := by
  decide +kernel
def t190539 : CertTree := (.conflictDup 4 7 7 10)
theorem t190539_ok : checkTreeNode 11 72 13 [1,5,0,0,3,4,12,8,2,9] [] [] t190539 = true := by
  decide +kernel
def t190538 : CertTree := (.conflictDup 3 6 7 10)
theorem t190538_ok : checkTreeNode 11 72 13 [1,5,0,12,3,4,0,8,2,9] [] [] t190538 = true := by
  decide +kernel
def t190537 : CertTree := (.branch false t211393 [(3,t211394),(6,t211395)])
theorem t190537_ok : checkTreeNode 11 72 13 [1,5,12,0,3,4,0,8,2,9] [] [] t190537 = true := by
  dsimp only [t190537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211393_ok,t211394_ok,t211395_ok]
  decide +kernel
def t190536 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t190536_ok : checkTreeNode 11 72 13 [1,5,0,0,3,4,0,8,2,9] [12] [] t190536 = true := by
  decide +kernel
def t190535 : CertTree := (.conflictDup 3 6 7 10)
theorem t190535_ok : checkTreeNode 11 72 13 [1,9,0,4,3,12,5,11,2,6] [] [] t190535 = true := by
  decide +kernel
def t190534 : CertTree := (.conflictDup 2 5 7 10)
theorem t190534_ok : checkTreeNode 11 72 13 [1,9,12,4,3,0,5,11,2,6] [] [] t190534 = true := by
  decide +kernel
def t190533 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190533_ok : checkTreeNode 11 72 13 [1,9,0,4,3,0,5,11,2,6] [12] [] t190533 = true := by
  decide +kernel
def t190532 : CertTree := (.conflictDup 4 6 7 9)
theorem t190532_ok : checkTreeNode 11 72 13 [1,9,0,4,3,11,5,12,2,6] [] [] t190532 = true := by
  decide +kernel
def t190531 : CertTree := (.conflictDup 2 4 5 7)
theorem t190531_ok : checkTreeNode 11 72 13 [1,9,12,4,3,11,5,0,2,6] [] [] t190531 = true := by
  decide +kernel
def t190530 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190530_ok : checkTreeNode 11 72 13 [1,9,0,4,3,11,5,0,2,6] [12] [] t190530 = true := by
  decide +kernel
def t190529 : CertTree := (.branch false t211390 [(2,t211391),(5,t211392)])
theorem t190529_ok : checkTreeNode 11 72 13 [1,5,0,4,3,0,12,9,2,8] [] [] t190529 = true := by
  dsimp only [t190529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211390_ok,t211391_ok,t211392_ok]
  decide +kernel
def t190528 : CertTree := (.conflictDup 3 6 7 10)
theorem t190528_ok : checkTreeNode 11 72 13 [1,5,0,4,3,12,0,9,2,8] [] [] t190528 = true := by
  decide +kernel
def t190527 : CertTree := (.conflictDup 2 5 7 10)
theorem t190527_ok : checkTreeNode 11 72 13 [1,5,12,4,3,0,0,9,2,8] [] [] t190527 = true := by
  decide +kernel
def t190526 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t190526_ok : checkTreeNode 11 72 13 [1,5,0,4,3,0,0,9,2,8] [12] [] t190526 = true := by
  decide +kernel
def t190525 : CertTree := (.conflictDup 5 7 7 10)
theorem t190525_ok : checkTreeNode 11 72 13 [1,5,0,4,3,12,9,11,2,8] [] [] t190525 = true := by
  decide +kernel
def t190524 : CertTree := (.conflictDup 1 4 7 10)
theorem t190524_ok : checkTreeNode 11 72 13 [1,5,12,4,3,0,9,11,2,8] [] [] t190524 = true := by
  decide +kernel
def t190523 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190523_ok : checkTreeNode 11 72 13 [1,5,0,4,3,0,9,11,2,8] [12] [] t190523 = true := by
  decide +kernel
def t190522 : CertTree := (.conflictDup 4 6 7 9)
theorem t190522_ok : checkTreeNode 11 72 13 [1,5,0,4,3,11,9,12,2,8] [] [] t190522 = true := by
  decide +kernel
def t190521 : CertTree := (.conflictDup 0 3 3 6)
theorem t190521_ok : checkTreeNode 11 72 13 [1,5,12,4,3,11,9,0,2,8] [] [] t190521 = true := by
  decide +kernel
def t190520 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190520_ok : checkTreeNode 11 72 13 [1,5,0,4,3,11,9,0,2,8] [12] [] t190520 = true := by
  decide +kernel
def t190519 : CertTree := (.branch false t211387 [(2,t211388),(7,t211389)])
theorem t190519_ok : checkTreeNode 11 72 13 [1,5,0,4,3,9,11,0,2,8] [] [] t190519 = true := by
  dsimp only [t190519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211387_ok,t211388_ok,t211389_ok]
  decide +kernel
def t190518 : CertTree := (.branch false t211384 [(2,t211385),(5,t211386)])
theorem t190518_ok : checkTreeNode 11 72 13 [1,5,0,4,3,0,8,10,2,9] [] [] t190518 = true := by
  dsimp only [t190518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211384_ok,t211385_ok,t211386_ok]
  decide +kernel
def t160836 : CertTree := (.branch false t190551 [(3,t190552),(6,t190553)])
theorem t160836_ok : checkTreeNode 11 72 12 [1,9,5,0,3,4,0,11,2,6] [] [] t160836 = true := by
  dsimp only [t160836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190551_ok,t190552_ok,t190553_ok]
  decide +kernel
def t160835 : CertTree := (.conflictDup 0 3 5 7)
theorem t160835_ok : checkTreeNode 11 72 12 [1,9,5,0,3,4,11,0,2,6] [] [] t160835 = true := by
  decide +kernel
def t160834 : CertTree := (.conflictDup 1 3 3 5)
theorem t160834_ok : checkTreeNode 11 72 12 [1,9,5,11,3,4,0,0,2,6] [] [] t160834 = true := by
  decide +kernel
def t160833 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t160833_ok : checkTreeNode 11 72 12 [1,9,5,0,3,4,0,0,2,6] [11] [] t160833 = true := by
  decide +kernel
def t160832 : CertTree := (.branch false t190547 [(2,t190548),(3,t190549),(6,t190550)])
theorem t160832_ok : checkTreeNode 11 72 12 [1,5,0,0,3,4,0,9,2,8] [] [] t160832 = true := by
  dsimp only [t160832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190547_ok,t190548_ok,t190549_ok,t190550_ok]
  decide +kernel
def t160831 : CertTree := (.conflictDup 5 7 7 9)
theorem t160831_ok : checkTreeNode 11 72 12 [1,5,0,0,3,4,9,11,2,8] [] [] t160831 = true := by
  decide +kernel
def t160830 : CertTree := (.branch false t190544 [(2,t190545),(7,t190546)])
theorem t160830_ok : checkTreeNode 11 72 12 [1,5,0,11,3,4,9,0,2,8] [] [] t160830 = true := by
  dsimp only [t160830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190544_ok,t190545_ok,t190546_ok]
  decide +kernel
def t160829 : CertTree := (.conflictDup 1 3 4 7)
theorem t160829_ok : checkTreeNode 11 72 12 [1,5,11,0,3,4,9,0,2,8] [] [] t160829 = true := by
  decide +kernel
def t160828 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t160828_ok : checkTreeNode 11 72 12 [1,5,0,0,3,4,9,0,2,8] [11] [] t160828 = true := by
  decide +kernel
def t160827 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t160827_ok : checkTreeNode 11 72 12 [1,5,0,9,3,4,0,11,2,8] [] [] t160827 = true := by
  decide +kernel
def t160826 : CertTree := (.advance 3 5 t190543)
theorem t160826_ok : checkTreeNode 11 72 12 [1,5,0,9,3,4,11,0,2,8] [] [] t160826 = true := by
  dsimp only [t160826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190543_ok]
  decide +kernel
def t160825 : CertTree := (.conflictDup 1 3 3 6)
theorem t160825_ok : checkTreeNode 11 72 12 [1,5,11,9,3,4,0,0,2,8] [] [] t160825 = true := by
  decide +kernel
def t160824 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t160824_ok : checkTreeNode 11 72 12 [1,5,0,9,3,4,0,0,2,8] [11] [] t160824 = true := by
  decide +kernel
def t160823 : CertTree := (.branch false t190540 [(3,t190541),(6,t190542)])
theorem t160823_ok : checkTreeNode 11 72 12 [1,5,9,0,3,4,0,11,2,8] [] [] t160823 = true := by
  dsimp only [t160823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190540_ok,t190541_ok,t190542_ok]
  decide +kernel
def t160822 : CertTree := (.conflictDup 0 3 5 7)
theorem t160822_ok : checkTreeNode 11 72 12 [1,5,9,0,3,4,11,0,2,8] [] [] t160822 = true := by
  decide +kernel
def t160821 : CertTree := (.conflictDup 1 3 3 5)
theorem t160821_ok : checkTreeNode 11 72 12 [1,5,9,11,3,4,0,0,2,8] [] [] t160821 = true := by
  decide +kernel
def t160820 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t160820_ok : checkTreeNode 11 72 12 [1,5,9,0,3,4,0,0,2,8] [11] [] t160820 = true := by
  decide +kernel
def t160819 : CertTree := (.branch false t190536 [(2,t190537),(3,t190538),(6,t190539)])
theorem t160819_ok : checkTreeNode 11 72 12 [1,5,0,0,3,4,0,8,2,9] [] [] t160819 = true := by
  dsimp only [t160819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190536_ok,t190537_ok,t190538_ok,t190539_ok]
  decide +kernel
def t160818 : CertTree := (.conflictDup 3 6 7 10)
theorem t160818_ok : checkTreeNode 11 72 12 [1,0,9,4,3,11,5,10,2,6] [] [] t160818 = true := by
  decide +kernel
def t160817 : CertTree := (.conflictDup 0 2 7 9)
theorem t160817_ok : checkTreeNode 11 72 12 [1,11,9,4,3,0,5,10,2,6] [] [] t160817 = true := by
  decide +kernel
def t160816 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t160816_ok : checkTreeNode 11 72 12 [1,0,9,4,3,0,5,10,2,6] [11] [] t160816 = true := by
  decide +kernel
def t160815 : CertTree := (.branch false t190533 [(2,t190534),(5,t190535)])
theorem t160815_ok : checkTreeNode 11 72 12 [1,9,0,4,3,0,5,11,2,6] [] [] t160815 = true := by
  dsimp only [t160815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190533_ok,t190534_ok,t190535_ok]
  decide +kernel
def t160814 : CertTree := (.branch false t190530 [(2,t190531),(7,t190532)])
theorem t160814_ok : checkTreeNode 11 72 12 [1,9,0,4,3,11,5,0,2,6] [] [] t160814 = true := by
  dsimp only [t160814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190530_ok,t190531_ok,t190532_ok]
  decide +kernel
def t160813 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t160813_ok : checkTreeNode 11 72 12 [1,9,11,4,3,0,5,0,2,6] [] [] t160813 = true := by
  decide +kernel
def t160812 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t160812_ok : checkTreeNode 11 72 12 [1,9,0,4,3,0,5,0,2,6] [11] [] t160812 = true := by
  decide +kernel
def t160811 : CertTree := (.branch false t190526 [(2,t190527),(5,t190528),(6,t190529)])
theorem t160811_ok : checkTreeNode 11 72 12 [1,5,0,4,3,0,0,9,2,8] [] [] t160811 = true := by
  dsimp only [t160811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190526_ok,t190527_ok,t190528_ok,t190529_ok]
  decide +kernel
def t160810 : CertTree := (.branch false t190523 [(2,t190524),(5,t190525)])
theorem t160810_ok : checkTreeNode 11 72 12 [1,5,0,4,3,0,9,11,2,8] [] [] t160810 = true := by
  dsimp only [t160810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190523_ok,t190524_ok,t190525_ok]
  decide +kernel
def t160809 : CertTree := (.branch false t190520 [(2,t190521),(7,t190522)])
theorem t160809_ok : checkTreeNode 11 72 12 [1,5,0,4,3,11,9,0,2,8] [] [] t160809 = true := by
  dsimp only [t160809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190520_ok,t190521_ok,t190522_ok]
  decide +kernel
def t160808 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t160808_ok : checkTreeNode 11 72 12 [1,5,11,4,3,0,9,0,2,8] [] [] t160808 = true := by
  decide +kernel
def t160807 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t160807_ok : checkTreeNode 11 72 12 [1,5,0,4,3,0,9,0,2,8] [11] [] t160807 = true := by
  decide +kernel
def t160806 : CertTree := (.dual 10 [(1,p 0x98e730739439c834518828c2),(4,p 0x39ce)] [])
theorem t160806_ok : checkTreeNode 11 72 12 [1,5,0,4,3,9,0,11,2,8] [] [] t160806 = true := by
  decide +kernel
def t160805 : CertTree := (.advance 4 6 t190519)
theorem t160805_ok : checkTreeNode 11 72 12 [1,5,0,4,3,9,11,0,2,8] [] [] t160805 = true := by
  dsimp only [t160805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190519_ok]
  decide +kernel
def t160804 : CertTree := (.conflictDup 1 3 3 6)
theorem t160804_ok : checkTreeNode 11 72 12 [1,5,11,4,3,9,0,0,2,8] [] [] t160804 = true := by
  decide +kernel
def t160803 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t160803_ok : checkTreeNode 11 72 12 [1,5,0,4,3,9,0,0,2,8] [11] [] t160803 = true := by
  decide +kernel
def t160802 : CertTree := (.advance 7 9 t190518)
theorem t160802_ok : checkTreeNode 11 72 12 [1,5,0,4,3,0,8,10,2,9] [] [] t160802 = true := by
  dsimp only [t160802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190518_ok]
  decide +kernel
def t124487 : CertTree := (.conflictDup 4 7 7 10)
theorem t124487_ok : checkTreeNode 11 72 11 [1,0,5,0,3,4,10,9,2,6] [] [] t124487 = true := by
  decide +kernel
def t124486 : CertTree := (.conflictDup 3 6 7 10)
theorem t124486_ok : checkTreeNode 11 72 11 [1,0,5,10,3,4,0,9,2,6] [] [] t124486 = true := by
  decide +kernel
def t124485 : CertTree := (.conflictDup 0 2 7 9)
theorem t124485_ok : checkTreeNode 11 72 11 [1,10,5,0,3,4,0,9,2,6] [] [] t124485 = true := by
  decide +kernel
def t124484 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t124484_ok : checkTreeNode 11 72 11 [1,0,5,0,3,4,0,9,2,6] [10] [] t124484 = true := by
  decide +kernel
def t124483 : CertTree := (.dual 10003 [(1429,p 0xf18830e1882),(2142,p 0xa1082)] [])
theorem t124483_ok : checkTreeNode 11 72 11 [1,0,5,0,3,4,9,10,2,6] [] [] t124483 = true := by
  decide +kernel
def t124482 : CertTree := (.conflictDup 3 5 5 7)
theorem t124482_ok : checkTreeNode 11 72 11 [1,0,5,10,3,4,9,0,2,6] [] [] t124482 = true := by
  decide +kernel
def t124481 : CertTree := (.conflictDup 0 3 4 7)
theorem t124481_ok : checkTreeNode 11 72 11 [1,10,5,0,3,4,9,0,2,6] [] [] t124481 = true := by
  decide +kernel
def t124480 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t124480_ok : checkTreeNode 11 72 11 [1,0,5,0,3,4,9,0,2,6] [10] [] t124480 = true := by
  decide +kernel
def t124479 : CertTree := (.branch false t160833 [(3,t160834),(6,t160835),(7,t160836)])
theorem t124479_ok : checkTreeNode 11 72 11 [1,9,5,0,3,4,0,0,2,6] [] [] t124479 = true := by
  dsimp only [t124479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160833_ok,t160834_ok,t160835_ok,t160836_ok]
  decide +kernel
def t124478 : CertTree := (.advance 7 9 t160832)
theorem t124478_ok : checkTreeNode 11 72 11 [1,5,0,0,3,4,0,9,2,8] [] [] t124478 = true := by
  dsimp only [t124478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160832_ok]
  decide +kernel
def t124477 : CertTree := (.branch false t160828 [(2,t160829),(3,t160830),(7,t160831)])
theorem t124477_ok : checkTreeNode 11 72 11 [1,5,0,0,3,4,9,0,2,8] [] [] t124477 = true := by
  dsimp only [t124477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160828_ok,t160829_ok,t160830_ok,t160831_ok]
  decide +kernel
def t124476 : CertTree := (.branch false t160824 [(2,t160825),(6,t160826),(7,t160827)])
theorem t124476_ok : checkTreeNode 11 72 11 [1,5,0,9,3,4,0,0,2,8] [] [] t124476 = true := by
  dsimp only [t124476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160824_ok,t160825_ok,t160826_ok,t160827_ok]
  decide +kernel
def t124475 : CertTree := (.branch false t160820 [(3,t160821),(6,t160822),(7,t160823)])
theorem t124475_ok : checkTreeNode 11 72 11 [1,5,9,0,3,4,0,0,2,8] [] [] t124475 = true := by
  dsimp only [t124475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160820_ok,t160821_ok,t160822_ok,t160823_ok]
  decide +kernel
def t124474 : CertTree := (.advance 8 10 t160819)
theorem t124474_ok : checkTreeNode 11 72 11 [1,5,0,0,3,4,0,8,2,9] [] [] t124474 = true := by
  dsimp only [t124474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160819_ok]
  decide +kernel
def t124473 : CertTree := (.conflictDup 5 7 7 9)
theorem t124473_ok : checkTreeNode 11 72 11 [1,5,0,0,3,4,8,10,2,9] [] [] t124473 = true := by
  decide +kernel
def t124472 : CertTree := (.dual 10005 [(541,p 0x15290714830a4144a083c718838c2),(270,p 0xa948389418420a2c418820c2)] [])
theorem t124472_ok : checkTreeNode 11 72 11 [1,5,0,10,3,4,8,0,2,9] [] [] t124472 = true := by
  decide +kernel
def t124471 : CertTree := (.conflictDup 1 3 4 7)
theorem t124471_ok : checkTreeNode 11 72 11 [1,5,10,0,3,4,8,0,2,9] [] [] t124471 = true := by
  decide +kernel
def t124470 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t124470_ok : checkTreeNode 11 72 11 [1,5,0,0,3,4,8,0,2,9] [10] [] t124470 = true := by
  decide +kernel
def t124469 : CertTree := (.conflictDup 3 6 7 10)
theorem t124469_ok : checkTreeNode 11 72 11 [1,0,0,4,3,10,5,9,2,6] [] [] t124469 = true := by
  decide +kernel
def t124468 : CertTree := (.conflictDup 2 5 7 10)
theorem t124468_ok : checkTreeNode 11 72 11 [1,0,10,4,3,0,5,9,2,6] [] [] t124468 = true := by
  decide +kernel
def t124467 : CertTree := (.conflictDup 0 2 7 9)
theorem t124467_ok : checkTreeNode 11 72 11 [1,10,0,4,3,0,5,9,2,6] [] [] t124467 = true := by
  decide +kernel
def t124466 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t124466_ok : checkTreeNode 11 72 11 [1,0,0,4,3,0,5,9,2,6] [10] [] t124466 = true := by
  decide +kernel
def t124465 : CertTree := (.branch false t160816 [(1,t160817),(5,t160818)])
theorem t124465_ok : checkTreeNode 11 72 11 [1,0,9,4,3,0,5,10,2,6] [] [] t124465 = true := by
  dsimp only [t124465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160816_ok,t160817_ok,t160818_ok]
  decide +kernel
def t124464 : CertTree := (.conflictDup 2 4 4 6)
theorem t124464_ok : checkTreeNode 11 72 11 [1,0,9,4,3,10,5,0,2,6] [] [] t124464 = true := by
  decide +kernel
def t124463 : CertTree := (.dual 13 [(1,p 0x54a41c88e62873103186),(1,p 0x2a520e3c73143188)] [])
theorem t124463_ok : checkTreeNode 11 72 11 [1,10,9,4,3,0,5,0,2,6] [] [] t124463 = true := by
  decide +kernel
def t124462 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t124462_ok : checkTreeNode 11 72 11 [1,0,9,4,3,0,5,0,2,6] [10] [] t124462 = true := by
  decide +kernel
def t124461 : CertTree := (.branch false t160812 [(2,t160813),(5,t160814),(7,t160815)])
theorem t124461_ok : checkTreeNode 11 72 11 [1,9,0,4,3,0,5,0,2,6] [] [] t124461 = true := by
  dsimp only [t124461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160812_ok,t160813_ok,t160814_ok,t160815_ok]
  decide +kernel
def t124460 : CertTree := (.advance 7 9 t160811)
theorem t124460_ok : checkTreeNode 11 72 11 [1,5,0,4,3,0,0,9,2,8] [] [] t124460 = true := by
  dsimp only [t124460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160811_ok]
  decide +kernel
def t124459 : CertTree := (.branch false t160807 [(2,t160808),(5,t160809),(7,t160810)])
theorem t124459_ok : checkTreeNode 11 72 11 [1,5,0,4,3,0,9,0,2,8] [] [] t124459 = true := by
  dsimp only [t124459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160807_ok,t160808_ok,t160809_ok,t160810_ok]
  decide +kernel
def t124458 : CertTree := (.branch false t160803 [(2,t160804),(6,t160805),(7,t160806)])
theorem t124458_ok : checkTreeNode 11 72 11 [1,5,0,4,3,9,0,0,2,8] [] [] t124458 = true := by
  dsimp only [t124458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160803_ok,t160804_ok,t160805_ok,t160806_ok]
  decide +kernel
def t124457 : CertTree := (.advance 8 10 t160802)
theorem t124457_ok : checkTreeNode 11 72 11 [1,5,0,4,3,0,8,10,2,9] [] [] t124457 = true := by
  dsimp only [t124457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160802_ok]
  decide +kernel
def t124456 : CertTree := (.dual 20 [(1,p 0x152907128309414420834518828c2),(1,p 0xa948389418420a34518828c2)] [])
theorem t124456_ok : checkTreeNode 11 72 11 [1,5,0,4,3,10,8,0,2,9] [] [] t124456 = true := by
  decide +kernel
def t124455 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t124455_ok : checkTreeNode 11 72 11 [1,5,10,4,3,0,8,0,2,9] [] [] t124455 = true := by
  decide +kernel
def t124454 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t124454_ok : checkTreeNode 11 72 11 [1,5,0,4,3,0,8,0,2,9] [10] [] t124454 = true := by
  decide +kernel
def t85608 : CertTree := (.branch false t124484 [(1,t124485),(3,t124486),(6,t124487)])
theorem t85608_ok : checkTreeNode 11 72 10 [1,0,5,0,3,4,0,9,2,6] [] [] t85608 = true := by
  dsimp only [t85608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124484_ok,t124485_ok,t124486_ok,t124487_ok]
  decide +kernel
def t85607 : CertTree := (.branch false t124480 [(1,t124481),(3,t124482),(7,t124483)])
theorem t85607_ok : checkTreeNode 11 72 10 [1,0,5,0,3,4,9,0,2,6] [] [] t85607 = true := by
  dsimp only [t85607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124480_ok,t124481_ok,t124482_ok,t124483_ok]
  decide +kernel
def t85606 : CertTree := (.dual 9998 [(333,p 0x2aa94730a39441c81ce31a3082),(1667,p 0xa9e39cc1ce50e1882)] [])
theorem t85606_ok : checkTreeNode 11 72 10 [1,0,5,9,3,4,0,0,2,6] [] [] t85606 = true := by
  decide +kernel
def t85605 : CertTree := (.advance 0 2 t124479)
theorem t85605_ok : checkTreeNode 11 72 10 [1,9,5,0,3,4,0,0,2,6] [] [] t85605 = true := by
  dsimp only [t85605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124479_ok]
  decide +kernel
def t85604 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t85604_ok : checkTreeNode 11 72 10 [1,0,5,0,3,4,0,0,2,6] [9] [] t85604 = true := by
  decide +kernel
def t85603 : CertTree := (.advance 8 10 t124478)
theorem t85603_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,0,9,2,8] [] [] t85603 = true := by
  dsimp only [t85603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124478_ok]
  decide +kernel
def t85602 : CertTree := (.advance 8 10 t124477)
theorem t85602_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,9,0,2,8] [] [] t85602 = true := by
  dsimp only [t85602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124477_ok]
  decide +kernel
def t85601 : CertTree := (.advance 8 10 t124476)
theorem t85601_ok : checkTreeNode 11 72 10 [1,5,0,9,3,4,0,0,2,8] [] [] t85601 = true := by
  dsimp only [t85601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124476_ok]
  decide +kernel
def t85600 : CertTree := (.advance 8 10 t124475)
theorem t85600_ok : checkTreeNode 11 72 10 [1,5,9,0,3,4,0,0,2,8] [] [] t85600 = true := by
  dsimp only [t85600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124475_ok]
  decide +kernel
def t85599 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t85599_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,0,0,2,8] [9] [] t85599 = true := by
  decide +kernel
def t85598 : CertTree := (.advance 7 9 t124474)
theorem t85598_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,0,8,2,9] [] [] t85598 = true := by
  dsimp only [t85598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124474_ok]
  decide +kernel
def t85597 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t85597_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,9,8,2,0] [] [] t85597 = true := by
  decide +kernel
def t85596 : CertTree := (.dual 10000 [(833,p 0xa94a48a520a92730939439c834618830c2),(834,p 0x54a52439ce),(5000,p 0x5294)] [])
theorem t85596_ok : checkTreeNode 11 72 10 [1,5,0,9,3,4,0,8,2,0] [] [] t85596 = true := by
  decide +kernel
def t85595 : CertTree := (.dual 5001 [(349,p 0xa94a48a520a94730939478c41862083102),(116,p 0x2a529229482649cc1ce51a2106),(2907,p 0x5294)] [])
theorem t85595_ok : checkTreeNode 11 72 10 [1,5,9,0,3,4,0,8,2,0] [] [] t85595 = true := by
  decide +kernel
def t85594 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t85594_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,0,8,2,0] [9] [] t85594 = true := by
  decide +kernel
def t85593 : CertTree := (.branch false t124470 [(2,t124471),(3,t124472),(7,t124473)])
theorem t85593_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,8,0,2,9] [] [] t85593 = true := by
  dsimp only [t85593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124470_ok,t124471_ok,t124472_ok,t124473_ok]
  decide +kernel
def t85592 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t85592_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,8,9,2,0] [] [] t85592 = true := by
  decide +kernel
def t85591 : CertTree := (.conflictDup 3 5 5 7)
theorem t85591_ok : checkTreeNode 11 72 10 [1,5,0,9,3,4,8,0,2,0] [] [] t85591 = true := by
  decide +kernel
def t85590 : CertTree := (.conflictDup 0 3 4 7)
theorem t85590_ok : checkTreeNode 11 72 10 [1,5,9,0,3,4,8,0,2,0] [] [] t85590 = true := by
  decide +kernel
def t85589 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t85589_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,8,0,2,0] [9] [] t85589 = true := by
  decide +kernel
def t85588 : CertTree := (.branch false t124466 [(1,t124467),(2,t124468),(5,t124469)])
theorem t85588_ok : checkTreeNode 11 72 10 [1,0,0,4,3,0,5,9,2,6] [] [] t85588 = true := by
  dsimp only [t85588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124466_ok,t124467_ok,t124468_ok,t124469_ok]
  decide +kernel
def t85587 : CertTree := (.dual 9998 [(417,p 0x2a520e290614828941079a3082),(416,p 0x1529071283094147962882)] [])
theorem t85587_ok : checkTreeNode 11 72 10 [1,0,0,4,3,9,5,0,2,6] [] [] t85587 = true := by
  decide +kernel
def t85586 : CertTree := (.branch false t124462 [(1,t124463),(5,t124464),(7,t124465)])
theorem t85586_ok : checkTreeNode 11 72 10 [1,0,9,4,3,0,5,0,2,6] [] [] t85586 = true := by
  dsimp only [t85586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124462_ok,t124463_ok,t124464_ok,t124465_ok]
  decide +kernel
def t85585 : CertTree := (.advance 0 2 t124461)
theorem t85585_ok : checkTreeNode 11 72 10 [1,9,0,4,3,0,5,0,2,6] [] [] t85585 = true := by
  dsimp only [t85585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124461_ok]
  decide +kernel
def t85584 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t85584_ok : checkTreeNode 11 72 10 [1,0,0,4,3,0,5,0,2,6] [9] [] t85584 = true := by
  decide +kernel
def t85583 : CertTree := (.advance 8 10 t124460)
theorem t85583_ok : checkTreeNode 11 72 10 [1,5,0,4,3,0,0,9,2,8] [] [] t85583 = true := by
  dsimp only [t85583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124460_ok]
  decide +kernel
def t85582 : CertTree := (.advance 8 10 t124459)
theorem t85582_ok : checkTreeNode 11 72 10 [1,5,0,4,3,0,9,0,2,8] [] [] t85582 = true := by
  dsimp only [t85582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124459_ok]
  decide +kernel
def t85581 : CertTree := (.advance 8 10 t124458)
theorem t85581_ok : checkTreeNode 11 72 10 [1,5,0,4,3,9,0,0,2,8] [] [] t85581 = true := by
  dsimp only [t85581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124458_ok]
  decide +kernel
def t85580 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t85580_ok : checkTreeNode 11 72 10 [1,5,9,4,3,0,0,0,2,8] [] [] t85580 = true := by
  decide +kernel
def t85579 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t85579_ok : checkTreeNode 11 72 10 [1,5,0,4,3,0,0,0,2,8] [9] [] t85579 = true := by
  decide +kernel
def t85578 : CertTree := (.branch false t124454 [(2,t124455),(5,t124456),(7,t124457)])
theorem t85578_ok : checkTreeNode 11 72 10 [1,5,0,4,3,0,8,0,2,9] [] [] t85578 = true := by
  dsimp only [t85578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124454_ok,t124455_ok,t124456_ok,t124457_ok]
  decide +kernel
def t85577 : CertTree := (.dual 10003 [(526,p 0xa94a48a520528e4c9314418834518828c2),(527,p 0xa94a48a520528e44731439882c518828c2)] [])
theorem t85577_ok : checkTreeNode 11 72 10 [1,5,0,4,3,0,8,9,2,0] [] [] t85577 = true := by
  decide +kernel
def t85576 : CertTree := (.dual 10002 [(370,p 0xa94a4952907128308414420834618830c2),(618,p 0x2a529254a41c420c2c518828c2),(308,p 0x54a5244a10),(741,p 0x54a5244210),(617,p 0xa5284210),(679,p 0x5294)] [])
theorem t85576_ok : checkTreeNode 11 72 10 [1,5,0,4,3,9,8,0,2,0] [] [] t85576 = true := by
  decide +kernel
def t85575 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t85575_ok : checkTreeNode 11 72 10 [1,5,9,4,3,0,8,0,2,0] [] [] t85575 = true := by
  decide +kernel
def t85574 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t85574_ok : checkTreeNode 11 72 10 [1,5,0,4,3,0,8,0,2,0] [9] [] t85574 = true := by
  decide +kernel
def t51286 : CertTree := (.branch false t85604 [(1,t85605),(3,t85606),(6,t85607),(7,t85608)])
theorem t51286_ok : checkTreeNode 11 72 9 [1,0,5,0,3,4,0,0,2,6] [] [] t51286 = true := by
  dsimp only [t51286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85604_ok,t85605_ok,t85606_ok,t85607_ok,t85608_ok]
  decide +kernel
def t51285 : CertTree := (.branch false t85599 [(2,t85600),(3,t85601),(6,t85602),(7,t85603)])
theorem t51285_ok : checkTreeNode 11 72 9 [1,5,0,0,3,4,0,0,2,8] [] [] t51285 = true := by
  dsimp only [t51285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85599_ok,t85600_ok,t85601_ok,t85602_ok,t85603_ok]
  decide +kernel
def t51284 : CertTree := (.branch false t85594 [(2,t85595),(3,t85596),(6,t85597),(9,t85598)])
theorem t51284_ok : checkTreeNode 11 72 9 [1,5,0,0,3,4,0,8,2,0] [] [] t51284 = true := by
  dsimp only [t51284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85594_ok,t85595_ok,t85596_ok,t85597_ok,t85598_ok]
  decide +kernel
def t51283 : CertTree := (.branch false t85589 [(2,t85590),(3,t85591),(7,t85592),(9,t85593)])
theorem t51283_ok : checkTreeNode 11 72 9 [1,5,0,0,3,4,8,0,2,0] [] [] t51283 = true := by
  dsimp only [t51283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85589_ok,t85590_ok,t85591_ok,t85592_ok,t85593_ok]
  decide +kernel
def t51282 : CertTree := (.dual 13 [(1,p 0x1529492aa92730939441c834618830c2),(1,p 0x2a52924c739c18c6)] [])
theorem t51282_ok : checkTreeNode 11 72 9 [1,5,0,8,3,4,0,0,2,0] [] [] t51282 = true := by
  decide +kernel
def t51281 : CertTree := (.dual 2 [(1,p 0xa94a4933c73982908)] [])
theorem t51281_ok : checkTreeNode 11 72 9 [1,5,8,0,3,4,0,0,2,0] [] [] t51281 = true := by
  decide +kernel
def t51280 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t51280_ok : checkTreeNode 11 72 9 [1,5,0,0,3,4,0,0,2,0] [8] [] t51280 = true := by
  decide +kernel
def t51279 : CertTree := (.branch false t85584 [(1,t85585),(2,t85586),(5,t85587),(7,t85588)])
theorem t51279_ok : checkTreeNode 11 72 9 [1,0,0,4,3,0,5,0,2,6] [] [] t51279 = true := by
  dsimp only [t51279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85584_ok,t85585_ok,t85586_ok,t85587_ok,t85588_ok]
  decide +kernel
def t51278 : CertTree := (.branch false t85579 [(2,t85580),(5,t85581),(6,t85582),(7,t85583)])
theorem t51278_ok : checkTreeNode 11 72 9 [1,5,0,4,3,0,0,0,2,8] [] [] t51278 = true := by
  dsimp only [t51278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85579_ok,t85580_ok,t85581_ok,t85582_ok,t85583_ok]
  decide +kernel
def t51277 : CertTree := (.dual 10002 [(182,p 0x15294914a4154c9314418834518828c2),(909,p 0x15294914a4133c731431882c518828c2),(3273,p 0x1529491e318c)] [])
theorem t51277_ok : checkTreeNode 11 72 9 [1,5,0,4,3,0,0,8,2,0] [] [] t51277 = true := by
  decide +kernel
def t51276 : CertTree := (.branch false t85574 [(2,t85575),(5,t85576),(7,t85577),(9,t85578)])
theorem t51276_ok : checkTreeNode 11 72 9 [1,5,0,4,3,0,8,0,2,0] [] [] t51276 = true := by
  dsimp only [t51276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85574_ok,t85575_ok,t85576_ok,t85577_ok,t85578_ok]
  decide +kernel
def t51275 : CertTree := (.dual 13 [(1,p 0x1529492aa92730939441c834618830c2),(1,p 0x2a52924c739c18c6)] [])
theorem t51275_ok : checkTreeNode 11 72 9 [1,5,0,4,3,8,0,0,2,0] [] [] t51275 = true := by
  decide +kernel
def t51274 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t51274_ok : checkTreeNode 11 72 9 [1,5,8,4,3,0,0,0,2,0] [] [] t51274 = true := by
  decide +kernel
def t51273 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t51273_ok : checkTreeNode 11 72 9 [1,5,0,4,3,0,0,0,2,0] [8] [] t51273 = true := by
  decide +kernel
def t26299 : CertTree := (.advance 8 10 t51286)
theorem t26299_ok : checkTreeNode 11 72 8 [1,0,5,0,3,4,0,0,2,6] [] [] t26299 = true := by
  dsimp only [t26299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51286_ok]
  decide +kernel
def t26298 : CertTree := (.branch false t51280 [(2,t51281),(3,t51282),(6,t51283),(7,t51284),(9,t51285)])
theorem t26298_ok : checkTreeNode 11 72 8 [1,5,0,0,3,4,0,0,2,0] [] [] t26298 = true := by
  dsimp only [t26298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51280_ok,t51281_ok,t51282_ok,t51283_ok,t51284_ok,t51285_ok]
  decide +kernel
def t26297 : CertTree := (.advance 8 10 t51279)
theorem t26297_ok : checkTreeNode 11 72 8 [1,0,0,4,3,0,5,0,2,6] [] [] t26297 = true := by
  dsimp only [t26297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51279_ok]
  decide +kernel
def t26296 : CertTree := (.branch false t51273 [(2,t51274),(5,t51275),(6,t51276),(7,t51277),(9,t51278)])
theorem t26296_ok : checkTreeNode 11 72 8 [1,5,0,4,3,0,0,0,2,0] [] [] t26296 = true := by
  dsimp only [t26296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51273_ok,t51274_ok,t51275_ok,t51276_ok,t51277_ok,t51278_ok]
  decide +kernel
def t10774 : CertTree := (.advance 4 6 t26299)
theorem t10774_ok : checkTreeNode 11 72 7 [1,0,5,0,3,4,0,0,2,6] [] [] t10774 = true := by
  dsimp only [t10774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26299_ok]
  decide +kernel
def t10773 : CertTree := (.dual 9999 [(769,p 0x15294914a41528e614728f18831a3082),(1154,p 0x1529490a1082),(3077,p 0x5294)] [])
theorem t10773_ok : checkTreeNode 11 72 7 [1,0,5,0,3,4,0,6,2,0] [] [] t10773 = true := by
  decide +kernel
def t10772 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t10772_ok : checkTreeNode 11 72 7 [1,0,5,0,3,4,6,0,2,0] [] [] t10772 = true := by
  decide +kernel
def t10771 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t10771_ok : checkTreeNode 11 72 7 [1,0,5,6,3,4,0,0,2,0] [] [] t10771 = true := by
  decide +kernel
def t10770 : CertTree := (.conflictDup 0 2 4 6)
theorem t10770_ok : checkTreeNode 11 72 7 [1,6,5,0,3,4,0,0,2,0] [] [] t10770 = true := by
  decide +kernel
def t10769 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t10769_ok : checkTreeNode 11 72 7 [1,0,5,0,3,4,0,0,2,0] [6] [] t10769 = true := by
  decide +kernel
def t10768 : CertTree := (.advance 4 6 t26298)
theorem t10768_ok : checkTreeNode 11 72 7 [1,5,0,0,3,4,0,0,2,0] [] [] t10768 = true := by
  dsimp only [t10768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26298_ok]
  decide +kernel
def t10767 : CertTree := (.advance 3 5 t26297)
theorem t10767_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,5,0,2,6] [] [] t10767 = true := by
  dsimp only [t10767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26297_ok]
  decide +kernel
def t10766 : CertTree := (.dual 9999 [(667,p 0x15294914a40a51c98e62873105962082),(666,p 0x15294914a40a51c88e62873105922082),(1334,p 0xa5281084),(3333,p 0x5294)] [])
theorem t10766_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,5,6,2,0] [] [] t10766 = true := by
  decide +kernel
def t10765 : CertTree := (.dual 9998 [(637,p 0xa94a495290714830a41479a3082),(196,p 0xa94a495290714830a41438e1882),(1128,p 0x54a52438a1082),(294,p 0x1529490a1082)] [])
theorem t10765_ok : checkTreeNode 11 72 7 [1,0,0,4,3,6,5,0,2,0] [] [] t10765 = true := by
  decide +kernel
def t10764 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10764_ok : checkTreeNode 11 72 7 [1,0,6,4,3,0,5,0,2,0] [] [] t10764 = true := by
  decide +kernel
def t10763 : CertTree := (.conflictDup 0 2 3 5)
theorem t10763_ok : checkTreeNode 11 72 7 [1,6,0,4,3,0,5,0,2,0] [] [] t10763 = true := by
  decide +kernel
def t10762 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t10762_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,5,0,2,0] [6] [] t10762 = true := by
  decide +kernel
def t10761 : CertTree := (.advance 3 5 t26296)
theorem t10761_ok : checkTreeNode 11 72 7 [1,5,0,4,3,0,0,0,2,0] [] [] t10761 = true := by
  dsimp only [t10761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26296_ok]
  decide +kernel
def t3418 : CertTree := (.conflictDup 4 6 8 10)
theorem t3418_ok : checkTreeNode 11 72 6 [1,0,0,0,3,4,0,0,2,5] [] [] t3418 = true := by
  decide +kernel
def t3417 : CertTree := (.conflictDup 4 6 7 9)
theorem t3417_ok : checkTreeNode 11 72 6 [1,0,0,0,3,4,0,5,2,0] [] [] t3417 = true := by
  decide +kernel
def t3416 : CertTree := (.dual 9998 [(714,p 0x2a529254a41c520c2905267962882),(2143,p 0x54a52438a1082)] [])
theorem t3416_ok : checkTreeNode 11 72 6 [1,0,0,0,3,4,5,0,2,0] [] [] t3416 = true := by
  decide +kernel
def t3415 : CertTree := (.dual 16 [(1,p 0x2a529255528e612728839079a3082),(1,p 0x2a52924c739c48a1082),(1,p 0x2a52924c739c38a1082),(1,p 0x1529490a1082)] [])
theorem t3415_ok : checkTreeNode 11 72 6 [1,0,0,5,3,4,0,0,2,0] [] [] t3415 = true := by
  decide +kernel
def t3414 : CertTree := (.branch false t10769 [(1,t10770),(3,t10771),(6,t10772),(7,t10773),(9,t10774)])
theorem t3414_ok : checkTreeNode 11 72 6 [1,0,5,0,3,4,0,0,2,0] [] [] t3414 = true := by
  dsimp only [t3414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10769_ok,t10770_ok,t10771_ok,t10772_ok,t10773_ok,t10774_ok]
  decide +kernel
def t3413 : CertTree := (.advance 0 2 t10768)
theorem t3413_ok : checkTreeNode 11 72 6 [1,5,0,0,3,4,0,0,2,0] [] [] t3413 = true := by
  dsimp only [t3413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10768_ok]
  decide +kernel
def t3412 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc20e51e6962882),(2,p 0x54a524aaa41cc1ce51a5922082),(2,p 0x2a529254f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t3412_ok : checkTreeNode 11 72 6 [1,0,0,0,3,4,0,0,2,0] [5] [] t3412 = true := by
  decide +kernel
def t3411 : CertTree := (.conflictDup 3 5 8 10)
theorem t3411_ok : checkTreeNode 11 72 6 [1,0,0,4,3,0,0,0,2,5] [] [] t3411 = true := by
  decide +kernel
def t3410 : CertTree := (.conflictDup 3 5 7 9)
theorem t3410_ok : checkTreeNode 11 72 6 [1,0,0,4,3,0,0,5,2,0] [] [] t3410 = true := by
  decide +kernel
def t3409 : CertTree := (.branch false t10762 [(1,t10763),(2,t10764),(5,t10765),(7,t10766),(9,t10767)])
theorem t3409_ok : checkTreeNode 11 72 6 [1,0,0,4,3,0,5,0,2,0] [] [] t3409 = true := by
  dsimp only [t3409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10762_ok,t10763_ok,t10764_ok,t10765_ok,t10766_ok,t10767_ok]
  decide +kernel
def t3408 : CertTree := (.dual 16 [(1,p 0x2a529255528e612728839079a3082),(1,p 0x2a52924c739c48a1082),(1,p 0x2a52924c739c38a1082),(1,p 0x1529490a1082)] [])
theorem t3408_ok : checkTreeNode 11 72 6 [1,0,0,4,3,5,0,0,2,0] [] [] t3408 = true := by
  decide +kernel
def t3407 : CertTree := (.dual 10001 [(313,p 0x2a52925554c7314398818c3162882),(937,p 0x2a52925553c7314398818c3162882),(625,p 0x54a524a9e318c)] [])
theorem t3407_ok : checkTreeNode 11 72 6 [1,0,5,4,3,0,0,0,2,0] [] [] t3407 = true := by
  decide +kernel
def t3406 : CertTree := (.advance 0 2 t10761)
theorem t3406_ok : checkTreeNode 11 72 6 [1,5,0,4,3,0,0,0,2,0] [] [] t3406 = true := by
  dsimp only [t3406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10761_ok]
  decide +kernel
def t3405 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873106962882),(2,p 0x54a524aaa88e62863105922082),(2,p 0x2a529254f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t3405_ok : checkTreeNode 11 72 6 [1,0,0,4,3,0,0,0,2,0] [5] [] t3405 = true := by
  decide +kernel
def t754 : CertTree := (.branch false t3412 [(1,t3413),(2,t3414),(3,t3415),(6,t3416),(7,t3417),(9,t3418)])
theorem t754_ok : checkTreeNode 11 72 5 [1,0,0,0,3,4,0,0,2,0] [] [] t754 = true := by
  dsimp only [t754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3412_ok,t3413_ok,t3414_ok,t3415_ok,t3416_ok,t3417_ok,t3418_ok]
  decide +kernel
def t753 : CertTree := (.branch false t3405 [(1,t3406),(2,t3407),(5,t3408),(6,t3409),(7,t3410),(9,t3411)])
theorem t753_ok : checkTreeNode 11 72 5 [1,0,0,4,3,0,0,0,2,0] [] [] t753 = true := by
  dsimp only [t753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3405_ok,t3406_ok,t3407_ok,t3408_ok,t3409_ok,t3410_ok,t3411_ok]
  decide +kernel
end Pure11L72
