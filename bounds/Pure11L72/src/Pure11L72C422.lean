import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228632 : CertTree := (.conflictDup 2 4 6 10)
theorem t228632_ok : checkTreeNode 11 72 17 [1,5,16,9,2,12,8,10,3,4] [15] [] t228632 = true := by
  decide +kernel
def t228631 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228631_ok : checkTreeNode 11 72 17 [1,5,0,9,2,12,8,10,3,4] [16,15] [] t228631 = true := by
  decide +kernel
def t226126 : CertTree := (.conflictDup 2 4 6 8)
theorem t226126_ok : checkTreeNode 11 72 16 [1,11,5,15,2,8,14,6,3,4] [] [] t226126 = true := by
  decide +kernel
def t226125 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t226125_ok : checkTreeNode 11 72 16 [1,11,5,0,2,8,14,6,3,4] [15] [] t226125 = true := by
  decide +kernel
def t226124 : CertTree := (.conflictDup 0 3 6 9)
theorem t226124_ok : checkTreeNode 11 72 16 [1,5,15,9,2,12,8,10,3,4] [] [] t226124 = true := by
  decide +kernel
def t226123 : CertTree := (.branch false t228631 [(2,t228632)])
theorem t226123_ok : checkTreeNode 11 72 16 [1,5,0,9,2,12,8,10,3,4] [15] [] t226123 = true := by
  dsimp only [t226123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228631_ok,t228632_ok]
  decide +kernel
def t220988 : CertTree := (.branch false t226125 [(3,t226126)])
theorem t220988_ok : checkTreeNode 11 72 15 [1,11,5,0,2,8,14,6,3,4] [] [] t220988 = true := by
  dsimp only [t220988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226125_ok,t226126_ok]
  decide +kernel
def t220987 : CertTree := (.conflictDup 1 3 3 5)
theorem t220987_ok : checkTreeNode 11 72 15 [1,11,5,14,2,8,0,6,3,4] [] [] t220987 = true := by
  decide +kernel
def t220986 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t220986_ok : checkTreeNode 11 72 15 [1,11,5,0,2,8,0,6,3,4] [14] [] t220986 = true := by
  decide +kernel
def t220985 : CertTree := (.conflictDup 4 6 7 10)
theorem t220985_ok : checkTreeNode 11 72 15 [1,0,5,6,2,14,10,9,3,4] [] [] t220985 = true := by
  decide +kernel
def t220984 : CertTree := (.conflictDup 0 4 6 10)
theorem t220984_ok : checkTreeNode 11 72 15 [1,14,5,6,2,0,10,9,3,4] [] [] t220984 = true := by
  decide +kernel
def t220983 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t220983_ok : checkTreeNode 11 72 15 [1,0,5,6,2,0,10,9,3,4] [14] [] t220983 = true := by
  decide +kernel
def t220982 : CertTree := (.conflictDup 0 5 5 8)
theorem t220982_ok : checkTreeNode 11 72 15 [1,5,13,10,2,14,9,8,3,4] [] [] t220982 = true := by
  decide +kernel
def t220981 : CertTree := (.dual 2 [(1,p 0x1a318a)] [])
theorem t220981_ok : checkTreeNode 11 72 15 [1,5,13,10,2,0,9,8,3,4] [14] [] t220981 = true := by
  decide +kernel
def t220980 : CertTree := (.conflictDup 3 6 7 10)
theorem t220980_ok : checkTreeNode 11 72 15 [1,5,0,10,2,9,8,14,3,4] [13] [] t220980 = true := by
  decide +kernel
def t220979 : CertTree := (.conflictDup 1 3 4 7)
theorem t220979_ok : checkTreeNode 11 72 15 [1,5,14,10,2,9,8,0,3,4] [13] [] t220979 = true := by
  decide +kernel
def t220978 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220978_ok : checkTreeNode 11 72 15 [1,5,0,10,2,9,8,0,3,4] [14,13] [] t220978 = true := by
  decide +kernel
def t220977 : CertTree := (.branch false t226123 [(2,t226124)])
theorem t220977_ok : checkTreeNode 11 72 15 [1,5,0,9,2,12,8,10,3,4] [] [] t220977 = true := by
  dsimp only [t220977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226123_ok,t226124_ok]
  decide +kernel
def t220976 : CertTree := (.conflictDup 3 6 6 10)
theorem t220976_ok : checkTreeNode 11 72 15 [1,5,0,9,2,14,8,10,3,4] [12] [] t220976 = true := by
  decide +kernel
def t220975 : CertTree := (.conflictDup 2 5 6 10)
theorem t220975_ok : checkTreeNode 11 72 15 [1,5,14,9,2,0,8,10,3,4] [12] [] t220975 = true := by
  decide +kernel
def t220974 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t220974_ok : checkTreeNode 11 72 15 [1,5,0,9,2,0,8,10,3,4] [14,12] [] t220974 = true := by
  decide +kernel
def t220973 : CertTree := (.conflictDup 3 6 7 10)
theorem t220973_ok : checkTreeNode 11 72 15 [1,5,0,9,2,10,8,14,3,4] [13] [] t220973 = true := by
  decide +kernel
def t220972 : CertTree := (.conflictDup 0 3 4 7)
theorem t220972_ok : checkTreeNode 11 72 15 [1,5,14,9,2,10,8,0,3,4] [13] [] t220972 = true := by
  decide +kernel
def t220971 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220971_ok : checkTreeNode 11 72 15 [1,5,0,9,2,10,8,0,3,4] [14,13] [] t220971 = true := by
  decide +kernel
def t220970 : CertTree := (.conflictDup 0 4 6 8)
theorem t220970_ok : checkTreeNode 11 72 15 [1,5,12,9,2,8,14,13,3,4] [] [] t220970 = true := by
  decide +kernel
def t220969 : CertTree := (.dual 1 [] [])
theorem t220969_ok : checkTreeNode 11 72 15 [1,5,12,9,2,8,0,13,3,4] [14] [] t220969 = true := by
  decide +kernel
def t220968 : CertTree := (.conflictDup 0 3 7 10)
theorem t220968_ok : checkTreeNode 11 72 15 [1,5,14,8,2,9,12,13,3,4] [] [] t220968 = true := by
  decide +kernel
def t220967 : CertTree := (.dual 1 [] [])
theorem t220967_ok : checkTreeNode 11 72 15 [1,5,0,8,2,9,12,13,3,4] [14] [] t220967 = true := by
  decide +kernel
def t209157 : CertTree := (.branch false t220986 [(3,t220987),(6,t220988)])
theorem t209157_ok : checkTreeNode 11 72 14 [1,11,5,0,2,8,0,6,3,4] [] [] t209157 = true := by
  dsimp only [t209157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220986_ok,t220987_ok,t220988_ok]
  decide +kernel
def t209156 : CertTree := (.branch false t220983 [(1,t220984),(5,t220985)])
theorem t209156_ok : checkTreeNode 11 72 14 [1,0,5,6,2,0,10,9,3,4] [] [] t209156 = true := by
  dsimp only [t209156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220983_ok,t220984_ok,t220985_ok]
  decide +kernel
def t209155 : CertTree := (.conflictDup 3 5 7 10)
theorem t209155_ok : checkTreeNode 11 72 14 [1,5,0,13,2,10,9,8,3,4] [] [] t209155 = true := by
  decide +kernel
def t209154 : CertTree := (.conflictDup 0 3 5 7)
theorem t209154_ok : checkTreeNode 11 72 14 [1,5,13,0,2,10,9,8,3,4] [] [] t209154 = true := by
  decide +kernel
def t209153 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t209153_ok : checkTreeNode 11 72 14 [1,5,0,0,2,10,9,8,3,4] [13] [] t209153 = true := by
  decide +kernel
def t209152 : CertTree := (.conflictDup 4 6 7 10)
theorem t209152_ok : checkTreeNode 11 72 14 [1,5,0,10,2,13,9,8,3,4] [] [] t209152 = true := by
  decide +kernel
def t209151 : CertTree := (.branch false t220981 [(5,t220982)])
theorem t209151_ok : checkTreeNode 11 72 14 [1,5,13,10,2,0,9,8,3,4] [] [] t209151 = true := by
  dsimp only [t209151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220981_ok,t220982_ok]
  decide +kernel
def t209150 : CertTree := (.dual 9999 [(769,p 0x3c731431882c518828c2),(3077,p 0x34631418c6)] [])
theorem t209150_ok : checkTreeNode 11 72 14 [1,5,0,10,2,0,9,8,3,4] [13] [] t209150 = true := by
  decide +kernel
def t209149 : CertTree := (.conflictDup 3 6 6 8)
theorem t209149_ok : checkTreeNode 11 72 14 [1,5,0,10,2,9,8,13,3,4] [] [] t209149 = true := by
  decide +kernel
def t209148 : CertTree := (.conflictDup 0 3 4 7)
theorem t209148_ok : checkTreeNode 11 72 14 [1,5,13,10,2,9,8,0,3,4] [] [] t209148 = true := by
  decide +kernel
def t209147 : CertTree := (.branch false t220978 [(2,t220979),(7,t220980)])
theorem t209147_ok : checkTreeNode 11 72 14 [1,5,0,10,2,9,8,0,3,4] [13] [] t209147 = true := by
  dsimp only [t209147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220978_ok,t220979_ok,t220980_ok]
  decide +kernel
def t209146 : CertTree := (.conflictDup 0 3 7 9)
theorem t209146_ok : checkTreeNode 11 72 14 [1,5,10,12,2,9,8,13,3,4] [] [] t209146 = true := by
  decide +kernel
def t209145 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t209145_ok : checkTreeNode 11 72 14 [1,5,10,12,2,9,8,0,3,4] [13] [] t209145 = true := by
  decide +kernel
def t209144 : CertTree := (.advance 4 6 t220977)
theorem t209144_ok : checkTreeNode 11 72 14 [1,5,0,9,2,12,8,10,3,4] [] [] t209144 = true := by
  dsimp only [t209144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220977_ok]
  decide +kernel
def t209143 : CertTree := (.branch false t220974 [(2,t220975),(5,t220976)])
theorem t209143_ok : checkTreeNode 11 72 14 [1,5,0,9,2,0,8,10,3,4] [12] [] t209143 = true := by
  dsimp only [t209143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220974_ok,t220975_ok,t220976_ok]
  decide +kernel
def t209142 : CertTree := (.conflictDup 4 7 7 10)
theorem t209142_ok : checkTreeNode 11 72 14 [1,5,0,9,2,10,8,13,3,4] [] [] t209142 = true := by
  decide +kernel
def t209141 : CertTree := (.conflictDup 1 3 5 7)
theorem t209141_ok : checkTreeNode 11 72 14 [1,5,13,9,2,10,8,0,3,4] [] [] t209141 = true := by
  decide +kernel
def t209140 : CertTree := (.branch false t220971 [(2,t220972),(7,t220973)])
theorem t209140_ok : checkTreeNode 11 72 14 [1,5,0,9,2,10,8,0,3,4] [13] [] t209140 = true := by
  dsimp only [t209140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220971_ok,t220972_ok,t220973_ok]
  decide +kernel
def t209139 : CertTree := (.conflictDup 5 7 7 10)
theorem t209139_ok : checkTreeNode 11 72 14 [1,5,10,9,2,12,8,13,3,4] [] [] t209139 = true := by
  decide +kernel
def t209138 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t209138_ok : checkTreeNode 11 72 14 [1,5,10,9,2,12,8,0,3,4] [13] [] t209138 = true := by
  decide +kernel
def t209137 : CertTree := (.conflictDup 3 6 6 9)
theorem t209137_ok : checkTreeNode 11 72 14 [1,5,0,13,2,8,11,9,3,4] [] [] t209137 = true := by
  decide +kernel
def t209136 : CertTree := (.conflictDup 0 3 5 7)
theorem t209136_ok : checkTreeNode 11 72 14 [1,5,13,0,2,8,11,9,3,4] [] [] t209136 = true := by
  decide +kernel
def t209135 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t209135_ok : checkTreeNode 11 72 14 [1,5,0,0,2,8,11,9,3,4] [13] [] t209135 = true := by
  decide +kernel
def t209134 : CertTree := (.conflictDup 5 7 7 10)
theorem t209134_ok : checkTreeNode 11 72 14 [1,5,0,9,2,8,12,13,3,4] [] [] t209134 = true := by
  decide +kernel
def t209133 : CertTree := (.conflictDup 2 4 4 7)
theorem t209133_ok : checkTreeNode 11 72 14 [1,5,13,9,2,8,12,0,3,4] [] [] t209133 = true := by
  decide +kernel
def t209132 : CertTree := (.dual 1 [] [])
theorem t209132_ok : checkTreeNode 11 72 14 [1,5,0,9,2,8,12,0,3,4] [13] [] t209132 = true := by
  decide +kernel
def t209131 : CertTree := (.branch false t220969 [(6,t220970)])
theorem t209131_ok : checkTreeNode 11 72 14 [1,5,12,9,2,8,0,13,3,4] [] [] t209131 = true := by
  dsimp only [t209131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220969_ok,t220970_ok]
  decide +kernel
def t209130 : CertTree := (.conflictDup 2 4 5 7)
theorem t209130_ok : checkTreeNode 11 72 14 [1,5,12,9,2,8,13,0,3,4] [] [] t209130 = true := by
  decide +kernel
def t209129 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t209129_ok : checkTreeNode 11 72 14 [1,5,12,9,2,8,0,0,3,4] [13] [] t209129 = true := by
  decide +kernel
def t209128 : CertTree := (.conflictDup 3 6 6 9)
theorem t209128_ok : checkTreeNode 11 72 14 [1,5,0,8,2,13,11,9,3,4] [] [] t209128 = true := by
  decide +kernel
def t209127 : CertTree := (.conflictDup 0 4 6 10)
theorem t209127_ok : checkTreeNode 11 72 14 [1,5,13,8,2,0,11,9,3,4] [] [] t209127 = true := by
  decide +kernel
def t209126 : CertTree := (.dual 9999 [(769,p 0x3c731431882c518828c2),(3077,p 0x34631418c6)] [])
theorem t209126_ok : checkTreeNode 11 72 14 [1,5,0,8,2,0,11,9,3,4] [13] [] t209126 = true := by
  decide +kernel
def t209125 : CertTree := (.branch false t220967 [(2,t220968)])
theorem t209125_ok : checkTreeNode 11 72 14 [1,5,0,8,2,9,12,13,3,4] [] [] t209125 = true := by
  dsimp only [t209125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220967_ok,t220968_ok]
  decide +kernel
def t209124 : CertTree := (.conflictDup 2 4 5 7)
theorem t209124_ok : checkTreeNode 11 72 14 [1,5,13,8,2,9,12,0,3,4] [] [] t209124 = true := by
  decide +kernel
def t209123 : CertTree := (.dual 1 [] [])
theorem t209123_ok : checkTreeNode 11 72 14 [1,5,0,8,2,9,12,0,3,4] [13] [] t209123 = true := by
  decide +kernel
def t209122 : CertTree := (.conflictDup 2 4 7 10)
theorem t209122_ok : checkTreeNode 11 72 14 [1,5,12,8,2,9,0,13,3,4] [] [] t209122 = true := by
  decide +kernel
def t209121 : CertTree := (.conflictDup 2 5 5 7)
theorem t209121_ok : checkTreeNode 11 72 14 [1,5,12,8,2,9,13,0,3,4] [] [] t209121 = true := by
  decide +kernel
def t209120 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t209120_ok : checkTreeNode 11 72 14 [1,5,12,8,2,9,0,0,3,4] [13] [] t209120 = true := by
  decide +kernel
def t186567 : CertTree := (.conflictDup 2 4 6 8)
theorem t186567_ok : checkTreeNode 11 72 13 [1,0,5,12,2,8,11,6,3,4] [] [] t186567 = true := by
  decide +kernel
def t186566 : CertTree := (.conflictDup 0 2 7 10)
theorem t186566_ok : checkTreeNode 11 72 13 [1,12,5,0,2,8,11,6,3,4] [] [] t186566 = true := by
  decide +kernel
def t186565 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t186565_ok : checkTreeNode 11 72 13 [1,0,5,0,2,8,11,6,3,4] [12] [] t186565 = true := by
  decide +kernel
def t186564 : CertTree := (.advance 7 10 t209157)
theorem t186564_ok : checkTreeNode 11 72 13 [1,11,5,0,2,8,0,6,3,4] [] [] t186564 = true := by
  dsimp only [t186564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209157_ok]
  decide +kernel
def t186563 : CertTree := (.conflictDup 4 7 7 10)
theorem t186563_ok : checkTreeNode 11 72 13 [1,9,5,0,2,6,11,12,3,4] [] [] t186563 = true := by
  decide +kernel
def t186562 : CertTree := (.conflictDup 2 4 5 7)
theorem t186562_ok : checkTreeNode 11 72 13 [1,9,5,12,2,6,11,0,3,4] [] [] t186562 = true := by
  decide +kernel
def t186561 : CertTree := (.dual 10005 [(556,p 0x15290714830a41478c41862083102),(555,p 0xa4203108),(556,p 0xa4202908)] [])
theorem t186561_ok : checkTreeNode 11 72 13 [1,9,5,0,2,6,11,0,3,4] [12] [] t186561 = true := by
  decide +kernel
def t186560 : CertTree := (.advance 2 5 t209156)
theorem t186560_ok : checkTreeNode 11 72 13 [1,0,5,6,2,0,10,9,3,4] [] [] t186560 = true := by
  dsimp only [t186560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209156_ok]
  decide +kernel
def t186559 : CertTree := (.branch false t209153 [(2,t209154),(3,t209155)])
theorem t186559_ok : checkTreeNode 11 72 13 [1,5,0,0,2,10,9,8,3,4] [] [] t186559 = true := by
  dsimp only [t186559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209153_ok,t209154_ok,t209155_ok]
  decide +kernel
def t186558 : CertTree := (.branch false t209150 [(2,t209151),(5,t209152)])
theorem t186558_ok : checkTreeNode 11 72 13 [1,5,0,10,2,0,9,8,3,4] [] [] t186558 = true := by
  dsimp only [t186558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209150_ok,t209151_ok,t209152_ok]
  decide +kernel
def t186557 : CertTree := (.branch false t209147 [(2,t209148),(7,t209149)])
theorem t186557_ok : checkTreeNode 11 72 13 [1,5,0,10,2,9,8,0,3,4] [] [] t186557 = true := by
  dsimp only [t186557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209147_ok,t209148_ok,t209149_ok]
  decide +kernel
def t186556 : CertTree := (.conflictDup 4 7 7 10)
theorem t186556_ok : checkTreeNode 11 72 13 [1,5,10,0,2,9,8,12,3,4] [] [] t186556 = true := by
  decide +kernel
def t186555 : CertTree := (.branch false t209145 [(7,t209146)])
theorem t186555_ok : checkTreeNode 11 72 13 [1,5,10,12,2,9,8,0,3,4] [] [] t186555 = true := by
  dsimp only [t186555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209145_ok,t209146_ok]
  decide +kernel
def t186554 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t186554_ok : checkTreeNode 11 72 13 [1,5,10,0,2,9,8,0,3,4] [12] [] t186554 = true := by
  decide +kernel
def t186553 : CertTree := (.advance 7 9 t209144)
theorem t186553_ok : checkTreeNode 11 72 13 [1,5,0,9,2,12,8,10,3,4] [] [] t186553 = true := by
  dsimp only [t186553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209144_ok]
  decide +kernel
def t186552 : CertTree := (.conflictDup 1 3 7 10)
theorem t186552_ok : checkTreeNode 11 72 13 [1,5,12,9,2,0,8,10,3,4] [] [] t186552 = true := by
  decide +kernel
def t186551 : CertTree := (.advance 7 9 t209143)
theorem t186551_ok : checkTreeNode 11 72 13 [1,5,0,9,2,0,8,10,3,4] [12] [] t186551 = true := by
  dsimp only [t186551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209143_ok]
  decide +kernel
def t186550 : CertTree := (.branch false t209140 [(2,t209141),(7,t209142)])
theorem t186550_ok : checkTreeNode 11 72 13 [1,5,0,9,2,10,8,0,3,4] [] [] t186550 = true := by
  dsimp only [t186550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209140_ok,t209141_ok,t209142_ok]
  decide +kernel
def t186549 : CertTree := (.conflictDup 2 4 7 10)
theorem t186549_ok : checkTreeNode 11 72 13 [1,5,10,9,2,0,8,12,3,4] [] [] t186549 = true := by
  decide +kernel
def t186548 : CertTree := (.branch false t209138 [(7,t209139)])
theorem t186548_ok : checkTreeNode 11 72 13 [1,5,10,9,2,12,8,0,3,4] [] [] t186548 = true := by
  dsimp only [t186548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209138_ok,t209139_ok]
  decide +kernel
def t186547 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t186547_ok : checkTreeNode 11 72 13 [1,5,10,9,2,0,8,0,3,4] [12] [] t186547 = true := by
  decide +kernel
def t186546 : CertTree := (.branch false t209135 [(2,t209136),(3,t209137)])
theorem t186546_ok : checkTreeNode 11 72 13 [1,5,0,0,2,8,11,9,3,4] [] [] t186546 = true := by
  dsimp only [t186546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209135_ok,t209136_ok,t209137_ok]
  decide +kernel
def t186545 : CertTree := (.conflictDup 3 5 7 9)
theorem t186545_ok : checkTreeNode 11 72 13 [1,5,0,12,2,8,9,11,3,4] [] [] t186545 = true := by
  decide +kernel
def t186544 : CertTree := (.conflictDup 0 3 7 10)
theorem t186544_ok : checkTreeNode 11 72 13 [1,5,12,0,2,8,9,11,3,4] [] [] t186544 = true := by
  decide +kernel
def t186543 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t186543_ok : checkTreeNode 11 72 13 [1,5,0,0,2,8,9,11,3,4] [12] [] t186543 = true := by
  decide +kernel
def t186542 : CertTree := (.conflictDup 4 7 7 10)
theorem t186542_ok : checkTreeNode 11 72 13 [1,5,0,11,2,8,9,12,3,4] [] [] t186542 = true := by
  decide +kernel
def t186541 : CertTree := (.conflictDup 1 3 5 7)
theorem t186541_ok : checkTreeNode 11 72 13 [1,5,12,11,2,8,9,0,3,4] [] [] t186541 = true := by
  decide +kernel
def t186540 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t186540_ok : checkTreeNode 11 72 13 [1,5,0,11,2,8,9,0,3,4] [12] [] t186540 = true := by
  decide +kernel
def t186539 : CertTree := (.conflictDup 3 6 7 10)
theorem t186539_ok : checkTreeNode 11 72 13 [1,5,0,9,2,8,0,12,3,4] [] [] t186539 = true := by
  decide +kernel
def t186538 : CertTree := (.branch false t209132 [(2,t209133),(7,t209134)])
theorem t186538_ok : checkTreeNode 11 72 13 [1,5,0,9,2,8,12,0,3,4] [] [] t186538 = true := by
  dsimp only [t186538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209132_ok,t209133_ok,t209134_ok]
  decide +kernel
def t186537 : CertTree := (.branch false t209129 [(6,t209130),(7,t209131)])
theorem t186537_ok : checkTreeNode 11 72 13 [1,5,12,9,2,8,0,0,3,4] [] [] t186537 = true := by
  dsimp only [t186537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209129_ok,t209130_ok,t209131_ok]
  decide +kernel
def t186536 : CertTree := (.dual 3 [(1,p 0xa9e39cc1c318818c2)] [])
theorem t186536_ok : checkTreeNode 11 72 13 [1,5,0,9,2,8,0,0,3,4] [12] [] t186536 = true := by
  decide +kernel
def t186535 : CertTree := (.conflictDup 5 7 7 10)
theorem t186535_ok : checkTreeNode 11 72 13 [1,5,9,0,2,8,11,12,3,4] [] [] t186535 = true := by
  decide +kernel
def t186534 : CertTree := (.conflictDup 2 4 4 7)
theorem t186534_ok : checkTreeNode 11 72 13 [1,5,9,12,2,8,11,0,3,4] [] [] t186534 = true := by
  decide +kernel
def t186533 : CertTree := (.dual 10000 [(3333,p 0xa4202908),(3334,p 0x2108)] [])
theorem t186533_ok : checkTreeNode 11 72 13 [1,5,9,0,2,8,11,0,3,4] [12] [] t186533 = true := by
  decide +kernel
def t186532 : CertTree := (.conflictDup 0 3 7 9)
theorem t186532_ok : checkTreeNode 11 72 13 [1,5,9,11,2,8,0,12,3,4] [] [] t186532 = true := by
  decide +kernel
def t186531 : CertTree := (.conflictDup 2 4 5 7)
theorem t186531_ok : checkTreeNode 11 72 13 [1,5,9,11,2,8,12,0,3,4] [] [] t186531 = true := by
  decide +kernel
def t186530 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t186530_ok : checkTreeNode 11 72 13 [1,5,9,11,2,8,0,0,3,4] [12] [] t186530 = true := by
  decide +kernel
def t186529 : CertTree := (.branch false t209126 [(2,t209127),(5,t209128)])
theorem t186529_ok : checkTreeNode 11 72 13 [1,5,0,8,2,0,11,9,3,4] [] [] t186529 = true := by
  dsimp only [t186529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209126_ok,t209127_ok,t209128_ok]
  decide +kernel
def t186528 : CertTree := (.conflictDup 4 6 7 9)
theorem t186528_ok : checkTreeNode 11 72 13 [1,5,0,8,2,12,9,11,3,4] [] [] t186528 = true := by
  decide +kernel
def t186527 : CertTree := (.conflictDup 0 3 7 10)
theorem t186527_ok : checkTreeNode 11 72 13 [1,5,12,8,2,0,9,11,3,4] [] [] t186527 = true := by
  decide +kernel
def t186526 : CertTree := (.dual 9999 [(769,p 0x3c731431882c518828c2),(3077,p 0x34631418c6)] [])
theorem t186526_ok : checkTreeNode 11 72 13 [1,5,0,8,2,0,9,11,3,4] [12] [] t186526 = true := by
  decide +kernel
def t186525 : CertTree := (.conflictDup 3 6 6 8)
theorem t186525_ok : checkTreeNode 11 72 13 [1,5,0,8,2,11,9,12,3,4] [] [] t186525 = true := by
  decide +kernel
def t186524 : CertTree := (.conflictDup 2 4 5 7)
theorem t186524_ok : checkTreeNode 11 72 13 [1,5,12,8,2,11,9,0,3,4] [] [] t186524 = true := by
  decide +kernel
def t186523 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t186523_ok : checkTreeNode 11 72 13 [1,5,0,8,2,11,9,0,3,4] [12] [] t186523 = true := by
  decide +kernel
def t186522 : CertTree := (.conflictDup 2 4 7 10)
theorem t186522_ok : checkTreeNode 11 72 13 [1,5,11,8,2,0,9,12,3,4] [] [] t186522 = true := by
  decide +kernel
def t186521 : CertTree := (.conflictDup 2 5 5 7)
theorem t186521_ok : checkTreeNode 11 72 13 [1,5,11,8,2,12,9,0,3,4] [] [] t186521 = true := by
  decide +kernel
def t186520 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t186520_ok : checkTreeNode 11 72 13 [1,5,11,8,2,0,9,0,3,4] [12] [] t186520 = true := by
  decide +kernel
def t186519 : CertTree := (.conflictDup 3 6 7 10)
theorem t186519_ok : checkTreeNode 11 72 13 [1,5,0,8,2,9,0,12,3,4] [] [] t186519 = true := by
  decide +kernel
def t186518 : CertTree := (.branch false t209123 [(2,t209124),(7,t209125)])
theorem t186518_ok : checkTreeNode 11 72 13 [1,5,0,8,2,9,12,0,3,4] [] [] t186518 = true := by
  dsimp only [t186518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209123_ok,t209124_ok,t209125_ok]
  decide +kernel
def t186517 : CertTree := (.branch false t209120 [(6,t209121),(7,t209122)])
theorem t186517_ok : checkTreeNode 11 72 13 [1,5,12,8,2,9,0,0,3,4] [] [] t186517 = true := by
  dsimp only [t186517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209120_ok,t209121_ok,t209122_ok]
  decide +kernel
def t186516 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t186516_ok : checkTreeNode 11 72 13 [1,5,0,8,2,9,0,0,3,4] [12] [] t186516 = true := by
  decide +kernel
def t186515 : CertTree := (.conflictDup 2 5 7 10)
theorem t186515_ok : checkTreeNode 11 72 13 [1,5,9,8,2,0,11,12,3,4] [] [] t186515 = true := by
  decide +kernel
def t186514 : CertTree := (.conflictDup 0 4 5 7)
theorem t186514_ok : checkTreeNode 11 72 13 [1,5,9,8,2,12,11,0,3,4] [] [] t186514 = true := by
  decide +kernel
def t186513 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t186513_ok : checkTreeNode 11 72 13 [1,5,9,8,2,0,11,0,3,4] [12] [] t186513 = true := by
  decide +kernel
def t186512 : CertTree := (.conflictDup 5 7 7 10)
theorem t186512_ok : checkTreeNode 11 72 13 [1,5,8,0,2,9,10,12,3,4] [] [] t186512 = true := by
  decide +kernel
def t186511 : CertTree := (.conflictDup 0 3 3 5)
theorem t186511_ok : checkTreeNode 11 72 13 [1,5,8,12,2,9,10,0,3,4] [] [] t186511 = true := by
  decide +kernel
def t186510 : CertTree := (.dual 4 [(1,p 0x4c841c2908),(1,p 0x84202908)] [])
theorem t186510_ok : checkTreeNode 11 72 13 [1,5,8,0,2,9,10,0,3,4] [12] [] t186510 = true := by
  decide +kernel
def t186509 : CertTree := (.conflictDup 2 5 7 10)
theorem t186509_ok : checkTreeNode 11 72 13 [1,5,8,9,2,0,10,12,3,4] [] [] t186509 = true := by
  decide +kernel
def t186508 : CertTree := (.conflictDup 1 4 5 7)
theorem t186508_ok : checkTreeNode 11 72 13 [1,5,8,9,2,12,10,0,3,4] [] [] t186508 = true := by
  decide +kernel
def t186507 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t186507_ok : checkTreeNode 11 72 13 [1,5,8,9,2,0,10,0,3,4] [12] [] t186507 = true := by
  decide +kernel
def t155305 : CertTree := (.branch false t186565 [(1,t186566),(3,t186567)])
theorem t155305_ok : checkTreeNode 11 72 12 [1,0,5,0,2,8,11,6,3,4] [] [] t155305 = true := by
  dsimp only [t155305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186565_ok,t186566_ok,t186567_ok]
  decide +kernel
def t155304 : CertTree := (.conflictDup 3 5 7 10)
theorem t155304_ok : checkTreeNode 11 72 12 [1,0,5,11,2,8,0,6,3,4] [] [] t155304 = true := by
  decide +kernel
def t155303 : CertTree := (.advance 0 2 t186564)
theorem t155303_ok : checkTreeNode 11 72 12 [1,11,5,0,2,8,0,6,3,4] [] [] t155303 = true := by
  dsimp only [t155303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186564_ok]
  decide +kernel
def t155302 : CertTree := (.dual 9998 [(714,p 0x1528e610728f1883162882),(2143,p 0x39ce10840a1082)] [])
theorem t155302_ok : checkTreeNode 11 72 12 [1,0,5,0,2,8,0,6,3,4] [11] [] t155302 = true := by
  decide +kernel
def t155301 : CertTree := (.conflictDup 4 7 7 10)
theorem t155301_ok : checkTreeNode 11 72 12 [1,8,5,0,2,10,6,11,3,4] [] [] t155301 = true := by
  decide +kernel
def t155300 : CertTree := (.conflictDup 2 4 5 7)
theorem t155300_ok : checkTreeNode 11 72 12 [1,8,5,11,2,10,6,0,3,4] [] [] t155300 = true := by
  decide +kernel
def t155299 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t155299_ok : checkTreeNode 11 72 12 [1,8,5,0,2,10,6,0,3,4] [11] [] t155299 = true := by
  decide +kernel
def t155298 : CertTree := (.conflictDup 0 3 7 9)
theorem t155298_ok : checkTreeNode 11 72 12 [1,8,5,10,2,0,6,11,3,4] [] [] t155298 = true := by
  decide +kernel
def t155297 : CertTree := (.conflictDup 2 5 5 7)
theorem t155297_ok : checkTreeNode 11 72 12 [1,8,5,10,2,11,6,0,3,4] [] [] t155297 = true := by
  decide +kernel
def t155296 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t155296_ok : checkTreeNode 11 72 12 [1,8,5,10,2,0,6,0,3,4] [11] [] t155296 = true := by
  decide +kernel
def t155295 : CertTree := (.conflictDup 1 3 7 9)
theorem t155295_ok : checkTreeNode 11 72 12 [1,9,5,0,2,6,0,11,3,4] [] [] t155295 = true := by
  decide +kernel
def t155294 : CertTree := (.branch false t186561 [(3,t186562),(7,t186563)])
theorem t155294_ok : checkTreeNode 11 72 12 [1,9,5,0,2,6,11,0,3,4] [] [] t155294 = true := by
  dsimp only [t155294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186561_ok,t186562_ok,t186563_ok]
  decide +kernel
def t155293 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x99e39cc)] [])
theorem t155293_ok : checkTreeNode 11 72 12 [1,9,5,11,2,6,0,0,3,4] [] [] t155293 = true := by
  decide +kernel
def t155292 : CertTree := (.dual 9997 [(571,p 0x2aa94730a39478c41862083102),(858,p 0x2a78e73073943108),(571,p 0x4210)] [])
theorem t155292_ok : checkTreeNode 11 72 12 [1,9,5,0,2,6,0,0,3,4] [11] [] t155292 = true := by
  decide +kernel
def t155291 : CertTree := (.advance 7 9 t186560)
theorem t155291_ok : checkTreeNode 11 72 12 [1,0,5,6,2,0,10,9,3,4] [] [] t155291 = true := by
  dsimp only [t155291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186560_ok]
  decide +kernel
def t155290 : CertTree := (.advance 4 6 t186559)
theorem t155290_ok : checkTreeNode 11 72 12 [1,5,0,0,2,10,9,8,3,4] [] [] t155290 = true := by
  dsimp only [t155290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186559_ok]
  decide +kernel
def t155289 : CertTree := (.advance 3 5 t186558)
theorem t155289_ok : checkTreeNode 11 72 12 [1,5,0,10,2,0,9,8,3,4] [] [] t155289 = true := by
  dsimp only [t155289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186558_ok]
  decide +kernel
def t155288 : CertTree := (.advance 3 5 t186557)
theorem t155288_ok : checkTreeNode 11 72 12 [1,5,0,10,2,9,8,0,3,4] [] [] t155288 = true := by
  dsimp only [t155288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186557_ok]
  decide +kernel
def t155287 : CertTree := (.branch false t186554 [(3,t186555),(7,t186556)])
theorem t155287_ok : checkTreeNode 11 72 12 [1,5,10,0,2,9,8,0,3,4] [] [] t155287 = true := by
  dsimp only [t155287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186554_ok,t186555_ok,t186556_ok]
  decide +kernel
def t155286 : CertTree := (.branch false t186551 [(2,t186552),(5,t186553)])
theorem t155286_ok : checkTreeNode 11 72 12 [1,5,0,9,2,0,8,10,3,4] [] [] t155286 = true := by
  dsimp only [t155286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186551_ok,t186552_ok,t186553_ok]
  decide +kernel
def t155285 : CertTree := (.advance 4 6 t186550)
theorem t155285_ok : checkTreeNode 11 72 12 [1,5,0,9,2,10,8,0,3,4] [] [] t155285 = true := by
  dsimp only [t155285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186550_ok]
  decide +kernel
def t155284 : CertTree := (.branch false t186547 [(5,t186548),(7,t186549)])
theorem t155284_ok : checkTreeNode 11 72 12 [1,5,10,9,2,0,8,0,3,4] [] [] t155284 = true := by
  dsimp only [t155284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186547_ok,t186548_ok,t186549_ok]
  decide +kernel
def t155283 : CertTree := (.conflictDup 4 6 7 9)
theorem t155283_ok : checkTreeNode 11 72 12 [1,5,9,0,2,11,8,10,3,4] [] [] t155283 = true := by
  decide +kernel
def t155282 : CertTree := (.conflictDup 3 5 7 9)
theorem t155282_ok : checkTreeNode 11 72 12 [1,5,9,11,2,0,8,10,3,4] [] [] t155282 = true := by
  decide +kernel
def t155281 : CertTree := (.dual 10000 [(476,p 0x3c731468a41852082902),(1429,p 0xf1cc5162906)] [])
theorem t155281_ok : checkTreeNode 11 72 12 [1,5,9,0,2,0,8,10,3,4] [11] [] t155281 = true := by
  decide +kernel
def t155280 : CertTree := (.conflictDup 5 7 7 10)
theorem t155280_ok : checkTreeNode 11 72 12 [1,5,9,0,2,10,8,11,3,4] [] [] t155280 = true := by
  decide +kernel
def t155279 : CertTree := (.conflictDup 2 4 4 7)
theorem t155279_ok : checkTreeNode 11 72 12 [1,5,9,11,2,10,8,0,3,4] [] [] t155279 = true := by
  decide +kernel
def t155278 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t155278_ok : checkTreeNode 11 72 12 [1,5,9,0,2,10,8,0,3,4] [11] [] t155278 = true := by
  decide +kernel
def t155277 : CertTree := (.conflictDup 1 3 7 9)
theorem t155277_ok : checkTreeNode 11 72 12 [1,5,9,10,2,0,8,11,3,4] [] [] t155277 = true := by
  decide +kernel
def t155276 : CertTree := (.conflictDup 2 4 5 7)
theorem t155276_ok : checkTreeNode 11 72 12 [1,5,9,10,2,11,8,0,3,4] [] [] t155276 = true := by
  decide +kernel
def t155275 : CertTree := (.dual 9998 [(833,p 0x2a520e3c73143988),(2500,p 0x21081a318a)] [])
theorem t155275_ok : checkTreeNode 11 72 12 [1,5,9,10,2,0,8,0,3,4] [11] [] t155275 = true := by
  decide +kernel
def t155274 : CertTree := (.advance 7 9 t186546)
theorem t155274_ok : checkTreeNode 11 72 12 [1,5,0,0,2,8,11,9,3,4] [] [] t155274 = true := by
  dsimp only [t155274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186546_ok]
  decide +kernel
def t155273 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t155273_ok : checkTreeNode 11 72 12 [1,5,0,11,2,8,0,9,3,4] [] [] t155273 = true := by
  decide +kernel
def t155272 : CertTree := (.conflictDup 1 3 7 10)
theorem t155272_ok : checkTreeNode 11 72 12 [1,5,11,0,2,8,0,9,3,4] [] [] t155272 = true := by
  decide +kernel
def t155271 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t155271_ok : checkTreeNode 11 72 12 [1,5,0,0,2,8,0,9,3,4] [11] [] t155271 = true := by
  decide +kernel
def t155270 : CertTree := (.branch false t186543 [(2,t186544),(3,t186545)])
theorem t155270_ok : checkTreeNode 11 72 12 [1,5,0,0,2,8,9,11,3,4] [] [] t155270 = true := by
  dsimp only [t155270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186543_ok,t186544_ok,t186545_ok]
  decide +kernel
def t155269 : CertTree := (.branch false t186540 [(2,t186541),(7,t186542)])
theorem t155269_ok : checkTreeNode 11 72 12 [1,5,0,11,2,8,9,0,3,4] [] [] t155269 = true := by
  dsimp only [t155269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186540_ok,t186541_ok,t186542_ok]
  decide +kernel
def t155268 : CertTree := (.conflictDup 0 3 5 7)
theorem t155268_ok : checkTreeNode 11 72 12 [1,5,11,0,2,8,9,0,3,4] [] [] t155268 = true := by
  decide +kernel
def t155267 : CertTree := (.dual 3 [(1,p 0x14840b1c318818c2)] [])
theorem t155267_ok : checkTreeNode 11 72 12 [1,5,0,0,2,8,9,0,3,4] [11] [] t155267 = true := by
  decide +kernel
def t155266 : CertTree := (.branch false t186536 [(2,t186537),(6,t186538),(7,t186539)])
theorem t155266_ok : checkTreeNode 11 72 12 [1,5,0,9,2,8,0,0,3,4] [] [] t155266 = true := by
  dsimp only [t155266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186536_ok,t186537_ok,t186538_ok,t186539_ok]
  decide +kernel
def t155265 : CertTree := (.conflictDup 1 3 7 9)
theorem t155265_ok : checkTreeNode 11 72 12 [1,5,9,0,2,8,0,11,3,4] [] [] t155265 = true := by
  decide +kernel
def t155264 : CertTree := (.branch false t186533 [(3,t186534),(7,t186535)])
theorem t155264_ok : checkTreeNode 11 72 12 [1,5,9,0,2,8,11,0,3,4] [] [] t155264 = true := by
  dsimp only [t155264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186533_ok,t186534_ok,t186535_ok]
  decide +kernel
def t155263 : CertTree := (.branch false t186530 [(6,t186531),(7,t186532)])
theorem t155263_ok : checkTreeNode 11 72 12 [1,5,9,11,2,8,0,0,3,4] [] [] t155263 = true := by
  dsimp only [t155263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186530_ok,t186531_ok,t186532_ok]
  decide +kernel
def t155262 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t155262_ok : checkTreeNode 11 72 12 [1,5,9,0,2,8,0,0,3,4] [11] [] t155262 = true := by
  decide +kernel
def t155261 : CertTree := (.advance 7 9 t186529)
theorem t155261_ok : checkTreeNode 11 72 12 [1,5,0,8,2,0,11,9,3,4] [] [] t155261 = true := by
  dsimp only [t155261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186529_ok]
  decide +kernel
def t155260 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t155260_ok : checkTreeNode 11 72 12 [1,5,0,8,2,11,0,9,3,4] [] [] t155260 = true := by
  decide +kernel
def t155259 : CertTree := (.conflictDup 1 3 7 10)
theorem t155259_ok : checkTreeNode 11 72 12 [1,5,11,8,2,0,0,9,3,4] [] [] t155259 = true := by
  decide +kernel
def t155258 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t155258_ok : checkTreeNode 11 72 12 [1,5,0,8,2,0,0,9,3,4] [11] [] t155258 = true := by
  decide +kernel
def t155257 : CertTree := (.branch false t186526 [(2,t186527),(5,t186528)])
theorem t155257_ok : checkTreeNode 11 72 12 [1,5,0,8,2,0,9,11,3,4] [] [] t155257 = true := by
  dsimp only [t155257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186526_ok,t186527_ok,t186528_ok]
  decide +kernel
def t155256 : CertTree := (.branch false t186523 [(2,t186524),(7,t186525)])
theorem t155256_ok : checkTreeNode 11 72 12 [1,5,0,8,2,11,9,0,3,4] [] [] t155256 = true := by
  dsimp only [t155256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186523_ok,t186524_ok,t186525_ok]
  decide +kernel
def t155255 : CertTree := (.branch false t186520 [(5,t186521),(7,t186522)])
theorem t155255_ok : checkTreeNode 11 72 12 [1,5,11,8,2,0,9,0,3,4] [] [] t155255 = true := by
  dsimp only [t155255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186520_ok,t186521_ok,t186522_ok]
  decide +kernel
def t155254 : CertTree := (.dual 9998 [(833,p 0x2a520e3c731439882c518828c2),(2500,p 0x421034631418c6)] [])
theorem t155254_ok : checkTreeNode 11 72 12 [1,5,0,8,2,0,9,0,3,4] [11] [] t155254 = true := by
  decide +kernel
def t155253 : CertTree := (.branch false t186516 [(2,t186517),(6,t186518),(7,t186519)])
theorem t155253_ok : checkTreeNode 11 72 12 [1,5,0,8,2,9,0,0,3,4] [] [] t155253 = true := by
  dsimp only [t155253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186516_ok,t186517_ok,t186518_ok,t186519_ok]
  decide +kernel
def t155252 : CertTree := (.conflictDup 1 3 7 9)
theorem t155252_ok : checkTreeNode 11 72 12 [1,5,9,8,2,0,0,11,3,4] [] [] t155252 = true := by
  decide +kernel
def t155251 : CertTree := (.branch false t186513 [(5,t186514),(7,t186515)])
theorem t155251_ok : checkTreeNode 11 72 12 [1,5,9,8,2,0,11,0,3,4] [] [] t155251 = true := by
  dsimp only [t155251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186513_ok,t186514_ok,t186515_ok]
  decide +kernel
def t155250 : CertTree := (.dual 10000 [(909,p 0x1544739839ca),(6364,p 0x2239ce)] [])
theorem t155250_ok : checkTreeNode 11 72 12 [1,5,9,8,2,11,0,0,3,4] [] [] t155250 = true := by
  decide +kernel
def t155249 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t155249_ok : checkTreeNode 11 72 12 [1,5,9,8,2,0,0,0,3,4] [11] [] t155249 = true := by
  decide +kernel
def t155248 : CertTree := (.conflictDup 1 3 4 6)
theorem t155248_ok : checkTreeNode 11 72 12 [1,5,8,0,2,11,10,9,3,4] [] [] t155248 = true := by
  decide +kernel
def t155247 : CertTree := (.conflictDup 1 5 6 10)
theorem t155247_ok : checkTreeNode 11 72 12 [1,5,8,11,2,0,10,9,3,4] [] [] t155247 = true := by
  decide +kernel
def t155246 : CertTree := (.dual 10000 [(476,p 0x3c731468a41852082902),(1429,p 0xf1cc5162906)] [])
theorem t155246_ok : checkTreeNode 11 72 12 [1,5,8,0,2,0,10,9,3,4] [11] [] t155246 = true := by
  decide +kernel
def t155245 : CertTree := (.conflictDup 0 3 7 9)
theorem t155245_ok : checkTreeNode 11 72 12 [1,5,8,0,2,10,9,11,3,4] [] [] t155245 = true := by
  decide +kernel
def t155244 : CertTree := (.conflictDup 2 4 5 7)
theorem t155244_ok : checkTreeNode 11 72 12 [1,5,8,11,2,10,9,0,3,4] [] [] t155244 = true := by
  decide +kernel
def t155243 : CertTree := (.dual 10000 [(3333,p 0xa4202908),(3334,p 0x2108)] [])
theorem t155243_ok : checkTreeNode 11 72 12 [1,5,8,0,2,10,9,0,3,4] [11] [] t155243 = true := by
  decide +kernel
def t155242 : CertTree := (.conflictDup 2 4 7 10)
theorem t155242_ok : checkTreeNode 11 72 12 [1,5,8,10,2,0,9,11,3,4] [] [] t155242 = true := by
  decide +kernel
def t155241 : CertTree := (.conflictDup 2 5 5 7)
theorem t155241_ok : checkTreeNode 11 72 12 [1,5,8,10,2,11,9,0,3,4] [] [] t155241 = true := by
  decide +kernel
def t155240 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t155240_ok : checkTreeNode 11 72 12 [1,5,8,10,2,0,9,0,3,4] [11] [] t155240 = true := by
  decide +kernel
def t155239 : CertTree := (.branch false t186510 [(3,t186511),(7,t186512)])
theorem t155239_ok : checkTreeNode 11 72 12 [1,5,8,0,2,9,10,0,3,4] [] [] t155239 = true := by
  dsimp only [t155239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186510_ok,t186511_ok,t186512_ok]
  decide +kernel
def t155238 : CertTree := (.branch false t186507 [(5,t186508),(7,t186509)])
theorem t155238_ok : checkTreeNode 11 72 12 [1,5,8,9,2,0,10,0,3,4] [] [] t155238 = true := by
  dsimp only [t155238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186507_ok,t186508_ok,t186509_ok]
  decide +kernel
def t117816 : CertTree := (.branch false t155302 [(1,t155303),(3,t155304),(6,t155305)])
theorem t117816_ok : checkTreeNode 11 72 11 [1,0,5,0,2,8,0,6,3,4] [] [] t117816 = true := by
  dsimp only [t117816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155302_ok,t155303_ok,t155304_ok,t155305_ok]
  decide +kernel
def t117815 : CertTree := (.conflictDup 1 3 7 9)
theorem t117815_ok : checkTreeNode 11 72 11 [1,8,5,0,2,0,6,10,3,4] [] [] t117815 = true := by
  decide +kernel
def t117814 : CertTree := (.branch false t155299 [(3,t155300),(7,t155301)])
theorem t117814_ok : checkTreeNode 11 72 11 [1,8,5,0,2,10,6,0,3,4] [] [] t117814 = true := by
  dsimp only [t117814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155299_ok,t155300_ok,t155301_ok]
  decide +kernel
def t117813 : CertTree := (.branch false t155296 [(5,t155297),(7,t155298)])
theorem t117813_ok : checkTreeNode 11 72 11 [1,8,5,10,2,0,6,0,3,4] [] [] t117813 = true := by
  dsimp only [t117813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155296_ok,t155297_ok,t155298_ok]
  decide +kernel
def t117812 : CertTree := (.dual 10000 [(526,p 0x2a520e44831478a41852082902),(527,p 0xa94838f1cc51a2906),(526,p 0xa92838f1cc5162906)] [])
theorem t117812_ok : checkTreeNode 11 72 11 [1,8,5,0,2,0,6,0,3,4] [10] [] t117812 = true := by
  decide +kernel
def t117811 : CertTree := (.conflictDup 5 7 7 10)
theorem t117811_ok : checkTreeNode 11 72 11 [1,0,5,0,2,6,10,9,3,4] [] [] t117811 = true := by
  decide +kernel
def t117810 : CertTree := (.conflictDup 3 5 7 9)
theorem t117810_ok : checkTreeNode 11 72 11 [1,0,5,10,2,6,0,9,3,4] [] [] t117810 = true := by
  decide +kernel
def t117809 : CertTree := (.conflictDup 0 3 7 10)
theorem t117809_ok : checkTreeNode 11 72 11 [1,10,5,0,2,6,0,9,3,4] [] [] t117809 = true := by
  decide +kernel
def t117808 : CertTree := (.dual 14 [(1,p 0x1528e614728f1c831a3082)] [])
theorem t117808_ok : checkTreeNode 11 72 11 [1,0,5,0,2,6,0,9,3,4] [10] [] t117808 = true := by
  decide +kernel
def t117807 : CertTree := (.conflictDup 4 7 7 10)
theorem t117807_ok : checkTreeNode 11 72 11 [1,0,5,0,2,6,9,10,3,4] [] [] t117807 = true := by
  decide +kernel
def t117806 : CertTree := (.conflictDup 2 4 5 7)
theorem t117806_ok : checkTreeNode 11 72 11 [1,0,5,10,2,6,9,0,3,4] [] [] t117806 = true := by
  decide +kernel
def t117805 : CertTree := (.conflictDup 1 3 5 7)
theorem t117805_ok : checkTreeNode 11 72 11 [1,10,5,0,2,6,9,0,3,4] [] [] t117805 = true := by
  decide +kernel
def t117804 : CertTree := (.dual 9997 [(625,p 0x2a520e290614828f1c831a2882),(208,p 0x2a520e290614828f1883161882)] [])
theorem t117804_ok : checkTreeNode 11 72 11 [1,0,5,0,2,6,9,0,3,4] [10] [] t117804 = true := by
  decide +kernel
def t117803 : CertTree := (.conflictDup 3 6 7 10)
theorem t117803_ok : checkTreeNode 11 72 11 [1,0,5,9,2,6,0,10,3,4] [] [] t117803 = true := by
  decide +kernel
def t117802 : CertTree := (.conflictDup 2 5 5 7)
theorem t117802_ok : checkTreeNode 11 72 11 [1,0,5,9,2,6,10,0,3,4] [] [] t117802 = true := by
  decide +kernel
def t117801 : CertTree := (.conflictDup 0 2 3 5)
theorem t117801_ok : checkTreeNode 11 72 11 [1,10,5,9,2,6,0,0,3,4] [] [] t117801 = true := by
  decide +kernel
def t117800 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t117800_ok : checkTreeNode 11 72 11 [1,0,5,9,2,6,0,0,3,4] [10] [] t117800 = true := by
  decide +kernel
def t117799 : CertTree := (.branch false t155292 [(3,t155293),(6,t155294),(7,t155295)])
theorem t117799_ok : checkTreeNode 11 72 11 [1,9,5,0,2,6,0,0,3,4] [] [] t117799 = true := by
  dsimp only [t117799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155292_ok,t155293_ok,t155294_ok,t155295_ok]
  decide +kernel
def t117798 : CertTree := (.advance 2 4 t155291)
theorem t117798_ok : checkTreeNode 11 72 11 [1,0,5,6,2,0,10,9,3,4] [] [] t117798 = true := by
  dsimp only [t117798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155291_ok]
  decide +kernel
def t117797 : CertTree := (.conflictDup 4 6 7 9)
theorem t117797_ok : checkTreeNode 11 72 11 [1,0,5,6,2,10,0,9,3,4] [] [] t117797 = true := by
  decide +kernel
def t117796 : CertTree := (.conflictDup 0 3 7 10)
theorem t117796_ok : checkTreeNode 11 72 11 [1,10,5,6,2,0,0,9,3,4] [] [] t117796 = true := by
  decide +kernel
def t117795 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t117795_ok : checkTreeNode 11 72 11 [1,0,5,6,2,0,0,9,3,4] [10] [] t117795 = true := by
  decide +kernel
def t117794 : CertTree := (.conflictDup 2 5 7 9)
theorem t117794_ok : checkTreeNode 11 72 11 [1,0,5,6,2,0,9,10,3,4] [] [] t117794 = true := by
  decide +kernel
def t117793 : CertTree := (.dual 10000 [(833,p 0x54a41c4a0c2105162882),(417,p 0x152907162882)] [])
theorem t117793_ok : checkTreeNode 11 72 11 [1,0,5,6,2,10,9,0,3,4] [] [] t117793 = true := by
  decide +kernel
def t117792 : CertTree := (.conflictDup 0 2 2 4)
theorem t117792_ok : checkTreeNode 11 72 11 [1,10,5,6,2,0,9,0,3,4] [] [] t117792 = true := by
  decide +kernel
def t117791 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t117791_ok : checkTreeNode 11 72 11 [1,0,5,6,2,0,9,0,3,4] [10] [] t117791 = true := by
  decide +kernel
def t117790 : CertTree := (.advance 7 9 t155290)
theorem t117790_ok : checkTreeNode 11 72 11 [1,5,0,0,2,10,9,8,3,4] [] [] t117790 = true := by
  dsimp only [t117790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155290_ok]
  decide +kernel
def t117789 : CertTree := (.advance 7 9 t155289)
theorem t117789_ok : checkTreeNode 11 72 11 [1,5,0,10,2,0,9,8,3,4] [] [] t117789 = true := by
  dsimp only [t117789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155289_ok]
  decide +kernel
def t117788 : CertTree := (.conflictDup 1 3 7 10)
theorem t117788_ok : checkTreeNode 11 72 11 [1,5,10,0,2,0,9,8,3,4] [] [] t117788 = true := by
  decide +kernel
def t117787 : CertTree := (.dual 10001 [(1429,p 0x78e628d2c318818c2),(1428,p 0x34631458e18c4)] [])
theorem t117787_ok : checkTreeNode 11 72 11 [1,5,0,0,2,0,9,8,3,4] [10] [] t117787 = true := by
  decide +kernel
def t117786 : CertTree := (.conflictDup 4 6 7 9)
theorem t117786_ok : checkTreeNode 11 72 11 [1,5,0,0,2,10,8,9,3,4] [] [] t117786 = true := by
  decide +kernel
def t117785 : CertTree := (.conflictDup 3 5 7 9)
theorem t117785_ok : checkTreeNode 11 72 11 [1,5,0,10,2,0,8,9,3,4] [] [] t117785 = true := by
  decide +kernel
def t117784 : CertTree := (.conflictDup 0 3 7 10)
theorem t117784_ok : checkTreeNode 11 72 11 [1,5,10,0,2,0,8,9,3,4] [] [] t117784 = true := by
  decide +kernel
def t117783 : CertTree := (.dual 10001 [(1429,p 0x78e628d2c318818c2),(1428,p 0x34631458e18c4)] [])
theorem t117783_ok : checkTreeNode 11 72 11 [1,5,0,0,2,0,8,9,3,4] [10] [] t117783 = true := by
  decide +kernel
def t117782 : CertTree := (.conflictDup 5 7 7 10)
theorem t117782_ok : checkTreeNode 11 72 11 [1,5,0,0,2,9,8,10,3,4] [] [] t117782 = true := by
  decide +kernel
def t117781 : CertTree := (.advance 4 6 t155288)
theorem t117781_ok : checkTreeNode 11 72 11 [1,5,0,10,2,9,8,0,3,4] [] [] t117781 = true := by
  dsimp only [t117781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155288_ok]
  decide +kernel
def t117780 : CertTree := (.advance 4 6 t155287)
theorem t117780_ok : checkTreeNode 11 72 11 [1,5,10,0,2,9,8,0,3,4] [] [] t117780 = true := by
  dsimp only [t117780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155287_ok]
  decide +kernel
def t117779 : CertTree := (.dual 4 [(1,p 0x14840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t117779_ok : checkTreeNode 11 72 11 [1,5,0,0,2,9,8,0,3,4] [10] [] t117779 = true := by
  decide +kernel
def t117778 : CertTree := (.advance 3 5 t155286)
theorem t117778_ok : checkTreeNode 11 72 11 [1,5,0,9,2,0,8,10,3,4] [] [] t117778 = true := by
  dsimp only [t117778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155286_ok]
  decide +kernel
def t117777 : CertTree := (.advance 3 5 t155285)
theorem t117777_ok : checkTreeNode 11 72 11 [1,5,0,9,2,10,8,0,3,4] [] [] t117777 = true := by
  dsimp only [t117777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155285_ok]
  decide +kernel
def t117776 : CertTree := (.advance 3 5 t155284)
theorem t117776_ok : checkTreeNode 11 72 11 [1,5,10,9,2,0,8,0,3,4] [] [] t117776 = true := by
  dsimp only [t117776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155284_ok]
  decide +kernel
def t117775 : CertTree := (.dual 9998 [(833,p 0x2a520e3c731439882c518828c2),(2500,p 0x4a1034631418c6)] [])
theorem t117775_ok : checkTreeNode 11 72 11 [1,5,0,9,2,0,8,0,3,4] [10] [] t117775 = true := by
  decide +kernel
def t117774 : CertTree := (.branch false t155281 [(3,t155282),(5,t155283)])
theorem t117774_ok : checkTreeNode 11 72 11 [1,5,9,0,2,0,8,10,3,4] [] [] t117774 = true := by
  dsimp only [t117774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155281_ok,t155282_ok,t155283_ok]
  decide +kernel
def t117773 : CertTree := (.branch false t155278 [(3,t155279),(7,t155280)])
theorem t117773_ok : checkTreeNode 11 72 11 [1,5,9,0,2,10,8,0,3,4] [] [] t117773 = true := by
  dsimp only [t117773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155278_ok,t155279_ok,t155280_ok]
  decide +kernel
def t117772 : CertTree := (.branch false t155275 [(5,t155276),(7,t155277)])
theorem t117772_ok : checkTreeNode 11 72 11 [1,5,9,10,2,0,8,0,3,4] [] [] t117772 = true := by
  dsimp only [t117772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155275_ok,t155276_ok,t155277_ok]
  decide +kernel
def t117771 : CertTree := (.dual 5 [(1,p 0x14840f18c5162106),(1,p 0x4a103463142908)] [])
theorem t117771_ok : checkTreeNode 11 72 11 [1,5,9,0,2,0,8,0,3,4] [10] [] t117771 = true := by
  decide +kernel
def t117770 : CertTree := (.dual 10001 [(1429,p 0x78e628d2c318818c2),(1428,p 0x34631458e18c4)] [])
theorem t117770_ok : checkTreeNode 11 72 11 [1,5,0,0,2,0,8,10,3,4] [9] [] t117770 = true := by
  decide +kernel
def t117769 : CertTree := (.dual 4 [(1,p 0x14840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t117769_ok : checkTreeNode 11 72 11 [1,5,0,0,2,10,8,0,3,4] [9] [] t117769 = true := by
  decide +kernel
def t117768 : CertTree := (.dual 9998 [(833,p 0x2a520e3c731439882c518828c2),(2500,p 0x4a1034631418c6)] [])
theorem t117768_ok : checkTreeNode 11 72 11 [1,5,0,10,2,0,8,0,3,4] [9] [] t117768 = true := by
  decide +kernel
def t117767 : CertTree := (.dual 5 [(1,p 0x14840f18c5162106),(1,p 0x4a103463142908)] [])
theorem t117767_ok : checkTreeNode 11 72 11 [1,5,10,0,2,0,8,0,3,4] [9] [] t117767 = true := by
  decide +kernel
def t117766 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117766_ok : checkTreeNode 11 72 11 [1,5,0,0,2,0,8,0,3,4] [10,9] [] t117766 = true := by
  decide +kernel
def t117765 : CertTree := (.branch false t155271 [(2,t155272),(3,t155273),(6,t155274)])
theorem t117765_ok : checkTreeNode 11 72 11 [1,5,0,0,2,8,0,9,3,4] [] [] t117765 = true := by
  dsimp only [t117765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155271_ok,t155272_ok,t155273_ok,t155274_ok]
  decide +kernel
def t117764 : CertTree := (.branch false t155267 [(2,t155268),(3,t155269),(7,t155270)])
theorem t117764_ok : checkTreeNode 11 72 11 [1,5,0,0,2,8,9,0,3,4] [] [] t117764 = true := by
  dsimp only [t117764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155267_ok,t155268_ok,t155269_ok,t155270_ok]
  decide +kernel
def t117763 : CertTree := (.advance 3 5 t155266)
theorem t117763_ok : checkTreeNode 11 72 11 [1,5,0,9,2,8,0,0,3,4] [] [] t117763 = true := by
  dsimp only [t117763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155266_ok]
  decide +kernel
def t117762 : CertTree := (.branch false t155262 [(3,t155263),(6,t155264),(7,t155265)])
theorem t117762_ok : checkTreeNode 11 72 11 [1,5,9,0,2,8,0,0,3,4] [] [] t117762 = true := by
  dsimp only [t117762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155262_ok,t155263_ok,t155264_ok,t155265_ok]
  decide +kernel
def t117761 : CertTree := (.branch false t155258 [(2,t155259),(5,t155260),(6,t155261)])
theorem t117761_ok : checkTreeNode 11 72 11 [1,5,0,8,2,0,0,9,3,4] [] [] t117761 = true := by
  dsimp only [t117761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155258_ok,t155259_ok,t155260_ok,t155261_ok]
  decide +kernel
def t117760 : CertTree := (.branch false t155254 [(2,t155255),(5,t155256),(7,t155257)])
theorem t117760_ok : checkTreeNode 11 72 11 [1,5,0,8,2,0,9,0,3,4] [] [] t117760 = true := by
  dsimp only [t117760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155254_ok,t155255_ok,t155256_ok,t155257_ok]
  decide +kernel
def t117759 : CertTree := (.advance 4 6 t155253)
theorem t117759_ok : checkTreeNode 11 72 11 [1,5,0,8,2,9,0,0,3,4] [] [] t117759 = true := by
  dsimp only [t117759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155253_ok]
  decide +kernel
def t117758 : CertTree := (.branch false t155249 [(5,t155250),(6,t155251),(7,t155252)])
theorem t117758_ok : checkTreeNode 11 72 11 [1,5,9,8,2,0,0,0,3,4] [] [] t117758 = true := by
  dsimp only [t117758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155249_ok,t155250_ok,t155251_ok,t155252_ok]
  decide +kernel
def t117757 : CertTree := (.branch false t155246 [(3,t155247),(5,t155248)])
theorem t117757_ok : checkTreeNode 11 72 11 [1,5,8,0,2,0,10,9,3,4] [] [] t117757 = true := by
  dsimp only [t117757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155246_ok,t155247_ok,t155248_ok]
  decide +kernel
def t117756 : CertTree := (.conflictDup 4 6 7 9)
theorem t117756_ok : checkTreeNode 11 72 11 [1,5,8,0,2,10,0,9,3,4] [] [] t117756 = true := by
  decide +kernel
def t117755 : CertTree := (.conflictDup 3 5 7 9)
theorem t117755_ok : checkTreeNode 11 72 11 [1,5,8,10,2,0,0,9,3,4] [] [] t117755 = true := by
  decide +kernel
def t117754 : CertTree := (.dual 10000 [(3333,p 0x3cd18c5162106),(3334,p 0x1e318c),(3333,p 0x39ce)] [])
theorem t117754_ok : checkTreeNode 11 72 11 [1,5,8,0,2,0,0,9,3,4] [10] [] t117754 = true := by
  decide +kernel
def t117753 : CertTree := (.conflictDup 1 3 7 9)
theorem t117753_ok : checkTreeNode 11 72 11 [1,5,8,0,2,0,9,10,3,4] [] [] t117753 = true := by
  decide +kernel
def t117752 : CertTree := (.branch false t155243 [(3,t155244),(7,t155245)])
theorem t117752_ok : checkTreeNode 11 72 11 [1,5,8,0,2,10,9,0,3,4] [] [] t117752 = true := by
  dsimp only [t117752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155243_ok,t155244_ok,t155245_ok]
  decide +kernel
def t117751 : CertTree := (.branch false t155240 [(5,t155241),(7,t155242)])
theorem t117751_ok : checkTreeNode 11 72 11 [1,5,8,10,2,0,9,0,3,4] [] [] t117751 = true := by
  dsimp only [t117751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155240_ok,t155241_ok,t155242_ok]
  decide +kernel
def t117750 : CertTree := (.dual 5 [(1,p 0x14840f18c5162106),(1,p 0x4a103463142908)] [])
theorem t117750_ok : checkTreeNode 11 72 11 [1,5,8,0,2,0,9,0,3,4] [10] [] t117750 = true := by
  decide +kernel
def t117749 : CertTree := (.conflictDup 1 3 7 9)
theorem t117749_ok : checkTreeNode 11 72 11 [1,5,8,0,2,9,0,10,3,4] [] [] t117749 = true := by
  decide +kernel
def t117748 : CertTree := (.advance 4 6 t155239)
theorem t117748_ok : checkTreeNode 11 72 11 [1,5,8,0,2,9,10,0,3,4] [] [] t117748 = true := by
  dsimp only [t117748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155239_ok]
  decide +kernel
def t117747 : CertTree := (.dual 4 [(1,p 0x2639ce),(2,p 0x2239ce),(1,p 0x39ce)] [])
theorem t117747_ok : checkTreeNode 11 72 11 [1,5,8,10,2,9,0,0,3,4] [] [] t117747 = true := by
  decide +kernel
def t117746 : CertTree := (.dual 4 [(1,p 0x2678e73073942908),(1,p 0x4c739c2908)] [])
theorem t117746_ok : checkTreeNode 11 72 11 [1,5,8,0,2,9,0,0,3,4] [10] [] t117746 = true := by
  decide +kernel
def t117745 : CertTree := (.conflictDup 2 4 7 10)
theorem t117745_ok : checkTreeNode 11 72 11 [1,5,8,9,2,0,0,10,3,4] [] [] t117745 = true := by
  decide +kernel
def t117744 : CertTree := (.advance 3 5 t155238)
theorem t117744_ok : checkTreeNode 11 72 11 [1,5,8,9,2,0,10,0,3,4] [] [] t117744 = true := by
  dsimp only [t117744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155238_ok]
  decide +kernel
def t117743 : CertTree := (.dual 10001 [(1667,p 0xaa239cc),(3333,p 0x2239ce)] [])
theorem t117743_ok : checkTreeNode 11 72 11 [1,5,8,9,2,10,0,0,3,4] [] [] t117743 = true := by
  decide +kernel
def t117742 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t117742_ok : checkTreeNode 11 72 11 [1,5,8,9,2,0,0,0,3,4] [10] [] t117742 = true := by
  decide +kernel
def t79333 : CertTree := (.advance 4 6 t117816)
theorem t79333_ok : checkTreeNode 11 72 10 [1,0,5,0,2,8,0,6,3,4] [] [] t79333 = true := by
  dsimp only [t79333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117816_ok]
  decide +kernel
def t79332 : CertTree := (.conflictDup 4 7 7 10)
theorem t79332_ok : checkTreeNode 11 72 10 [1,0,5,0,2,8,6,9,3,4] [] [] t79332 = true := by
  decide +kernel
def t79331 : CertTree := (.conflictDup 2 4 5 7)
theorem t79331_ok : checkTreeNode 11 72 10 [1,0,5,9,2,8,6,0,3,4] [] [] t79331 = true := by
  decide +kernel
def t79330 : CertTree := (.conflictDup 1 3 5 7)
theorem t79330_ok : checkTreeNode 11 72 10 [1,9,5,0,2,8,6,0,3,4] [] [] t79330 = true := by
  decide +kernel
def t79329 : CertTree := (.dual 4 [(1,p 0xa90838b14830e1882)] [])
theorem t79329_ok : checkTreeNode 11 72 10 [1,0,5,0,2,8,6,0,3,4] [9] [] t79329 = true := by
  decide +kernel
def t79328 : CertTree := (.conflictDup 2 5 6 8)
theorem t79328_ok : checkTreeNode 11 72 10 [1,0,5,8,2,0,6,9,3,4] [] [] t79328 = true := by
  decide +kernel
def t79327 : CertTree := (.conflictDup 2 5 5 7)
theorem t79327_ok : checkTreeNode 11 72 10 [1,0,5,8,2,9,6,0,3,4] [] [] t79327 = true := by
  decide +kernel
def t79326 : CertTree := (.conflictDup 0 2 3 5)
theorem t79326_ok : checkTreeNode 11 72 10 [1,9,5,8,2,0,6,0,3,4] [] [] t79326 = true := by
  decide +kernel
def t79325 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t79325_ok : checkTreeNode 11 72 10 [1,0,5,8,2,0,6,0,3,4] [9] [] t79325 = true := by
  decide +kernel
def t79324 : CertTree := (.branch false t117812 [(3,t117813),(5,t117814),(7,t117815)])
theorem t79324_ok : checkTreeNode 11 72 10 [1,8,5,0,2,0,6,0,3,4] [] [] t79324 = true := by
  dsimp only [t79324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117812_ok,t117813_ok,t117814_ok,t117815_ok]
  decide +kernel
def t79323 : CertTree := (.branch false t117808 [(1,t117809),(3,t117810),(6,t117811)])
theorem t79323_ok : checkTreeNode 11 72 10 [1,0,5,0,2,6,0,9,3,4] [] [] t79323 = true := by
  dsimp only [t79323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117808_ok,t117809_ok,t117810_ok,t117811_ok]
  decide +kernel
def t79322 : CertTree := (.branch false t117804 [(1,t117805),(3,t117806),(7,t117807)])
theorem t79322_ok : checkTreeNode 11 72 10 [1,0,5,0,2,6,9,0,3,4] [] [] t79322 = true := by
  dsimp only [t79322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117804_ok,t117805_ok,t117806_ok,t117807_ok]
  decide +kernel
def t79321 : CertTree := (.branch false t117800 [(1,t117801),(6,t117802),(7,t117803)])
theorem t79321_ok : checkTreeNode 11 72 10 [1,0,5,9,2,6,0,0,3,4] [] [] t79321 = true := by
  dsimp only [t79321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117800_ok,t117801_ok,t117802_ok,t117803_ok]
  decide +kernel
def t79320 : CertTree := (.advance 0 2 t117799)
theorem t79320_ok : checkTreeNode 11 72 10 [1,9,5,0,2,6,0,0,3,4] [] [] t79320 = true := by
  dsimp only [t79320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117799_ok]
  decide +kernel
def t79319 : CertTree := (.dual 10000 [(714,p 0x55528e614728f1c831a3082),(715,p 0x25080e1882)] [])
theorem t79319_ok : checkTreeNode 11 72 10 [1,0,5,0,2,6,0,0,3,4] [9] [] t79319 = true := by
  decide +kernel
def t79318 : CertTree := (.branch false t117795 [(1,t117796),(5,t117797),(6,t117798)])
theorem t79318_ok : checkTreeNode 11 72 10 [1,0,5,6,2,0,0,9,3,4] [] [] t79318 = true := by
  dsimp only [t79318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117795_ok,t117796_ok,t117797_ok,t117798_ok]
  decide +kernel
def t79317 : CertTree := (.branch false t117791 [(1,t117792),(5,t117793),(7,t117794)])
theorem t79317_ok : checkTreeNode 11 72 10 [1,0,5,6,2,0,9,0,3,4] [] [] t79317 = true := by
  dsimp only [t79317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117791_ok,t117792_ok,t117793_ok,t117794_ok]
  decide +kernel
def t79316 : CertTree := (.conflictDup 2 4 4 6)
theorem t79316_ok : checkTreeNode 11 72 10 [1,0,5,6,2,9,0,0,3,4] [] [] t79316 = true := by
  decide +kernel
def t79315 : CertTree := (.dual 5 [(1,p 0x2a79e318a),(1,p 0x2679a318a)] [])
theorem t79315_ok : checkTreeNode 11 72 10 [1,9,5,6,2,0,0,0,3,4] [] [] t79315 = true := by
  decide +kernel
def t79314 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t79314_ok : checkTreeNode 11 72 10 [1,0,5,6,2,0,0,0,3,4] [9] [] t79314 = true := by
  decide +kernel
def t79313 : CertTree := (.branch false t117787 [(2,t117788),(3,t117789),(5,t117790)])
theorem t79313_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,9,8,3,4] [] [] t79313 = true := by
  dsimp only [t79313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117787_ok,t117788_ok,t117789_ok,t117790_ok]
  decide +kernel
def t79312 : CertTree := (.conflictDup 4 6 7 9)
theorem t79312_ok : checkTreeNode 11 72 10 [1,5,0,0,2,9,0,8,3,4] [] [] t79312 = true := by
  decide +kernel
def t79311 : CertTree := (.conflictDup 3 5 7 9)
theorem t79311_ok : checkTreeNode 11 72 10 [1,5,0,9,2,0,0,8,3,4] [] [] t79311 = true := by
  decide +kernel
def t79310 : CertTree := (.conflictDup 0 3 7 10)
theorem t79310_ok : checkTreeNode 11 72 10 [1,5,9,0,2,0,0,8,3,4] [] [] t79310 = true := by
  decide +kernel
def t79309 : CertTree := (.dual 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x3cd18c51618c6)] [])
theorem t79309_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,0,8,3,4] [9] [] t79309 = true := by
  decide +kernel
def t79308 : CertTree := (.branch false t117783 [(2,t117784),(3,t117785),(5,t117786)])
theorem t79308_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,8,9,3,4] [] [] t79308 = true := by
  dsimp only [t79308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117783_ok,t117784_ok,t117785_ok,t117786_ok]
  decide +kernel
def t79307 : CertTree := (.branch false t117779 [(2,t117780),(3,t117781),(7,t117782)])
theorem t79307_ok : checkTreeNode 11 72 10 [1,5,0,0,2,9,8,0,3,4] [] [] t79307 = true := by
  dsimp only [t79307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117779_ok,t117780_ok,t117781_ok,t117782_ok]
  decide +kernel
def t79306 : CertTree := (.branch false t117775 [(2,t117776),(5,t117777),(7,t117778)])
theorem t79306_ok : checkTreeNode 11 72 10 [1,5,0,9,2,0,8,0,3,4] [] [] t79306 = true := by
  dsimp only [t79306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117775_ok,t117776_ok,t117777_ok,t117778_ok]
  decide +kernel
def t79305 : CertTree := (.branch false t117771 [(3,t117772),(5,t117773),(7,t117774)])
theorem t79305_ok : checkTreeNode 11 72 10 [1,5,9,0,2,0,8,0,3,4] [] [] t79305 = true := by
  dsimp only [t79305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117771_ok,t117772_ok,t117773_ok,t117774_ok]
  decide +kernel
def t79304 : CertTree := (.branch false t117766 [(2,t117767),(3,t117768),(5,t117769),(7,t117770)])
theorem t79304_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,8,0,3,4] [9] [] t79304 = true := by
  dsimp only [t79304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117766_ok,t117767_ok,t117768_ok,t117769_ok,t117770_ok]
  decide +kernel
def t79303 : CertTree := (.advance 4 6 t117765)
theorem t79303_ok : checkTreeNode 11 72 10 [1,5,0,0,2,8,0,9,3,4] [] [] t79303 = true := by
  dsimp only [t79303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117765_ok]
  decide +kernel
def t79302 : CertTree := (.advance 4 6 t117764)
theorem t79302_ok : checkTreeNode 11 72 10 [1,5,0,0,2,8,9,0,3,4] [] [] t79302 = true := by
  dsimp only [t79302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117764_ok]
  decide +kernel
def t79301 : CertTree := (.advance 4 6 t117763)
theorem t79301_ok : checkTreeNode 11 72 10 [1,5,0,9,2,8,0,0,3,4] [] [] t79301 = true := by
  dsimp only [t79301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117763_ok]
  decide +kernel
def t79300 : CertTree := (.advance 4 6 t117762)
theorem t79300_ok : checkTreeNode 11 72 10 [1,5,9,0,2,8,0,0,3,4] [] [] t79300 = true := by
  dsimp only [t79300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117762_ok]
  decide +kernel
def t79299 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t79299_ok : checkTreeNode 11 72 10 [1,5,0,0,2,8,0,0,3,4] [9] [] t79299 = true := by
  decide +kernel
def t79298 : CertTree := (.advance 3 5 t117761)
theorem t79298_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,0,9,3,4] [] [] t79298 = true := by
  dsimp only [t79298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117761_ok]
  decide +kernel
def t79297 : CertTree := (.advance 3 5 t117760)
theorem t79297_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,9,0,3,4] [] [] t79297 = true := by
  dsimp only [t79297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117760_ok]
  decide +kernel
def t79296 : CertTree := (.advance 3 5 t117759)
theorem t79296_ok : checkTreeNode 11 72 10 [1,5,0,8,2,9,0,0,3,4] [] [] t79296 = true := by
  dsimp only [t79296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117759_ok]
  decide +kernel
def t79295 : CertTree := (.advance 3 5 t117758)
theorem t79295_ok : checkTreeNode 11 72 10 [1,5,9,8,2,0,0,0,3,4] [] [] t79295 = true := by
  dsimp only [t79295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117758_ok]
  decide +kernel
def t79294 : CertTree := (.dual 10000 [(1111,p 0x5533c631431882c418820c2),(2222,p 0x133c631818c6),(3334,p 0x1e318c)] [])
theorem t79294_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,0,0,3,4] [9] [] t79294 = true := by
  decide +kernel
def t79293 : CertTree := (.branch false t117754 [(3,t117755),(5,t117756),(6,t117757)])
theorem t79293_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,0,9,3,4] [] [] t79293 = true := by
  dsimp only [t79293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117754_ok,t117755_ok,t117756_ok,t117757_ok]
  decide +kernel
def t79292 : CertTree := (.branch false t117750 [(3,t117751),(5,t117752),(7,t117753)])
theorem t79292_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,9,0,3,4] [] [] t79292 = true := by
  dsimp only [t79292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117750_ok,t117751_ok,t117752_ok,t117753_ok]
  decide +kernel
def t79291 : CertTree := (.branch false t117746 [(3,t117747),(6,t117748),(7,t117749)])
theorem t79291_ok : checkTreeNode 11 72 10 [1,5,8,0,2,9,0,0,3,4] [] [] t79291 = true := by
  dsimp only [t79291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117746_ok,t117747_ok,t117748_ok,t117749_ok]
  decide +kernel
def t79290 : CertTree := (.branch false t117742 [(5,t117743),(6,t117744),(7,t117745)])
theorem t79290_ok : checkTreeNode 11 72 10 [1,5,8,9,2,0,0,0,3,4] [] [] t79290 = true := by
  dsimp only [t79290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117742_ok,t117743_ok,t117744_ok,t117745_ok]
  decide +kernel
def t79289 : CertTree := (.dual 5 [(1,p 0x153cf18c5162106),(1,p 0x4cf3463142908)] [])
theorem t79289_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,0,0,3,4] [9] [] t79289 = true := by
  decide +kernel
def t45901 : CertTree := (.dual 10000 [(2500,p 0x78e628b14830e1882)] [])
theorem t45901_ok : checkTreeNode 11 72 9 [1,0,5,0,2,0,8,6,3,4] [] [] t45901 = true := by
  decide +kernel
def t45900 : CertTree := (.advance 7 9 t79333)
theorem t45900_ok : checkTreeNode 11 72 9 [1,0,5,0,2,8,0,6,3,4] [] [] t45900 = true := by
  dsimp only [t45900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79333_ok]
  decide +kernel
def t45899 : CertTree := (.conflictDup 2 4 7 10)
theorem t45899_ok : checkTreeNode 11 72 9 [1,0,5,8,2,0,0,6,3,4] [] [] t45899 = true := by
  decide +kernel
def t45898 : CertTree := (.conflictDup 1 3 7 10)
theorem t45898_ok : checkTreeNode 11 72 9 [1,8,5,0,2,0,0,6,3,4] [] [] t45898 = true := by
  decide +kernel
def t45897 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t45897_ok : checkTreeNode 11 72 9 [1,0,5,0,2,0,0,6,3,4] [8] [] t45897 = true := by
  decide +kernel
def t45896 : CertTree := (.dual 10000 [(2500,p 0x78e628b14830e1882)] [])
theorem t45896_ok : checkTreeNode 11 72 9 [1,0,5,0,2,0,6,8,3,4] [] [] t45896 = true := by
  decide +kernel
def t45895 : CertTree := (.branch false t79329 [(1,t79330),(3,t79331),(7,t79332)])
theorem t45895_ok : checkTreeNode 11 72 9 [1,0,5,0,2,8,6,0,3,4] [] [] t45895 = true := by
  dsimp only [t45895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79329_ok,t79330_ok,t79331_ok,t79332_ok]
  decide +kernel
def t45894 : CertTree := (.branch false t79325 [(1,t79326),(5,t79327),(7,t79328)])
theorem t45894_ok : checkTreeNode 11 72 9 [1,0,5,8,2,0,6,0,3,4] [] [] t45894 = true := by
  dsimp only [t45894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79325_ok,t79326_ok,t79327_ok,t79328_ok]
  decide +kernel
def t45893 : CertTree := (.advance 0 2 t79324)
theorem t45893_ok : checkTreeNode 11 72 9 [1,8,5,0,2,0,6,0,3,4] [] [] t45893 = true := by
  dsimp only [t45893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79324_ok]
  decide +kernel
def t45892 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x942078e628b14830e1882)] [])
theorem t45892_ok : checkTreeNode 11 72 9 [1,0,5,0,2,0,6,0,3,4] [8] [] t45892 = true := by
  decide +kernel
def t45891 : CertTree := (.branch false t79319 [(1,t79320),(3,t79321),(6,t79322),(7,t79323)])
theorem t45891_ok : checkTreeNode 11 72 9 [1,0,5,0,2,6,0,0,3,4] [] [] t45891 = true := by
  dsimp only [t45891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79319_ok,t79320_ok,t79321_ok,t79322_ok,t79323_ok]
  decide +kernel
def t45890 : CertTree := (.branch false t79314 [(1,t79315),(5,t79316),(6,t79317),(7,t79318)])
theorem t45890_ok : checkTreeNode 11 72 9 [1,0,5,6,2,0,0,0,3,4] [] [] t45890 = true := by
  dsimp only [t45890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79314_ok,t79315_ok,t79316_ok,t79317_ok,t79318_ok]
  decide +kernel
def t45889 : CertTree := (.branch false t79309 [(2,t79310),(3,t79311),(5,t79312),(6,t79313)])
theorem t45889_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,0,8,3,4] [] [] t45889 = true := by
  dsimp only [t45889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79309_ok,t79310_ok,t79311_ok,t79312_ok,t79313_ok]
  decide +kernel
def t45888 : CertTree := (.branch false t79304 [(2,t79305),(3,t79306),(5,t79307),(7,t79308)])
theorem t45888_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,8,0,3,4] [] [] t45888 = true := by
  dsimp only [t45888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79304_ok,t79305_ok,t79306_ok,t79307_ok,t79308_ok]
  decide +kernel
def t45887 : CertTree := (.branch false t79299 [(2,t79300),(3,t79301),(6,t79302),(7,t79303)])
theorem t45887_ok : checkTreeNode 11 72 9 [1,5,0,0,2,8,0,0,3,4] [] [] t45887 = true := by
  dsimp only [t45887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79299_ok,t79300_ok,t79301_ok,t79302_ok,t79303_ok]
  decide +kernel
def t45886 : CertTree := (.branch false t79294 [(2,t79295),(5,t79296),(6,t79297),(7,t79298)])
theorem t45886_ok : checkTreeNode 11 72 9 [1,5,0,8,2,0,0,0,3,4] [] [] t45886 = true := by
  dsimp only [t45886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79294_ok,t79295_ok,t79296_ok,t79297_ok,t79298_ok]
  decide +kernel
def t45885 : CertTree := (.branch false t79289 [(3,t79290),(5,t79291),(6,t79292),(7,t79293)])
theorem t45885_ok : checkTreeNode 11 72 9 [1,5,8,0,2,0,0,0,3,4] [] [] t45885 = true := by
  dsimp only [t45885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79289_ok,t79290_ok,t79291_ok,t79292_ok,t79293_ok]
  decide +kernel
def t45884 : CertTree := (.dual 10001 [(345,p 0xaaa78e628d2c518828c2),(1379,p 0xa9e78c628b1c318818c2),(345,p 0x99e68c628b1c318818c2),(1379,p 0x133cd18c51618c6),(345,p 0x113cd18c51618c6)] [])
theorem t45884_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,0,0,3,4] [8] [] t45884 = true := by
  decide +kernel
def t22756 : CertTree := (.branch false t45897 [(1,t45898),(3,t45899),(5,t45900),(6,t45901)])
theorem t22756_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,0,6,3,4] [] [] t22756 = true := by
  dsimp only [t22756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45897_ok,t45898_ok,t45899_ok,t45900_ok,t45901_ok]
  decide +kernel
def t22755 : CertTree := (.branch false t45892 [(1,t45893),(3,t45894),(5,t45895),(7,t45896)])
theorem t22755_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,6,0,3,4] [] [] t22755 = true := by
  dsimp only [t22755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45892_ok,t45893_ok,t45894_ok,t45895_ok,t45896_ok]
  decide +kernel
def t22754 : CertTree := (.advance 4 6 t45891)
theorem t22754_ok : checkTreeNode 11 72 8 [1,0,5,0,2,6,0,0,3,4] [] [] t22754 = true := by
  dsimp only [t22754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45891_ok]
  decide +kernel
def t22753 : CertTree := (.advance 3 5 t45890)
theorem t22753_ok : checkTreeNode 11 72 8 [1,0,5,6,2,0,0,0,3,4] [] [] t22753 = true := by
  dsimp only [t22753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45890_ok]
  decide +kernel
def t22752 : CertTree := (.branch false t45884 [(2,t45885),(3,t45886),(5,t45887),(6,t45888),(7,t45889)])
theorem t22752_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,0,0,3,4] [] [] t22752 = true := by
  dsimp only [t22752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45884_ok,t45885_ok,t45886_ok,t45887_ok,t45888_ok,t45889_ok]
  decide +kernel
def t8759 : CertTree := (.advance 8 10 t22756)
theorem t8759_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,0,6,3,4] [] [] t8759 = true := by
  dsimp only [t8759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22756_ok]
  decide +kernel
def t8758 : CertTree := (.advance 8 10 t22755)
theorem t8758_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,6,0,3,4] [] [] t8758 = true := by
  dsimp only [t8758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22755_ok]
  decide +kernel
def t8757 : CertTree := (.advance 8 10 t22754)
theorem t8757_ok : checkTreeNode 11 72 7 [1,0,5,0,2,6,0,0,3,4] [] [] t8757 = true := by
  dsimp only [t8757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22754_ok]
  decide +kernel
def t8756 : CertTree := (.advance 8 10 t22753)
theorem t8756_ok : checkTreeNode 11 72 7 [1,0,5,6,2,0,0,0,3,4] [] [] t8756 = true := by
  dsimp only [t8756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22753_ok]
  decide +kernel
def t8755 : CertTree := (.conflictDup 0 2 8 10)
theorem t8755_ok : checkTreeNode 11 72 7 [1,6,5,0,2,0,0,0,3,4] [] [] t8755 = true := by
  decide +kernel
def t8754 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t8754_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,0,0,3,4] [6] [] t8754 = true := by
  decide +kernel
def t8753 : CertTree := (.advance 8 10 t22752)
theorem t8753_ok : checkTreeNode 11 72 7 [1,5,0,0,2,0,0,0,3,4] [] [] t8753 = true := by
  dsimp only [t8753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22752_ok]
  decide +kernel
def t2638 : CertTree := (.conflictDup 4 6 8 10)
theorem t2638_ok : checkTreeNode 11 72 6 [1,0,0,0,2,5,0,0,3,4] [] [] t2638 = true := by
  decide +kernel
def t2637 : CertTree := (.conflictDup 3 5 8 10)
theorem t2637_ok : checkTreeNode 11 72 6 [1,0,0,5,2,0,0,0,3,4] [] [] t2637 = true := by
  decide +kernel
def t2636 : CertTree := (.branch false t8754 [(1,t8755),(3,t8756),(5,t8757),(6,t8758),(7,t8759)])
theorem t2636_ok : checkTreeNode 11 72 6 [1,0,5,0,2,0,0,0,3,4] [] [] t2636 = true := by
  dsimp only [t2636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8754_ok,t8755_ok,t8756_ok,t8757_ok,t8758_ok,t8759_ok]
  decide +kernel
def t2635 : CertTree := (.advance 0 2 t8753)
theorem t2635_ok : checkTreeNode 11 72 6 [1,5,0,0,2,0,0,0,3,4] [] [] t2635 = true := by
  dsimp only [t2635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8753_ok]
  decide +kernel
end Pure11L72
