import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228852 : CertTree := (.conflictDup 0 4 5 10)
theorem t228852_ok : checkTreeNode 11 72 17 [1,13,10,7,8,4,16,2,3,6] [] [] t228852 = true := by
  decide +kernel
def t228851 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228851_ok : checkTreeNode 11 72 17 [1,13,10,7,8,4,0,2,3,6] [16] [] t228851 = true := by
  decide +kernel
def t228850 : CertTree := (.conflictDup 1 4 6 10)
theorem t228850_ok : checkTreeNode 11 72 17 [1,12,7,8,10,4,16,2,3,6] [] [] t228850 = true := by
  decide +kernel
def t228849 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228849_ok : checkTreeNode 11 72 17 [1,12,7,8,10,4,0,2,3,6] [16] [] t228849 = true := by
  decide +kernel
def t226451 : CertTree := (.branch false t228851 [(6,t228852)])
theorem t226451_ok : checkTreeNode 11 72 16 [1,13,10,7,8,4,0,2,3,6] [] [] t226451 = true := by
  dsimp only [t226451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228851_ok,t228852_ok]
  decide +kernel
def t226450 : CertTree := (.conflictDup 1 3 6 9)
theorem t226450_ok : checkTreeNode 11 72 16 [1,13,7,10,8,4,15,2,3,6] [] [] t226450 = true := by
  decide +kernel
def t226449 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226449_ok : checkTreeNode 11 72 16 [1,13,7,10,8,4,0,2,3,6] [15] [] t226449 = true := by
  decide +kernel
def t226448 : CertTree := (.branch false t228849 [(6,t228850)])
theorem t226448_ok : checkTreeNode 11 72 16 [1,12,7,8,10,4,0,2,3,6] [] [] t226448 = true := by
  dsimp only [t226448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228849_ok,t228850_ok]
  decide +kernel
def t221674 : CertTree := (.advance 3 5 t226451)
theorem t221674_ok : checkTreeNode 11 72 15 [1,13,10,7,8,4,0,2,3,6] [] [] t221674 = true := by
  dsimp only [t221674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226451_ok]
  decide +kernel
def t221673 : CertTree := (.branch false t226449 [(6,t226450)])
theorem t221673_ok : checkTreeNode 11 72 15 [1,13,7,10,8,4,0,2,3,6] [] [] t221673 = true := by
  dsimp only [t221673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226449_ok,t226450_ok]
  decide +kernel
def t221672 : CertTree := (.advance 2 4 t226448)
theorem t221672_ok : checkTreeNode 11 72 15 [1,12,7,8,10,4,0,2,3,6] [] [] t221672 = true := by
  dsimp only [t221672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226448_ok]
  decide +kernel
def t210682 : CertTree := (.conflictDup 3 5 6 8)
theorem t210682_ok : checkTreeNode 11 72 14 [1,0,10,7,8,4,13,2,3,6] [] [] t210682 = true := by
  decide +kernel
def t210681 : CertTree := (.advance 0 2 t221674)
theorem t210681_ok : checkTreeNode 11 72 14 [1,13,10,7,8,4,0,2,3,6] [] [] t210681 = true := by
  dsimp only [t210681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221674_ok]
  decide +kernel
def t210680 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t210680_ok : checkTreeNode 11 72 14 [1,0,10,7,8,4,0,2,3,6] [13] [] t210680 = true := by
  decide +kernel
def t210679 : CertTree := (.conflictDup 3 5 6 9)
theorem t210679_ok : checkTreeNode 11 72 14 [1,0,7,10,8,4,13,2,3,6] [] [] t210679 = true := by
  decide +kernel
def t210678 : CertTree := (.advance 0 2 t221673)
theorem t210678_ok : checkTreeNode 11 72 14 [1,13,7,10,8,4,0,2,3,6] [] [] t210678 = true := by
  dsimp only [t210678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221673_ok]
  decide +kernel
def t210677 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t210677_ok : checkTreeNode 11 72 14 [1,0,7,10,8,4,0,2,3,6] [13] [] t210677 = true := by
  decide +kernel
def t210676 : CertTree := (.advance 4 6 t221672)
theorem t210676_ok : checkTreeNode 11 72 14 [1,12,7,8,10,4,0,2,3,6] [] [] t210676 = true := by
  dsimp only [t210676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221672_ok]
  decide +kernel
def t210675 : CertTree := (.conflictDup 4 6 6 8)
theorem t210675_ok : checkTreeNode 11 72 14 [1,8,0,6,11,4,13,2,3,7] [] [] t210675 = true := by
  decide +kernel
def t210674 : CertTree := (.conflictDup 1 3 3 6)
theorem t210674_ok : checkTreeNode 11 72 14 [1,8,13,6,11,4,0,2,3,7] [] [] t210674 = true := by
  decide +kernel
def t210673 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t210673_ok : checkTreeNode 11 72 14 [1,8,0,6,11,4,0,2,3,7] [13] [] t210673 = true := by
  decide +kernel
def t210672 : CertTree := (.conflictDup 1 4 6 10)
theorem t210672_ok : checkTreeNode 11 72 14 [1,8,11,6,0,4,13,2,3,7] [] [] t210672 = true := by
  decide +kernel
def t210671 : CertTree := (.conflictDup 2 4 4 6)
theorem t210671_ok : checkTreeNode 11 72 14 [1,8,11,6,13,4,0,2,3,7] [] [] t210671 = true := by
  decide +kernel
def t210670 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t210670_ok : checkTreeNode 11 72 14 [1,8,11,6,0,4,0,2,3,7] [13] [] t210670 = true := by
  decide +kernel
def t189342 : CertTree := (.branch false t210680 [(1,t210681),(6,t210682)])
theorem t189342_ok : checkTreeNode 11 72 13 [1,0,10,7,8,4,0,2,3,6] [] [] t189342 = true := by
  dsimp only [t189342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210680_ok,t210681_ok,t210682_ok]
  decide +kernel
def t189341 : CertTree := (.conflictDup 3 5 6 9)
theorem t189341_ok : checkTreeNode 11 72 13 [1,0,8,7,10,4,12,2,3,6] [] [] t189341 = true := by
  decide +kernel
def t189340 : CertTree := (.conflictDup 0 3 3 6)
theorem t189340_ok : checkTreeNode 11 72 13 [1,12,8,7,10,4,0,2,3,6] [] [] t189340 = true := by
  decide +kernel
def t189339 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189339_ok : checkTreeNode 11 72 13 [1,0,8,7,10,4,0,2,3,6] [12] [] t189339 = true := by
  decide +kernel
def t189338 : CertTree := (.branch false t210677 [(1,t210678),(6,t210679)])
theorem t189338_ok : checkTreeNode 11 72 13 [1,0,7,10,8,4,0,2,3,6] [] [] t189338 = true := by
  dsimp only [t189338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210677_ok,t210678_ok,t210679_ok]
  decide +kernel
def t189337 : CertTree := (.conflictDup 4 6 6 8)
theorem t189337_ok : checkTreeNode 11 72 13 [1,0,7,8,10,4,12,2,3,6] [] [] t189337 = true := by
  decide +kernel
def t189336 : CertTree := (.advance 0 2 t210676)
theorem t189336_ok : checkTreeNode 11 72 13 [1,12,7,8,10,4,0,2,3,6] [] [] t189336 = true := by
  dsimp only [t189336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210676_ok]
  decide +kernel
def t189335 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189335_ok : checkTreeNode 11 72 13 [1,0,7,8,10,4,0,2,3,6] [12] [] t189335 = true := by
  decide +kernel
def t189334 : CertTree := (.conflictDup 2 4 5 7)
theorem t189334_ok : checkTreeNode 11 72 13 [1,0,7,9,6,4,12,2,3,8] [] [] t189334 = true := by
  decide +kernel
def t189333 : CertTree := (.conflictDup 0 2 7 10)
theorem t189333_ok : checkTreeNode 11 72 13 [1,12,7,9,6,4,0,2,3,8] [] [] t189333 = true := by
  decide +kernel
def t189332 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189332_ok : checkTreeNode 11 72 13 [1,0,7,9,6,4,0,2,3,8] [12] [] t189332 = true := by
  decide +kernel
def t189331 : CertTree := (.branch false t210673 [(2,t210674),(6,t210675)])
theorem t189331_ok : checkTreeNode 11 72 13 [1,8,0,6,11,4,0,2,3,7] [] [] t189331 = true := by
  dsimp only [t189331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210673_ok,t210674_ok,t210675_ok]
  decide +kernel
def t189330 : CertTree := (.branch false t210670 [(4,t210671),(6,t210672)])
theorem t189330_ok : checkTreeNode 11 72 13 [1,8,11,6,0,4,0,2,3,7] [] [] t189330 = true := by
  dsimp only [t189330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210670_ok,t210671_ok,t210672_ok]
  decide +kernel
def t189329 : CertTree := (.conflictDup 4 6 6 8)
theorem t189329_ok : checkTreeNode 11 72 13 [1,6,0,9,10,4,12,2,3,8] [] [] t189329 = true := by
  decide +kernel
def t189328 : CertTree := (.conflictDup 0 3 3 5)
theorem t189328_ok : checkTreeNode 11 72 13 [1,6,12,9,10,4,0,2,3,8] [] [] t189328 = true := by
  decide +kernel
def t189327 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t189327_ok : checkTreeNode 11 72 13 [1,6,0,9,10,4,0,2,3,8] [12] [] t189327 = true := by
  decide +kernel
def t189326 : CertTree := (.conflictDup 1 4 6 10)
theorem t189326_ok : checkTreeNode 11 72 13 [1,6,10,9,0,4,12,2,3,8] [] [] t189326 = true := by
  decide +kernel
def t189325 : CertTree := (.conflictDup 1 3 4 6)
theorem t189325_ok : checkTreeNode 11 72 13 [1,6,10,9,12,4,0,2,3,8] [] [] t189325 = true := by
  decide +kernel
def t189324 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t189324_ok : checkTreeNode 11 72 13 [1,6,10,9,0,4,0,2,3,8] [12] [] t189324 = true := by
  decide +kernel
def t189323 : CertTree := (.conflictDup 1 4 6 10)
theorem t189323_ok : checkTreeNode 11 72 13 [1,6,9,10,0,4,12,2,3,8] [] [] t189323 = true := by
  decide +kernel
def t189322 : CertTree := (.conflictDup 0 3 4 6)
theorem t189322_ok : checkTreeNode 11 72 13 [1,6,9,10,12,4,0,2,3,8] [] [] t189322 = true := by
  decide +kernel
def t189321 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t189321_ok : checkTreeNode 11 72 13 [1,6,9,10,0,4,0,2,3,8] [12] [] t189321 = true := by
  decide +kernel
def t159153 : CertTree := (.advance 4 6 t189342)
theorem t159153_ok : checkTreeNode 11 72 12 [1,0,10,7,8,4,0,2,3,6] [] [] t159153 = true := by
  dsimp only [t159153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189342_ok]
  decide +kernel
def t159152 : CertTree := (.branch false t189339 [(1,t189340),(6,t189341)])
theorem t159152_ok : checkTreeNode 11 72 12 [1,0,8,7,10,4,0,2,3,6] [] [] t159152 = true := by
  dsimp only [t159152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189339_ok,t189340_ok,t189341_ok]
  decide +kernel
def t159151 : CertTree := (.advance 4 6 t189338)
theorem t159151_ok : checkTreeNode 11 72 12 [1,0,7,10,8,4,0,2,3,6] [] [] t159151 = true := by
  dsimp only [t159151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189338_ok]
  decide +kernel
def t159150 : CertTree := (.branch false t189335 [(1,t189336),(6,t189337)])
theorem t159150_ok : checkTreeNode 11 72 12 [1,0,7,8,10,4,0,2,3,6] [] [] t159150 = true := by
  dsimp only [t159150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189335_ok,t189336_ok,t189337_ok]
  decide +kernel
def t159149 : CertTree := (.branch false t189332 [(1,t189333),(6,t189334)])
theorem t159149_ok : checkTreeNode 11 72 12 [1,0,7,9,6,4,0,2,3,8] [] [] t159149 = true := by
  dsimp only [t159149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189332_ok,t189333_ok,t189334_ok]
  decide +kernel
def t159148 : CertTree := (.conflictDup 2 5 6 10)
theorem t159148_ok : checkTreeNode 11 72 12 [1,0,8,6,9,4,11,2,3,7] [] [] t159148 = true := by
  decide +kernel
def t159147 : CertTree := (.conflictDup 0 2 7 10)
theorem t159147_ok : checkTreeNode 11 72 12 [1,11,8,6,9,4,0,2,3,7] [] [] t159147 = true := by
  decide +kernel
def t159146 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t159146_ok : checkTreeNode 11 72 12 [1,0,8,6,9,4,0,2,3,7] [11] [] t159146 = true := by
  decide +kernel
def t159145 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159145_ok : checkTreeNode 11 72 12 [1,8,0,6,0,4,11,2,3,7] [] [] t159145 = true := by
  decide +kernel
def t159144 : CertTree := (.advance 7 10 t189331)
theorem t159144_ok : checkTreeNode 11 72 12 [1,8,0,6,11,4,0,2,3,7] [] [] t159144 = true := by
  dsimp only [t159144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189331_ok]
  decide +kernel
def t159143 : CertTree := (.advance 7 10 t189330)
theorem t159143_ok : checkTreeNode 11 72 12 [1,8,11,6,0,4,0,2,3,7] [] [] t159143 = true := by
  dsimp only [t159143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189330_ok]
  decide +kernel
def t159142 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t159142_ok : checkTreeNode 11 72 12 [1,8,0,6,0,4,0,2,3,7] [11] [] t159142 = true := by
  decide +kernel
def t159141 : CertTree := (.conflictDup 2 5 6 10)
theorem t159141_ok : checkTreeNode 11 72 12 [1,0,6,8,9,4,11,2,3,7] [] [] t159141 = true := by
  decide +kernel
def t159140 : CertTree := (.conflictDup 0 2 7 10)
theorem t159140_ok : checkTreeNode 11 72 12 [1,11,6,8,9,4,0,2,3,7] [] [] t159140 = true := by
  decide +kernel
def t159139 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t159139_ok : checkTreeNode 11 72 12 [1,0,6,8,9,4,0,2,3,7] [11] [] t159139 = true := by
  decide +kernel
def t159138 : CertTree := (.branch false t189327 [(2,t189328),(6,t189329)])
theorem t159138_ok : checkTreeNode 11 72 12 [1,6,0,9,10,4,0,2,3,8] [] [] t159138 = true := by
  dsimp only [t159138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189327_ok,t189328_ok,t189329_ok]
  decide +kernel
def t159137 : CertTree := (.branch false t189324 [(4,t189325),(6,t189326)])
theorem t159137_ok : checkTreeNode 11 72 12 [1,6,10,9,0,4,0,2,3,8] [] [] t159137 = true := by
  dsimp only [t159137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189324_ok,t189325_ok,t189326_ok]
  decide +kernel
def t159136 : CertTree := (.branch false t189321 [(4,t189322),(6,t189323)])
theorem t159136_ok : checkTreeNode 11 72 12 [1,6,9,10,0,4,0,2,3,8] [] [] t159136 = true := by
  dsimp only [t159136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189321_ok,t189322_ok,t189323_ok]
  decide +kernel
def t159135 : CertTree := (.conflictDup 6 8 8 10)
theorem t159135_ok : checkTreeNode 11 72 12 [1,6,0,9,8,4,11,2,3,10] [] [] t159135 = true := by
  decide +kernel
def t159134 : CertTree := (.conflictDup 1 3 3 5)
theorem t159134_ok : checkTreeNode 11 72 12 [1,6,11,9,8,4,0,2,3,10] [] [] t159134 = true := by
  decide +kernel
def t159133 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t159133_ok : checkTreeNode 11 72 12 [1,6,0,9,8,4,0,2,3,10] [11] [] t159133 = true := by
  decide +kernel
def t122717 : CertTree := (.conflictDup 3 5 6 9)
theorem t122717_ok : checkTreeNode 11 72 11 [1,0,0,7,8,4,10,2,3,6] [] [] t122717 = true := by
  decide +kernel
def t122716 : CertTree := (.advance 7 10 t159153)
theorem t122716_ok : checkTreeNode 11 72 11 [1,0,10,7,8,4,0,2,3,6] [] [] t122716 = true := by
  dsimp only [t122716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159153_ok]
  decide +kernel
def t122715 : CertTree := (.conflictDup 0 2 7 10)
theorem t122715_ok : checkTreeNode 11 72 11 [1,10,0,7,8,4,0,2,3,6] [] [] t122715 = true := by
  decide +kernel
def t122714 : CertTree := (.dual 30 [(1,p 0x1528e61072873906962882),(2,p 0xa9073073945922082),(2,p 0x3c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t122714_ok : checkTreeNode 11 72 11 [1,0,0,7,8,4,0,2,3,6] [10] [] t122714 = true := by
  decide +kernel
def t122713 : CertTree := (.conflictDup 2 4 6 9)
theorem t122713_ok : checkTreeNode 11 72 11 [1,0,8,7,0,4,10,2,3,6] [] [] t122713 = true := by
  decide +kernel
def t122712 : CertTree := (.advance 7 10 t159152)
theorem t122712_ok : checkTreeNode 11 72 11 [1,0,8,7,10,4,0,2,3,6] [] [] t122712 = true := by
  dsimp only [t122712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159152_ok]
  decide +kernel
def t122711 : CertTree := (.conflictDup 0 2 7 10)
theorem t122711_ok : checkTreeNode 11 72 11 [1,10,8,7,0,4,0,2,3,6] [] [] t122711 = true := by
  decide +kernel
def t122710 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t122710_ok : checkTreeNode 11 72 11 [1,0,8,7,0,4,0,2,3,6] [10] [] t122710 = true := by
  decide +kernel
def t122709 : CertTree := (.conflictDup 4 6 6 8)
theorem t122709_ok : checkTreeNode 11 72 11 [1,0,7,0,8,4,10,2,3,6] [] [] t122709 = true := by
  decide +kernel
def t122708 : CertTree := (.advance 7 10 t159151)
theorem t122708_ok : checkTreeNode 11 72 11 [1,0,7,10,8,4,0,2,3,6] [] [] t122708 = true := by
  dsimp only [t122708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159151_ok]
  decide +kernel
def t122707 : CertTree := (.conflictDup 0 2 7 10)
theorem t122707_ok : checkTreeNode 11 72 11 [1,10,7,0,8,4,0,2,3,6] [] [] t122707 = true := by
  decide +kernel
def t122706 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122706_ok : checkTreeNode 11 72 11 [1,0,7,0,8,4,0,2,3,6] [10] [] t122706 = true := by
  decide +kernel
def t122705 : CertTree := (.conflictDup 2 4 6 9)
theorem t122705_ok : checkTreeNode 11 72 11 [1,0,7,8,0,4,10,2,3,6] [] [] t122705 = true := by
  decide +kernel
def t122704 : CertTree := (.advance 7 10 t159150)
theorem t122704_ok : checkTreeNode 11 72 11 [1,0,7,8,10,4,0,2,3,6] [] [] t122704 = true := by
  dsimp only [t122704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159150_ok]
  decide +kernel
def t122703 : CertTree := (.conflictDup 0 2 7 10)
theorem t122703_ok : checkTreeNode 11 72 11 [1,10,7,8,0,4,0,2,3,6] [] [] t122703 = true := by
  decide +kernel
def t122702 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t122702_ok : checkTreeNode 11 72 11 [1,0,7,8,0,4,0,2,3,6] [10] [] t122702 = true := by
  decide +kernel
def t122701 : CertTree := (.advance 8 10 t159149)
theorem t122701_ok : checkTreeNode 11 72 11 [1,0,7,9,6,4,0,2,3,8] [] [] t122701 = true := by
  dsimp only [t122701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159149_ok]
  decide +kernel
def t122700 : CertTree := (.branch false t159146 [(1,t159147),(6,t159148)])
theorem t122700_ok : checkTreeNode 11 72 11 [1,0,8,6,9,4,0,2,3,7] [] [] t122700 = true := by
  dsimp only [t122700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159146_ok,t159147_ok,t159148_ok]
  decide +kernel
def t122699 : CertTree := (.branch false t159142 [(2,t159143),(4,t159144),(6,t159145)])
theorem t122699_ok : checkTreeNode 11 72 11 [1,8,0,6,0,4,0,2,3,7] [] [] t122699 = true := by
  dsimp only [t122699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159142_ok,t159143_ok,t159144_ok,t159145_ok]
  decide +kernel
def t122698 : CertTree := (.conflictDup 6 8 8 10)
theorem t122698_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,10,2,3,9] [] [] t122698 = true := by
  decide +kernel
def t122697 : CertTree := (.conflictDup 4 6 7 10)
theorem t122697_ok : checkTreeNode 11 72 11 [1,7,0,6,10,4,0,2,3,9] [] [] t122697 = true := by
  decide +kernel
def t122696 : CertTree := (.dual 6 [(1,p 0x1324e61a3148)] [])
theorem t122696_ok : checkTreeNode 11 72 11 [1,7,10,6,0,4,0,2,3,9] [] [] t122696 = true := by
  decide +kernel
def t122695 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122695_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,0,2,3,9] [10] [] t122695 = true := by
  decide +kernel
def t122694 : CertTree := (.branch false t159139 [(1,t159140),(6,t159141)])
theorem t122694_ok : checkTreeNode 11 72 11 [1,0,6,8,9,4,0,2,3,7] [] [] t122694 = true := by
  dsimp only [t122694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159139_ok,t159140_ok,t159141_ok]
  decide +kernel
def t122693 : CertTree := (.conflictDup 0 3 7 10)
theorem t122693_ok : checkTreeNode 11 72 11 [1,8,6,0,7,4,0,2,3,10] [] [] t122693 = true := by
  decide +kernel
def t122692 : CertTree := (.conflictDup 0 3 6 9)
theorem t122692_ok : checkTreeNode 11 72 11 [1,8,6,0,7,4,10,2,3,0] [] [] t122692 = true := by
  decide +kernel
def t122691 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t122691_ok : checkTreeNode 11 72 11 [1,8,6,10,7,4,0,2,3,0] [] [] t122691 = true := by
  decide +kernel
def t122690 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839478c41852082902),(2,p 0xa94a48a520a90730739468a41842082102),(2,p 0x54a52452903c73982908),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t122690_ok : checkTreeNode 11 72 11 [1,8,6,0,7,4,0,2,3,0] [10] [] t122690 = true := by
  decide +kernel
def t122689 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t122689_ok : checkTreeNode 11 72 11 [1,6,0,9,0,4,10,2,3,8] [] [] t122689 = true := by
  decide +kernel
def t122688 : CertTree := (.advance 8 10 t159138)
theorem t122688_ok : checkTreeNode 11 72 11 [1,6,0,9,10,4,0,2,3,8] [] [] t122688 = true := by
  dsimp only [t122688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159138_ok]
  decide +kernel
def t122687 : CertTree := (.advance 8 10 t159137)
theorem t122687_ok : checkTreeNode 11 72 11 [1,6,10,9,0,4,0,2,3,8] [] [] t122687 = true := by
  dsimp only [t122687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159137_ok]
  decide +kernel
def t122686 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122686_ok : checkTreeNode 11 72 11 [1,6,0,9,0,4,0,2,3,8] [10] [] t122686 = true := by
  decide +kernel
def t122685 : CertTree := (.conflictDup 1 3 6 9)
theorem t122685_ok : checkTreeNode 11 72 11 [1,6,9,0,0,4,10,2,3,8] [] [] t122685 = true := by
  decide +kernel
def t122684 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t122684_ok : checkTreeNode 11 72 11 [1,6,9,0,10,4,0,2,3,8] [] [] t122684 = true := by
  decide +kernel
def t122683 : CertTree := (.advance 8 10 t159136)
theorem t122683_ok : checkTreeNode 11 72 11 [1,6,9,10,0,4,0,2,3,8] [] [] t122683 = true := by
  dsimp only [t122683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159136_ok]
  decide +kernel
def t122682 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t122682_ok : checkTreeNode 11 72 11 [1,6,9,0,0,4,0,2,3,8] [10] [] t122682 = true := by
  decide +kernel
def t122681 : CertTree := (.branch false t159133 [(2,t159134),(6,t159135)])
theorem t122681_ok : checkTreeNode 11 72 11 [1,6,0,9,8,4,0,2,3,10] [] [] t122681 = true := by
  dsimp only [t122681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159133_ok,t159134_ok,t159135_ok]
  decide +kernel
def t122680 : CertTree := (.conflictDup 4 6 6 8)
theorem t122680_ok : checkTreeNode 11 72 11 [1,6,0,9,8,4,10,2,3,0] [] [] t122680 = true := by
  decide +kernel
def t122679 : CertTree := (.conflictDup 0 3 3 5)
theorem t122679_ok : checkTreeNode 11 72 11 [1,6,10,9,8,4,0,2,3,0] [] [] t122679 = true := by
  decide +kernel
def t122678 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t122678_ok : checkTreeNode 11 72 11 [1,6,0,9,8,4,0,2,3,0] [10] [] t122678 = true := by
  decide +kernel
def t122677 : CertTree := (.conflictDup 1 3 7 10)
theorem t122677_ok : checkTreeNode 11 72 11 [1,6,9,0,8,4,0,2,3,10] [] [] t122677 = true := by
  decide +kernel
def t122676 : CertTree := (.conflictDup 1 3 6 9)
theorem t122676_ok : checkTreeNode 11 72 11 [1,6,9,0,8,4,10,2,3,0] [] [] t122676 = true := by
  decide +kernel
def t122675 : CertTree := (.dual 7 [(1,p 0x54a52452904c939839ca)] [])
theorem t122675_ok : checkTreeNode 11 72 11 [1,6,9,10,8,4,0,2,3,0] [] [] t122675 = true := by
  decide +kernel
def t122674 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839478c41852082902),(2,p 0xa94a48a520a90730739468a41842082102),(2,p 0x54a52452903c73982908),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t122674_ok : checkTreeNode 11 72 11 [1,6,9,0,8,4,0,2,3,0] [10] [] t122674 = true := by
  decide +kernel
def t122673 : CertTree := (.conflictDup 6 8 8 10)
theorem t122673_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,10,2,3,9] [] [] t122673 = true := by
  decide +kernel
def t122672 : CertTree := (.conflictDup 4 6 7 10)
theorem t122672_ok : checkTreeNode 11 72 11 [1,6,0,8,10,4,0,2,3,9] [] [] t122672 = true := by
  decide +kernel
def t122671 : CertTree := (.dual 6 [(1,p 0x1324e61a3148)] [])
theorem t122671_ok : checkTreeNode 11 72 11 [1,6,10,8,0,4,0,2,3,9] [] [] t122671 = true := by
  decide +kernel
def t122670 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122670_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,0,2,3,9] [10] [] t122670 = true := by
  decide +kernel
def t122669 : CertTree := (.conflictDup 4 6 8 10)
theorem t122669_ok : checkTreeNode 11 72 11 [1,6,0,8,9,4,0,2,3,10] [] [] t122669 = true := by
  decide +kernel
def t122668 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t122668_ok : checkTreeNode 11 72 11 [1,6,0,8,9,4,10,2,3,0] [] [] t122668 = true := by
  decide +kernel
def t122667 : CertTree := (.conflictDup 0 3 3 5)
theorem t122667_ok : checkTreeNode 11 72 11 [1,6,10,8,9,4,0,2,3,0] [] [] t122667 = true := by
  decide +kernel
def t122666 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t122666_ok : checkTreeNode 11 72 11 [1,6,0,8,9,4,0,2,3,0] [10] [] t122666 = true := by
  decide +kernel
def t122665 : CertTree := (.conflictDup 4 6 8 10)
theorem t122665_ok : checkTreeNode 11 72 11 [1,6,8,0,9,4,0,2,3,10] [] [] t122665 = true := by
  decide +kernel
def t122664 : CertTree := (.conflictDup 0 3 6 9)
theorem t122664_ok : checkTreeNode 11 72 11 [1,6,8,0,9,4,10,2,3,0] [] [] t122664 = true := by
  decide +kernel
def t122663 : CertTree := (.dual 10001 [(833,p 0x2a529229482a49cc),(834,p 0x2a529229482641cc)] [])
theorem t122663_ok : checkTreeNode 11 72 11 [1,6,8,10,9,4,0,2,3,0] [] [] t122663 = true := by
  decide +kernel
def t122662 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839478c41852082902),(2,p 0xa94a48a520a90730739468a41842082102),(2,p 0x54a52452903c73982908),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t122662_ok : checkTreeNode 11 72 11 [1,6,8,0,9,4,0,2,3,0] [10] [] t122662 = true := by
  decide +kernel
def t84039 : CertTree := (.branch false t122714 [(1,t122715),(2,t122716),(6,t122717)])
theorem t84039_ok : checkTreeNode 11 72 10 [1,0,0,7,8,4,0,2,3,6] [] [] t84039 = true := by
  dsimp only [t84039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122714_ok,t122715_ok,t122716_ok,t122717_ok]
  decide +kernel
def t84038 : CertTree := (.branch false t122710 [(1,t122711),(4,t122712),(6,t122713)])
theorem t84038_ok : checkTreeNode 11 72 10 [1,0,8,7,0,4,0,2,3,6] [] [] t84038 = true := by
  dsimp only [t84038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122710_ok,t122711_ok,t122712_ok,t122713_ok]
  decide +kernel
def t84037 : CertTree := (.branch false t122706 [(1,t122707),(3,t122708),(6,t122709)])
theorem t84037_ok : checkTreeNode 11 72 10 [1,0,7,0,8,4,0,2,3,6] [] [] t84037 = true := by
  dsimp only [t84037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122706_ok,t122707_ok,t122708_ok,t122709_ok]
  decide +kernel
def t84036 : CertTree := (.branch false t122702 [(1,t122703),(4,t122704),(6,t122705)])
theorem t84036_ok : checkTreeNode 11 72 10 [1,0,7,8,0,4,0,2,3,6] [] [] t84036 = true := by
  dsimp only [t84036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122702_ok,t122703_ok,t122704_ok,t122705_ok]
  decide +kernel
def t84035 : CertTree := (.conflictDup 6 8 8 10)
theorem t84035_ok : checkTreeNode 11 72 10 [1,0,7,0,6,4,9,2,3,8] [] [] t84035 = true := by
  decide +kernel
def t84034 : CertTree := (.advance 4 6 t122701)
theorem t84034_ok : checkTreeNode 11 72 10 [1,0,7,9,6,4,0,2,3,8] [] [] t84034 = true := by
  dsimp only [t84034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122701_ok]
  decide +kernel
def t84033 : CertTree := (.conflictDup 0 2 4 6)
theorem t84033_ok : checkTreeNode 11 72 10 [1,9,7,0,6,4,0,2,3,8] [] [] t84033 = true := by
  decide +kernel
def t84032 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t84032_ok : checkTreeNode 11 72 10 [1,0,7,0,6,4,0,2,3,8] [9] [] t84032 = true := by
  decide +kernel
def t84031 : CertTree := (.conflictDup 2 4 6 9)
theorem t84031_ok : checkTreeNode 11 72 10 [1,0,8,6,0,4,9,2,3,7] [] [] t84031 = true := by
  decide +kernel
def t84030 : CertTree := (.advance 8 10 t122700)
theorem t84030_ok : checkTreeNode 11 72 10 [1,0,8,6,9,4,0,2,3,7] [] [] t84030 = true := by
  dsimp only [t84030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122700_ok]
  decide +kernel
def t84029 : CertTree := (.conflictDup 0 2 8 10)
theorem t84029_ok : checkTreeNode 11 72 10 [1,9,8,6,0,4,0,2,3,7] [] [] t84029 = true := by
  decide +kernel
def t84028 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t84028_ok : checkTreeNode 11 72 10 [1,0,8,6,0,4,0,2,3,7] [9] [] t84028 = true := by
  decide +kernel
def t84027 : CertTree := (.advance 8 10 t122699)
theorem t84027_ok : checkTreeNode 11 72 10 [1,8,0,6,0,4,0,2,3,7] [] [] t84027 = true := by
  dsimp only [t84027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122699_ok]
  decide +kernel
def t84026 : CertTree := (.branch false t122695 [(2,t122696),(4,t122697),(6,t122698)])
theorem t84026_ok : checkTreeNode 11 72 10 [1,7,0,6,0,4,0,2,3,9] [] [] t84026 = true := by
  dsimp only [t84026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122695_ok,t122696_ok,t122697_ok,t122698_ok]
  decide +kernel
def t84025 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t84025_ok : checkTreeNode 11 72 10 [1,7,0,6,0,4,9,2,3,0] [] [] t84025 = true := by
  decide +kernel
def t84024 : CertTree := (.dual 10004 [(385,p 0xa94a48a520a94730939449c834618830c2),(769,p 0x2a529229482649cc2c418820c2)] [])
theorem t84024_ok : checkTreeNode 11 72 10 [1,7,0,6,9,4,0,2,3,0] [] [] t84024 = true := by
  decide +kernel
def t84023 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t84023_ok : checkTreeNode 11 72 10 [1,7,9,6,0,4,0,2,3,0] [] [] t84023 = true := by
  decide +kernel
def t84022 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t84022_ok : checkTreeNode 11 72 10 [1,7,0,6,0,4,0,2,3,0] [9] [] t84022 = true := by
  decide +kernel
def t84021 : CertTree := (.conflictDup 2 4 6 9)
theorem t84021_ok : checkTreeNode 11 72 10 [1,0,6,8,0,4,9,2,3,7] [] [] t84021 = true := by
  decide +kernel
def t84020 : CertTree := (.advance 8 10 t122694)
theorem t84020_ok : checkTreeNode 11 72 10 [1,0,6,8,9,4,0,2,3,7] [] [] t84020 = true := by
  dsimp only [t84020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122694_ok]
  decide +kernel
def t84019 : CertTree := (.conflictDup 0 2 8 10)
theorem t84019_ok : checkTreeNode 11 72 10 [1,9,6,8,0,4,0,2,3,7] [] [] t84019 = true := by
  decide +kernel
def t84018 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t84018_ok : checkTreeNode 11 72 10 [1,0,6,8,0,4,0,2,3,7] [9] [] t84018 = true := by
  decide +kernel
def t84017 : CertTree := (.branch false t122690 [(3,t122691),(6,t122692),(9,t122693)])
theorem t84017_ok : checkTreeNode 11 72 10 [1,8,6,0,7,4,0,2,3,0] [] [] t84017 = true := by
  dsimp only [t84017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122690_ok,t122691_ok,t122692_ok,t122693_ok]
  decide +kernel
def t84016 : CertTree := (.conflictDup 6 8 8 10)
theorem t84016_ok : checkTreeNode 11 72 10 [1,6,0,0,0,4,9,2,3,8] [] [] t84016 = true := by
  decide +kernel
def t84015 : CertTree := (.conflictDup 4 6 7 10)
theorem t84015_ok : checkTreeNode 11 72 10 [1,6,0,0,9,4,0,2,3,8] [] [] t84015 = true := by
  decide +kernel
def t84014 : CertTree := (.branch false t122686 [(2,t122687),(4,t122688),(6,t122689)])
theorem t84014_ok : checkTreeNode 11 72 10 [1,6,0,9,0,4,0,2,3,8] [] [] t84014 = true := by
  dsimp only [t84014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122686_ok,t122687_ok,t122688_ok,t122689_ok]
  decide +kernel
def t84013 : CertTree := (.branch false t122682 [(3,t122683),(4,t122684),(6,t122685)])
theorem t84013_ok : checkTreeNode 11 72 10 [1,6,9,0,0,4,0,2,3,8] [] [] t84013 = true := by
  dsimp only [t84013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122682_ok,t122683_ok,t122684_ok,t122685_ok]
  decide +kernel
def t84012 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t84012_ok : checkTreeNode 11 72 10 [1,6,0,0,0,4,0,2,3,8] [9] [] t84012 = true := by
  decide +kernel
def t84011 : CertTree := (.conflictDup 4 6 8 10)
theorem t84011_ok : checkTreeNode 11 72 10 [1,6,0,0,8,4,0,2,3,9] [] [] t84011 = true := by
  decide +kernel
def t84010 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t84010_ok : checkTreeNode 11 72 10 [1,6,0,0,8,4,9,2,3,0] [] [] t84010 = true := by
  decide +kernel
def t84009 : CertTree := (.branch false t122678 [(2,t122679),(6,t122680),(9,t122681)])
theorem t84009_ok : checkTreeNode 11 72 10 [1,6,0,9,8,4,0,2,3,0] [] [] t84009 = true := by
  dsimp only [t84009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122678_ok,t122679_ok,t122680_ok,t122681_ok]
  decide +kernel
def t84008 : CertTree := (.branch false t122674 [(3,t122675),(6,t122676),(9,t122677)])
theorem t84008_ok : checkTreeNode 11 72 10 [1,6,9,0,8,4,0,2,3,0] [] [] t84008 = true := by
  dsimp only [t84008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122674_ok,t122675_ok,t122676_ok,t122677_ok]
  decide +kernel
def t84007 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t84007_ok : checkTreeNode 11 72 10 [1,6,0,0,8,4,0,2,3,0] [9] [] t84007 = true := by
  decide +kernel
def t84006 : CertTree := (.branch false t122670 [(2,t122671),(4,t122672),(6,t122673)])
theorem t84006_ok : checkTreeNode 11 72 10 [1,6,0,8,0,4,0,2,3,9] [] [] t84006 = true := by
  dsimp only [t84006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122670_ok,t122671_ok,t122672_ok,t122673_ok]
  decide +kernel
def t84005 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t84005_ok : checkTreeNode 11 72 10 [1,6,0,8,0,4,9,2,3,0] [] [] t84005 = true := by
  decide +kernel
def t84004 : CertTree := (.branch false t122666 [(2,t122667),(6,t122668),(9,t122669)])
theorem t84004_ok : checkTreeNode 11 72 10 [1,6,0,8,9,4,0,2,3,0] [] [] t84004 = true := by
  dsimp only [t84004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122666_ok,t122667_ok,t122668_ok,t122669_ok]
  decide +kernel
def t84003 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t84003_ok : checkTreeNode 11 72 10 [1,6,9,8,0,4,0,2,3,0] [] [] t84003 = true := by
  decide +kernel
def t84002 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t84002_ok : checkTreeNode 11 72 10 [1,6,0,8,0,4,0,2,3,0] [9] [] t84002 = true := by
  decide +kernel
def t84001 : CertTree := (.conflictDup 1 3 7 10)
theorem t84001_ok : checkTreeNode 11 72 10 [1,6,8,0,0,4,0,2,3,9] [] [] t84001 = true := by
  decide +kernel
def t84000 : CertTree := (.conflictDup 1 3 6 9)
theorem t84000_ok : checkTreeNode 11 72 10 [1,6,8,0,0,4,9,2,3,0] [] [] t84000 = true := by
  decide +kernel
def t83999 : CertTree := (.branch false t122662 [(3,t122663),(6,t122664),(9,t122665)])
theorem t83999_ok : checkTreeNode 11 72 10 [1,6,8,0,9,4,0,2,3,0] [] [] t83999 = true := by
  dsimp only [t83999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122662_ok,t122663_ok,t122664_ok,t122665_ok]
  decide +kernel
def t83998 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t83998_ok : checkTreeNode 11 72 10 [1,6,8,9,0,4,0,2,3,0] [] [] t83998 = true := by
  decide +kernel
def t83997 : CertTree := (.dual 30 [(1,p 0x15294914a41528e62278c41852082902),(2,p 0x15294914a41520e61e68a41842082102),(2,p 0x15294914a40f1ce61a2908),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t83997_ok : checkTreeNode 11 72 10 [1,6,8,0,0,4,0,2,3,0] [9] [] t83997 = true := by
  decide +kernel
def t50007 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t50007_ok : checkTreeNode 11 72 9 [1,0,0,7,0,4,8,2,3,6] [] [] t50007 = true := by
  decide +kernel
def t50006 : CertTree := (.advance 8 10 t84039)
theorem t50006_ok : checkTreeNode 11 72 9 [1,0,0,7,8,4,0,2,3,6] [] [] t50006 = true := by
  dsimp only [t50006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84039_ok]
  decide +kernel
def t50005 : CertTree := (.advance 8 10 t84038)
theorem t50005_ok : checkTreeNode 11 72 9 [1,0,8,7,0,4,0,2,3,6] [] [] t50005 = true := by
  dsimp only [t50005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84038_ok]
  decide +kernel
def t50004 : CertTree := (.conflictDup 0 2 8 10)
theorem t50004_ok : checkTreeNode 11 72 9 [1,8,0,7,0,4,0,2,3,6] [] [] t50004 = true := by
  decide +kernel
def t50003 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t50003_ok : checkTreeNode 11 72 9 [1,0,0,7,0,4,0,2,3,6] [8] [] t50003 = true := by
  decide +kernel
def t50002 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t50002_ok : checkTreeNode 11 72 9 [1,0,7,0,0,4,8,2,3,6] [] [] t50002 = true := by
  decide +kernel
def t50001 : CertTree := (.advance 8 10 t84037)
theorem t50001_ok : checkTreeNode 11 72 9 [1,0,7,0,8,4,0,2,3,6] [] [] t50001 = true := by
  dsimp only [t50001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84037_ok]
  decide +kernel
def t50000 : CertTree := (.advance 8 10 t84036)
theorem t50000_ok : checkTreeNode 11 72 9 [1,0,7,8,0,4,0,2,3,6] [] [] t50000 = true := by
  dsimp only [t50000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84036_ok]
  decide +kernel
def t49999 : CertTree := (.conflictDup 0 2 8 10)
theorem t49999_ok : checkTreeNode 11 72 9 [1,8,7,0,0,4,0,2,3,6] [] [] t49999 = true := by
  decide +kernel
def t49998 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t49998_ok : checkTreeNode 11 72 9 [1,0,7,0,0,4,0,2,3,6] [8] [] t49998 = true := by
  decide +kernel
def t49997 : CertTree := (.branch false t84032 [(1,t84033),(3,t84034),(6,t84035)])
theorem t49997_ok : checkTreeNode 11 72 9 [1,0,7,0,6,4,0,2,3,8] [] [] t49997 = true := by
  dsimp only [t49997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84032_ok,t84033_ok,t84034_ok,t84035_ok]
  decide +kernel
def t49996 : CertTree := (.conflictDup 4 6 6 8)
theorem t49996_ok : checkTreeNode 11 72 9 [1,0,7,0,6,4,8,2,3,0] [] [] t49996 = true := by
  decide +kernel
def t49995 : CertTree := (.dual 10003 [(1429,p 0x2a529229482649cc1ce5122082),(714,p 0x2a529229480a1082)] [])
theorem t49995_ok : checkTreeNode 11 72 9 [1,0,7,8,6,4,0,2,3,0] [] [] t49995 = true := by
  decide +kernel
def t49994 : CertTree := (.dual 8 [(1,p 0xa94a48a520992730839468c41842082102),(5,p 0x5294)] [])
theorem t49994_ok : checkTreeNode 11 72 9 [1,8,7,0,6,4,0,2,3,0] [] [] t49994 = true := by
  decide +kernel
def t49993 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t49993_ok : checkTreeNode 11 72 9 [1,0,7,0,6,4,0,2,3,0] [8] [] t49993 = true := by
  decide +kernel
def t49992 : CertTree := (.conflictDup 6 8 8 10)
theorem t49992_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,8,2,3,7] [] [] t49992 = true := by
  decide +kernel
def t49991 : CertTree := (.conflictDup 4 6 7 10)
theorem t49991_ok : checkTreeNode 11 72 9 [1,0,0,6,8,4,0,2,3,7] [] [] t49991 = true := by
  decide +kernel
def t49990 : CertTree := (.branch false t84028 [(1,t84029),(4,t84030),(6,t84031)])
theorem t49990_ok : checkTreeNode 11 72 9 [1,0,8,6,0,4,0,2,3,7] [] [] t49990 = true := by
  dsimp only [t49990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84028_ok,t84029_ok,t84030_ok,t84031_ok]
  decide +kernel
def t49989 : CertTree := (.advance 0 2 t84027)
theorem t49989_ok : checkTreeNode 11 72 9 [1,8,0,6,0,4,0,2,3,7] [] [] t49989 = true := by
  dsimp only [t49989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84027_ok]
  decide +kernel
def t49988 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t49988_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,0,2,3,7] [8] [] t49988 = true := by
  decide +kernel
def t49987 : CertTree := (.branch false t84022 [(2,t84023),(4,t84024),(6,t84025),(9,t84026)])
theorem t49987_ok : checkTreeNode 11 72 9 [1,7,0,6,0,4,0,2,3,0] [] [] t49987 = true := by
  dsimp only [t49987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84022_ok,t84023_ok,t84024_ok,t84025_ok,t84026_ok]
  decide +kernel
def t49986 : CertTree := (.conflictDup 6 8 8 10)
theorem t49986_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,8,2,3,7] [] [] t49986 = true := by
  decide +kernel
def t49985 : CertTree := (.conflictDup 4 6 7 10)
theorem t49985_ok : checkTreeNode 11 72 9 [1,0,6,0,8,4,0,2,3,7] [] [] t49985 = true := by
  decide +kernel
def t49984 : CertTree := (.branch false t84018 [(1,t84019),(4,t84020),(6,t84021)])
theorem t49984_ok : checkTreeNode 11 72 9 [1,0,6,8,0,4,0,2,3,7] [] [] t49984 = true := by
  dsimp only [t49984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84018_ok,t84019_ok,t84020_ok,t84021_ok]
  decide +kernel
def t49983 : CertTree := (.dual 5 [(1,p 0x4c83986962106),(2,p 0x162108)] [])
theorem t49983_ok : checkTreeNode 11 72 9 [1,8,6,0,0,4,0,2,3,7] [] [] t49983 = true := by
  decide +kernel
def t49982 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t49982_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,0,2,3,7] [8] [] t49982 = true := by
  decide +kernel
def t49981 : CertTree := (.conflictDup 4 6 8 10)
theorem t49981_ok : checkTreeNode 11 72 9 [1,0,6,0,7,4,0,2,3,8] [] [] t49981 = true := by
  decide +kernel
def t49980 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t49980_ok : checkTreeNode 11 72 9 [1,0,6,0,7,4,8,2,3,0] [] [] t49980 = true := by
  decide +kernel
def t49979 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e6122082),(834,p 0x15294914a41320e6122082)] [])
theorem t49979_ok : checkTreeNode 11 72 9 [1,0,6,8,7,4,0,2,3,0] [] [] t49979 = true := by
  decide +kernel
def t49978 : CertTree := (.advance 0 2 t84017)
theorem t49978_ok : checkTreeNode 11 72 9 [1,8,6,0,7,4,0,2,3,0] [] [] t49978 = true := by
  dsimp only [t49978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84017_ok]
  decide +kernel
def t49977 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t49977_ok : checkTreeNode 11 72 9 [1,0,6,0,7,4,0,2,3,0] [8] [] t49977 = true := by
  decide +kernel
def t49976 : CertTree := (.branch false t84012 [(2,t84013),(3,t84014),(4,t84015),(6,t84016)])
theorem t49976_ok : checkTreeNode 11 72 9 [1,6,0,0,0,4,0,2,3,8] [] [] t49976 = true := by
  dsimp only [t49976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84012_ok,t84013_ok,t84014_ok,t84015_ok,t84016_ok]
  decide +kernel
def t49975 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t49975_ok : checkTreeNode 11 72 9 [1,6,0,0,0,4,8,2,3,0] [] [] t49975 = true := by
  decide +kernel
def t49974 : CertTree := (.branch false t84007 [(2,t84008),(3,t84009),(6,t84010),(9,t84011)])
theorem t49974_ok : checkTreeNode 11 72 9 [1,6,0,0,8,4,0,2,3,0] [] [] t49974 = true := by
  dsimp only [t49974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84007_ok,t84008_ok,t84009_ok,t84010_ok,t84011_ok]
  decide +kernel
def t49973 : CertTree := (.branch false t84002 [(2,t84003),(4,t84004),(6,t84005),(9,t84006)])
theorem t49973_ok : checkTreeNode 11 72 9 [1,6,0,8,0,4,0,2,3,0] [] [] t49973 = true := by
  dsimp only [t49973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84002_ok,t84003_ok,t84004_ok,t84005_ok,t84006_ok]
  decide +kernel
def t49972 : CertTree := (.branch false t83997 [(3,t83998),(4,t83999),(6,t84000),(9,t84001)])
theorem t49972_ok : checkTreeNode 11 72 9 [1,6,8,0,0,4,0,2,3,0] [] [] t49972 = true := by
  dsimp only [t49972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83997_ok,t83998_ok,t83999_ok,t84000_ok,t84001_ok]
  decide +kernel
def t49971 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t49971_ok : checkTreeNode 11 72 9 [1,6,0,0,0,4,0,2,3,0] [8] [] t49971 = true := by
  decide +kernel
def t25570 : CertTree := (.conflictDup 6 8 8 10)
theorem t25570_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,7,2,3,6] [] [] t25570 = true := by
  decide +kernel
def t25569 : CertTree := (.conflictDup 4 6 7 10)
theorem t25569_ok : checkTreeNode 11 72 8 [1,0,0,0,7,4,0,2,3,6] [] [] t25569 = true := by
  decide +kernel
def t25568 : CertTree := (.branch false t50003 [(1,t50004),(2,t50005),(4,t50006),(6,t50007)])
theorem t25568_ok : checkTreeNode 11 72 8 [1,0,0,7,0,4,0,2,3,6] [] [] t25568 = true := by
  dsimp only [t25568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50003_ok,t50004_ok,t50005_ok,t50006_ok,t50007_ok]
  decide +kernel
def t25567 : CertTree := (.branch false t49998 [(1,t49999),(3,t50000),(4,t50001),(6,t50002)])
theorem t25567_ok : checkTreeNode 11 72 8 [1,0,7,0,0,4,0,2,3,6] [] [] t25567 = true := by
  dsimp only [t25567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49998_ok,t49999_ok,t50000_ok,t50001_ok,t50002_ok]
  decide +kernel
def t25566 : CertTree := (.dual 10002 [(1667,p 0x2649cc34d24318818c2),(3333,p 0x59218c6)] [])
theorem t25566_ok : checkTreeNode 11 72 8 [1,7,0,0,0,4,0,2,3,6] [] [] t25566 = true := by
  decide +kernel
def t25565 : CertTree := (.dual 30 [(1,p 0x54a39889e6962882),(2,p 0x54839879a5922082),(2,p 0x3c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t25565_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,0,2,3,6] [7] [] t25565 = true := by
  decide +kernel
def t25564 : CertTree := (.conflictDup 4 6 8 10)
theorem t25564_ok : checkTreeNode 11 72 8 [1,0,0,0,6,4,0,2,3,7] [] [] t25564 = true := by
  decide +kernel
def t25563 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e29461e6962882),(2,p 0x54a524529029471a5922082),(2,p 0x2a529229481638e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t25563_ok : checkTreeNode 11 72 8 [1,0,0,0,6,4,7,2,3,0] [] [] t25563 = true := by
  decide +kernel
def t25562 : CertTree := (.dual 20 [(1,p 0x15294914a41528e612728939069a3082),(3,p 0x15294914a40839c48a1082),(2,p 0xa94a48a52038a1082)] [])
theorem t25562_ok : checkTreeNode 11 72 8 [1,0,0,7,6,4,0,2,3,0] [] [] t25562 = true := by
  decide +kernel
def t25561 : CertTree := (.branch false t49993 [(1,t49994),(3,t49995),(6,t49996),(9,t49997)])
theorem t25561_ok : checkTreeNode 11 72 8 [1,0,7,0,6,4,0,2,3,0] [] [] t25561 = true := by
  dsimp only [t25561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49993_ok,t49994_ok,t49995_ok,t49996_ok,t49997_ok]
  decide +kernel
def t25560 : CertTree := (.dual 5000 [(294,p 0x15294914a41524e612728d34418820c2),(294,p 0x15294914a41324e60e728d24318818c2),(1471,p 0x1529491218c6)] [])
theorem t25560_ok : checkTreeNode 11 72 8 [1,7,0,0,6,4,0,2,3,0] [] [] t25560 = true := by
  decide +kernel
def t25559 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc20e51e6962882),(2,p 0x2a529229482a41cc1ce51a5922082),(2,p 0x15294914a40f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t25559_ok : checkTreeNode 11 72 8 [1,0,0,0,6,4,0,2,3,0] [7] [] t25559 = true := by
  decide +kernel
def t25558 : CertTree := (.branch false t49988 [(1,t49989),(2,t49990),(4,t49991),(6,t49992)])
theorem t25558_ok : checkTreeNode 11 72 8 [1,0,0,6,0,4,0,2,3,7] [] [] t25558 = true := by
  dsimp only [t25558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49988_ok,t49989_ok,t49990_ok,t49991_ok,t49992_ok]
  decide +kernel
def t25557 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t25557_ok : checkTreeNode 11 72 8 [1,0,0,6,0,4,7,2,3,0] [] [] t25557 = true := by
  decide +kernel
def t25556 : CertTree := (.dual 20 [(1,p 0x15294914a41528e612728939069a3082),(3,p 0x15294914a40839c48a1082),(2,p 0xa94a48a52038a1082)] [])
theorem t25556_ok : checkTreeNode 11 72 8 [1,0,0,6,7,4,0,2,3,0] [] [] t25556 = true := by
  decide +kernel
def t25555 : CertTree := (.dual 6 [(1,p 0x15294914a41324e61a314818a3122082)] [])
theorem t25555_ok : checkTreeNode 11 72 8 [1,0,7,6,0,4,0,2,3,0] [] [] t25555 = true := by
  decide +kernel
def t25554 : CertTree := (.advance 0 2 t49987)
theorem t25554_ok : checkTreeNode 11 72 8 [1,7,0,6,0,4,0,2,3,0] [] [] t25554 = true := by
  dsimp only [t25554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49987_ok]
  decide +kernel
def t25553 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t25553_ok : checkTreeNode 11 72 8 [1,0,0,6,0,4,0,2,3,0] [7] [] t25553 = true := by
  decide +kernel
def t25552 : CertTree := (.branch false t49982 [(1,t49983),(3,t49984),(4,t49985),(6,t49986)])
theorem t25552_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,0,2,3,7] [] [] t25552 = true := by
  dsimp only [t25552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49982_ok,t49983_ok,t49984_ok,t49985_ok,t49986_ok]
  decide +kernel
def t25551 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t25551_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,7,2,3,0] [] [] t25551 = true := by
  decide +kernel
def t25550 : CertTree := (.branch false t49977 [(1,t49978),(3,t49979),(6,t49980),(9,t49981)])
theorem t25550_ok : checkTreeNode 11 72 8 [1,0,6,0,7,4,0,2,3,0] [] [] t25550 = true := by
  dsimp only [t25550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49977_ok,t49978_ok,t49979_ok,t49980_ok,t49981_ok]
  decide +kernel
def t25549 : CertTree := (.dual 6 [(1,p 0x15294914a41324e61a314818a3122082)] [])
theorem t25549_ok : checkTreeNode 11 72 8 [1,0,6,7,0,4,0,2,3,0] [] [] t25549 = true := by
  decide +kernel
def t25548 : CertTree := (.dual 10002 [(556,p 0x15294914a41324e62268c41842082102),(1388,p 0x54a52452904473986922106),(1389,p 0x15294914a40739c6922106)] [])
theorem t25548_ok : checkTreeNode 11 72 8 [1,7,6,0,0,4,0,2,3,0] [] [] t25548 = true := by
  decide +kernel
def t25547 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t25547_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,0,2,3,0] [7] [] t25547 = true := by
  decide +kernel
def t25546 : CertTree := (.branch false t49971 [(2,t49972),(3,t49973),(4,t49974),(6,t49975),(9,t49976)])
theorem t25546_ok : checkTreeNode 11 72 8 [1,6,0,0,0,4,0,2,3,0] [] [] t25546 = true := by
  dsimp only [t25546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49971_ok,t49972_ok,t49973_ok,t49974_ok,t49975_ok,t49976_ok]
  decide +kernel
def t10365 : CertTree := (.branch false t25565 [(1,t25566),(2,t25567),(3,t25568),(4,t25569),(6,t25570)])
theorem t10365_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,0,2,3,6] [] [] t10365 = true := by
  dsimp only [t10365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25565_ok,t25566_ok,t25567_ok,t25568_ok,t25569_ok,t25570_ok]
  decide +kernel
def t10364 : CertTree := (.dual 30 [(1,p 0x2a5292294814a38a51889e6962882),(2,p 0x15294914a40a51c79a5922082),(2,p 0xa94a48a52069638e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t10364_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,6,2,3,0] [] [] t10364 = true := by
  decide +kernel
def t10363 : CertTree := (.branch false t25559 [(1,t25560),(2,t25561),(3,t25562),(6,t25563),(9,t25564)])
theorem t10363_ok : checkTreeNode 11 72 7 [1,0,0,0,6,4,0,2,3,0] [] [] t10363 = true := by
  dsimp only [t10363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25559_ok,t25560_ok,t25561_ok,t25562_ok,t25563_ok,t25564_ok]
  decide +kernel
def t10362 : CertTree := (.branch false t25553 [(1,t25554),(2,t25555),(4,t25556),(6,t25557),(9,t25558)])
theorem t10362_ok : checkTreeNode 11 72 7 [1,0,0,6,0,4,0,2,3,0] [] [] t10362 = true := by
  dsimp only [t10362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25553_ok,t25554_ok,t25555_ok,t25556_ok,t25557_ok,t25558_ok]
  decide +kernel
def t10361 : CertTree := (.branch false t25547 [(1,t25548),(3,t25549),(4,t25550),(6,t25551),(9,t25552)])
theorem t10361_ok : checkTreeNode 11 72 7 [1,0,6,0,0,4,0,2,3,0] [] [] t10361 = true := by
  dsimp only [t10361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25547_ok,t25548_ok,t25549_ok,t25550_ok,t25551_ok,t25552_ok]
  decide +kernel
def t10360 : CertTree := (.advance 0 2 t25546)
theorem t10360_ok : checkTreeNode 11 72 7 [1,6,0,0,0,4,0,2,3,0] [] [] t10360 = true := by
  dsimp only [t10360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25546_ok]
  decide +kernel
def t10359 : CertTree := (.dual 30 [(1,p 0x54a524529054a39889e6962882),(2,p 0x54a524529054839879a5922082),(2,p 0x54a52452903c739869638e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t10359_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,0,2,3,0] [6] [] t10359 = true := by
  decide +kernel
def t3259 : CertTree := (.branch false t10359 [(1,t10360),(2,t10361),(3,t10362),(4,t10363),(6,t10364),(9,t10365)])
theorem t3259_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,0,2,3,0] [] [] t3259 = true := by
  dsimp only [t3259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10359_ok,t10360_ok,t10361_ok,t10362_ok,t10363_ok,t10364_ok,t10365_ok]
  decide +kernel
def t723 : CertTree := (.dual 10001 [(833,p 0x54a524529029472279a5922082),(834,p 0x54a524529029472279658e1882),(833,p 0x2a529234b10840a1082),(1667,p 0x5294)] [])
theorem t723_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,4,2,3,0] [] [] t723 = true := by
  decide +kernel
def t722 : CertTree := (.advance 7 9 t3259)
theorem t722_ok : checkTreeNode 11 72 5 [1,0,0,0,0,4,0,2,3,0] [] [] t722 = true := by
  dsimp only [t722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3259_ok]
  decide +kernel
end Pure11L72
