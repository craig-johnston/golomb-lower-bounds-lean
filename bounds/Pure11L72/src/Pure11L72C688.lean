import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228836 : CertTree := (.conflictDup 2 5 6 10)
theorem t228836_ok : checkTreeNode 11 72 17 [1,3,6,16,8,7,11,2,12,5] [] [] t228836 = true := by
  decide +kernel
def t228835 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228835_ok : checkTreeNode 11 72 17 [1,3,6,0,8,7,11,2,12,5] [16] [] t228835 = true := by
  decide +kernel
def t226409 : CertTree := (.branch false t228835 [(3,t228836)])
theorem t226409_ok : checkTreeNode 11 72 16 [1,3,6,0,8,7,11,2,12,5] [] [] t226409 = true := by
  dsimp only [t226409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228835_ok,t228836_ok]
  decide +kernel
def t221592 : CertTree := (.advance 4 6 t226409)
theorem t221592_ok : checkTreeNode 11 72 15 [1,3,6,0,8,7,11,2,12,5] [] [] t221592 = true := by
  dsimp only [t221592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226409_ok]
  decide +kernel
def t210547 : CertTree := (.advance 7 9 t221592)
theorem t210547_ok : checkTreeNode 11 72 14 [1,3,6,0,8,7,11,2,12,5] [] [] t210547 = true := by
  dsimp only [t210547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221592_ok]
  decide +kernel
def t210536 : CertTree := (.conflictDup 5 8 8 10)
theorem t210536_ok : checkTreeNode 11 72 14 [1,3,8,0,5,10,7,2,13,6] [] [] t210536 = true := by
  decide +kernel
def t210535 : CertTree := (.conflictDup 1 4 4 8)
theorem t210535_ok : checkTreeNode 11 72 14 [1,3,8,13,5,10,7,2,0,6] [] [] t210535 = true := by
  decide +kernel
def t210534 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t210534_ok : checkTreeNode 11 72 14 [1,3,8,0,5,10,7,2,0,6] [13] [] t210534 = true := by
  decide +kernel
def t210533 : CertTree := (.conflictDup 3 6 6 10)
theorem t210533_ok : checkTreeNode 11 72 14 [1,3,0,7,5,13,9,2,8,6] [] [] t210533 = true := by
  decide +kernel
def t210532 : CertTree := (.conflictDup 1 3 7 10)
theorem t210532_ok : checkTreeNode 11 72 14 [1,3,13,7,5,0,9,2,8,6] [] [] t210532 = true := by
  decide +kernel
def t210531 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210531_ok : checkTreeNode 11 72 14 [1,3,0,7,5,0,9,2,8,6] [13] [] t210531 = true := by
  decide +kernel
def t210530 : CertTree := (.conflictDup 3 6 6 10)
theorem t210530_ok : checkTreeNode 11 72 14 [1,3,0,7,5,13,8,2,9,6] [] [] t210530 = true := by
  decide +kernel
def t210529 : CertTree := (.conflictDup 0 3 7 10)
theorem t210529_ok : checkTreeNode 11 72 14 [1,3,13,7,5,0,8,2,9,6] [] [] t210529 = true := by
  decide +kernel
def t210528 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210528_ok : checkTreeNode 11 72 14 [1,3,0,7,5,0,8,2,9,6] [13] [] t210528 = true := by
  decide +kernel
def t189062 : CertTree := (.dual 10000 [(1667,p 0x122106),(6666,p 0x2108)] [])
theorem t189062_ok : checkTreeNode 11 72 13 [1,3,6,0,8,7,12,2,11,5] [] [] t189062 = true := by
  decide +kernel
def t189061 : CertTree := (.conflictDup 2 4 7 10)
theorem t189061_ok : checkTreeNode 11 72 13 [1,3,6,12,8,7,0,2,11,5] [] [] t189061 = true := by
  decide +kernel
def t189060 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t189060_ok : checkTreeNode 11 72 13 [1,3,6,0,8,7,0,2,11,5] [12] [] t189060 = true := by
  decide +kernel
def t189059 : CertTree := (.advance 6 8 t210547)
theorem t189059_ok : checkTreeNode 11 72 13 [1,3,6,0,8,7,11,2,12,5] [] [] t189059 = true := by
  dsimp only [t189059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210547_ok]
  decide +kernel
def t189058 : CertTree := (.conflictDup 3 5 5 8)
theorem t189058_ok : checkTreeNode 11 72 13 [1,3,6,12,8,7,11,2,0,5] [] [] t189058 = true := by
  decide +kernel
def t189057 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t189057_ok : checkTreeNode 11 72 13 [1,3,6,0,8,7,11,2,0,5] [12] [] t189057 = true := by
  decide +kernel
def t189056 : CertTree := (.conflictDup 2 4 8 10)
theorem t189056_ok : checkTreeNode 11 72 13 [1,3,6,11,8,7,0,2,12,5] [] [] t189056 = true := by
  decide +kernel
def t189055 : CertTree := (.conflictDup 0 4 5 8)
theorem t189055_ok : checkTreeNode 11 72 13 [1,3,6,11,8,7,12,2,0,5] [] [] t189055 = true := by
  decide +kernel
def t189054 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t189054_ok : checkTreeNode 11 72 13 [1,3,6,11,8,7,0,2,0,5] [12] [] t189054 = true := by
  decide +kernel
def t189053 : CertTree := (.dual 10000 [(1667,p 0x122106),(6666,p 0x2108)] [])
theorem t189053_ok : checkTreeNode 11 72 13 [1,3,6,0,7,8,12,2,11,5] [] [] t189053 = true := by
  decide +kernel
def t189052 : CertTree := (.conflictDup 2 4 7 10)
theorem t189052_ok : checkTreeNode 11 72 13 [1,3,6,12,7,8,0,2,11,5] [] [] t189052 = true := by
  decide +kernel
def t189051 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t189051_ok : checkTreeNode 11 72 13 [1,3,6,0,7,8,0,2,11,5] [12] [] t189051 = true := by
  decide +kernel
def t189050 : CertTree := (.conflictDup 5 7 7 10)
theorem t189050_ok : checkTreeNode 11 72 13 [1,3,6,0,7,8,11,2,12,5] [] [] t189050 = true := by
  decide +kernel
def t189049 : CertTree := (.conflictDup 1 4 5 8)
theorem t189049_ok : checkTreeNode 11 72 13 [1,3,6,12,7,8,11,2,0,5] [] [] t189049 = true := by
  decide +kernel
def t189048 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t189048_ok : checkTreeNode 11 72 13 [1,3,6,0,7,8,11,2,0,5] [12] [] t189048 = true := by
  decide +kernel
def t189047 : CertTree := (.conflictDup 2 4 8 10)
theorem t189047_ok : checkTreeNode 11 72 13 [1,3,6,11,7,8,0,2,12,5] [] [] t189047 = true := by
  decide +kernel
def t189046 : CertTree := (.conflictDup 1 4 5 7)
theorem t189046_ok : checkTreeNode 11 72 13 [1,3,6,11,7,8,12,2,0,5] [] [] t189046 = true := by
  decide +kernel
def t189045 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t189045_ok : checkTreeNode 11 72 13 [1,3,6,11,7,8,0,2,0,5] [12] [] t189045 = true := by
  decide +kernel
def t189017 : CertTree := (.conflictDup 4 6 6 9)
theorem t189017_ok : checkTreeNode 11 72 13 [1,3,0,11,5,12,8,2,7,6] [] [] t189017 = true := by
  decide +kernel
def t189016 : CertTree := (.conflictDup 1 3 7 10)
theorem t189016_ok : checkTreeNode 11 72 13 [1,3,12,11,5,0,8,2,7,6] [] [] t189016 = true := by
  decide +kernel
def t189015 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189015_ok : checkTreeNode 11 72 13 [1,3,0,11,5,0,8,2,7,6] [12] [] t189015 = true := by
  decide +kernel
def t189014 : CertTree := (.branch false t210534 [(3,t210535),(8,t210536)])
theorem t189014_ok : checkTreeNode 11 72 13 [1,3,8,0,5,10,7,2,0,6] [] [] t189014 = true := by
  dsimp only [t189014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210534_ok,t210535_ok,t210536_ok]
  decide +kernel
def t189013 : CertTree := (.branch false t210531 [(2,t210532),(5,t210533)])
theorem t189013_ok : checkTreeNode 11 72 13 [1,3,0,7,5,0,9,2,8,6] [] [] t189013 = true := by
  dsimp only [t189013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210531_ok,t210532_ok,t210533_ok]
  decide +kernel
def t189012 : CertTree := (.branch false t210528 [(2,t210529),(5,t210530)])
theorem t189012_ok : checkTreeNode 11 72 13 [1,3,0,7,5,0,8,2,9,6] [] [] t189012 = true := by
  dsimp only [t189012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210528_ok,t210529_ok,t210530_ok]
  decide +kernel
def t189011 : CertTree := (.conflictDup 5 7 7 10)
theorem t189011_ok : checkTreeNode 11 72 13 [1,3,0,10,5,12,6,2,9,7] [] [] t189011 = true := by
  decide +kernel
def t189010 : CertTree := (.conflictDup 0 3 8 10)
theorem t189010_ok : checkTreeNode 11 72 13 [1,3,12,10,5,0,6,2,9,7] [] [] t189010 = true := by
  decide +kernel
def t189009 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189009_ok : checkTreeNode 11 72 13 [1,3,0,10,5,0,6,2,9,7] [12] [] t189009 = true := by
  decide +kernel
def t189008 : CertTree := (.conflictDup 5 7 7 10)
theorem t189008_ok : checkTreeNode 11 72 13 [1,3,10,0,5,12,6,2,9,7] [] [] t189008 = true := by
  decide +kernel
def t189007 : CertTree := (.conflictDup 3 5 6 9)
theorem t189007_ok : checkTreeNode 11 72 13 [1,3,10,12,5,0,6,2,9,7] [] [] t189007 = true := by
  decide +kernel
def t189006 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t189006_ok : checkTreeNode 11 72 13 [1,3,10,0,5,0,6,2,9,7] [12] [] t189006 = true := by
  decide +kernel
def t158786 : CertTree := (.branch false t189060 [(3,t189061),(6,t189062)])
theorem t158786_ok : checkTreeNode 11 72 12 [1,3,6,0,8,7,0,2,11,5] [] [] t158786 = true := by
  dsimp only [t158786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189060_ok,t189061_ok,t189062_ok]
  decide +kernel
def t158785 : CertTree := (.branch false t189057 [(3,t189058),(8,t189059)])
theorem t158785_ok : checkTreeNode 11 72 12 [1,3,6,0,8,7,11,2,0,5] [] [] t158785 = true := by
  dsimp only [t158785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189057_ok,t189058_ok,t189059_ok]
  decide +kernel
def t158784 : CertTree := (.branch false t189054 [(6,t189055),(8,t189056)])
theorem t158784_ok : checkTreeNode 11 72 12 [1,3,6,11,8,7,0,2,0,5] [] [] t158784 = true := by
  dsimp only [t158784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189054_ok,t189055_ok,t189056_ok]
  decide +kernel
def t158783 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t158783_ok : checkTreeNode 11 72 12 [1,3,6,0,8,7,0,2,0,5] [11] [] t158783 = true := by
  decide +kernel
def t158782 : CertTree := (.branch false t189051 [(3,t189052),(6,t189053)])
theorem t158782_ok : checkTreeNode 11 72 12 [1,3,6,0,7,8,0,2,11,5] [] [] t158782 = true := by
  dsimp only [t158782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189051_ok,t189052_ok,t189053_ok]
  decide +kernel
def t158781 : CertTree := (.branch false t189048 [(3,t189049),(8,t189050)])
theorem t158781_ok : checkTreeNode 11 72 12 [1,3,6,0,7,8,11,2,0,5] [] [] t158781 = true := by
  dsimp only [t158781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189048_ok,t189049_ok,t189050_ok]
  decide +kernel
def t158780 : CertTree := (.branch false t189045 [(6,t189046),(8,t189047)])
theorem t158780_ok : checkTreeNode 11 72 12 [1,3,6,11,7,8,0,2,0,5] [] [] t158780 = true := by
  dsimp only [t158780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189045_ok,t189046_ok,t189047_ok]
  decide +kernel
def t158779 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t158779_ok : checkTreeNode 11 72 12 [1,3,6,0,7,8,0,2,0,5] [11] [] t158779 = true := by
  decide +kernel
def t158732 : CertTree := (.dual 10000 [(769,p 0xb24318818c2),(2308,p 0xb1c318818c2)] [])
theorem t158732_ok : checkTreeNode 11 72 12 [1,3,0,0,5,11,8,2,7,6] [] [] t158732 = true := by
  decide +kernel
def t158731 : CertTree := (.branch false t189015 [(2,t189016),(5,t189017)])
theorem t158731_ok : checkTreeNode 11 72 12 [1,3,0,11,5,0,8,2,7,6] [] [] t158731 = true := by
  dsimp only [t158731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189015_ok,t189016_ok,t189017_ok]
  decide +kernel
def t158730 : CertTree := (.conflictDup 0 3 7 10)
theorem t158730_ok : checkTreeNode 11 72 12 [1,3,11,0,5,0,8,2,7,6] [] [] t158730 = true := by
  decide +kernel
def t158729 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t158729_ok : checkTreeNode 11 72 12 [1,3,0,0,5,0,8,2,7,6] [11] [] t158729 = true := by
  decide +kernel
def t158728 : CertTree := (.conflictDup 4 6 7 10)
theorem t158728_ok : checkTreeNode 11 72 12 [1,3,0,0,5,11,7,2,8,6] [] [] t158728 = true := by
  decide +kernel
def t158727 : CertTree := (.conflictDup 3 5 7 10)
theorem t158727_ok : checkTreeNode 11 72 12 [1,3,0,11,5,0,7,2,8,6] [] [] t158727 = true := by
  decide +kernel
def t158726 : CertTree := (.conflictDup 1 3 8 10)
theorem t158726_ok : checkTreeNode 11 72 12 [1,3,11,0,5,0,7,2,8,6] [] [] t158726 = true := by
  decide +kernel
def t158725 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t158725_ok : checkTreeNode 11 72 12 [1,3,0,0,5,0,7,2,8,6] [11] [] t158725 = true := by
  decide +kernel
def t158724 : CertTree := (.conflictDup 4 6 8 10)
theorem t158724_ok : checkTreeNode 11 72 12 [1,3,0,8,5,11,7,2,10,6] [] [] t158724 = true := by
  decide +kernel
def t158723 : CertTree := (.conflictDup 2 4 6 9)
theorem t158723_ok : checkTreeNode 11 72 12 [1,3,11,8,5,0,7,2,10,6] [] [] t158723 = true := by
  decide +kernel
def t158722 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158722_ok : checkTreeNode 11 72 12 [1,3,0,8,5,0,7,2,10,6] [11] [] t158722 = true := by
  decide +kernel
def t158721 : CertTree := (.conflictDup 5 7 8 10)
theorem t158721_ok : checkTreeNode 11 72 12 [1,3,0,8,5,10,7,2,11,6] [] [] t158721 = true := by
  decide +kernel
def t158720 : CertTree := (.conflictDup 2 4 5 8)
theorem t158720_ok : checkTreeNode 11 72 12 [1,3,11,8,5,10,7,2,0,6] [] [] t158720 = true := by
  decide +kernel
def t158719 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158719_ok : checkTreeNode 11 72 12 [1,3,0,8,5,10,7,2,0,6] [11] [] t158719 = true := by
  decide +kernel
def t158718 : CertTree := (.advance 0 3 t189014)
theorem t158718_ok : checkTreeNode 11 72 12 [1,3,8,0,5,10,7,2,0,6] [] [] t158718 = true := by
  dsimp only [t158718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189014_ok]
  decide +kernel
def t158717 : CertTree := (.advance 3 5 t189013)
theorem t158717_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,9,2,8,6] [] [] t158717 = true := by
  dsimp only [t158717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189013_ok]
  decide +kernel
def t158716 : CertTree := (.advance 3 5 t189012)
theorem t158716_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,8,2,9,6] [] [] t158716 = true := by
  dsimp only [t158716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189012_ok]
  decide +kernel
def t158715 : CertTree := (.conflictDup 3 6 6 10)
theorem t158715_ok : checkTreeNode 11 72 12 [1,3,0,9,5,11,10,2,6,7] [] [] t158715 = true := by
  decide +kernel
def t158714 : CertTree := (.conflictDup 0 3 7 10)
theorem t158714_ok : checkTreeNode 11 72 12 [1,3,11,9,5,0,10,2,6,7] [] [] t158714 = true := by
  decide +kernel
def t158713 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158713_ok : checkTreeNode 11 72 12 [1,3,0,9,5,0,10,2,6,7] [11] [] t158713 = true := by
  decide +kernel
def t158712 : CertTree := (.conflictDup 5 7 7 10)
theorem t158712_ok : checkTreeNode 11 72 12 [1,3,0,9,5,7,11,2,6,10] [] [] t158712 = true := by
  decide +kernel
def t158711 : CertTree := (.conflictDup 1 3 3 5)
theorem t158711_ok : checkTreeNode 11 72 12 [1,3,11,9,5,7,0,2,6,10] [] [] t158711 = true := by
  decide +kernel
def t158710 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t158710_ok : checkTreeNode 11 72 12 [1,3,0,9,5,7,0,2,6,10] [11] [] t158710 = true := by
  decide +kernel
def t158709 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t158709_ok : checkTreeNode 11 72 12 [1,3,0,7,5,9,11,2,6,10] [] [] t158709 = true := by
  decide +kernel
def t158708 : CertTree := (.conflictDup 2 4 7 10)
theorem t158708_ok : checkTreeNode 11 72 12 [1,3,11,7,5,9,0,2,6,10] [] [] t158708 = true := by
  decide +kernel
def t158707 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t158707_ok : checkTreeNode 11 72 12 [1,3,0,7,5,9,0,2,6,10] [11] [] t158707 = true := by
  decide +kernel
def t158706 : CertTree := (.branch false t189009 [(2,t189010),(5,t189011)])
theorem t158706_ok : checkTreeNode 11 72 12 [1,3,0,10,5,0,6,2,9,7] [] [] t158706 = true := by
  dsimp only [t158706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189009_ok,t189010_ok,t189011_ok]
  decide +kernel
def t158705 : CertTree := (.branch false t189006 [(3,t189007),(5,t189008)])
theorem t158705_ok : checkTreeNode 11 72 12 [1,3,10,0,5,0,6,2,9,7] [] [] t158705 = true := by
  dsimp only [t158705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189006_ok,t189007_ok,t189008_ok]
  decide +kernel
def t158704 : CertTree := (.conflictDup 5 7 8 10)
theorem t158704_ok : checkTreeNode 11 72 12 [1,3,0,9,5,11,6,2,10,7] [] [] t158704 = true := by
  decide +kernel
def t158703 : CertTree := (.conflictDup 2 5 6 10)
theorem t158703_ok : checkTreeNode 11 72 12 [1,3,11,9,5,0,6,2,10,7] [] [] t158703 = true := by
  decide +kernel
def t158702 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158702_ok : checkTreeNode 11 72 12 [1,3,0,9,5,0,6,2,10,7] [11] [] t158702 = true := by
  decide +kernel
def t122019 : CertTree := (.branch false t158783 [(3,t158784),(6,t158785),(8,t158786)])
theorem t122019_ok : checkTreeNode 11 72 11 [1,3,6,0,8,7,0,2,0,5] [] [] t122019 = true := by
  dsimp only [t122019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158783_ok,t158784_ok,t158785_ok,t158786_ok]
  decide +kernel
def t122018 : CertTree := (.branch false t158779 [(3,t158780),(6,t158781),(8,t158782)])
theorem t122018_ok : checkTreeNode 11 72 11 [1,3,6,0,7,8,0,2,0,5] [] [] t122018 = true := by
  dsimp only [t122018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158779_ok,t158780_ok,t158781_ok,t158782_ok]
  decide +kernel
def t121885 : CertTree := (.branch false t158729 [(2,t158730),(3,t158731),(5,t158732)])
theorem t121885_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,8,2,7,6] [] [] t121885 = true := by
  dsimp only [t121885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158729_ok,t158730_ok,t158731_ok,t158732_ok]
  decide +kernel
def t121884 : CertTree := (.branch false t158725 [(2,t158726),(3,t158727),(5,t158728)])
theorem t121884_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,7,2,8,6] [] [] t121884 = true := by
  dsimp only [t121884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158725_ok,t158726_ok,t158727_ok,t158728_ok]
  decide +kernel
def t121883 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t121883_ok : checkTreeNode 11 72 11 [1,3,0,0,5,8,7,2,10,6] [] [] t121883 = true := by
  decide +kernel
def t121882 : CertTree := (.conflictDup 3 5 5 7)
theorem t121882_ok : checkTreeNode 11 72 11 [1,3,0,10,5,8,7,2,0,6] [] [] t121882 = true := by
  decide +kernel
def t121881 : CertTree := (.conflictDup 1 3 4 6)
theorem t121881_ok : checkTreeNode 11 72 11 [1,3,10,0,5,8,7,2,0,6] [] [] t121881 = true := by
  decide +kernel
def t121880 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t121880_ok : checkTreeNode 11 72 11 [1,3,0,0,5,8,7,2,0,6] [10] [] t121880 = true := by
  decide +kernel
def t121879 : CertTree := (.branch false t158722 [(2,t158723),(5,t158724)])
theorem t121879_ok : checkTreeNode 11 72 11 [1,3,0,8,5,0,7,2,10,6] [] [] t121879 = true := by
  dsimp only [t121879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158722_ok,t158723_ok,t158724_ok]
  decide +kernel
def t121878 : CertTree := (.branch false t158719 [(2,t158720),(8,t158721)])
theorem t121878_ok : checkTreeNode 11 72 11 [1,3,0,8,5,10,7,2,0,6] [] [] t121878 = true := by
  dsimp only [t121878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158719_ok,t158720_ok,t158721_ok]
  decide +kernel
def t121877 : CertTree := (.conflictDup 1 3 3 5)
theorem t121877_ok : checkTreeNode 11 72 11 [1,3,10,8,5,0,7,2,0,6] [] [] t121877 = true := by
  decide +kernel
def t121876 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t121876_ok : checkTreeNode 11 72 11 [1,3,0,8,5,0,7,2,0,6] [10] [] t121876 = true := by
  decide +kernel
def t121875 : CertTree := (.conflictDup 0 3 7 9)
theorem t121875_ok : checkTreeNode 11 72 11 [1,3,8,0,5,0,7,2,10,6] [] [] t121875 = true := by
  decide +kernel
def t121874 : CertTree := (.advance 1 3 t158718)
theorem t121874_ok : checkTreeNode 11 72 11 [1,3,8,0,5,10,7,2,0,6] [] [] t121874 = true := by
  dsimp only [t121874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158718_ok]
  decide +kernel
def t121873 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t121873_ok : checkTreeNode 11 72 11 [1,3,8,10,5,0,7,2,0,6] [] [] t121873 = true := by
  decide +kernel
def t121872 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t121872_ok : checkTreeNode 11 72 11 [1,3,8,0,5,0,7,2,0,6] [10] [] t121872 = true := by
  decide +kernel
def t121871 : CertTree := (.conflictDup 5 7 7 10)
theorem t121871_ok : checkTreeNode 11 72 11 [1,3,0,8,5,7,10,2,9,6] [] [] t121871 = true := by
  decide +kernel
def t121870 : CertTree := (.conflictDup 1 3 3 5)
theorem t121870_ok : checkTreeNode 11 72 11 [1,3,10,8,5,7,0,2,9,6] [] [] t121870 = true := by
  decide +kernel
def t121869 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t121869_ok : checkTreeNode 11 72 11 [1,3,0,8,5,7,0,2,9,6] [10] [] t121869 = true := by
  decide +kernel
def t121868 : CertTree := (.advance 6 8 t158717)
theorem t121868_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,9,2,8,6] [] [] t121868 = true := by
  dsimp only [t121868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158717_ok]
  decide +kernel
def t121867 : CertTree := (.advance 7 9 t158716)
theorem t121867_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,8,2,9,6] [] [] t121867 = true := by
  dsimp only [t121867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158716_ok]
  decide +kernel
def t121866 : CertTree := (.conflictDup 3 5 6 8)
theorem t121866_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,10,2,9,6] [] [] t121866 = true := by
  decide +kernel
def t121865 : CertTree := (.conflictDup 2 4 7 10)
theorem t121865_ok : checkTreeNode 11 72 11 [1,3,10,7,5,8,0,2,9,6] [] [] t121865 = true := by
  decide +kernel
def t121864 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t121864_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,0,2,9,6] [10] [] t121864 = true := by
  decide +kernel
def t121863 : CertTree := (.conflictDup 3 5 7 9)
theorem t121863_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,9,2,10,6] [] [] t121863 = true := by
  decide +kernel
def t121862 : CertTree := (.conflictDup 2 4 5 7)
theorem t121862_ok : checkTreeNode 11 72 11 [1,3,10,7,5,8,9,2,0,6] [] [] t121862 = true := by
  decide +kernel
def t121861 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t121861_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,9,2,0,6] [10] [] t121861 = true := by
  decide +kernel
def t121860 : CertTree := (.conflictDup 4 6 7 10)
theorem t121860_ok : checkTreeNode 11 72 11 [1,3,0,0,5,10,9,2,6,7] [] [] t121860 = true := by
  decide +kernel
def t121859 : CertTree := (.conflictDup 3 5 7 10)
theorem t121859_ok : checkTreeNode 11 72 11 [1,3,0,10,5,0,9,2,6,7] [] [] t121859 = true := by
  decide +kernel
def t121858 : CertTree := (.conflictDup 1 3 8 10)
theorem t121858_ok : checkTreeNode 11 72 11 [1,3,10,0,5,0,9,2,6,7] [] [] t121858 = true := by
  decide +kernel
def t121857 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t121857_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,9,2,6,7] [10] [] t121857 = true := by
  decide +kernel
def t121856 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t121856_ok : checkTreeNode 11 72 11 [1,3,0,0,5,9,10,2,6,7] [] [] t121856 = true := by
  decide +kernel
def t121855 : CertTree := (.conflictDup 3 5 7 10)
theorem t121855_ok : checkTreeNode 11 72 11 [1,3,0,10,5,9,0,2,6,7] [] [] t121855 = true := by
  decide +kernel
def t121854 : CertTree := (.conflictDup 1 3 8 10)
theorem t121854_ok : checkTreeNode 11 72 11 [1,3,10,0,5,9,0,2,6,7] [] [] t121854 = true := by
  decide +kernel
def t121853 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t121853_ok : checkTreeNode 11 72 11 [1,3,0,0,5,9,0,2,6,7] [10] [] t121853 = true := by
  decide +kernel
def t121852 : CertTree := (.branch false t158713 [(2,t158714),(5,t158715)])
theorem t121852_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,10,2,6,7] [] [] t121852 = true := by
  dsimp only [t121852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158713_ok,t158714_ok,t158715_ok]
  decide +kernel
def t121851 : CertTree := (.conflictDup 4 6 7 10)
theorem t121851_ok : checkTreeNode 11 72 11 [1,3,0,9,5,10,0,2,6,7] [] [] t121851 = true := by
  decide +kernel
def t121850 : CertTree := (.conflictDup 1 3 8 10)
theorem t121850_ok : checkTreeNode 11 72 11 [1,3,10,9,5,0,0,2,6,7] [] [] t121850 = true := by
  decide +kernel
def t121849 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t121849_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,0,2,6,7] [10] [] t121849 = true := by
  decide +kernel
def t121848 : CertTree := (.conflictDup 5 7 7 10)
theorem t121848_ok : checkTreeNode 11 72 11 [1,3,0,0,5,7,10,2,6,9] [] [] t121848 = true := by
  decide +kernel
def t121847 : CertTree := (.conflictDup 3 5 8 10)
theorem t121847_ok : checkTreeNode 11 72 11 [1,3,0,10,5,7,0,2,6,9] [] [] t121847 = true := by
  decide +kernel
def t121846 : CertTree := (.dual 2 [(1,p 0x839c2908)] [])
theorem t121846_ok : checkTreeNode 11 72 11 [1,3,10,0,5,7,0,2,6,9] [] [] t121846 = true := by
  decide +kernel
def t121845 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t121845_ok : checkTreeNode 11 72 11 [1,3,0,0,5,7,0,2,6,9] [10] [] t121845 = true := by
  decide +kernel
def t121844 : CertTree := (.branch false t158710 [(2,t158711),(6,t158712)])
theorem t121844_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,0,2,6,10] [] [] t121844 = true := by
  dsimp only [t121844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158710_ok,t158711_ok,t158712_ok]
  decide +kernel
def t121843 : CertTree := (.conflictDup 4 6 6 8)
theorem t121843_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,10,2,6,0] [] [] t121843 = true := by
  decide +kernel
def t121842 : CertTree := (.conflictDup 0 3 3 5)
theorem t121842_ok : checkTreeNode 11 72 11 [1,3,10,9,5,7,0,2,6,0] [] [] t121842 = true := by
  decide +kernel
def t121841 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t121841_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,0,2,6,0] [10] [] t121841 = true := by
  decide +kernel
def t121840 : CertTree := (.conflictDup 3 5 6 8)
theorem t121840_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,10,2,6,9] [] [] t121840 = true := by
  decide +kernel
def t121839 : CertTree := (.conflictDup 4 6 8 10)
theorem t121839_ok : checkTreeNode 11 72 11 [1,3,0,7,5,10,0,2,6,9] [] [] t121839 = true := by
  decide +kernel
def t121838 : CertTree := (.conflictDup 2 4 7 10)
theorem t121838_ok : checkTreeNode 11 72 11 [1,3,10,7,5,0,0,2,6,9] [] [] t121838 = true := by
  decide +kernel
def t121837 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t121837_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,0,2,6,9] [10] [] t121837 = true := by
  decide +kernel
def t121836 : CertTree := (.branch false t158707 [(2,t158708),(6,t158709)])
theorem t121836_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,0,2,6,10] [] [] t121836 = true := by
  dsimp only [t121836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158707_ok,t158708_ok,t158709_ok]
  decide +kernel
def t121835 : CertTree := (.conflictDup 3 5 6 8)
theorem t121835_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,10,2,6,0] [] [] t121835 = true := by
  decide +kernel
def t121834 : CertTree := (.conflictDup 0 3 4 6)
theorem t121834_ok : checkTreeNode 11 72 11 [1,3,10,7,5,9,0,2,6,0] [] [] t121834 = true := by
  decide +kernel
def t121833 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t121833_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,0,2,6,0] [10] [] t121833 = true := by
  decide +kernel
def t121832 : CertTree := (.conflictDup 5 7 8 10)
theorem t121832_ok : checkTreeNode 11 72 11 [1,3,0,0,5,10,6,2,9,7] [] [] t121832 = true := by
  decide +kernel
def t121831 : CertTree := (.advance 7 9 t158706)
theorem t121831_ok : checkTreeNode 11 72 11 [1,3,0,10,5,0,6,2,9,7] [] [] t121831 = true := by
  dsimp only [t121831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158706_ok]
  decide +kernel
def t121830 : CertTree := (.advance 7 9 t158705)
theorem t121830_ok : checkTreeNode 11 72 11 [1,3,10,0,5,0,6,2,9,7] [] [] t121830 = true := by
  dsimp only [t121830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158705_ok]
  decide +kernel
def t121829 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t121829_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,6,2,9,7] [10] [] t121829 = true := by
  decide +kernel
def t121828 : CertTree := (.branch false t158702 [(2,t158703),(5,t158704)])
theorem t121828_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,6,2,10,7] [] [] t121828 = true := by
  dsimp only [t121828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158702_ok,t158703_ok,t158704_ok]
  decide +kernel
def t121827 : CertTree := (.dual 10 [(1,p 0x15292814938a4984a4a34518828c2)] [])
theorem t121827_ok : checkTreeNode 11 72 11 [1,3,0,9,5,10,6,2,0,7] [] [] t121827 = true := by
  decide +kernel
def t121826 : CertTree := (.conflictDup 0 3 3 5)
theorem t121826_ok : checkTreeNode 11 72 11 [1,3,10,9,5,0,6,2,0,7] [] [] t121826 = true := by
  decide +kernel
def t121825 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t121825_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,6,2,0,7] [10] [] t121825 = true := by
  decide +kernel
def t121824 : CertTree := (.conflictDup 1 3 7 9)
theorem t121824_ok : checkTreeNode 11 72 11 [1,3,9,0,5,0,6,2,10,7] [] [] t121824 = true := by
  decide +kernel
def t121823 : CertTree := (.dual 10001 [(1176,p 0xa94940a49c68a41842082102),(589,p 0x2a52502527162106)] [])
theorem t121823_ok : checkTreeNode 11 72 11 [1,3,9,0,5,10,6,2,0,7] [] [] t121823 = true := by
  decide +kernel
def t121822 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t121822_ok : checkTreeNode 11 72 11 [1,3,9,10,5,0,6,2,0,7] [] [] t121822 = true := by
  decide +kernel
def t121821 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t121821_ok : checkTreeNode 11 72 11 [1,3,9,0,5,0,6,2,0,7] [10] [] t121821 = true := by
  decide +kernel
def t83352 : CertTree := (.advance 0 3 t122019)
theorem t83352_ok : checkTreeNode 11 72 10 [1,3,6,0,8,7,0,2,0,5] [] [] t83352 = true := by
  dsimp only [t83352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122019_ok]
  decide +kernel
def t83351 : CertTree := (.advance 0 3 t122018)
theorem t83351_ok : checkTreeNode 11 72 10 [1,3,6,0,7,8,0,2,0,5] [] [] t83351 = true := by
  dsimp only [t83351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122018_ok]
  decide +kernel
def t83209 : CertTree := (.advance 6 8 t121885)
theorem t83209_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,8,2,7,6] [] [] t83209 = true := by
  dsimp only [t83209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121885_ok]
  decide +kernel
def t83208 : CertTree := (.advance 7 9 t121884)
theorem t83208_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,7,2,8,6] [] [] t83208 = true := by
  dsimp only [t83208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121884_ok]
  decide +kernel
def t83207 : CertTree := (.branch false t121880 [(2,t121881),(3,t121882),(8,t121883)])
theorem t83207_ok : checkTreeNode 11 72 10 [1,3,0,0,5,8,7,2,0,6] [] [] t83207 = true := by
  dsimp only [t83207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121880_ok,t121881_ok,t121882_ok,t121883_ok]
  decide +kernel
def t83206 : CertTree := (.branch false t121876 [(2,t121877),(5,t121878),(8,t121879)])
theorem t83206_ok : checkTreeNode 11 72 10 [1,3,0,8,5,0,7,2,0,6] [] [] t83206 = true := by
  dsimp only [t83206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121876_ok,t121877_ok,t121878_ok,t121879_ok]
  decide +kernel
def t83205 : CertTree := (.branch false t121872 [(3,t121873),(5,t121874),(8,t121875)])
theorem t83205_ok : checkTreeNode 11 72 10 [1,3,8,0,5,0,7,2,0,6] [] [] t83205 = true := by
  dsimp only [t83205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121872_ok,t121873_ok,t121874_ok,t121875_ok]
  decide +kernel
def t83204 : CertTree := (.conflictDup 5 7 7 10)
theorem t83204_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,9,2,8,6] [] [] t83204 = true := by
  decide +kernel
def t83203 : CertTree := (.conflictDup 3 5 8 10)
theorem t83203_ok : checkTreeNode 11 72 10 [1,3,0,9,5,7,0,2,8,6] [] [] t83203 = true := by
  decide +kernel
def t83202 : CertTree := (.conflictDup 1 3 4 6)
theorem t83202_ok : checkTreeNode 11 72 10 [1,3,9,0,5,7,0,2,8,6] [] [] t83202 = true := by
  decide +kernel
def t83201 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t83201_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,0,2,8,6] [9] [] t83201 = true := by
  decide +kernel
def t83200 : CertTree := (.conflictDup 5 7 8 10)
theorem t83200_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,8,2,9,6] [] [] t83200 = true := by
  decide +kernel
def t83199 : CertTree := (.dual 9 [(1,p 0x15292814938a4984a4a2c518828c2)] [])
theorem t83199_ok : checkTreeNode 11 72 10 [1,3,0,9,5,7,8,2,0,6] [] [] t83199 = true := by
  decide +kernel
def t83198 : CertTree := (.conflictDup 1 3 4 6)
theorem t83198_ok : checkTreeNode 11 72 10 [1,3,9,0,5,7,8,2,0,6] [] [] t83198 = true := by
  decide +kernel
def t83197 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t83197_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,8,2,0,6] [9] [] t83197 = true := by
  decide +kernel
def t83196 : CertTree := (.branch false t121869 [(2,t121870),(6,t121871)])
theorem t83196_ok : checkTreeNode 11 72 10 [1,3,0,8,5,7,0,2,9,6] [] [] t83196 = true := by
  dsimp only [t83196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121869_ok,t121870_ok,t121871_ok]
  decide +kernel
def t83195 : CertTree := (.dual 9 [(1,p 0x15292814938a4984a4a2c518828c2)] [])
theorem t83195_ok : checkTreeNode 11 72 10 [1,3,0,8,5,7,9,2,0,6] [] [] t83195 = true := by
  decide +kernel
def t83194 : CertTree := (.conflictDup 1 3 4 6)
theorem t83194_ok : checkTreeNode 11 72 10 [1,3,9,8,5,7,0,2,0,6] [] [] t83194 = true := by
  decide +kernel
def t83193 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83193_ok : checkTreeNode 11 72 10 [1,3,0,8,5,7,0,2,0,6] [9] [] t83193 = true := by
  decide +kernel
def t83192 : CertTree := (.advance 7 9 t121868)
theorem t83192_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,9,2,8,6] [] [] t83192 = true := by
  dsimp only [t83192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121868_ok]
  decide +kernel
def t83191 : CertTree := (.conflictDup 4 6 8 10)
theorem t83191_ok : checkTreeNode 11 72 10 [1,3,0,7,5,9,0,2,8,6] [] [] t83191 = true := by
  decide +kernel
def t83190 : CertTree := (.conflictDup 2 4 7 10)
theorem t83190_ok : checkTreeNode 11 72 10 [1,3,9,7,5,0,0,2,8,6] [] [] t83190 = true := by
  decide +kernel
def t83189 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t83189_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,0,2,8,6] [9] [] t83189 = true := by
  decide +kernel
def t83188 : CertTree := (.advance 6 8 t121867)
theorem t83188_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,8,2,9,6] [] [] t83188 = true := by
  dsimp only [t83188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121867_ok]
  decide +kernel
def t83187 : CertTree := (.dual 9 [(1,p 0x15292814938a4984a4a2c518828c2)] [])
theorem t83187_ok : checkTreeNode 11 72 10 [1,3,0,7,5,9,8,2,0,6] [] [] t83187 = true := by
  decide +kernel
def t83186 : CertTree := (.conflictDup 1 3 3 5)
theorem t83186_ok : checkTreeNode 11 72 10 [1,3,9,7,5,0,8,2,0,6] [] [] t83186 = true := by
  decide +kernel
def t83185 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t83185_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,8,2,0,6] [9] [] t83185 = true := by
  decide +kernel
def t83184 : CertTree := (.branch false t121864 [(2,t121865),(6,t121866)])
theorem t83184_ok : checkTreeNode 11 72 10 [1,3,0,7,5,8,0,2,9,6] [] [] t83184 = true := by
  dsimp only [t83184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121864_ok,t121865_ok,t121866_ok]
  decide +kernel
def t83183 : CertTree := (.branch false t121861 [(2,t121862),(8,t121863)])
theorem t83183_ok : checkTreeNode 11 72 10 [1,3,0,7,5,8,9,2,0,6] [] [] t83183 = true := by
  dsimp only [t83183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121861_ok,t121862_ok,t121863_ok]
  decide +kernel
def t83182 : CertTree := (.conflictDup 0 3 4 6)
theorem t83182_ok : checkTreeNode 11 72 10 [1,3,9,7,5,8,0,2,0,6] [] [] t83182 = true := by
  decide +kernel
def t83181 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83181_ok : checkTreeNode 11 72 10 [1,3,0,7,5,8,0,2,0,6] [9] [] t83181 = true := by
  decide +kernel
def t83180 : CertTree := (.conflictDup 0 3 7 9)
theorem t83180_ok : checkTreeNode 11 72 10 [1,3,7,0,5,8,0,2,9,6] [] [] t83180 = true := by
  decide +kernel
def t83179 : CertTree := (.conflictDup 0 3 6 8)
theorem t83179_ok : checkTreeNode 11 72 10 [1,3,7,0,5,8,9,2,0,6] [] [] t83179 = true := by
  decide +kernel
def t83178 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t83178_ok : checkTreeNode 11 72 10 [1,3,7,9,5,8,0,2,0,6] [] [] t83178 = true := by
  decide +kernel
def t83177 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t83177_ok : checkTreeNode 11 72 10 [1,3,7,0,5,8,0,2,0,6] [9] [] t83177 = true := by
  decide +kernel
def t83176 : CertTree := (.branch false t121857 [(2,t121858),(3,t121859),(5,t121860)])
theorem t83176_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,9,2,6,7] [] [] t83176 = true := by
  dsimp only [t83176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121857_ok,t121858_ok,t121859_ok,t121860_ok]
  decide +kernel
def t83175 : CertTree := (.branch false t121853 [(2,t121854),(3,t121855),(6,t121856)])
theorem t83175_ok : checkTreeNode 11 72 10 [1,3,0,0,5,9,0,2,6,7] [] [] t83175 = true := by
  dsimp only [t83175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121853_ok,t121854_ok,t121855_ok,t121856_ok]
  decide +kernel
def t83174 : CertTree := (.branch false t121849 [(2,t121850),(5,t121851),(6,t121852)])
theorem t83174_ok : checkTreeNode 11 72 10 [1,3,0,9,5,0,0,2,6,7] [] [] t83174 = true := by
  dsimp only [t83174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121849_ok,t121850_ok,t121851_ok,t121852_ok]
  decide +kernel
def t83173 : CertTree := (.conflictDup 0 3 8 10)
theorem t83173_ok : checkTreeNode 11 72 10 [1,3,9,0,5,0,0,2,6,7] [] [] t83173 = true := by
  decide +kernel
def t83172 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t83172_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,0,2,6,7] [9] [] t83172 = true := by
  decide +kernel
def t83171 : CertTree := (.branch false t121845 [(2,t121846),(3,t121847),(6,t121848)])
theorem t83171_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,0,2,6,9] [] [] t83171 = true := by
  dsimp only [t83171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121845_ok,t121846_ok,t121847_ok,t121848_ok]
  decide +kernel
def t83170 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t83170_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,9,2,6,0] [] [] t83170 = true := by
  decide +kernel
def t83169 : CertTree := (.branch false t121841 [(2,t121842),(6,t121843),(9,t121844)])
theorem t83169_ok : checkTreeNode 11 72 10 [1,3,0,9,5,7,0,2,6,0] [] [] t83169 = true := by
  dsimp only [t83169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121841_ok,t121842_ok,t121843_ok,t121844_ok]
  decide +kernel
def t83168 : CertTree := (.conflictDup 1 3 4 6)
theorem t83168_ok : checkTreeNode 11 72 10 [1,3,9,0,5,7,0,2,6,0] [] [] t83168 = true := by
  decide +kernel
def t83167 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t83167_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,0,2,6,0] [9] [] t83167 = true := by
  decide +kernel
def t83166 : CertTree := (.branch false t121837 [(2,t121838),(5,t121839),(6,t121840)])
theorem t83166_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,0,2,6,9] [] [] t83166 = true := by
  dsimp only [t83166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121837_ok,t121838_ok,t121839_ok,t121840_ok]
  decide +kernel
def t83165 : CertTree := (.dual 9999 [(370,p 0xa94a48a520528e4c931441882c518828c2),(741,p 0xa94a48a520528e4c831431882c518828c2)] [])
theorem t83165_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,9,2,6,0] [] [] t83165 = true := by
  decide +kernel
def t83164 : CertTree := (.branch false t121833 [(2,t121834),(6,t121835),(9,t121836)])
theorem t83164_ok : checkTreeNode 11 72 10 [1,3,0,7,5,9,0,2,6,0] [] [] t83164 = true := by
  dsimp only [t83164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121833_ok,t121834_ok,t121835_ok,t121836_ok]
  decide +kernel
def t83163 : CertTree := (.conflictDup 1 3 3 5)
theorem t83163_ok : checkTreeNode 11 72 10 [1,3,9,7,5,0,0,2,6,0] [] [] t83163 = true := by
  decide +kernel
def t83162 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t83162_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,0,2,6,0] [9] [] t83162 = true := by
  decide +kernel
def t83161 : CertTree := (.branch false t121829 [(2,t121830),(3,t121831),(5,t121832)])
theorem t83161_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,6,2,9,7] [] [] t83161 = true := by
  dsimp only [t83161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121829_ok,t121830_ok,t121831_ok,t121832_ok]
  decide +kernel
def t83160 : CertTree := (.dual 7 [(1,p 0x2a5250292712930d2c418820c2)] [])
theorem t83160_ok : checkTreeNode 11 72 10 [1,3,0,0,5,9,6,2,0,7] [] [] t83160 = true := by
  decide +kernel
def t83159 : CertTree := (.branch false t121825 [(2,t121826),(5,t121827),(8,t121828)])
theorem t83159_ok : checkTreeNode 11 72 10 [1,3,0,9,5,0,6,2,0,7] [] [] t83159 = true := by
  dsimp only [t83159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121825_ok,t121826_ok,t121827_ok,t121828_ok]
  decide +kernel
def t83158 : CertTree := (.branch false t121821 [(3,t121822),(5,t121823),(8,t121824)])
theorem t83158_ok : checkTreeNode 11 72 10 [1,3,9,0,5,0,6,2,0,7] [] [] t83158 = true := by
  dsimp only [t83158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121821_ok,t121822_ok,t121823_ok,t121824_ok]
  decide +kernel
def t83157 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t83157_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,6,2,0,7] [9] [] t83157 = true := by
  decide +kernel
def t49245 : CertTree := (.conflictDup 0 3 7 9)
theorem t49245_ok : checkTreeNode 11 72 9 [1,3,6,0,0,7,0,2,8,5] [] [] t49245 = true := by
  decide +kernel
def t49244 : CertTree := (.conflictDup 0 3 6 8)
theorem t49244_ok : checkTreeNode 11 72 9 [1,3,6,0,0,7,8,2,0,5] [] [] t49244 = true := by
  decide +kernel
def t49243 : CertTree := (.advance 1 3 t83352)
theorem t49243_ok : checkTreeNode 11 72 9 [1,3,6,0,8,7,0,2,0,5] [] [] t49243 = true := by
  dsimp only [t49243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83352_ok]
  decide +kernel
def t49242 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc3462902946),(833,p 0x2a5250448398314a)] [])
theorem t49242_ok : checkTreeNode 11 72 9 [1,3,6,8,0,7,0,2,0,5] [] [] t49242 = true := by
  decide +kernel
def t49241 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t49241_ok : checkTreeNode 11 72 9 [1,3,6,0,0,7,0,2,0,5] [8] [] t49241 = true := by
  decide +kernel
def t49240 : CertTree := (.conflictDup 0 3 7 9)
theorem t49240_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,0,2,8,5] [] [] t49240 = true := by
  decide +kernel
def t49239 : CertTree := (.conflictDup 0 3 6 8)
theorem t49239_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,8,2,0,5] [] [] t49239 = true := by
  decide +kernel
def t49238 : CertTree := (.advance 1 3 t83351)
theorem t49238_ok : checkTreeNode 11 72 9 [1,3,6,0,7,8,0,2,0,5] [] [] t49238 = true := by
  dsimp only [t49238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83351_ok]
  decide +kernel
def t49237 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t49237_ok : checkTreeNode 11 72 9 [1,3,6,8,7,0,0,2,0,5] [] [] t49237 = true := by
  decide +kernel
def t49236 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t49236_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,0,2,0,5] [8] [] t49236 = true := by
  decide +kernel
def t49147 : CertTree := (.advance 7 9 t83209)
theorem t49147_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,8,2,7,6] [] [] t49147 = true := by
  dsimp only [t49147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83209_ok]
  decide +kernel
def t49146 : CertTree := (.conflictDup 4 6 8 10)
theorem t49146_ok : checkTreeNode 11 72 9 [1,3,0,0,5,8,0,2,7,6] [] [] t49146 = true := by
  decide +kernel
def t49145 : CertTree := (.conflictDup 3 5 8 10)
theorem t49145_ok : checkTreeNode 11 72 9 [1,3,0,8,5,0,0,2,7,6] [] [] t49145 = true := by
  decide +kernel
def t49144 : CertTree := (.dual 4 [(1,p 0x44d18c5162106),(1,p 0x113463142108)] [])
theorem t49144_ok : checkTreeNode 11 72 9 [1,3,8,0,5,0,0,2,7,6] [] [] t49144 = true := by
  decide +kernel
def t49143 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t49143_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,0,2,7,6] [8] [] t49143 = true := by
  decide +kernel
def t49142 : CertTree := (.advance 6 8 t83208)
theorem t49142_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,7,2,8,6] [] [] t49142 = true := by
  dsimp only [t49142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83208_ok]
  decide +kernel
def t49141 : CertTree := (.advance 6 8 t83207)
theorem t49141_ok : checkTreeNode 11 72 9 [1,3,0,0,5,8,7,2,0,6] [] [] t49141 = true := by
  dsimp only [t49141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83207_ok]
  decide +kernel
def t49140 : CertTree := (.advance 6 8 t83206)
theorem t49140_ok : checkTreeNode 11 72 9 [1,3,0,8,5,0,7,2,0,6] [] [] t49140 = true := by
  dsimp only [t49140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83206_ok]
  decide +kernel
def t49139 : CertTree := (.advance 6 8 t83205)
theorem t49139_ok : checkTreeNode 11 72 9 [1,3,8,0,5,0,7,2,0,6] [] [] t49139 = true := by
  dsimp only [t49139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83205_ok]
  decide +kernel
def t49138 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t49138_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,7,2,0,6] [8] [] t49138 = true := by
  decide +kernel
def t49137 : CertTree := (.branch false t83201 [(2,t83202),(3,t83203),(6,t83204)])
theorem t49137_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,0,2,8,6] [] [] t49137 = true := by
  dsimp only [t49137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83201_ok,t83202_ok,t83203_ok,t83204_ok]
  decide +kernel
def t49136 : CertTree := (.branch false t83197 [(2,t83198),(3,t83199),(8,t83200)])
theorem t49136_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,8,2,0,6] [] [] t49136 = true := by
  dsimp only [t49136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83197_ok,t83198_ok,t83199_ok,t83200_ok]
  decide +kernel
def t49135 : CertTree := (.branch false t83193 [(2,t83194),(6,t83195),(8,t83196)])
theorem t49135_ok : checkTreeNode 11 72 9 [1,3,0,8,5,7,0,2,0,6] [] [] t49135 = true := by
  dsimp only [t49135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83193_ok,t83194_ok,t83195_ok,t83196_ok]
  decide +kernel
def t49134 : CertTree := (.conflictDup 0 3 4 6)
theorem t49134_ok : checkTreeNode 11 72 9 [1,3,8,0,5,7,0,2,0,6] [] [] t49134 = true := by
  decide +kernel
def t49133 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t49133_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,0,2,0,6] [8] [] t49133 = true := by
  decide +kernel
def t49132 : CertTree := (.branch false t83189 [(2,t83190),(5,t83191),(6,t83192)])
theorem t49132_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,0,2,8,6] [] [] t49132 = true := by
  dsimp only [t49132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83189_ok,t83190_ok,t83191_ok,t83192_ok]
  decide +kernel
def t49131 : CertTree := (.branch false t83185 [(2,t83186),(5,t83187),(8,t83188)])
theorem t49131_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,8,2,0,6] [] [] t49131 = true := by
  dsimp only [t49131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83185_ok,t83186_ok,t83187_ok,t83188_ok]
  decide +kernel
def t49130 : CertTree := (.branch false t83181 [(2,t83182),(6,t83183),(8,t83184)])
theorem t49130_ok : checkTreeNode 11 72 9 [1,3,0,7,5,8,0,2,0,6] [] [] t49130 = true := by
  dsimp only [t49130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83181_ok,t83182_ok,t83183_ok,t83184_ok]
  decide +kernel
def t49129 : CertTree := (.conflictDup 0 3 3 5)
theorem t49129_ok : checkTreeNode 11 72 9 [1,3,8,7,5,0,0,2,0,6] [] [] t49129 = true := by
  decide +kernel
def t49128 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t49128_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,0,2,0,6] [8] [] t49128 = true := by
  decide +kernel
def t49127 : CertTree := (.conflictDup 1 3 7 9)
theorem t49127_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,0,2,8,6] [] [] t49127 = true := by
  decide +kernel
def t49126 : CertTree := (.conflictDup 1 3 6 8)
theorem t49126_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,8,2,0,6] [] [] t49126 = true := by
  decide +kernel
def t49125 : CertTree := (.branch false t83177 [(3,t83178),(6,t83179),(8,t83180)])
theorem t49125_ok : checkTreeNode 11 72 9 [1,3,7,0,5,8,0,2,0,6] [] [] t49125 = true := by
  dsimp only [t49125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83177_ok,t83178_ok,t83179_ok,t83180_ok]
  decide +kernel
def t49124 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t49124_ok : checkTreeNode 11 72 9 [1,3,7,8,5,0,0,2,0,6] [] [] t49124 = true := by
  decide +kernel
def t49123 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t49123_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,0,2,0,6] [8] [] t49123 = true := by
  decide +kernel
def t49122 : CertTree := (.branch false t83172 [(2,t83173),(3,t83174),(5,t83175),(6,t83176)])
theorem t49122_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,0,2,6,7] [] [] t49122 = true := by
  dsimp only [t49122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83172_ok,t83173_ok,t83174_ok,t83175_ok,t83176_ok]
  decide +kernel
def t49121 : CertTree := (.branch false t83167 [(2,t83168),(3,t83169),(6,t83170),(9,t83171)])
theorem t49121_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,0,2,6,0] [] [] t49121 = true := by
  dsimp only [t49121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83167_ok,t83168_ok,t83169_ok,t83170_ok,t83171_ok]
  decide +kernel
def t49120 : CertTree := (.branch false t83162 [(2,t83163),(5,t83164),(6,t83165),(9,t83166)])
theorem t49120_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,0,2,6,0] [] [] t49120 = true := by
  dsimp only [t49120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83162_ok,t83163_ok,t83164_ok,t83165_ok,t83166_ok]
  decide +kernel
def t49119 : CertTree := (.branch false t83157 [(2,t83158),(3,t83159),(5,t83160),(8,t83161)])
theorem t49119_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,6,2,0,7] [] [] t49119 = true := by
  dsimp only [t49119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83157_ok,t83158_ok,t83159_ok,t83160_ok,t83161_ok]
  decide +kernel
def t24961 : CertTree := (.conflictDup 1 3 7 9)
theorem t24961_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,0,2,7,5] [] [] t24961 = true := by
  decide +kernel
def t24960 : CertTree := (.conflictDup 1 3 6 8)
theorem t24960_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,7,2,0,5] [] [] t24960 = true := by
  decide +kernel
def t24959 : CertTree := (.branch false t49241 [(3,t49242),(4,t49243),(6,t49244),(8,t49245)])
theorem t24959_ok : checkTreeNode 11 72 8 [1,3,6,0,0,7,0,2,0,5] [] [] t24959 = true := by
  dsimp only [t24959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49241_ok,t49242_ok,t49243_ok,t49244_ok,t49245_ok]
  decide +kernel
def t24958 : CertTree := (.branch false t49236 [(3,t49237),(5,t49238),(6,t49239),(8,t49240)])
theorem t24958_ok : checkTreeNode 11 72 8 [1,3,6,0,7,0,0,2,0,5] [] [] t24958 = true := by
  dsimp only [t24958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49236_ok,t49237_ok,t49238_ok,t49239_ok,t49240_ok]
  decide +kernel
def t24957 : CertTree := (.dual 5 [(1,p 0x2a52504d13462902946)] [])
theorem t24957_ok : checkTreeNode 11 72 8 [1,3,6,7,0,0,0,2,0,5] [] [] t24957 = true := by
  decide +kernel
def t24956 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t24956_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,0,2,0,5] [7] [] t24956 = true := by
  decide +kernel
def t24920 : CertTree := (.branch false t49143 [(2,t49144),(3,t49145),(5,t49146),(6,t49147)])
theorem t24920_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,0,2,7,6] [] [] t24920 = true := by
  dsimp only [t24920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49143_ok,t49144_ok,t49145_ok,t49146_ok,t49147_ok]
  decide +kernel
def t24919 : CertTree := (.branch false t49138 [(2,t49139),(3,t49140),(5,t49141),(8,t49142)])
theorem t24919_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,7,2,0,6] [] [] t24919 = true := by
  dsimp only [t24919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49138_ok,t49139_ok,t49140_ok,t49141_ok,t49142_ok]
  decide +kernel
def t24918 : CertTree := (.branch false t49133 [(2,t49134),(3,t49135),(6,t49136),(8,t49137)])
theorem t24918_ok : checkTreeNode 11 72 8 [1,3,0,0,5,7,0,2,0,6] [] [] t24918 = true := by
  dsimp only [t24918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49133_ok,t49134_ok,t49135_ok,t49136_ok,t49137_ok]
  decide +kernel
def t24917 : CertTree := (.branch false t49128 [(2,t49129),(5,t49130),(6,t49131),(8,t49132)])
theorem t24917_ok : checkTreeNode 11 72 8 [1,3,0,7,5,0,0,2,0,6] [] [] t24917 = true := by
  dsimp only [t24917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49128_ok,t49129_ok,t49130_ok,t49131_ok,t49132_ok]
  decide +kernel
def t24916 : CertTree := (.branch false t49123 [(3,t49124),(5,t49125),(6,t49126),(8,t49127)])
theorem t24916_ok : checkTreeNode 11 72 8 [1,3,7,0,5,0,0,2,0,6] [] [] t24916 = true := by
  dsimp only [t24916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49123_ok,t49124_ok,t49125_ok,t49126_ok,t49127_ok]
  decide +kernel
def t24915 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t24915_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,0,2,0,6] [7] [] t24915 = true := by
  decide +kernel
def t24914 : CertTree := (.advance 7 9 t49122)
theorem t24914_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,0,2,6,7] [] [] t24914 = true := by
  dsimp only [t24914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49122_ok]
  decide +kernel
def t24913 : CertTree := (.dual 3333 [(204,p 0x15294914a40a51c992628f2c518828c2),(136,p 0x15294914a40a51c990628b2c518828c2),(68,p 0x15294914a40a51c88e628b24318818c2),(1701,p 0x5294)] [])
theorem t24913_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,7,2,6,0] [] [] t24913 = true := by
  decide +kernel
def t24912 : CertTree := (.advance 7 9 t49121)
theorem t24912_ok : checkTreeNode 11 72 8 [1,3,0,0,5,7,0,2,6,0] [] [] t24912 = true := by
  dsimp only [t24912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49121_ok]
  decide +kernel
def t24911 : CertTree := (.advance 7 9 t49120)
theorem t24911_ok : checkTreeNode 11 72 8 [1,3,0,7,5,0,0,2,6,0] [] [] t24911 = true := by
  dsimp only [t24911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49120_ok]
  decide +kernel
def t24910 : CertTree := (.dual 20 [(1,p 0x15294914a4134c831468a41852082902),(5,p 0x15294914a4113463142908),(1,p 0xa94a4913463142108)] [])
theorem t24910_ok : checkTreeNode 11 72 8 [1,3,7,0,5,0,0,2,6,0] [] [] t24910 = true := by
  decide +kernel
def t24909 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t24909_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,0,2,6,0] [7] [] t24909 = true := by
  decide +kernel
def t24908 : CertTree := (.advance 6 8 t49119)
theorem t24908_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,6,2,0,7] [] [] t24908 = true := by
  dsimp only [t24908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49119_ok]
  decide +kernel
def t24907 : CertTree := (.dual 3333 [(204,p 0x15294914a40a51c992628f2c518828c2),(136,p 0x15294914a40a51c990628b2c518828c2),(68,p 0x15294914a40a51c88e628b24318818c2),(1701,p 0x5294)] [])
theorem t24907_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,6,2,7,0] [] [] t24907 = true := by
  decide +kernel
def t24906 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t24906_ok : checkTreeNode 11 72 8 [1,3,0,0,5,7,6,2,0,0] [] [] t24906 = true := by
  decide +kernel
def t24905 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(1,p 0xaa64a50)] [])
theorem t24905_ok : checkTreeNode 11 72 8 [1,3,0,7,5,0,6,2,0,0] [] [] t24905 = true := by
  decide +kernel
def t24904 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831468a41852082902),(1,p 0x5494a4318c)] [])
theorem t24904_ok : checkTreeNode 11 72 8 [1,3,7,0,5,0,6,2,0,0] [] [] t24904 = true := by
  decide +kernel
def t24903 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t24903_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,6,2,0,0] [7] [] t24903 = true := by
  decide +kernel
def t10054 : CertTree := (.branch false t24956 [(3,t24957),(4,t24958),(5,t24959),(6,t24960),(8,t24961)])
theorem t10054_ok : checkTreeNode 11 72 7 [1,3,6,0,0,0,0,2,0,5] [] [] t10054 = true := by
  dsimp only [t10054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24956_ok,t24957_ok,t24958_ok,t24959_ok,t24960_ok,t24961_ok]
  decide +kernel
def t10053 : CertTree := (.dual 30 [(1,p 0x2a525055544f34518828c2),(2,p 0x2a52505513cd2c418820c2),(2,p 0x2a52503cf34b1c318818c2),(1,p 0x29291e6962108)] [])
theorem t10053_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,0,2,0,5] [6] [] t10053 = true := by
  decide +kernel
def t10031 : CertTree := (.branch false t24915 [(2,t24916),(3,t24917),(5,t24918),(6,t24919),(8,t24920)])
theorem t10031_ok : checkTreeNode 11 72 7 [1,3,0,0,5,0,0,2,0,6] [] [] t10031 = true := by
  dsimp only [t10031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24915_ok,t24916_ok,t24917_ok,t24918_ok,t24919_ok,t24920_ok]
  decide +kernel
def t10030 : CertTree := (.branch false t24909 [(2,t24910),(3,t24911),(5,t24912),(6,t24913),(9,t24914)])
theorem t10030_ok : checkTreeNode 11 72 7 [1,3,0,0,5,0,0,2,6,0] [] [] t10030 = true := by
  dsimp only [t10030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24909_ok,t24910_ok,t24911_ok,t24912_ok,t24913_ok,t24914_ok]
  decide +kernel
def t10029 : CertTree := (.branch false t24903 [(2,t24904),(3,t24905),(5,t24906),(8,t24907),(9,t24908)])
theorem t10029_ok : checkTreeNode 11 72 7 [1,3,0,0,5,0,6,2,0,0] [] [] t10029 = true := by
  dsimp only [t10029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24903_ok,t24904_ok,t24905_ok,t24906_ok,t24907_ok,t24908_ok]
  decide +kernel
end Pure11L72
