import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228834 : CertTree := (.conflictDup 1 4 6 9)
theorem t228834_ok : checkTreeNode 11 72 17 [1,3,9,11,8,6,16,2,5,10] [] [] t228834 = true := by
  decide +kernel
def t228833 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228833_ok : checkTreeNode 11 72 17 [1,3,9,11,8,6,0,2,5,10] [16] [] t228833 = true := by
  decide +kernel
def t226408 : CertTree := (.conflictDup 2 4 6 10)
theorem t226408_ok : checkTreeNode 11 72 16 [1,3,15,10,8,9,12,2,5,6] [] [] t226408 = true := by
  decide +kernel
def t226407 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226407_ok : checkTreeNode 11 72 16 [1,3,0,10,8,9,12,2,5,6] [15] [] t226407 = true := by
  decide +kernel
def t226406 : CertTree := (.conflictDup 0 3 6 9)
theorem t226406_ok : checkTreeNode 11 72 16 [1,3,15,9,8,10,12,2,5,6] [] [] t226406 = true := by
  decide +kernel
def t226405 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226405_ok : checkTreeNode 11 72 16 [1,3,0,9,8,10,12,2,5,6] [15] [] t226405 = true := by
  decide +kernel
def t226404 : CertTree := (.branch false t228833 [(6,t228834)])
theorem t226404_ok : checkTreeNode 11 72 16 [1,3,9,11,8,6,0,2,5,10] [] [] t226404 = true := by
  dsimp only [t226404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228833_ok,t228834_ok]
  decide +kernel
def t221591 : CertTree := (.conflictDup 3 6 6 10)
theorem t221591_ok : checkTreeNode 11 72 15 [1,3,12,10,9,8,14,2,5,6] [] [] t221591 = true := by
  decide +kernel
def t221590 : CertTree := (.dual 1 [(1,p 0x420e)] [])
theorem t221590_ok : checkTreeNode 11 72 15 [1,3,12,10,9,8,0,2,5,6] [14] [] t221590 = true := by
  decide +kernel
def t221589 : CertTree := (.conflictDup 3 6 6 10)
theorem t221589_ok : checkTreeNode 11 72 15 [1,3,12,9,10,8,14,2,5,6] [] [] t221589 = true := by
  decide +kernel
def t221588 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t221588_ok : checkTreeNode 11 72 15 [1,3,12,9,10,8,0,2,5,6] [14] [] t221588 = true := by
  decide +kernel
def t221587 : CertTree := (.branch false t226407 [(2,t226408)])
theorem t221587_ok : checkTreeNode 11 72 15 [1,3,0,10,8,9,12,2,5,6] [] [] t221587 = true := by
  dsimp only [t221587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226407_ok,t226408_ok]
  decide +kernel
def t221586 : CertTree := (.branch false t226405 [(2,t226406)])
theorem t221586_ok : checkTreeNode 11 72 15 [1,3,0,9,8,10,12,2,5,6] [] [] t221586 = true := by
  dsimp only [t221586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226405_ok,t226406_ok]
  decide +kernel
def t221585 : CertTree := (.conflictDup 3 6 6 10)
theorem t221585_ok : checkTreeNode 11 72 15 [1,3,12,8,10,9,14,2,5,6] [] [] t221585 = true := by
  decide +kernel
def t221584 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t221584_ok : checkTreeNode 11 72 15 [1,3,12,8,10,9,0,2,5,6] [14] [] t221584 = true := by
  decide +kernel
def t221583 : CertTree := (.conflictDup 3 6 6 10)
theorem t221583_ok : checkTreeNode 11 72 15 [1,3,12,8,9,10,14,2,5,6] [] [] t221583 = true := by
  decide +kernel
def t221582 : CertTree := (.dual 1 [(1,p 0x420e)] [])
theorem t221582_ok : checkTreeNode 11 72 15 [1,3,12,8,9,10,0,2,5,6] [14] [] t221582 = true := by
  decide +kernel
def t221581 : CertTree := (.advance 8 10 t226404)
theorem t221581_ok : checkTreeNode 11 72 15 [1,3,9,11,8,6,0,2,5,10] [] [] t221581 = true := by
  dsimp only [t221581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226404_ok]
  decide +kernel
def t210546 : CertTree := (.branch false t221590 [(6,t221591)])
theorem t210546_ok : checkTreeNode 11 72 14 [1,3,12,10,9,8,0,2,5,6] [] [] t210546 = true := by
  dsimp only [t210546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221590_ok,t221591_ok]
  decide +kernel
def t210545 : CertTree := (.branch false t221588 [(6,t221589)])
theorem t210545_ok : checkTreeNode 11 72 14 [1,3,12,9,10,8,0,2,5,6] [] [] t210545 = true := by
  dsimp only [t210545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221588_ok,t221589_ok]
  decide +kernel
def t210544 : CertTree := (.advance 6 8 t221587)
theorem t210544_ok : checkTreeNode 11 72 14 [1,3,0,10,8,9,12,2,5,6] [] [] t210544 = true := by
  dsimp only [t210544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221587_ok]
  decide +kernel
def t210543 : CertTree := (.advance 6 8 t221586)
theorem t210543_ok : checkTreeNode 11 72 14 [1,3,0,9,8,10,12,2,5,6] [] [] t210543 = true := by
  dsimp only [t210543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221586_ok]
  decide +kernel
def t210542 : CertTree := (.branch false t221584 [(6,t221585)])
theorem t210542_ok : checkTreeNode 11 72 14 [1,3,12,8,10,9,0,2,5,6] [] [] t210542 = true := by
  dsimp only [t210542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221584_ok,t221585_ok]
  decide +kernel
def t210541 : CertTree := (.branch false t221582 [(6,t221583)])
theorem t210541_ok : checkTreeNode 11 72 14 [1,3,12,8,9,10,0,2,5,6] [] [] t210541 = true := by
  dsimp only [t210541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221582_ok,t221583_ok]
  decide +kernel
def t210540 : CertTree := (.advance 4 6 t221581)
theorem t210540_ok : checkTreeNode 11 72 14 [1,3,9,11,8,6,0,2,5,10] [] [] t210540 = true := by
  dsimp only [t210540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221581_ok]
  decide +kernel
def t189044 : CertTree := (.conflictDup 3 5 6 9)
theorem t189044_ok : checkTreeNode 11 72 13 [1,3,0,10,9,8,12,2,5,6] [] [] t189044 = true := by
  decide +kernel
def t189043 : CertTree := (.advance 7 10 t210546)
theorem t189043_ok : checkTreeNode 11 72 13 [1,3,12,10,9,8,0,2,5,6] [] [] t189043 = true := by
  dsimp only [t189043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210546_ok]
  decide +kernel
def t189042 : CertTree := (.dual 9 [(1,p 0x4c939839ca24418820c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t189042_ok : checkTreeNode 11 72 13 [1,3,0,10,9,8,0,2,5,6] [12] [] t189042 = true := by
  decide +kernel
def t189041 : CertTree := (.conflictDup 3 5 6 9)
theorem t189041_ok : checkTreeNode 11 72 13 [1,3,0,9,10,8,12,2,5,6] [] [] t189041 = true := by
  decide +kernel
def t189040 : CertTree := (.advance 7 10 t210545)
theorem t189040_ok : checkTreeNode 11 72 13 [1,3,12,9,10,8,0,2,5,6] [] [] t189040 = true := by
  dsimp only [t189040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210545_ok]
  decide +kernel
def t189039 : CertTree := (.dual 9 [(1,p 0x4c939839ca24418820c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t189039_ok : checkTreeNode 11 72 13 [1,3,0,9,10,8,0,2,5,6] [12] [] t189039 = true := by
  decide +kernel
def t189038 : CertTree := (.advance 7 10 t210544)
theorem t189038_ok : checkTreeNode 11 72 13 [1,3,0,10,8,9,12,2,5,6] [] [] t189038 = true := by
  dsimp only [t189038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210544_ok]
  decide +kernel
def t189037 : CertTree := (.dual 2 [(1,p 0x41ce)] [])
theorem t189037_ok : checkTreeNode 11 72 13 [1,3,12,10,8,9,0,2,5,6] [] [] t189037 = true := by
  decide +kernel
def t189036 : CertTree := (.dual 9 [(1,p 0x4c939839ca24418820c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t189036_ok : checkTreeNode 11 72 13 [1,3,0,10,8,9,0,2,5,6] [12] [] t189036 = true := by
  decide +kernel
def t189035 : CertTree := (.advance 7 10 t210543)
theorem t189035_ok : checkTreeNode 11 72 13 [1,3,0,9,8,10,12,2,5,6] [] [] t189035 = true := by
  dsimp only [t189035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210543_ok]
  decide +kernel
def t189034 : CertTree := (.dual 2 [(1,p 0x41ce)] [])
theorem t189034_ok : checkTreeNode 11 72 13 [1,3,12,9,8,10,0,2,5,6] [] [] t189034 = true := by
  decide +kernel
def t189033 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t189033_ok : checkTreeNode 11 72 13 [1,3,0,9,8,10,0,2,5,6] [12] [] t189033 = true := by
  decide +kernel
def t189032 : CertTree := (.conflictDup 4 6 6 9)
theorem t189032_ok : checkTreeNode 11 72 13 [1,3,0,8,10,9,12,2,5,6] [] [] t189032 = true := by
  decide +kernel
def t189031 : CertTree := (.advance 7 10 t210542)
theorem t189031_ok : checkTreeNode 11 72 13 [1,3,12,8,10,9,0,2,5,6] [] [] t189031 = true := by
  dsimp only [t189031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210542_ok]
  decide +kernel
def t189030 : CertTree := (.dual 9 [(1,p 0x4c939839ca24418820c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t189030_ok : checkTreeNode 11 72 13 [1,3,0,8,10,9,0,2,5,6] [12] [] t189030 = true := by
  decide +kernel
def t189029 : CertTree := (.conflictDup 4 6 6 9)
theorem t189029_ok : checkTreeNode 11 72 13 [1,3,0,8,9,10,12,2,5,6] [] [] t189029 = true := by
  decide +kernel
def t189028 : CertTree := (.advance 7 10 t210541)
theorem t189028_ok : checkTreeNode 11 72 13 [1,3,12,8,9,10,0,2,5,6] [] [] t189028 = true := by
  dsimp only [t189028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210541_ok]
  decide +kernel
def t189027 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t189027_ok : checkTreeNode 11 72 13 [1,3,0,8,9,10,0,2,5,6] [12] [] t189027 = true := by
  decide +kernel
def t189026 : CertTree := (.advance 0 3 t210540)
theorem t189026_ok : checkTreeNode 11 72 13 [1,3,9,11,8,6,0,2,5,10] [] [] t189026 = true := by
  dsimp only [t189026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210540_ok]
  decide +kernel
def t158778 : CertTree := (.branch false t189042 [(2,t189043),(6,t189044)])
theorem t158778_ok : checkTreeNode 11 72 12 [1,3,0,10,9,8,0,2,5,6] [] [] t158778 = true := by
  dsimp only [t158778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189042_ok,t189043_ok,t189044_ok]
  decide +kernel
def t158777 : CertTree := (.branch false t189039 [(2,t189040),(6,t189041)])
theorem t158777_ok : checkTreeNode 11 72 12 [1,3,0,9,10,8,0,2,5,6] [] [] t158777 = true := by
  dsimp only [t158777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189039_ok,t189040_ok,t189041_ok]
  decide +kernel
def t158776 : CertTree := (.branch false t189036 [(2,t189037),(6,t189038)])
theorem t158776_ok : checkTreeNode 11 72 12 [1,3,0,10,8,9,0,2,5,6] [] [] t158776 = true := by
  dsimp only [t158776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189036_ok,t189037_ok,t189038_ok]
  decide +kernel
def t158775 : CertTree := (.branch false t189033 [(2,t189034),(6,t189035)])
theorem t158775_ok : checkTreeNode 11 72 12 [1,3,0,9,8,10,0,2,5,6] [] [] t158775 = true := by
  dsimp only [t158775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189033_ok,t189034_ok,t189035_ok]
  decide +kernel
def t158774 : CertTree := (.branch false t189030 [(2,t189031),(6,t189032)])
theorem t158774_ok : checkTreeNode 11 72 12 [1,3,0,8,10,9,0,2,5,6] [] [] t158774 = true := by
  dsimp only [t158774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189030_ok,t189031_ok,t189032_ok]
  decide +kernel
def t158773 : CertTree := (.branch false t189027 [(2,t189028),(6,t189029)])
theorem t158773_ok : checkTreeNode 11 72 12 [1,3,0,8,9,10,0,2,5,6] [] [] t158773 = true := by
  dsimp only [t158773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189027_ok,t189028_ok,t189029_ok]
  decide +kernel
def t158772 : CertTree := (.conflictDup 6 8 8 10)
theorem t158772_ok : checkTreeNode 11 72 12 [1,3,0,9,10,6,11,2,5,8] [] [] t158772 = true := by
  decide +kernel
def t158771 : CertTree := (.conflictDup 0 3 7 10)
theorem t158771_ok : checkTreeNode 11 72 12 [1,3,11,9,10,6,0,2,5,8] [] [] t158771 = true := by
  decide +kernel
def t158770 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t158770_ok : checkTreeNode 11 72 12 [1,3,0,9,10,6,0,2,5,8] [11] [] t158770 = true := by
  decide +kernel
def t158769 : CertTree := (.conflictDup 5 7 7 10)
theorem t158769_ok : checkTreeNode 11 72 12 [1,3,9,0,8,6,11,2,5,10] [] [] t158769 = true := by
  decide +kernel
def t158768 : CertTree := (.advance 1 3 t189026)
theorem t158768_ok : checkTreeNode 11 72 12 [1,3,9,11,8,6,0,2,5,10] [] [] t158768 = true := by
  dsimp only [t158768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189026_ok]
  decide +kernel
def t158767 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t158767_ok : checkTreeNode 11 72 12 [1,3,9,0,8,6,0,2,5,10] [11] [] t158767 = true := by
  decide +kernel
def t158766 : CertTree := (.conflictDup 6 8 8 10)
theorem t158766_ok : checkTreeNode 11 72 12 [1,3,0,6,10,9,11,2,5,8] [] [] t158766 = true := by
  decide +kernel
def t158765 : CertTree := (.conflictDup 0 3 7 10)
theorem t158765_ok : checkTreeNode 11 72 12 [1,3,11,6,10,9,0,2,5,8] [] [] t158765 = true := by
  decide +kernel
def t158764 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t158764_ok : checkTreeNode 11 72 12 [1,3,0,6,10,9,0,2,5,8] [11] [] t158764 = true := by
  decide +kernel
def t122017 : CertTree := (.conflictDup 4 6 6 9)
theorem t122017_ok : checkTreeNode 11 72 11 [1,3,0,0,9,8,10,2,5,6] [] [] t122017 = true := by
  decide +kernel
def t122016 : CertTree := (.advance 8 10 t158778)
theorem t122016_ok : checkTreeNode 11 72 11 [1,3,0,10,9,8,0,2,5,6] [] [] t122016 = true := by
  dsimp only [t122016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158778_ok]
  decide +kernel
def t122015 : CertTree := (.conflictDup 1 3 7 10)
theorem t122015_ok : checkTreeNode 11 72 11 [1,3,10,0,9,8,0,2,5,6] [] [] t122015 = true := by
  decide +kernel
def t122014 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122014_ok : checkTreeNode 11 72 11 [1,3,0,0,9,8,0,2,5,6] [10] [] t122014 = true := by
  decide +kernel
def t122013 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t122013_ok : checkTreeNode 11 72 11 [1,3,0,9,0,8,10,2,5,6] [] [] t122013 = true := by
  decide +kernel
def t122012 : CertTree := (.advance 8 10 t158777)
theorem t122012_ok : checkTreeNode 11 72 11 [1,3,0,9,10,8,0,2,5,6] [] [] t122012 = true := by
  dsimp only [t122012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158777_ok]
  decide +kernel
def t122011 : CertTree := (.conflictDup 1 3 7 10)
theorem t122011_ok : checkTreeNode 11 72 11 [1,3,10,9,0,8,0,2,5,6] [] [] t122011 = true := by
  decide +kernel
def t122010 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122010_ok : checkTreeNode 11 72 11 [1,3,0,9,0,8,0,2,5,6] [10] [] t122010 = true := by
  decide +kernel
def t122009 : CertTree := (.conflictDup 4 6 6 9)
theorem t122009_ok : checkTreeNode 11 72 11 [1,3,0,0,8,9,10,2,5,6] [] [] t122009 = true := by
  decide +kernel
def t122008 : CertTree := (.advance 8 10 t158776)
theorem t122008_ok : checkTreeNode 11 72 11 [1,3,0,10,8,9,0,2,5,6] [] [] t122008 = true := by
  dsimp only [t122008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158776_ok]
  decide +kernel
def t122007 : CertTree := (.conflictDup 1 3 7 10)
theorem t122007_ok : checkTreeNode 11 72 11 [1,3,10,0,8,9,0,2,5,6] [] [] t122007 = true := by
  decide +kernel
def t122006 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122006_ok : checkTreeNode 11 72 11 [1,3,0,0,8,9,0,2,5,6] [10] [] t122006 = true := by
  decide +kernel
def t122005 : CertTree := (.conflictDup 3 5 6 9)
theorem t122005_ok : checkTreeNode 11 72 11 [1,3,0,9,8,0,10,2,5,6] [] [] t122005 = true := by
  decide +kernel
def t122004 : CertTree := (.advance 8 10 t158775)
theorem t122004_ok : checkTreeNode 11 72 11 [1,3,0,9,8,10,0,2,5,6] [] [] t122004 = true := by
  dsimp only [t122004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158775_ok]
  decide +kernel
def t122003 : CertTree := (.conflictDup 1 3 7 10)
theorem t122003_ok : checkTreeNode 11 72 11 [1,3,10,9,8,0,0,2,5,6] [] [] t122003 = true := by
  decide +kernel
def t122002 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t122002_ok : checkTreeNode 11 72 11 [1,3,0,9,8,0,0,2,5,6] [10] [] t122002 = true := by
  decide +kernel
def t122001 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t122001_ok : checkTreeNode 11 72 11 [1,3,0,8,0,9,10,2,5,6] [] [] t122001 = true := by
  decide +kernel
def t122000 : CertTree := (.advance 8 10 t158774)
theorem t122000_ok : checkTreeNode 11 72 11 [1,3,0,8,10,9,0,2,5,6] [] [] t122000 = true := by
  dsimp only [t122000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158774_ok]
  decide +kernel
def t121999 : CertTree := (.conflictDup 1 3 7 10)
theorem t121999_ok : checkTreeNode 11 72 11 [1,3,10,8,0,9,0,2,5,6] [] [] t121999 = true := by
  decide +kernel
def t121998 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121998_ok : checkTreeNode 11 72 11 [1,3,0,8,0,9,0,2,5,6] [10] [] t121998 = true := by
  decide +kernel
def t121997 : CertTree := (.conflictDup 3 5 6 9)
theorem t121997_ok : checkTreeNode 11 72 11 [1,3,0,8,9,0,10,2,5,6] [] [] t121997 = true := by
  decide +kernel
def t121996 : CertTree := (.advance 8 10 t158773)
theorem t121996_ok : checkTreeNode 11 72 11 [1,3,0,8,9,10,0,2,5,6] [] [] t121996 = true := by
  dsimp only [t121996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158773_ok]
  decide +kernel
def t121995 : CertTree := (.conflictDup 1 3 7 10)
theorem t121995_ok : checkTreeNode 11 72 11 [1,3,10,8,9,0,0,2,5,6] [] [] t121995 = true := by
  decide +kernel
def t121994 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t121994_ok : checkTreeNode 11 72 11 [1,3,0,8,9,0,0,2,5,6] [10] [] t121994 = true := by
  decide +kernel
def t121993 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t121993_ok : checkTreeNode 11 72 11 [1,3,0,9,0,6,10,2,5,8] [] [] t121993 = true := by
  decide +kernel
def t121992 : CertTree := (.branch false t158770 [(2,t158771),(6,t158772)])
theorem t121992_ok : checkTreeNode 11 72 11 [1,3,0,9,10,6,0,2,5,8] [] [] t121992 = true := by
  dsimp only [t121992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158770_ok,t158771_ok,t158772_ok]
  decide +kernel
def t121991 : CertTree := (.conflictDup 1 3 8 10)
theorem t121991_ok : checkTreeNode 11 72 11 [1,3,10,9,0,6,0,2,5,8] [] [] t121991 = true := by
  decide +kernel
def t121990 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121990_ok : checkTreeNode 11 72 11 [1,3,0,9,0,6,0,2,5,8] [10] [] t121990 = true := by
  decide +kernel
def t121989 : CertTree := (.conflictDup 3 5 7 10)
theorem t121989_ok : checkTreeNode 11 72 11 [1,3,0,9,8,6,0,2,5,10] [] [] t121989 = true := by
  decide +kernel
def t121988 : CertTree := (.conflictDup 3 5 6 9)
theorem t121988_ok : checkTreeNode 11 72 11 [1,3,0,9,8,6,10,2,5,0] [] [] t121988 = true := by
  decide +kernel
def t121987 : CertTree := (.conflictDup 0 3 4 6)
theorem t121987_ok : checkTreeNode 11 72 11 [1,3,10,9,8,6,0,2,5,0] [] [] t121987 = true := by
  decide +kernel
def t121986 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t121986_ok : checkTreeNode 11 72 11 [1,3,0,9,8,6,0,2,5,0] [10] [] t121986 = true := by
  decide +kernel
def t121985 : CertTree := (.branch false t158767 [(3,t158768),(6,t158769)])
theorem t121985_ok : checkTreeNode 11 72 11 [1,3,9,0,8,6,0,2,5,10] [] [] t121985 = true := by
  dsimp only [t121985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158767_ok,t158768_ok,t158769_ok]
  decide +kernel
def t121984 : CertTree := (.conflictDup 1 3 6 8)
theorem t121984_ok : checkTreeNode 11 72 11 [1,3,9,0,8,6,10,2,5,0] [] [] t121984 = true := by
  decide +kernel
def t121983 : CertTree := (.dual 10001 [(833,p 0x2a529229482a49cc),(834,p 0x2a529229482641cc)] [])
theorem t121983_ok : checkTreeNode 11 72 11 [1,3,9,10,8,6,0,2,5,0] [] [] t121983 = true := by
  decide +kernel
def t121982 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839478c41852082902),(2,p 0xa94a48a520a90730739468a41842082102),(2,p 0x54a52452903c73982908),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t121982_ok : checkTreeNode 11 72 11 [1,3,9,0,8,6,0,2,5,0] [10] [] t121982 = true := by
  decide +kernel
def t121981 : CertTree := (.conflictDup 5 7 7 10)
theorem t121981_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,10,2,5,9] [] [] t121981 = true := by
  decide +kernel
def t121980 : CertTree := (.conflictDup 4 6 7 10)
theorem t121980_ok : checkTreeNode 11 72 11 [1,3,0,8,10,6,0,2,5,9] [] [] t121980 = true := by
  decide +kernel
def t121979 : CertTree := (.conflictDup 0 3 8 10)
theorem t121979_ok : checkTreeNode 11 72 11 [1,3,10,8,0,6,0,2,5,9] [] [] t121979 = true := by
  decide +kernel
def t121978 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121978_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,0,2,5,9] [10] [] t121978 = true := by
  decide +kernel
def t121977 : CertTree := (.conflictDup 4 6 8 10)
theorem t121977_ok : checkTreeNode 11 72 11 [1,3,0,8,9,6,0,2,5,10] [] [] t121977 = true := by
  decide +kernel
def t121976 : CertTree := (.conflictDup 3 5 6 9)
theorem t121976_ok : checkTreeNode 11 72 11 [1,3,0,8,9,6,10,2,5,0] [] [] t121976 = true := by
  decide +kernel
def t121975 : CertTree := (.dual 10001 [(833,p 0x2a529229482a49cc),(834,p 0x2a529229482641cc)] [])
theorem t121975_ok : checkTreeNode 11 72 11 [1,3,10,8,9,6,0,2,5,0] [] [] t121975 = true := by
  decide +kernel
def t121974 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t121974_ok : checkTreeNode 11 72 11 [1,3,0,8,9,6,0,2,5,0] [10] [] t121974 = true := by
  decide +kernel
def t121973 : CertTree := (.conflictDup 3 5 8 10)
theorem t121973_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,0,2,5,10] [] [] t121973 = true := by
  decide +kernel
def t121972 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t121972_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,10,2,5,0] [] [] t121972 = true := by
  decide +kernel
def t121971 : CertTree := (.conflictDup 0 3 4 6)
theorem t121971_ok : checkTreeNode 11 72 11 [1,3,10,9,6,8,0,2,5,0] [] [] t121971 = true := by
  decide +kernel
def t121970 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t121970_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,0,2,5,0] [10] [] t121970 = true := by
  decide +kernel
def t121969 : CertTree := (.conflictDup 4 6 8 10)
theorem t121969_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,0,2,5,10] [] [] t121969 = true := by
  decide +kernel
def t121968 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t121968_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,10,2,5,0] [] [] t121968 = true := by
  decide +kernel
def t121967 : CertTree := (.conflictDup 0 3 3 5)
theorem t121967_ok : checkTreeNode 11 72 11 [1,3,10,8,6,9,0,2,5,0] [] [] t121967 = true := by
  decide +kernel
def t121966 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t121966_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,0,2,5,0] [10] [] t121966 = true := by
  decide +kernel
def t121965 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t121965_ok : checkTreeNode 11 72 11 [1,3,0,6,0,9,10,2,5,8] [] [] t121965 = true := by
  decide +kernel
def t121964 : CertTree := (.branch false t158764 [(2,t158765),(6,t158766)])
theorem t121964_ok : checkTreeNode 11 72 11 [1,3,0,6,10,9,0,2,5,8] [] [] t121964 = true := by
  dsimp only [t121964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158764_ok,t158765_ok,t158766_ok]
  decide +kernel
def t121963 : CertTree := (.conflictDup 1 3 8 10)
theorem t121963_ok : checkTreeNode 11 72 11 [1,3,10,6,0,9,0,2,5,8] [] [] t121963 = true := by
  decide +kernel
def t121962 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121962_ok : checkTreeNode 11 72 11 [1,3,0,6,0,9,0,2,5,8] [10] [] t121962 = true := by
  decide +kernel
def t121961 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t121961_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,10,2,5,9] [] [] t121961 = true := by
  decide +kernel
def t121960 : CertTree := (.conflictDup 3 5 7 10)
theorem t121960_ok : checkTreeNode 11 72 11 [1,3,0,6,10,8,0,2,5,9] [] [] t121960 = true := by
  decide +kernel
def t121959 : CertTree := (.conflictDup 0 3 8 10)
theorem t121959_ok : checkTreeNode 11 72 11 [1,3,10,6,0,8,0,2,5,9] [] [] t121959 = true := by
  decide +kernel
def t121958 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121958_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,0,2,5,9] [10] [] t121958 = true := by
  decide +kernel
def t121957 : CertTree := (.conflictDup 3 5 8 10)
theorem t121957_ok : checkTreeNode 11 72 11 [1,3,0,6,9,8,0,2,5,10] [] [] t121957 = true := by
  decide +kernel
def t121956 : CertTree := (.conflictDup 4 6 6 9)
theorem t121956_ok : checkTreeNode 11 72 11 [1,3,0,6,9,8,10,2,5,0] [] [] t121956 = true := by
  decide +kernel
def t121955 : CertTree := (.dual 10001 [(833,p 0x2a529229482a49cc),(834,p 0x2a529229482641cc)] [])
theorem t121955_ok : checkTreeNode 11 72 11 [1,3,10,6,9,8,0,2,5,0] [] [] t121955 = true := by
  decide +kernel
def t121954 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t121954_ok : checkTreeNode 11 72 11 [1,3,0,6,9,8,0,2,5,0] [10] [] t121954 = true := by
  decide +kernel
def t121953 : CertTree := (.conflictDup 4 6 7 10)
theorem t121953_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,0,2,5,10] [] [] t121953 = true := by
  decide +kernel
def t121952 : CertTree := (.conflictDup 4 6 6 9)
theorem t121952_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,10,2,5,0] [] [] t121952 = true := by
  decide +kernel
def t121951 : CertTree := (.conflictDup 0 3 3 5)
theorem t121951_ok : checkTreeNode 11 72 11 [1,3,10,6,8,9,0,2,5,0] [] [] t121951 = true := by
  decide +kernel
def t121950 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t121950_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,0,2,5,0] [10] [] t121950 = true := by
  decide +kernel
def t83350 : CertTree := (.conflictDup 6 8 8 10)
theorem t83350_ok : checkTreeNode 11 72 10 [1,3,0,0,0,8,9,2,5,6] [] [] t83350 = true := by
  decide +kernel
def t83349 : CertTree := (.branch false t122014 [(2,t122015),(3,t122016),(6,t122017)])
theorem t83349_ok : checkTreeNode 11 72 10 [1,3,0,0,9,8,0,2,5,6] [] [] t83349 = true := by
  dsimp only [t83349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122014_ok,t122015_ok,t122016_ok,t122017_ok]
  decide +kernel
def t83348 : CertTree := (.branch false t122010 [(2,t122011),(4,t122012),(6,t122013)])
theorem t83348_ok : checkTreeNode 11 72 10 [1,3,0,9,0,8,0,2,5,6] [] [] t83348 = true := by
  dsimp only [t83348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122010_ok,t122011_ok,t122012_ok,t122013_ok]
  decide +kernel
def t83347 : CertTree := (.conflictDup 0 3 7 10)
theorem t83347_ok : checkTreeNode 11 72 10 [1,3,9,0,0,8,0,2,5,6] [] [] t83347 = true := by
  decide +kernel
def t83346 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t83346_ok : checkTreeNode 11 72 10 [1,3,0,0,0,8,0,2,5,6] [9] [] t83346 = true := by
  decide +kernel
def t83345 : CertTree := (.conflictDup 6 8 8 10)
theorem t83345_ok : checkTreeNode 11 72 10 [1,3,0,0,8,0,9,2,5,6] [] [] t83345 = true := by
  decide +kernel
def t83344 : CertTree := (.branch false t122006 [(2,t122007),(3,t122008),(6,t122009)])
theorem t83344_ok : checkTreeNode 11 72 10 [1,3,0,0,8,9,0,2,5,6] [] [] t83344 = true := by
  dsimp only [t83344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122006_ok,t122007_ok,t122008_ok,t122009_ok]
  decide +kernel
def t83343 : CertTree := (.branch false t122002 [(2,t122003),(5,t122004),(6,t122005)])
theorem t83343_ok : checkTreeNode 11 72 10 [1,3,0,9,8,0,0,2,5,6] [] [] t83343 = true := by
  dsimp only [t83343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122002_ok,t122003_ok,t122004_ok,t122005_ok]
  decide +kernel
def t83342 : CertTree := (.conflictDup 0 3 7 10)
theorem t83342_ok : checkTreeNode 11 72 10 [1,3,9,0,8,0,0,2,5,6] [] [] t83342 = true := by
  decide +kernel
def t83341 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t83341_ok : checkTreeNode 11 72 10 [1,3,0,0,8,0,0,2,5,6] [9] [] t83341 = true := by
  decide +kernel
def t83340 : CertTree := (.conflictDup 6 8 8 10)
theorem t83340_ok : checkTreeNode 11 72 10 [1,3,0,8,0,0,9,2,5,6] [] [] t83340 = true := by
  decide +kernel
def t83339 : CertTree := (.branch false t121998 [(2,t121999),(4,t122000),(6,t122001)])
theorem t83339_ok : checkTreeNode 11 72 10 [1,3,0,8,0,9,0,2,5,6] [] [] t83339 = true := by
  dsimp only [t83339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121998_ok,t121999_ok,t122000_ok,t122001_ok]
  decide +kernel
def t83338 : CertTree := (.branch false t121994 [(2,t121995),(5,t121996),(6,t121997)])
theorem t83338_ok : checkTreeNode 11 72 10 [1,3,0,8,9,0,0,2,5,6] [] [] t83338 = true := by
  dsimp only [t83338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121994_ok,t121995_ok,t121996_ok,t121997_ok]
  decide +kernel
def t83337 : CertTree := (.conflictDup 0 3 7 10)
theorem t83337_ok : checkTreeNode 11 72 10 [1,3,9,8,0,0,0,2,5,6] [] [] t83337 = true := by
  decide +kernel
def t83336 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t83336_ok : checkTreeNode 11 72 10 [1,3,0,8,0,0,0,2,5,6] [9] [] t83336 = true := by
  decide +kernel
def t83335 : CertTree := (.conflictDup 5 7 7 10)
theorem t83335_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,9,2,5,8] [] [] t83335 = true := by
  decide +kernel
def t83334 : CertTree := (.conflictDup 4 6 7 10)
theorem t83334_ok : checkTreeNode 11 72 10 [1,3,0,0,9,6,0,2,5,8] [] [] t83334 = true := by
  decide +kernel
def t83333 : CertTree := (.branch false t121990 [(2,t121991),(4,t121992),(6,t121993)])
theorem t83333_ok : checkTreeNode 11 72 10 [1,3,0,9,0,6,0,2,5,8] [] [] t83333 = true := by
  dsimp only [t83333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121990_ok,t121991_ok,t121992_ok,t121993_ok]
  decide +kernel
def t83332 : CertTree := (.conflictDup 0 3 8 10)
theorem t83332_ok : checkTreeNode 11 72 10 [1,3,9,0,0,6,0,2,5,8] [] [] t83332 = true := by
  decide +kernel
def t83331 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t83331_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,0,2,5,8] [9] [] t83331 = true := by
  decide +kernel
def t83330 : CertTree := (.conflictDup 4 6 8 10)
theorem t83330_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,0,2,5,9] [] [] t83330 = true := by
  decide +kernel
def t83329 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t83329_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,9,2,5,0] [] [] t83329 = true := by
  decide +kernel
def t83328 : CertTree := (.branch false t121986 [(2,t121987),(6,t121988),(9,t121989)])
theorem t83328_ok : checkTreeNode 11 72 10 [1,3,0,9,8,6,0,2,5,0] [] [] t83328 = true := by
  dsimp only [t83328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121986_ok,t121987_ok,t121988_ok,t121989_ok]
  decide +kernel
def t83327 : CertTree := (.branch false t121982 [(3,t121983),(6,t121984),(9,t121985)])
theorem t83327_ok : checkTreeNode 11 72 10 [1,3,9,0,8,6,0,2,5,0] [] [] t83327 = true := by
  dsimp only [t83327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121982_ok,t121983_ok,t121984_ok,t121985_ok]
  decide +kernel
def t83326 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t83326_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,0,2,5,0] [9] [] t83326 = true := by
  decide +kernel
def t83325 : CertTree := (.branch false t121978 [(2,t121979),(4,t121980),(6,t121981)])
theorem t83325_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,0,2,5,9] [] [] t83325 = true := by
  dsimp only [t83325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121978_ok,t121979_ok,t121980_ok,t121981_ok]
  decide +kernel
def t83324 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t83324_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,9,2,5,0] [] [] t83324 = true := by
  decide +kernel
def t83323 : CertTree := (.branch false t121974 [(2,t121975),(6,t121976),(9,t121977)])
theorem t83323_ok : checkTreeNode 11 72 10 [1,3,0,8,9,6,0,2,5,0] [] [] t83323 = true := by
  dsimp only [t83323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121974_ok,t121975_ok,t121976_ok,t121977_ok]
  decide +kernel
def t83322 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t83322_ok : checkTreeNode 11 72 10 [1,3,9,8,0,6,0,2,5,0] [] [] t83322 = true := by
  decide +kernel
def t83321 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t83321_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,0,2,5,0] [9] [] t83321 = true := by
  decide +kernel
def t83320 : CertTree := (.dual 4 [(1,p 0x68c628b1c318818c2),(1,p 0xd18c51618c6)] [])
theorem t83320_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,9,2,5,8] [] [] t83320 = true := by
  decide +kernel
def t83319 : CertTree := (.conflictDup 4 6 7 10)
theorem t83319_ok : checkTreeNode 11 72 10 [1,3,0,0,6,9,0,2,5,8] [] [] t83319 = true := by
  decide +kernel
def t83318 : CertTree := (.conflictDup 3 5 7 10)
theorem t83318_ok : checkTreeNode 11 72 10 [1,3,0,9,6,0,0,2,5,8] [] [] t83318 = true := by
  decide +kernel
def t83317 : CertTree := (.conflictDup 0 3 8 10)
theorem t83317_ok : checkTreeNode 11 72 10 [1,3,9,0,6,0,0,2,5,8] [] [] t83317 = true := by
  decide +kernel
def t83316 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t83316_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,0,2,5,8] [9] [] t83316 = true := by
  decide +kernel
def t83315 : CertTree := (.conflictDup 4 6 8 10)
theorem t83315_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,0,2,5,9] [] [] t83315 = true := by
  decide +kernel
def t83314 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t83314_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,9,2,5,0] [] [] t83314 = true := by
  decide +kernel
def t83313 : CertTree := (.branch false t121970 [(2,t121971),(6,t121972),(9,t121973)])
theorem t83313_ok : checkTreeNode 11 72 10 [1,3,0,9,6,8,0,2,5,0] [] [] t83313 = true := by
  dsimp only [t83313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121970_ok,t121971_ok,t121972_ok,t121973_ok]
  decide +kernel
def t83312 : CertTree := (.dual 5000 [(263,p 0xa94a48a520a92730839468a41852082902),(1316,p 0x15294914a40839c2908)] [])
theorem t83312_ok : checkTreeNode 11 72 10 [1,3,9,0,6,8,0,2,5,0] [] [] t83312 = true := by
  decide +kernel
def t83311 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t83311_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,0,2,5,0] [9] [] t83311 = true := by
  decide +kernel
def t83310 : CertTree := (.conflictDup 3 5 8 10)
theorem t83310_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,0,2,5,9] [] [] t83310 = true := by
  decide +kernel
def t83309 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c831431882c518828c2),(1,p 0xa94a48a520528e4c831431882c418820c2)] [])
theorem t83309_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,9,2,5,0] [] [] t83309 = true := by
  decide +kernel
def t83308 : CertTree := (.branch false t121966 [(2,t121967),(6,t121968),(9,t121969)])
theorem t83308_ok : checkTreeNode 11 72 10 [1,3,0,8,6,9,0,2,5,0] [] [] t83308 = true := by
  dsimp only [t83308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121966_ok,t121967_ok,t121968_ok,t121969_ok]
  decide +kernel
def t83307 : CertTree := (.dual 10001 [(833,p 0x2a529229482a98c62863103186),(834,p 0x15294914a4134463143188)] [])
theorem t83307_ok : checkTreeNode 11 72 10 [1,3,9,8,6,0,0,2,5,0] [] [] t83307 = true := by
  decide +kernel
def t83306 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t83306_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,0,2,5,0] [9] [] t83306 = true := by
  decide +kernel
def t83305 : CertTree := (.dual 10002 [(1667,p 0x89a294824418820c2),(3333,p 0x1a294a)] [])
theorem t83305_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,9,2,5,8] [] [] t83305 = true := by
  decide +kernel
def t83304 : CertTree := (.branch false t121962 [(2,t121963),(4,t121964),(6,t121965)])
theorem t83304_ok : checkTreeNode 11 72 10 [1,3,0,6,0,9,0,2,5,8] [] [] t83304 = true := by
  dsimp only [t83304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121962_ok,t121963_ok,t121964_ok,t121965_ok]
  decide +kernel
def t83303 : CertTree := (.conflictDup 3 5 7 10)
theorem t83303_ok : checkTreeNode 11 72 10 [1,3,0,6,9,0,0,2,5,8] [] [] t83303 = true := by
  decide +kernel
def t83302 : CertTree := (.conflictDup 0 3 8 10)
theorem t83302_ok : checkTreeNode 11 72 10 [1,3,9,6,0,0,0,2,5,8] [] [] t83302 = true := by
  decide +kernel
def t83301 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t83301_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,0,2,5,8] [9] [] t83301 = true := by
  decide +kernel
def t83300 : CertTree := (.branch false t121958 [(2,t121959),(4,t121960),(6,t121961)])
theorem t83300_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,0,2,5,9] [] [] t83300 = true := by
  dsimp only [t83300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121958_ok,t121959_ok,t121960_ok,t121961_ok]
  decide +kernel
def t83299 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t83299_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,9,2,5,0] [] [] t83299 = true := by
  decide +kernel
def t83298 : CertTree := (.branch false t121954 [(2,t121955),(6,t121956),(9,t121957)])
theorem t83298_ok : checkTreeNode 11 72 10 [1,3,0,6,9,8,0,2,5,0] [] [] t83298 = true := by
  dsimp only [t83298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121954_ok,t121955_ok,t121956_ok,t121957_ok]
  decide +kernel
def t83297 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t83297_ok : checkTreeNode 11 72 10 [1,3,9,6,0,8,0,2,5,0] [] [] t83297 = true := by
  decide +kernel
def t83296 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t83296_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,0,2,5,0] [9] [] t83296 = true := by
  decide +kernel
def t83295 : CertTree := (.conflictDup 3 5 8 10)
theorem t83295_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,0,2,5,9] [] [] t83295 = true := by
  decide +kernel
def t83294 : CertTree := (.dual 7 [(1,p 0xa94a48a520528e4c731431882c418820c2)] [])
theorem t83294_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,9,2,5,0] [] [] t83294 = true := by
  decide +kernel
def t83293 : CertTree := (.branch false t121950 [(2,t121951),(6,t121952),(9,t121953)])
theorem t83293_ok : checkTreeNode 11 72 10 [1,3,0,6,8,9,0,2,5,0] [] [] t83293 = true := by
  dsimp only [t83293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121950_ok,t121951_ok,t121952_ok,t121953_ok]
  decide +kernel
def t83292 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t83292_ok : checkTreeNode 11 72 10 [1,3,9,6,8,0,0,2,5,0] [] [] t83292 = true := by
  decide +kernel
def t83291 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t83291_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,0,2,5,0] [9] [] t83291 = true := by
  decide +kernel
def t49235 : CertTree := (.dual 4 [(1,p 0x1134b24318818c2),(1,p 0x162108)] [])
theorem t49235_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,8,2,5,6] [] [] t49235 = true := by
  decide +kernel
def t49234 : CertTree := (.branch false t83346 [(2,t83347),(3,t83348),(4,t83349),(6,t83350)])
theorem t49234_ok : checkTreeNode 11 72 9 [1,3,0,0,0,8,0,2,5,6] [] [] t49234 = true := by
  dsimp only [t49234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83346_ok,t83347_ok,t83348_ok,t83349_ok,t83350_ok]
  decide +kernel
def t49233 : CertTree := (.branch false t83341 [(2,t83342),(3,t83343),(5,t83344),(6,t83345)])
theorem t49233_ok : checkTreeNode 11 72 9 [1,3,0,0,8,0,0,2,5,6] [] [] t49233 = true := by
  dsimp only [t49233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83341_ok,t83342_ok,t83343_ok,t83344_ok,t83345_ok]
  decide +kernel
def t49232 : CertTree := (.branch false t83336 [(2,t83337),(4,t83338),(5,t83339),(6,t83340)])
theorem t49232_ok : checkTreeNode 11 72 9 [1,3,0,8,0,0,0,2,5,6] [] [] t49232 = true := by
  dsimp only [t49232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83336_ok,t83337_ok,t83338_ok,t83339_ok,t83340_ok]
  decide +kernel
def t49231 : CertTree := (.conflictDup 1 3 8 10)
theorem t49231_ok : checkTreeNode 11 72 9 [1,3,8,0,0,0,0,2,5,6] [] [] t49231 = true := by
  decide +kernel
def t49230 : CertTree := (.dual 30 [(1,p 0x55544f34518828c2),(2,p 0x5513cd2c418820c2),(2,p 0x3cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t49230_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,0,2,5,6] [8] [] t49230 = true := by
  decide +kernel
def t49229 : CertTree := (.branch false t83331 [(2,t83332),(3,t83333),(4,t83334),(6,t83335)])
theorem t49229_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,0,2,5,8] [] [] t49229 = true := by
  dsimp only [t49229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83331_ok,t83332_ok,t83333_ok,t83334_ok,t83335_ok]
  decide +kernel
def t49228 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t49228_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,8,2,5,0] [] [] t49228 = true := by
  decide +kernel
def t49227 : CertTree := (.branch false t83326 [(2,t83327),(3,t83328),(6,t83329),(9,t83330)])
theorem t49227_ok : checkTreeNode 11 72 9 [1,3,0,0,8,6,0,2,5,0] [] [] t49227 = true := by
  dsimp only [t49227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83326_ok,t83327_ok,t83328_ok,t83329_ok,t83330_ok]
  decide +kernel
def t49226 : CertTree := (.branch false t83321 [(2,t83322),(4,t83323),(6,t83324),(9,t83325)])
theorem t49226_ok : checkTreeNode 11 72 9 [1,3,0,8,0,6,0,2,5,0] [] [] t49226 = true := by
  dsimp only [t49226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83321_ok,t83322_ok,t83323_ok,t83324_ok,t83325_ok]
  decide +kernel
def t49225 : CertTree := (.dual 5 [(1,p 0x54a52452904c83986962106),(2,p 0x294a162108)] [])
theorem t49225_ok : checkTreeNode 11 72 9 [1,3,8,0,0,6,0,2,5,0] [] [] t49225 = true := by
  decide +kernel
def t49224 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t49224_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,0,2,5,0] [8] [] t49224 = true := by
  decide +kernel
def t49223 : CertTree := (.branch false t83316 [(2,t83317),(3,t83318),(5,t83319),(6,t83320)])
theorem t49223_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,0,2,5,8] [] [] t49223 = true := by
  dsimp only [t49223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83316_ok,t83317_ok,t83318_ok,t83319_ok,t83320_ok]
  decide +kernel
def t49222 : CertTree := (.dual 10002 [(149,p 0x15294914a40a51c992628f2c518828c2),(150,p 0x15294914a40a51c88e628d2c418820c2),(2537,p 0xa94a48a52078c628b1c318818c2),(1194,p 0xa5282908)] [])
theorem t49222_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,8,2,5,0] [] [] t49222 = true := by
  decide +kernel
def t49221 : CertTree := (.branch false t83311 [(2,t83312),(3,t83313),(6,t83314),(9,t83315)])
theorem t49221_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,0,2,5,0] [] [] t49221 = true := by
  dsimp only [t49221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83311_ok,t83312_ok,t83313_ok,t83314_ok,t83315_ok]
  decide +kernel
def t49220 : CertTree := (.branch false t83306 [(2,t83307),(5,t83308),(6,t83309),(9,t83310)])
theorem t49220_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,0,2,5,0] [] [] t49220 = true := by
  dsimp only [t49220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83306_ok,t83307_ok,t83308_ok,t83309_ok,t83310_ok]
  decide +kernel
def t49219 : CertTree := (.dual 10004 [(455,p 0x15294914a4154c931468c41852082902),(2727,p 0x15294914a4113463142908)] [])
theorem t49219_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,0,2,5,0] [] [] t49219 = true := by
  decide +kernel
def t49218 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t49218_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,0,2,5,0] [8] [] t49218 = true := by
  decide +kernel
def t49217 : CertTree := (.branch false t83301 [(2,t83302),(4,t83303),(5,t83304),(6,t83305)])
theorem t49217_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,0,2,5,8] [] [] t49217 = true := by
  dsimp only [t49217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83301_ok,t83302_ok,t83303_ok,t83304_ok,t83305_ok]
  decide +kernel
def t49216 : CertTree := (.dual 6 [(1,p 0x15294914a40a51c99a314824418820c2)] [])
theorem t49216_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,8,2,5,0] [] [] t49216 = true := by
  decide +kernel
def t49215 : CertTree := (.branch false t83296 [(2,t83297),(4,t83298),(6,t83299),(9,t83300)])
theorem t49215_ok : checkTreeNode 11 72 9 [1,3,0,6,0,8,0,2,5,0] [] [] t49215 = true := by
  dsimp only [t49215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83296_ok,t83297_ok,t83298_ok,t83299_ok,t83300_ok]
  decide +kernel
def t49214 : CertTree := (.branch false t83291 [(2,t83292),(5,t83293),(6,t83294),(9,t83295)])
theorem t49214_ok : checkTreeNode 11 72 9 [1,3,0,6,8,0,0,2,5,0] [] [] t49214 = true := by
  dsimp only [t49214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83291_ok,t83292_ok,t83293_ok,t83294_ok,t83295_ok]
  decide +kernel
def t49213 : CertTree := (.dual 10001 [(833,p 0x54a52452905533462903146),(834,p 0x54a52452904d13462902946)] [])
theorem t49213_ok : checkTreeNode 11 72 9 [1,3,8,6,0,0,0,2,5,0] [] [] t49213 = true := by
  decide +kernel
def t49212 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t49212_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,0,2,5,0] [8] [] t49212 = true := by
  decide +kernel
def t24955 : CertTree := (.branch false t49230 [(2,t49231),(3,t49232),(4,t49233),(5,t49234),(6,t49235)])
theorem t24955_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,0,2,5,6] [] [] t24955 = true := by
  dsimp only [t24955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49230_ok,t49231_ok,t49232_ok,t49233_ok,t49234_ok,t49235_ok]
  decide +kernel
def t24954 : CertTree := (.branch false t49224 [(2,t49225),(3,t49226),(4,t49227),(6,t49228),(9,t49229)])
theorem t24954_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,0,2,5,0] [] [] t24954 = true := by
  dsimp only [t24954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49224_ok,t49225_ok,t49226_ok,t49227_ok,t49228_ok,t49229_ok]
  decide +kernel
def t24953 : CertTree := (.branch false t49218 [(2,t49219),(3,t49220),(5,t49221),(6,t49222),(9,t49223)])
theorem t24953_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,0,2,5,0] [] [] t24953 = true := by
  dsimp only [t24953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49218_ok,t49219_ok,t49220_ok,t49221_ok,t49222_ok,t49223_ok]
  decide +kernel
def t24952 : CertTree := (.branch false t49212 [(2,t49213),(4,t49214),(5,t49215),(6,t49216),(9,t49217)])
theorem t24952_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,0,2,5,0] [] [] t24952 = true := by
  dsimp only [t24952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49212_ok,t49213_ok,t49214_ok,t49215_ok,t49216_ok,t49217_ok]
  decide +kernel
def t10052 : CertTree := (.advance 7 9 t24955)
theorem t10052_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,0,2,5,6] [] [] t10052 = true := by
  dsimp only [t10052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24955_ok]
  decide +kernel
def t10051 : CertTree := (.dual 9 [(1,p 0x2a5292294814a3933cb24418820c2),(1,p 0x15294914a40f34b1c318818c2),(2,p 0x294a162108)] [])
theorem t10051_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,6,2,5,0] [] [] t10051 = true := by
  decide +kernel
def t10050 : CertTree := (.advance 7 9 t24954)
theorem t10050_ok : checkTreeNode 11 72 7 [1,3,0,0,0,6,0,2,5,0] [] [] t10050 = true := by
  dsimp only [t10050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24954_ok]
  decide +kernel
def t10049 : CertTree := (.advance 7 9 t24953)
theorem t10049_ok : checkTreeNode 11 72 7 [1,3,0,0,6,0,0,2,5,0] [] [] t10049 = true := by
  dsimp only [t10049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24953_ok]
  decide +kernel
def t10048 : CertTree := (.advance 7 9 t24952)
theorem t10048_ok : checkTreeNode 11 72 7 [1,3,0,6,0,0,0,2,5,0] [] [] t10048 = true := by
  dsimp only [t10048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24952_ok]
  decide +kernel
def t10047 : CertTree := (.dual 10001 [(455,p 0x2a529229482a99a68841842082102),(227,p 0x2a529229482689a68841842082102),(454,p 0x15294914a41344d34420c2104),(1591,p 0x2a529229482269a2908),(228,p 0x2a529229481e69a2108),(227,p 0xa94a48a5206962108)] [])
theorem t10047_ok : checkTreeNode 11 72 7 [1,3,6,0,0,0,0,2,5,0] [] [] t10047 = true := by
  decide +kernel
def t10046 : CertTree := (.dual 30 [(1,p 0x54a524529055544f34518828c2),(2,p 0x54a52452905513cd2c418820c2),(2,p 0x54a52452903cf34b1c318818c2),(1,p 0x1529491e6962108),(9,p 0x5294)] [])
theorem t10046_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,0,2,5,0] [6] [] t10046 = true := by
  decide +kernel
def t3269 : CertTree := (.dual 30 [(1,p 0x2a52505554472906962882),(2,p 0x2a52505513c62905922082),(2,p 0x2a52503cf34529038e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t3269_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,0,2,0,3] [5] [] t3269 = true := by
  decide +kernel
def t3110 : CertTree := (.branch false t10046 [(2,t10047),(3,t10048),(4,t10049),(5,t10050),(6,t10051),(9,t10052)])
theorem t3110_ok : checkTreeNode 11 72 6 [1,3,0,0,0,0,0,2,5,0] [] [] t3110 = true := by
  dsimp only [t3110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10046_ok,t10047_ok,t10048_ok,t10049_ok,t10050_ok,t10051_ok,t10052_ok]
  decide +kernel
end Pure11L72
