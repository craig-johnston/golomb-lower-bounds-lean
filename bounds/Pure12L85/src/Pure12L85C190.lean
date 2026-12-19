import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208511 : CertTree := (.conflictDup 6 8 8 10)
theorem t208511_ok : checkTreeNode 12 85 16 [1,5,8,0,9,2,15,4,12,7,3] [] [] t208511 = true := by
  decide +kernel
def t208510 : CertTree := (.conflictDup 3 6 7 11)
theorem t208510_ok : checkTreeNode 12 85 16 [1,5,8,15,9,2,0,4,12,7,3] [] [] t208510 = true := by
  decide +kernel
def t208509 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208509_ok : checkTreeNode 12 85 16 [1,5,8,0,9,2,0,4,12,7,3] [15] [] t208509 = true := by
  decide +kernel
def t208508 : CertTree := (.conflictDup 1 4 8 11)
theorem t208508_ok : checkTreeNode 12 85 16 [1,5,8,12,9,2,0,4,15,7,3] [] [] t208508 = true := by
  decide +kernel
def t208507 : CertTree := (.conflictDup 3 5 5 8)
theorem t208507_ok : checkTreeNode 12 85 16 [1,5,8,12,9,2,15,4,0,7,3] [] [] t208507 = true := by
  decide +kernel
def t208506 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t208506_ok : checkTreeNode 12 85 16 [1,5,8,12,9,2,0,4,0,7,3] [15] [] t208506 = true := by
  decide +kernel
def t202454 : CertTree := (.conflictDup 1 4 7 10)
theorem t202454_ok : checkTreeNode 12 85 15 [1,5,12,8,0,2,9,4,14,7,3] [] [] t202454 = true := by
  decide +kernel
def t202453 : CertTree := (.conflictDup 1 4 4 7)
theorem t202453_ok : checkTreeNode 12 85 15 [1,5,12,8,14,2,9,4,0,7,3] [] [] t202453 = true := by
  decide +kernel
def t202452 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t202452_ok : checkTreeNode 12 85 15 [1,5,12,8,0,2,9,4,0,7,3] [14] [] t202452 = true := by
  decide +kernel
def t202451 : CertTree := (.branch false t208509 [(3,t208510),(6,t208511)])
theorem t202451_ok : checkTreeNode 12 85 15 [1,5,8,0,9,2,0,4,12,7,3] [] [] t202451 = true := by
  dsimp only [t202451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208509_ok,t208510_ok,t208511_ok]
  decide +kernel
def t202450 : CertTree := (.branch false t208506 [(6,t208507),(8,t208508)])
theorem t202450_ok : checkTreeNode 12 85 15 [1,5,8,12,9,2,0,4,0,7,3] [] [] t202450 = true := by
  dsimp only [t202450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208506_ok,t208507_ok,t208508_ok]
  decide +kernel
def t202449 : CertTree := (.conflictDup 6 8 8 10)
theorem t202449_ok : checkTreeNode 12 85 15 [1,5,11,0,7,2,14,4,8,10,3] [] [] t202449 = true := by
  decide +kernel
def t202448 : CertTree := (.conflictDup 3 5 8 11)
theorem t202448_ok : checkTreeNode 12 85 15 [1,5,11,14,7,2,0,4,8,10,3] [] [] t202448 = true := by
  decide +kernel
def t202447 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t202447_ok : checkTreeNode 12 85 15 [1,5,11,0,7,2,0,4,8,10,3] [14] [] t202447 = true := by
  decide +kernel
def t188798 : CertTree := (.branch false t202452 [(4,t202453),(8,t202454)])
theorem t188798_ok : checkTreeNode 12 85 14 [1,5,12,8,0,2,9,4,0,7,3] [] [] t188798 = true := by
  dsimp only [t188798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202452_ok,t202453_ok,t202454_ok]
  decide +kernel
def t188797 : CertTree := (.advance 0 3 t202451)
theorem t188797_ok : checkTreeNode 12 85 14 [1,5,8,0,9,2,0,4,12,7,3] [] [] t188797 = true := by
  dsimp only [t188797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202451_ok]
  decide +kernel
def t188796 : CertTree := (.advance 0 3 t202450)
theorem t188796_ok : checkTreeNode 12 85 14 [1,5,8,12,9,2,0,4,0,7,3] [] [] t188796 = true := by
  dsimp only [t188796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202450_ok]
  decide +kernel
def t188795 : CertTree := (.conflictDup 3 5 6 8)
theorem t188795_ok : checkTreeNode 12 85 14 [1,5,0,10,7,2,13,4,12,8,3] [] [] t188795 = true := by
  decide +kernel
def t188794 : CertTree := (.conflictDup 2 4 8 11)
theorem t188794_ok : checkTreeNode 12 85 14 [1,5,13,10,7,2,0,4,12,8,3] [] [] t188794 = true := by
  decide +kernel
def t188793 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188793_ok : checkTreeNode 12 85 14 [1,5,0,10,7,2,0,4,12,8,3] [13] [] t188793 = true := by
  decide +kernel
def t188792 : CertTree := (.branch false t202447 [(3,t202448),(6,t202449)])
theorem t188792_ok : checkTreeNode 12 85 14 [1,5,11,0,7,2,0,4,8,10,3] [] [] t188792 = true := by
  dsimp only [t188792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202447_ok,t202448_ok,t202449_ok]
  decide +kernel
def t188791 : CertTree := (.conflictDup 4 7 8 11)
theorem t188791_ok : checkTreeNode 12 85 14 [1,5,10,0,7,2,13,4,8,11,3] [] [] t188791 = true := by
  decide +kernel
def t188790 : CertTree := (.conflictDup 3 6 8 11)
theorem t188790_ok : checkTreeNode 12 85 14 [1,5,10,13,7,2,0,4,8,11,3] [] [] t188790 = true := by
  decide +kernel
def t188789 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188789_ok : checkTreeNode 12 85 14 [1,5,10,0,7,2,0,4,8,11,3] [13] [] t188789 = true := by
  decide +kernel
def t162054 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t162054_ok : checkTreeNode 12 85 13 [1,5,0,8,0,2,9,4,12,7,3] [] [] t162054 = true := by
  decide +kernel
def t162053 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t162053_ok : checkTreeNode 12 85 13 [1,5,0,8,12,2,9,4,0,7,3] [] [] t162053 = true := by
  decide +kernel
def t162052 : CertTree := (.advance 6 8 t188798)
theorem t162052_ok : checkTreeNode 12 85 13 [1,5,12,8,0,2,9,4,0,7,3] [] [] t162052 = true := by
  dsimp only [t162052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188798_ok]
  decide +kernel
def t162051 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162051_ok : checkTreeNode 12 85 13 [1,5,0,8,0,2,9,4,0,7,3] [12] [] t162051 = true := by
  decide +kernel
def t162050 : CertTree := (.conflictDup 3 6 8 10)
theorem t162050_ok : checkTreeNode 12 85 13 [1,5,0,8,9,2,0,4,12,7,3] [] [] t162050 = true := by
  decide +kernel
def t162049 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t162049_ok : checkTreeNode 12 85 13 [1,5,0,8,9,2,12,4,0,7,3] [] [] t162049 = true := by
  decide +kernel
def t162048 : CertTree := (.conflictDup 1 3 3 5)
theorem t162048_ok : checkTreeNode 12 85 13 [1,5,12,8,9,2,0,4,0,7,3] [] [] t162048 = true := by
  decide +kernel
def t162047 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t162047_ok : checkTreeNode 12 85 13 [1,5,0,8,9,2,0,4,0,7,3] [12] [] t162047 = true := by
  decide +kernel
def t162046 : CertTree := (.advance 1 3 t188797)
theorem t162046_ok : checkTreeNode 12 85 13 [1,5,8,0,9,2,0,4,12,7,3] [] [] t162046 = true := by
  dsimp only [t162046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188797_ok]
  decide +kernel
def t162045 : CertTree := (.conflictDup 0 3 5 7)
theorem t162045_ok : checkTreeNode 12 85 13 [1,5,8,0,9,2,12,4,0,7,3] [] [] t162045 = true := by
  decide +kernel
def t162044 : CertTree := (.advance 1 3 t188796)
theorem t162044_ok : checkTreeNode 12 85 13 [1,5,8,12,9,2,0,4,0,7,3] [] [] t162044 = true := by
  dsimp only [t162044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188796_ok]
  decide +kernel
def t162043 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t162043_ok : checkTreeNode 12 85 13 [1,5,8,0,9,2,0,4,0,7,3] [12] [] t162043 = true := by
  decide +kernel
def t162042 : CertTree := (.conflictDup 4 7 8 11)
theorem t162042_ok : checkTreeNode 12 85 13 [1,5,0,0,7,2,12,4,10,8,3] [] [] t162042 = true := by
  decide +kernel
def t162041 : CertTree := (.conflictDup 3 6 8 11)
theorem t162041_ok : checkTreeNode 12 85 13 [1,5,0,12,7,2,0,4,10,8,3] [] [] t162041 = true := by
  decide +kernel
def t162040 : CertTree := (.conflictDup 0 3 8 10)
theorem t162040_ok : checkTreeNode 12 85 13 [1,5,12,0,7,2,0,4,10,8,3] [] [] t162040 = true := by
  decide +kernel
def t162039 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t162039_ok : checkTreeNode 12 85 13 [1,5,0,0,7,2,0,4,10,8,3] [12] [] t162039 = true := by
  decide +kernel
def t162038 : CertTree := (.branch false t188793 [(2,t188794),(6,t188795)])
theorem t162038_ok : checkTreeNode 12 85 13 [1,5,0,10,7,2,0,4,12,8,3] [] [] t162038 = true := by
  dsimp only [t162038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188793_ok,t188794_ok,t188795_ok]
  decide +kernel
def t162037 : CertTree := (.dual 34 [(2,p 0x172d2816938a498524a34618830c2),(1,p 0x5cb4a0524e34518828c2)] [])
theorem t162037_ok : checkTreeNode 12 85 13 [1,5,0,10,7,2,12,4,0,8,3] [] [] t162037 = true := by
  decide +kernel
def t162036 : CertTree := (.conflictDup 1 3 3 5)
theorem t162036_ok : checkTreeNode 12 85 13 [1,5,12,10,7,2,0,4,0,8,3] [] [] t162036 = true := by
  decide +kernel
def t162035 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t162035_ok : checkTreeNode 12 85 13 [1,5,0,10,7,2,0,4,0,8,3] [12] [] t162035 = true := by
  decide +kernel
def t162034 : CertTree := (.conflictDup 0 3 7 9)
theorem t162034_ok : checkTreeNode 12 85 13 [1,5,10,0,7,2,0,4,12,8,3] [] [] t162034 = true := by
  decide +kernel
def t162033 : CertTree := (.conflictDup 0 3 6 8)
theorem t162033_ok : checkTreeNode 12 85 13 [1,5,10,0,7,2,12,4,0,8,3] [] [] t162033 = true := by
  decide +kernel
def t162032 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t162032_ok : checkTreeNode 12 85 13 [1,5,10,12,7,2,0,4,0,8,3] [] [] t162032 = true := by
  decide +kernel
def t162031 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t162031_ok : checkTreeNode 12 85 13 [1,5,10,0,7,2,0,4,0,8,3] [12] [] t162031 = true := by
  decide +kernel
def t162030 : CertTree := (.advance 9 11 t188792)
theorem t162030_ok : checkTreeNode 12 85 13 [1,5,11,0,7,2,0,4,8,10,3] [] [] t162030 = true := by
  dsimp only [t162030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188792_ok]
  decide +kernel
def t162029 : CertTree := (.branch false t188789 [(3,t188790),(6,t188791)])
theorem t162029_ok : checkTreeNode 12 85 13 [1,5,10,0,7,2,0,4,8,11,3] [] [] t162029 = true := by
  dsimp only [t162029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188789_ok,t188790_ok,t188791_ok]
  decide +kernel
def t124019 : CertTree := (.conflictDup 2 4 7 9)
theorem t124019_ok : checkTreeNode 12 85 12 [1,7,5,10,0,2,0,4,11,6,3] [] [] t124019 = true := by
  decide +kernel
def t124018 : CertTree := (.conflictDup 2 4 6 8)
theorem t124018_ok : checkTreeNode 12 85 12 [1,7,5,10,0,2,11,4,0,6,3] [] [] t124018 = true := by
  decide +kernel
def t124017 : CertTree := (.conflictDup 0 3 4 6)
theorem t124017_ok : checkTreeNode 12 85 12 [1,7,5,10,11,2,0,4,0,6,3] [] [] t124017 = true := by
  decide +kernel
def t124016 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124016_ok : checkTreeNode 12 85 12 [1,7,5,10,0,2,0,4,0,6,3] [11] [] t124016 = true := by
  decide +kernel
def t124015 : CertTree := (.branch false t162051 [(2,t162052),(4,t162053),(8,t162054)])
theorem t124015_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,9,4,0,7,3] [] [] t124015 = true := by
  dsimp only [t124015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162051_ok,t162052_ok,t162053_ok,t162054_ok]
  decide +kernel
def t124014 : CertTree := (.branch false t162047 [(2,t162048),(6,t162049),(8,t162050)])
theorem t124014_ok : checkTreeNode 12 85 12 [1,5,0,8,9,2,0,4,0,7,3] [] [] t124014 = true := by
  dsimp only [t124014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162047_ok,t162048_ok,t162049_ok,t162050_ok]
  decide +kernel
def t124013 : CertTree := (.conflictDup 1 4 7 10)
theorem t124013_ok : checkTreeNode 12 85 12 [1,5,9,8,0,2,0,4,11,7,3] [] [] t124013 = true := by
  decide +kernel
def t124012 : CertTree := (.conflictDup 0 3 6 8)
theorem t124012_ok : checkTreeNode 12 85 12 [1,5,9,8,0,2,11,4,0,7,3] [] [] t124012 = true := by
  decide +kernel
def t124011 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t124011_ok : checkTreeNode 12 85 12 [1,5,9,8,11,2,0,4,0,7,3] [] [] t124011 = true := by
  decide +kernel
def t124010 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124010_ok : checkTreeNode 12 85 12 [1,5,9,8,0,2,0,4,0,7,3] [11] [] t124010 = true := by
  decide +kernel
def t124009 : CertTree := (.branch false t162043 [(3,t162044),(6,t162045),(8,t162046)])
theorem t124009_ok : checkTreeNode 12 85 12 [1,5,8,0,9,2,0,4,0,7,3] [] [] t124009 = true := by
  dsimp only [t124009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162043_ok,t162044_ok,t162045_ok,t162046_ok]
  decide +kernel
def t124008 : CertTree := (.conflictDup 1 4 7 10)
theorem t124008_ok : checkTreeNode 12 85 12 [1,5,8,9,0,2,0,4,11,7,3] [] [] t124008 = true := by
  decide +kernel
def t124007 : CertTree := (.conflictDup 2 4 5 8)
theorem t124007_ok : checkTreeNode 12 85 12 [1,5,8,9,0,2,11,4,0,7,3] [] [] t124007 = true := by
  decide +kernel
def t124006 : CertTree := (.conflictDup 1 3 4 6)
theorem t124006_ok : checkTreeNode 12 85 12 [1,5,8,9,11,2,0,4,0,7,3] [] [] t124006 = true := by
  decide +kernel
def t124005 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124005_ok : checkTreeNode 12 85 12 [1,5,8,9,0,2,0,4,0,7,3] [11] [] t124005 = true := by
  decide +kernel
def t124004 : CertTree := (.branch false t162039 [(2,t162040),(3,t162041),(6,t162042)])
theorem t124004_ok : checkTreeNode 12 85 12 [1,5,0,0,7,2,0,4,10,8,3] [] [] t124004 = true := by
  dsimp only [t124004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162039_ok,t162040_ok,t162041_ok,t162042_ok]
  decide +kernel
def t124003 : CertTree := (.branch false t162035 [(2,t162036),(6,t162037),(8,t162038)])
theorem t124003_ok : checkTreeNode 12 85 12 [1,5,0,10,7,2,0,4,0,8,3] [] [] t124003 = true := by
  dsimp only [t124003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162035_ok,t162036_ok,t162037_ok,t162038_ok]
  decide +kernel
def t124002 : CertTree := (.branch false t162031 [(3,t162032),(6,t162033),(8,t162034)])
theorem t124002_ok : checkTreeNode 12 85 12 [1,5,10,0,7,2,0,4,0,8,3] [] [] t124002 = true := by
  dsimp only [t124002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162031_ok,t162032_ok,t162033_ok,t162034_ok]
  decide +kernel
def t124001 : CertTree := (.conflictDup 5 7 9 11)
theorem t124001_ok : checkTreeNode 12 85 12 [1,5,0,0,7,2,11,4,8,10,3] [] [] t124001 = true := by
  decide +kernel
def t124000 : CertTree := (.conflictDup 3 5 8 10)
theorem t124000_ok : checkTreeNode 12 85 12 [1,5,0,11,7,2,0,4,8,10,3] [] [] t124000 = true := by
  decide +kernel
def t123999 : CertTree := (.advance 7 9 t162030)
theorem t123999_ok : checkTreeNode 12 85 12 [1,5,11,0,7,2,0,4,8,10,3] [] [] t123999 = true := by
  dsimp only [t123999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162030_ok]
  decide +kernel
def t123998 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123998_ok : checkTreeNode 12 85 12 [1,5,0,0,7,2,0,4,8,10,3] [11] [] t123998 = true := by
  decide +kernel
def t123997 : CertTree := (.advance 7 9 t162029)
theorem t123997_ok : checkTreeNode 12 85 12 [1,5,10,0,7,2,0,4,8,11,3] [] [] t123997 = true := by
  dsimp only [t123997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162029_ok]
  decide +kernel
def t123996 : CertTree := (.conflictDup 1 3 6 8)
theorem t123996_ok : checkTreeNode 12 85 12 [1,5,10,0,7,2,11,4,8,0,3] [] [] t123996 = true := by
  decide +kernel
def t123995 : CertTree := (.dual 9999 [(417,p 0xb96a48b520b96730939441c8),(416,p 0xb96a48b520992730839439c8)] [])
theorem t123995_ok : checkTreeNode 12 85 12 [1,5,10,11,7,2,0,4,8,0,3] [] [] t123995 = true := by
  decide +kernel
def t123994 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t123994_ok : checkTreeNode 12 85 12 [1,5,10,0,7,2,0,4,8,0,3] [11] [] t123994 = true := by
  decide +kernel
def t86996 : CertTree := (.dual 8 [(1,p 0x1120e61a68841842082102),(2,p 0xf1ce61a2108)] [])
theorem t86996_ok : checkTreeNode 12 85 11 [1,7,5,0,0,2,0,4,10,6,3] [] [] t86996 = true := by
  decide +kernel
def t86995 : CertTree := (.conflictDup 1 3 5 7)
theorem t86995_ok : checkTreeNode 12 85 11 [1,7,5,0,0,2,10,4,0,6,3] [] [] t86995 = true := by
  decide +kernel
def t86994 : CertTree := (.conflictDup 1 3 4 6)
theorem t86994_ok : checkTreeNode 12 85 11 [1,7,5,0,10,2,0,4,0,6,3] [] [] t86994 = true := by
  decide +kernel
def t86993 : CertTree := (.branch false t124016 [(4,t124017),(6,t124018),(8,t124019)])
theorem t86993_ok : checkTreeNode 12 85 11 [1,7,5,10,0,2,0,4,0,6,3] [] [] t86993 = true := by
  dsimp only [t86993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124016_ok,t124017_ok,t124018_ok,t124019_ok]
  decide +kernel
def t86992 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t86992_ok : checkTreeNode 12 85 11 [1,7,5,0,0,2,0,4,0,6,3] [10] [] t86992 = true := by
  decide +kernel
def t86991 : CertTree := (.advance 5 7 t124015)
theorem t86991_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,9,4,0,7,3] [] [] t86991 = true := by
  dsimp only [t86991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124015_ok]
  decide +kernel
def t86990 : CertTree := (.advance 4 6 t124014)
theorem t86990_ok : checkTreeNode 12 85 11 [1,5,0,8,9,2,0,4,0,7,3] [] [] t86990 = true := by
  dsimp only [t86990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124014_ok]
  decide +kernel
def t86989 : CertTree := (.branch false t124010 [(4,t124011),(6,t124012),(8,t124013)])
theorem t86989_ok : checkTreeNode 12 85 11 [1,5,9,8,0,2,0,4,0,7,3] [] [] t86989 = true := by
  dsimp only [t86989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124010_ok,t124011_ok,t124012_ok,t124013_ok]
  decide +kernel
def t86988 : CertTree := (.advance 4 6 t124009)
theorem t86988_ok : checkTreeNode 12 85 11 [1,5,8,0,9,2,0,4,0,7,3] [] [] t86988 = true := by
  dsimp only [t86988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124009_ok]
  decide +kernel
def t86987 : CertTree := (.branch false t124005 [(4,t124006),(6,t124007),(8,t124008)])
theorem t86987_ok : checkTreeNode 12 85 11 [1,5,8,9,0,2,0,4,0,7,3] [] [] t86987 = true := by
  dsimp only [t86987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124005_ok,t124006_ok,t124007_ok,t124008_ok]
  decide +kernel
def t86986 : CertTree := (.advance 9 11 t124004)
theorem t86986_ok : checkTreeNode 12 85 11 [1,5,0,0,7,2,0,4,10,8,3] [] [] t86986 = true := by
  dsimp only [t86986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124004_ok]
  decide +kernel
def t86985 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t86985_ok : checkTreeNode 12 85 11 [1,5,0,0,7,2,10,4,0,8,3] [] [] t86985 = true := by
  decide +kernel
def t86984 : CertTree := (.advance 9 11 t124003)
theorem t86984_ok : checkTreeNode 12 85 11 [1,5,0,10,7,2,0,4,0,8,3] [] [] t86984 = true := by
  dsimp only [t86984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124003_ok]
  decide +kernel
def t86983 : CertTree := (.advance 9 11 t124002)
theorem t86983_ok : checkTreeNode 12 85 11 [1,5,10,0,7,2,0,4,0,8,3] [] [] t86983 = true := by
  dsimp only [t86983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124002_ok]
  decide +kernel
def t86982 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t86982_ok : checkTreeNode 12 85 11 [1,5,0,0,7,2,0,4,0,8,3] [10] [] t86982 = true := by
  decide +kernel
def t86981 : CertTree := (.branch false t123998 [(2,t123999),(3,t124000),(6,t124001)])
theorem t86981_ok : checkTreeNode 12 85 11 [1,5,0,0,7,2,0,4,8,10,3] [] [] t86981 = true := by
  dsimp only [t86981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123998_ok,t123999_ok,t124000_ok,t124001_ok]
  decide +kernel
def t86980 : CertTree := (.conflictDup 5 7 7 9)
theorem t86980_ok : checkTreeNode 12 85 11 [1,5,0,0,7,2,10,4,8,0,3] [] [] t86980 = true := by
  decide +kernel
def t86979 : CertTree := (.dual 9997 [(625,p 0xb96a48b520b92730939441c834618830c2),(208,p 0xb96a48b520992730839439c834618830c2)] [])
theorem t86979_ok : checkTreeNode 12 85 11 [1,5,0,10,7,2,0,4,8,0,3] [] [] t86979 = true := by
  decide +kernel
def t86978 : CertTree := (.branch false t123994 [(3,t123995),(6,t123996),(9,t123997)])
theorem t86978_ok : checkTreeNode 12 85 11 [1,5,10,0,7,2,0,4,8,0,3] [] [] t86978 = true := by
  dsimp only [t86978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123994_ok,t123995_ok,t123996_ok,t123997_ok]
  decide +kernel
def t86977 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t86977_ok : checkTreeNode 12 85 11 [1,5,0,0,7,2,0,4,8,0,3] [10] [] t86977 = true := by
  decide +kernel
def t86976 : CertTree := (.conflictDup 1 3 9 11)
theorem t86976_ok : checkTreeNode 12 85 11 [1,5,8,0,7,2,0,4,0,10,3] [] [] t86976 = true := by
  decide +kernel
def t86975 : CertTree := (.conflictDup 0 3 7 9)
theorem t86975_ok : checkTreeNode 12 85 11 [1,5,8,0,7,2,0,4,10,0,3] [] [] t86975 = true := by
  decide +kernel
def t86974 : CertTree := (.conflictDup 0 3 6 8)
theorem t86974_ok : checkTreeNode 12 85 11 [1,5,8,0,7,2,10,4,0,0,3] [] [] t86974 = true := by
  decide +kernel
def t86973 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t86973_ok : checkTreeNode 12 85 11 [1,5,8,10,7,2,0,4,0,0,3] [] [] t86973 = true := by
  decide +kernel
def t86972 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t86972_ok : checkTreeNode 12 85 11 [1,5,8,0,7,2,0,4,0,0,3] [10] [] t86972 = true := by
  decide +kernel
def t86971 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t86971_ok : checkTreeNode 12 85 11 [1,5,0,7,0,2,10,4,9,8,3] [] [] t86971 = true := by
  decide +kernel
def t86970 : CertTree := (.conflictDup 3 5 8 10)
theorem t86970_ok : checkTreeNode 12 85 11 [1,5,0,7,10,2,0,4,9,8,3] [] [] t86970 = true := by
  decide +kernel
def t86969 : CertTree := (.conflictDup 2 4 8 10)
theorem t86969_ok : checkTreeNode 12 85 11 [1,5,10,7,0,2,0,4,9,8,3] [] [] t86969 = true := by
  decide +kernel
def t86968 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86968_ok : checkTreeNode 12 85 11 [1,5,0,7,0,2,0,4,9,8,3] [10] [] t86968 = true := by
  decide +kernel
def t86967 : CertTree := (.conflictDup 3 6 8 10)
theorem t86967_ok : checkTreeNode 12 85 11 [1,5,0,7,9,2,0,4,8,10,3] [] [] t86967 = true := by
  decide +kernel
def t86966 : CertTree := (.conflictDup 5 7 7 9)
theorem t86966_ok : checkTreeNode 12 85 11 [1,5,0,7,9,2,10,4,8,0,3] [] [] t86966 = true := by
  decide +kernel
def t86965 : CertTree := (.conflictDup 0 3 3 5)
theorem t86965_ok : checkTreeNode 12 85 11 [1,5,10,7,9,2,0,4,8,0,3] [] [] t86965 = true := by
  decide +kernel
def t86964 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t86964_ok : checkTreeNode 12 85 11 [1,5,0,7,9,2,0,4,8,0,3] [10] [] t86964 = true := by
  decide +kernel
def t51077 : CertTree := (.branch false t86992 [(3,t86993),(4,t86994),(6,t86995),(8,t86996)])
theorem t51077_ok : checkTreeNode 12 85 10 [1,7,5,0,0,2,0,4,0,6,3] [] [] t51077 = true := by
  dsimp only [t51077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86992_ok,t86993_ok,t86994_ok,t86995_ok,t86996_ok]
  decide +kernel
def t51076 : CertTree := (.conflictDup 0 3 9 11)
theorem t51076_ok : checkTreeNode 12 85 10 [1,6,5,0,8,2,0,4,0,9,3] [] [] t51076 = true := by
  decide +kernel
def t51075 : CertTree := (.dual 8 [(1,p 0xb96a48b520992730839468c41842082102),(2,p 0x5294)] [])
theorem t51075_ok : checkTreeNode 12 85 10 [1,6,5,0,8,2,0,4,9,0,3] [] [] t51075 = true := by
  decide +kernel
def t51074 : CertTree := (.conflictDup 1 3 5 7)
theorem t51074_ok : checkTreeNode 12 85 10 [1,6,5,0,8,2,9,4,0,0,3] [] [] t51074 = true := by
  decide +kernel
def t51073 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t51073_ok : checkTreeNode 12 85 10 [1,6,5,9,8,2,0,4,0,0,3] [] [] t51073 = true := by
  decide +kernel
def t51072 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t51072_ok : checkTreeNode 12 85 10 [1,6,5,0,8,2,0,4,0,0,3] [9] [] t51072 = true := by
  decide +kernel
def t51071 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t51071_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,4,9,7,3] [] [] t51071 = true := by
  decide +kernel
def t51070 : CertTree := (.advance 9 11 t86991)
theorem t51070_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,9,4,0,7,3] [] [] t51070 = true := by
  dsimp only [t51070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86991_ok]
  decide +kernel
def t51069 : CertTree := (.advance 9 11 t86990)
theorem t51069_ok : checkTreeNode 12 85 10 [1,5,0,8,9,2,0,4,0,7,3] [] [] t51069 = true := by
  dsimp only [t51069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86990_ok]
  decide +kernel
def t51068 : CertTree := (.advance 9 11 t86989)
theorem t51068_ok : checkTreeNode 12 85 10 [1,5,9,8,0,2,0,4,0,7,3] [] [] t51068 = true := by
  dsimp only [t51068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86989_ok]
  decide +kernel
def t51067 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t51067_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,4,0,7,3] [9] [] t51067 = true := by
  decide +kernel
def t51066 : CertTree := (.conflictDup 1 3 7 9)
theorem t51066_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,0,4,9,7,3] [] [] t51066 = true := by
  decide +kernel
def t51065 : CertTree := (.conflictDup 1 3 6 8)
theorem t51065_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,9,4,0,7,3] [] [] t51065 = true := by
  decide +kernel
def t51064 : CertTree := (.advance 9 11 t86988)
theorem t51064_ok : checkTreeNode 12 85 10 [1,5,8,0,9,2,0,4,0,7,3] [] [] t51064 = true := by
  dsimp only [t51064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86988_ok]
  decide +kernel
def t51063 : CertTree := (.advance 9 11 t86987)
theorem t51063_ok : checkTreeNode 12 85 10 [1,5,8,9,0,2,0,4,0,7,3] [] [] t51063 = true := by
  dsimp only [t51063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86987_ok]
  decide +kernel
def t51062 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t51062_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,0,4,0,7,3] [9] [] t51062 = true := by
  decide +kernel
def t51061 : CertTree := (.dual 4 [(1,p 0x890730d24318818c2)] [])
theorem t51061_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,0,4,7,9,3] [] [] t51061 = true := by
  decide +kernel
def t51060 : CertTree := (.conflictDup 5 7 7 9)
theorem t51060_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,9,4,7,0,3] [] [] t51060 = true := by
  decide +kernel
def t51059 : CertTree := (.dual 9998 [(833,p 0xb96a48b520b92730839441c834618830c2),(3334,p 0x5294)] [])
theorem t51059_ok : checkTreeNode 12 85 10 [1,5,0,9,8,2,0,4,7,0,3] [] [] t51059 = true := by
  decide +kernel
def t51058 : CertTree := (.dual 8 [(1,p 0xb96a48b520992730839468c41842082102),(2,p 0x5294)] [])
theorem t51058_ok : checkTreeNode 12 85 10 [1,5,9,0,8,2,0,4,7,0,3] [] [] t51058 = true := by
  decide +kernel
def t51057 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t51057_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,0,4,7,0,3] [9] [] t51057 = true := by
  decide +kernel
def t51056 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t51056_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,4,7,9,3] [] [] t51056 = true := by
  decide +kernel
def t51055 : CertTree := (.conflictDup 5 7 7 9)
theorem t51055_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,9,4,7,0,3] [] [] t51055 = true := by
  decide +kernel
def t51054 : CertTree := (.conflictDup 4 6 7 9)
theorem t51054_ok : checkTreeNode 12 85 10 [1,5,0,8,9,2,0,4,7,0,3] [] [] t51054 = true := by
  decide +kernel
def t51053 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t51053_ok : checkTreeNode 12 85 10 [1,5,9,8,0,2,0,4,7,0,3] [] [] t51053 = true := by
  decide +kernel
def t51052 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t51052_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,4,7,0,3] [9] [] t51052 = true := by
  decide +kernel
def t51051 : CertTree := (.dual 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] [])
theorem t51051_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,0,4,7,9,3] [] [] t51051 = true := by
  decide +kernel
def t51050 : CertTree := (.conflictDup 5 7 7 9)
theorem t51050_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,9,4,7,0,3] [] [] t51050 = true := by
  decide +kernel
def t51049 : CertTree := (.conflictDup 4 6 7 9)
theorem t51049_ok : checkTreeNode 12 85 10 [1,5,8,0,9,2,0,4,7,0,3] [] [] t51049 = true := by
  decide +kernel
def t51048 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t51048_ok : checkTreeNode 12 85 10 [1,5,8,9,0,2,0,4,7,0,3] [] [] t51048 = true := by
  decide +kernel
def t51047 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t51047_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,0,4,7,0,3] [9] [] t51047 = true := by
  decide +kernel
def t51046 : CertTree := (.branch false t86982 [(2,t86983),(3,t86984),(6,t86985),(8,t86986)])
theorem t51046_ok : checkTreeNode 12 85 10 [1,5,0,0,7,2,0,4,0,8,3] [] [] t51046 = true := by
  dsimp only [t51046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86982_ok,t86983_ok,t86984_ok,t86985_ok,t86986_ok]
  decide +kernel
def t51045 : CertTree := (.branch false t86977 [(2,t86978),(3,t86979),(6,t86980),(9,t86981)])
theorem t51045_ok : checkTreeNode 12 85 10 [1,5,0,0,7,2,0,4,8,0,3] [] [] t51045 = true := by
  dsimp only [t51045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86977_ok,t86978_ok,t86979_ok,t86980_ok,t86981_ok]
  decide +kernel
def t51044 : CertTree := (.branch false t86972 [(3,t86973),(6,t86974),(8,t86975),(9,t86976)])
theorem t51044_ok : checkTreeNode 12 85 10 [1,5,8,0,7,2,0,4,0,0,3] [] [] t51044 = true := by
  dsimp only [t51044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86972_ok,t86973_ok,t86974_ok,t86975_ok,t86976_ok]
  decide +kernel
def t51043 : CertTree := (.branch false t86968 [(2,t86969),(4,t86970),(6,t86971)])
theorem t51043_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,0,4,9,8,3] [] [] t51043 = true := by
  dsimp only [t51043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86968_ok,t86969_ok,t86970_ok,t86971_ok]
  decide +kernel
def t51042 : CertTree := (.conflictDup 5 7 9 11)
theorem t51042_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,9,4,0,8,3] [] [] t51042 = true := by
  decide +kernel
def t51041 : CertTree := (.conflictDup 4 6 9 11)
theorem t51041_ok : checkTreeNode 12 85 10 [1,5,0,7,9,2,0,4,0,8,3] [] [] t51041 = true := by
  decide +kernel
def t51040 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t51040_ok : checkTreeNode 12 85 10 [1,5,9,7,0,2,0,4,0,8,3] [] [] t51040 = true := by
  decide +kernel
def t51039 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t51039_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,0,4,0,8,3] [9] [] t51039 = true := by
  decide +kernel
def t51038 : CertTree := (.conflictDup 7 9 9 11)
theorem t51038_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,0,4,8,9,3] [] [] t51038 = true := by
  decide +kernel
def t51037 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t51037_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,9,4,8,0,3] [] [] t51037 = true := by
  decide +kernel
def t51036 : CertTree := (.branch false t86964 [(2,t86965),(6,t86966),(9,t86967)])
theorem t51036_ok : checkTreeNode 12 85 10 [1,5,0,7,9,2,0,4,8,0,3] [] [] t51036 = true := by
  dsimp only [t51036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86964_ok,t86965_ok,t86966_ok,t86967_ok]
  decide +kernel
def t51035 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t51035_ok : checkTreeNode 12 85 10 [1,5,9,7,0,2,0,4,8,0,3] [] [] t51035 = true := by
  decide +kernel
def t51034 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t51034_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,0,4,8,0,3] [9] [] t51034 = true := by
  decide +kernel
def t51033 : CertTree := (.conflictDup 0 3 7 9)
theorem t51033_ok : checkTreeNode 12 85 10 [1,5,7,0,0,2,0,4,9,8,3] [] [] t51033 = true := by
  decide +kernel
def t51032 : CertTree := (.conflictDup 5 7 9 11)
theorem t51032_ok : checkTreeNode 12 85 10 [1,5,7,0,0,2,9,4,0,8,3] [] [] t51032 = true := by
  decide +kernel
def t51031 : CertTree := (.conflictDup 4 6 9 11)
theorem t51031_ok : checkTreeNode 12 85 10 [1,5,7,0,9,2,0,4,0,8,3] [] [] t51031 = true := by
  decide +kernel
def t51030 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t51030_ok : checkTreeNode 12 85 10 [1,5,7,9,0,2,0,4,0,8,3] [] [] t51030 = true := by
  decide +kernel
def t51029 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t51029_ok : checkTreeNode 12 85 10 [1,5,7,0,0,2,0,4,0,8,3] [9] [] t51029 = true := by
  decide +kernel
def t51028 : CertTree := (.conflictDup 1 3 9 11)
theorem t51028_ok : checkTreeNode 12 85 10 [1,5,7,0,8,2,0,4,0,9,3] [] [] t51028 = true := by
  decide +kernel
def t51027 : CertTree := (.conflictDup 0 3 7 9)
theorem t51027_ok : checkTreeNode 12 85 10 [1,5,7,0,8,2,0,4,9,0,3] [] [] t51027 = true := by
  decide +kernel
def t51026 : CertTree := (.conflictDup 0 3 6 8)
theorem t51026_ok : checkTreeNode 12 85 10 [1,5,7,0,8,2,9,4,0,0,3] [] [] t51026 = true := by
  decide +kernel
def t51025 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t51025_ok : checkTreeNode 12 85 10 [1,5,7,9,8,2,0,4,0,0,3] [] [] t51025 = true := by
  decide +kernel
def t51024 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t51024_ok : checkTreeNode 12 85 10 [1,5,7,0,8,2,0,4,0,0,3] [9] [] t51024 = true := by
  decide +kernel
def t26720 : CertTree := (.conflictDup 2 4 7 9)
theorem t26720_ok : checkTreeNode 12 85 9 [1,0,5,7,0,2,0,4,8,6,3] [] [] t26720 = true := by
  decide +kernel
def t26719 : CertTree := (.conflictDup 2 4 6 8)
theorem t26719_ok : checkTreeNode 12 85 9 [1,0,5,7,0,2,8,4,0,6,3] [] [] t26719 = true := by
  decide +kernel
def t26718 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t26718_ok : checkTreeNode 12 85 9 [1,0,5,7,8,2,0,4,0,6,3] [] [] t26718 = true := by
  decide +kernel
def t26717 : CertTree := (.conflictDup 0 2 9 11)
theorem t26717_ok : checkTreeNode 12 85 9 [1,8,5,7,0,2,0,4,0,6,3] [] [] t26717 = true := by
  decide +kernel
def t26716 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t26716_ok : checkTreeNode 12 85 9 [1,0,5,7,0,2,0,4,0,6,3] [8] [] t26716 = true := by
  decide +kernel
def t26715 : CertTree := (.advance 9 11 t51077)
theorem t26715_ok : checkTreeNode 12 85 9 [1,7,5,0,0,2,0,4,0,6,3] [] [] t26715 = true := by
  dsimp only [t26715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51077_ok]
  decide +kernel
def t26714 : CertTree := (.conflictDup 1 3 9 11)
theorem t26714_ok : checkTreeNode 12 85 9 [1,6,5,0,0,2,0,4,0,8,3] [] [] t26714 = true := by
  decide +kernel
def t26713 : CertTree := (.conflictDup 0 3 7 9)
theorem t26713_ok : checkTreeNode 12 85 9 [1,6,5,0,0,2,0,4,8,0,3] [] [] t26713 = true := by
  decide +kernel
def t26712 : CertTree := (.conflictDup 0 3 6 8)
theorem t26712_ok : checkTreeNode 12 85 9 [1,6,5,0,0,2,8,4,0,0,3] [] [] t26712 = true := by
  decide +kernel
def t26711 : CertTree := (.branch false t51072 [(3,t51073),(6,t51074),(8,t51075),(9,t51076)])
theorem t26711_ok : checkTreeNode 12 85 9 [1,6,5,0,8,2,0,4,0,0,3] [] [] t26711 = true := by
  dsimp only [t26711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51072_ok,t51073_ok,t51074_ok,t51075_ok,t51076_ok]
  decide +kernel
def t26710 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t26710_ok : checkTreeNode 12 85 9 [1,6,5,8,0,2,0,4,0,0,3] [] [] t26710 = true := by
  decide +kernel
def t26709 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t26709_ok : checkTreeNode 12 85 9 [1,6,5,0,0,2,0,4,0,0,3] [8] [] t26709 = true := by
  decide +kernel
def t26708 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t26708_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,4,8,7,3] [] [] t26708 = true := by
  decide +kernel
def t26707 : CertTree := (.conflictDup 5 7 9 11)
theorem t26707_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,8,4,0,7,3] [] [] t26707 = true := by
  decide +kernel
def t26706 : CertTree := (.conflictDup 4 6 9 11)
theorem t26706_ok : checkTreeNode 12 85 9 [1,5,0,0,8,2,0,4,0,7,3] [] [] t26706 = true := by
  decide +kernel
def t26705 : CertTree := (.branch false t51067 [(2,t51068),(4,t51069),(6,t51070),(8,t51071)])
theorem t26705_ok : checkTreeNode 12 85 9 [1,5,0,8,0,2,0,4,0,7,3] [] [] t26705 = true := by
  dsimp only [t26705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51067_ok,t51068_ok,t51069_ok,t51070_ok,t51071_ok]
  decide +kernel
def t26704 : CertTree := (.branch false t51062 [(3,t51063),(4,t51064),(6,t51065),(8,t51066)])
theorem t26704_ok : checkTreeNode 12 85 9 [1,5,8,0,0,2,0,4,0,7,3] [] [] t26704 = true := by
  dsimp only [t26704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51062_ok,t51063_ok,t51064_ok,t51065_ok,t51066_ok]
  decide +kernel
def t26703 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t26703_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,4,0,7,3] [8] [] t26703 = true := by
  decide +kernel
def t26702 : CertTree := (.conflictDup 7 9 9 11)
theorem t26702_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,4,7,8,3] [] [] t26702 = true := by
  decide +kernel
def t26701 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t26701_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,8,4,7,0,3] [] [] t26701 = true := by
  decide +kernel
def t26700 : CertTree := (.branch false t51057 [(2,t51058),(3,t51059),(6,t51060),(9,t51061)])
theorem t26700_ok : checkTreeNode 12 85 9 [1,5,0,0,8,2,0,4,7,0,3] [] [] t26700 = true := by
  dsimp only [t26700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51057_ok,t51058_ok,t51059_ok,t51060_ok,t51061_ok]
  decide +kernel
def t26699 : CertTree := (.branch false t51052 [(2,t51053),(4,t51054),(6,t51055),(9,t51056)])
theorem t26699_ok : checkTreeNode 12 85 9 [1,5,0,8,0,2,0,4,7,0,3] [] [] t26699 = true := by
  dsimp only [t26699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51052_ok,t51053_ok,t51054_ok,t51055_ok,t51056_ok]
  decide +kernel
def t26698 : CertTree := (.branch false t51047 [(3,t51048),(4,t51049),(6,t51050),(9,t51051)])
theorem t26698_ok : checkTreeNode 12 85 9 [1,5,8,0,0,2,0,4,7,0,3] [] [] t26698 = true := by
  dsimp only [t26698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51047_ok,t51048_ok,t51049_ok,t51050_ok,t51051_ok]
  decide +kernel
def t26697 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t26697_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,4,7,0,3] [8] [] t26697 = true := by
  decide +kernel
def t26696 : CertTree := (.advance 4 6 t51046)
theorem t26696_ok : checkTreeNode 12 85 9 [1,5,0,0,7,2,0,4,0,8,3] [] [] t26696 = true := by
  dsimp only [t26696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51046_ok]
  decide +kernel
def t26695 : CertTree := (.advance 4 6 t51045)
theorem t26695_ok : checkTreeNode 12 85 9 [1,5,0,0,7,2,0,4,8,0,3] [] [] t26695 = true := by
  dsimp only [t26695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51045_ok]
  decide +kernel
def t26694 : CertTree := (.dual 9998 [(294,p 0x175cb4a05a4e29261492913c618830c2),(294,p 0x175cb4a0524e252612928f34618830c2),(588,p 0x2eb92940d1c318818c2),(883,p 0x5c94a418c6),(882,p 0x5294)] [])
theorem t26694_ok : checkTreeNode 12 85 9 [1,5,0,0,7,2,8,4,0,0,3] [] [] t26694 = true := by
  decide +kernel
def t26693 : CertTree := (.dual 9998 [(500,p 0x175cb4a0b94730939441c834618830c2),(333,p 0x175cb4a0992730839439c834618830c2),(1334,p 0x2a4a52)] [])
theorem t26693_ok : checkTreeNode 12 85 9 [1,5,0,8,7,2,0,4,0,0,3] [] [] t26693 = true := by
  decide +kernel
def t26692 : CertTree := (.advance 4 6 t51044)
theorem t26692_ok : checkTreeNode 12 85 9 [1,5,8,0,7,2,0,4,0,0,3] [] [] t26692 = true := by
  dsimp only [t26692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51044_ok]
  decide +kernel
def t26691 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t26691_ok : checkTreeNode 12 85 9 [1,5,0,0,7,2,0,4,0,0,3] [8] [] t26691 = true := by
  decide +kernel
def t26690 : CertTree := (.branch false t51039 [(2,t51040),(4,t51041),(6,t51042),(8,t51043)])
theorem t26690_ok : checkTreeNode 12 85 9 [1,5,0,7,0,2,0,4,0,8,3] [] [] t26690 = true := by
  dsimp only [t26690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51039_ok,t51040_ok,t51041_ok,t51042_ok,t51043_ok]
  decide +kernel
def t26689 : CertTree := (.branch false t51034 [(2,t51035),(4,t51036),(6,t51037),(9,t51038)])
theorem t26689_ok : checkTreeNode 12 85 9 [1,5,0,7,0,2,0,4,8,0,3] [] [] t26689 = true := by
  dsimp only [t26689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51034_ok,t51035_ok,t51036_ok,t51037_ok,t51038_ok]
  decide +kernel
def t26688 : CertTree := (.dual 10003 [(233,p 0x175cb4a05a4e2d262641483c618830c2),(697,p 0x175cb4a04a4e252622394824418820c2),(698,p 0x174c94a0314a24318818c2),(2093,p 0x5294)] [])
theorem t26688_ok : checkTreeNode 12 85 9 [1,5,0,7,0,2,8,4,0,0,3] [] [] t26688 = true := by
  decide +kernel
def t26687 : CertTree := (.dual 9998 [(500,p 0x175cb4a0b94730939441c834618830c2),(333,p 0x175cb4a0992730839439c834618830c2),(1334,p 0x2a4a52)] [])
theorem t26687_ok : checkTreeNode 12 85 9 [1,5,0,7,8,2,0,4,0,0,3] [] [] t26687 = true := by
  decide +kernel
def t26686 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t26686_ok : checkTreeNode 12 85 9 [1,5,8,7,0,2,0,4,0,0,3] [] [] t26686 = true := by
  decide +kernel
def t26685 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t26685_ok : checkTreeNode 12 85 9 [1,5,0,7,0,2,0,4,0,0,3] [8] [] t26685 = true := by
  decide +kernel
def t26684 : CertTree := (.branch false t51029 [(3,t51030),(4,t51031),(6,t51032),(8,t51033)])
theorem t26684_ok : checkTreeNode 12 85 9 [1,5,7,0,0,2,0,4,0,8,3] [] [] t26684 = true := by
  dsimp only [t26684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51029_ok,t51030_ok,t51031_ok,t51032_ok,t51033_ok]
  decide +kernel
def t26683 : CertTree := (.conflictDup 1 3 7 9)
theorem t26683_ok : checkTreeNode 12 85 9 [1,5,7,0,0,2,0,4,8,0,3] [] [] t26683 = true := by
  decide +kernel
def t26682 : CertTree := (.conflictDup 1 3 6 8)
theorem t26682_ok : checkTreeNode 12 85 9 [1,5,7,0,0,2,8,4,0,0,3] [] [] t26682 = true := by
  decide +kernel
def t26681 : CertTree := (.branch false t51024 [(3,t51025),(6,t51026),(8,t51027),(9,t51028)])
theorem t26681_ok : checkTreeNode 12 85 9 [1,5,7,0,8,2,0,4,0,0,3] [] [] t26681 = true := by
  dsimp only [t26681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51024_ok,t51025_ok,t51026_ok,t51027_ok,t51028_ok]
  decide +kernel
def t26680 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t26680_ok : checkTreeNode 12 85 9 [1,5,7,8,0,2,0,4,0,0,3] [] [] t26680 = true := by
  decide +kernel
def t26679 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t26679_ok : checkTreeNode 12 85 9 [1,5,7,0,0,2,0,4,0,0,3] [8] [] t26679 = true := by
  decide +kernel
def t13280 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t13280_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,0,4,7,6,3] [] [] t13280 = true := by
  decide +kernel
def t13279 : CertTree := (.conflictDup 5 7 9 11)
theorem t13279_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,7,4,0,6,3] [] [] t13279 = true := by
  decide +kernel
def t13278 : CertTree := (.conflictDup 4 6 9 11)
theorem t13278_ok : checkTreeNode 12 85 8 [1,0,5,0,7,2,0,4,0,6,3] [] [] t13278 = true := by
  decide +kernel
def t13277 : CertTree := (.branch false t26716 [(1,t26717),(4,t26718),(6,t26719),(8,t26720)])
theorem t13277_ok : checkTreeNode 12 85 8 [1,0,5,7,0,2,0,4,0,6,3] [] [] t13277 = true := by
  dsimp only [t13277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26716_ok,t26717_ok,t26718_ok,t26719_ok,t26720_ok]
  decide +kernel
def t13276 : CertTree := (.advance 0 2 t26715)
theorem t13276_ok : checkTreeNode 12 85 8 [1,7,5,0,0,2,0,4,0,6,3] [] [] t13276 = true := by
  dsimp only [t13276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26715_ok]
  decide +kernel
def t13275 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t13275_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,0,4,0,6,3] [7] [] t13275 = true := by
  decide +kernel
def t13274 : CertTree := (.branch false t26709 [(3,t26710),(4,t26711),(6,t26712),(8,t26713),(9,t26714)])
theorem t13274_ok : checkTreeNode 12 85 8 [1,6,5,0,0,2,0,4,0,0,3] [] [] t13274 = true := by
  dsimp only [t13274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26709_ok,t26710_ok,t26711_ok,t26712_ok,t26713_ok,t26714_ok]
  decide +kernel
def t13273 : CertTree := (.branch false t26703 [(2,t26704),(3,t26705),(4,t26706),(6,t26707),(8,t26708)])
theorem t13273_ok : checkTreeNode 12 85 8 [1,5,0,0,0,2,0,4,0,7,3] [] [] t13273 = true := by
  dsimp only [t13273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26703_ok,t26704_ok,t26705_ok,t26706_ok,t26707_ok,t26708_ok]
  decide +kernel
def t13272 : CertTree := (.branch false t26697 [(2,t26698),(3,t26699),(4,t26700),(6,t26701),(9,t26702)])
theorem t13272_ok : checkTreeNode 12 85 8 [1,5,0,0,0,2,0,4,7,0,3] [] [] t13272 = true := by
  dsimp only [t13272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26697_ok,t26698_ok,t26699_ok,t26700_ok,t26701_ok,t26702_ok]
  decide +kernel
def t13271 : CertTree := (.dual 9 [(1,p 0x2eb96940949c4a4c44f24418820c2),(1,p 0x2e4a523491c318818c2),(1,p 0xa5282108)] [])
theorem t13271_ok : checkTreeNode 12 85 8 [1,5,0,0,0,2,7,4,0,0,3] [] [] t13271 = true := by
  decide +kernel
def t13270 : CertTree := (.branch false t26691 [(2,t26692),(3,t26693),(6,t26694),(8,t26695),(9,t26696)])
theorem t13270_ok : checkTreeNode 12 85 8 [1,5,0,0,7,2,0,4,0,0,3] [] [] t13270 = true := by
  dsimp only [t13270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26691_ok,t26692_ok,t26693_ok,t26694_ok,t26695_ok,t26696_ok]
  decide +kernel
def t13269 : CertTree := (.branch false t26685 [(2,t26686),(4,t26687),(6,t26688),(8,t26689),(9,t26690)])
theorem t13269_ok : checkTreeNode 12 85 8 [1,5,0,7,0,2,0,4,0,0,3] [] [] t13269 = true := by
  dsimp only [t13269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26685_ok,t26686_ok,t26687_ok,t26688_ok,t26689_ok,t26690_ok]
  decide +kernel
def t13268 : CertTree := (.branch false t26679 [(3,t26680),(4,t26681),(6,t26682),(8,t26683),(9,t26684)])
theorem t13268_ok : checkTreeNode 12 85 8 [1,5,7,0,0,2,0,4,0,0,3] [] [] t13268 = true := by
  dsimp only [t13268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26679_ok,t26680_ok,t26681_ok,t26682_ok,t26683_ok,t26684_ok]
  decide +kernel
def t13267 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t13267_ok : checkTreeNode 12 85 8 [1,5,0,0,0,2,0,4,0,0,3] [7] [] t13267 = true := by
  decide +kernel
def t5860 : CertTree := (.branch false t13275 [(1,t13276),(3,t13277),(4,t13278),(6,t13279),(8,t13280)])
theorem t5860_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,0,4,0,6,3] [] [] t5860 = true := by
  dsimp only [t5860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13275_ok,t13276_ok,t13277_ok,t13278_ok,t13279_ok,t13280_ok]
  decide +kernel
def t5859 : CertTree := (.dual 10002 [(625,p 0x2e5a922d482649cc44d1883122082),(625,p 0x2e5a922d482641cc3cd1483122082),(313,p 0x2e5a922d482241cc34910830e1882),(312,p 0x5a9418a50e1882)] [])
theorem t5859_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,0,4,6,0,3] [] [] t5859 = true := by
  decide +kernel
def t5858 : CertTree := (.dual 10000 [(511,p 0x2eb96940b49c5a4c44f1c831a3082),(57,p 0x2eb96940b49c5a4c44f1483122082),(227,p 0xbae4a503c91083121882),(569,p 0x2e5a523c910830e1882),(568,p 0x2e4a5210840a1082)] [])
theorem t5858_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,6,4,0,0,3] [] [] t5858 = true := by
  decide +kernel
def t5857 : CertTree := (.dual 8 [(1,p 0x2eb96941324e610728d1883122082),(1,p 0x2d4a0a1082)] [])
theorem t5857_ok : checkTreeNode 12 85 7 [1,0,5,0,6,2,0,4,0,0,3] [] [] t5857 = true := by
  decide +kernel
def t5856 : CertTree := (.dual 10002 [(556,p 0x2eb96941324e622314818a3122082),(555,p 0x2eb96941320e61e314818a3122082),(556,p 0x175494a0890730d14a4122082)] [])
theorem t5856_ok : checkTreeNode 12 85 7 [1,0,5,6,0,2,0,4,0,0,3] [] [] t5856 = true := by
  decide +kernel
def t5855 : CertTree := (.advance 0 2 t13274)
theorem t5855_ok : checkTreeNode 12 85 7 [1,6,5,0,0,2,0,4,0,0,3] [] [] t5855 = true := by
  dsimp only [t5855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13274_ok]
  decide +kernel
def t5854 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t5854_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,0,4,0,0,3] [6] [] t5854 = true := by
  decide +kernel
def t5853 : CertTree := (.branch false t13267 [(2,t13268),(3,t13269),(4,t13270),(6,t13271),(8,t13272),(9,t13273)])
theorem t5853_ok : checkTreeNode 12 85 7 [1,5,0,0,0,2,0,4,0,0,3] [] [] t5853 = true := by
  dsimp only [t5853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13267_ok,t13268_ok,t13269_ok,t13270_ok,t13271_ok,t13272_ok,t13273_ok]
  decide +kernel
def t2163 : CertTree := (.branch false t5854 [(1,t5855),(3,t5856),(4,t5857),(6,t5858),(8,t5859),(9,t5860)])
theorem t2163_ok : checkTreeNode 12 85 6 [1,0,5,0,0,2,0,4,0,0,3] [] [] t2163 = true := by
  dsimp only [t2163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5854_ok,t5855_ok,t5856_ok,t5857_ok,t5858_ok,t5859_ok,t5860_ok]
  decide +kernel
def t2162 : CertTree := (.advance 0 2 t5853)
theorem t2162_ok : checkTreeNode 12 85 6 [1,5,0,0,0,2,0,4,0,0,3] [] [] t2162 = true := by
  dsimp only [t2162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5853_ok]
  decide +kernel
end Pure12L85
