import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t190897 : CertTree := (.conflictDup 0 3 8 11)
theorem t190897_ok : checkTreeNode 12 85 14 [1,8,11,12,6,4,0,3,13,2,5] [] [] t190897 = true := by
  decide +kernel
def t190896 : CertTree := (.conflictDup 0 3 5 8)
theorem t190896_ok : checkTreeNode 12 85 14 [1,8,11,12,6,4,13,3,0,2,5] [] [] t190896 = true := by
  decide +kernel
def t190895 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t190895_ok : checkTreeNode 12 85 14 [1,8,11,12,6,4,0,3,0,2,5] [13] [] t190895 = true := by
  decide +kernel
def t190894 : CertTree := (.conflictDup 0 3 8 11)
theorem t190894_ok : checkTreeNode 12 85 14 [1,8,11,12,4,6,0,3,13,2,5] [] [] t190894 = true := by
  decide +kernel
def t190893 : CertTree := (.conflictDup 3 5 6 8)
theorem t190893_ok : checkTreeNode 12 85 14 [1,8,11,12,4,6,13,3,0,2,5] [] [] t190893 = true := by
  decide +kernel
def t190892 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t190892_ok : checkTreeNode 12 85 14 [1,8,11,12,4,6,0,3,0,2,5] [13] [] t190892 = true := by
  decide +kernel
def t190891 : CertTree := (.conflictDup 1 3 8 10)
theorem t190891_ok : checkTreeNode 12 85 14 [1,9,6,0,4,8,11,3,13,2,5] [] [] t190891 = true := by
  decide +kernel
def t190890 : CertTree := (.conflictDup 2 4 5 7)
theorem t190890_ok : checkTreeNode 12 85 14 [1,9,6,13,4,8,11,3,0,2,5] [] [] t190890 = true := by
  decide +kernel
def t190889 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190889_ok : checkTreeNode 12 85 14 [1,9,6,0,4,8,11,3,0,2,5] [13] [] t190889 = true := by
  decide +kernel
def t165921 : CertTree := (.conflictDup 3 5 7 10)
theorem t165921_ok : checkTreeNode 12 85 13 [1,8,0,11,6,4,0,3,12,2,5] [] [] t165921 = true := by
  decide +kernel
def t165920 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t165920_ok : checkTreeNode 12 85 13 [1,8,0,11,6,4,12,3,0,2,5] [] [] t165920 = true := by
  decide +kernel
def t165919 : CertTree := (.conflictDup 0 3 3 6)
theorem t165919_ok : checkTreeNode 12 85 13 [1,8,12,11,6,4,0,3,0,2,5] [] [] t165919 = true := by
  decide +kernel
def t165918 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t165918_ok : checkTreeNode 12 85 13 [1,8,0,11,6,4,0,3,0,2,5] [12] [] t165918 = true := by
  decide +kernel
def t165917 : CertTree := (.conflictDup 1 3 8 11)
theorem t165917_ok : checkTreeNode 12 85 13 [1,8,11,0,6,4,0,3,12,2,5] [] [] t165917 = true := by
  decide +kernel
def t165916 : CertTree := (.conflictDup 1 3 5 8)
theorem t165916_ok : checkTreeNode 12 85 13 [1,8,11,0,6,4,12,3,0,2,5] [] [] t165916 = true := by
  decide +kernel
def t165915 : CertTree := (.branch false t190895 [(6,t190896),(8,t190897)])
theorem t165915_ok : checkTreeNode 12 85 13 [1,8,11,12,6,4,0,3,0,2,5] [] [] t165915 = true := by
  dsimp only [t165915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190895_ok,t190896_ok,t190897_ok]
  decide +kernel
def t165914 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165914_ok : checkTreeNode 12 85 13 [1,8,11,0,6,4,0,3,0,2,5] [12] [] t165914 = true := by
  decide +kernel
def t165913 : CertTree := (.conflictDup 3 5 7 9)
theorem t165913_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,0,3,12,2,5] [] [] t165913 = true := by
  decide +kernel
def t165912 : CertTree := (.conflictDup 3 5 6 8)
theorem t165912_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,12,3,0,2,5] [] [] t165912 = true := by
  decide +kernel
def t165911 : CertTree := (.conflictDup 0 3 3 6)
theorem t165911_ok : checkTreeNode 12 85 13 [1,8,12,11,4,6,0,3,0,2,5] [] [] t165911 = true := by
  decide +kernel
def t165910 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t165910_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,0,3,0,2,5] [12] [] t165910 = true := by
  decide +kernel
def t165909 : CertTree := (.conflictDup 1 3 8 11)
theorem t165909_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,0,3,12,2,5] [] [] t165909 = true := by
  decide +kernel
def t165908 : CertTree := (.dual 33 [(2,p 0x2e5a502d2714930a49488c41862083102),(1,p 0x2e5a5025271a2906)] [])
theorem t165908_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,12,3,0,2,5] [] [] t165908 = true := by
  decide +kernel
def t165907 : CertTree := (.branch false t190892 [(6,t190893),(8,t190894)])
theorem t165907_ok : checkTreeNode 12 85 13 [1,8,11,12,4,6,0,3,0,2,5] [] [] t165907 = true := by
  dsimp only [t165907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190892_ok,t190893_ok,t190894_ok]
  decide +kernel
def t165906 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165906_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,0,3,0,2,5] [12] [] t165906 = true := by
  decide +kernel
def t165905 : CertTree := (.branch false t190889 [(3,t190890),(8,t190891)])
theorem t165905_ok : checkTreeNode 12 85 13 [1,9,6,0,4,8,11,3,0,2,5] [] [] t165905 = true := by
  dsimp only [t165905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190889_ok,t190890_ok,t190891_ok]
  decide +kernel
def t129613 : CertTree := (.dual 5 [(1,p 0x131ce60e728d24318818c2),(1,p 0x1218c6)] [])
theorem t129613_ok : checkTreeNode 12 85 12 [1,8,0,0,6,4,0,3,11,2,5] [] [] t129613 = true := by
  decide +kernel
def t129612 : CertTree := (.dual 9999 [(526,p 0x5cb4a05a4e2d261492913c618830c2),(527,p 0xb94940d24318818c2)] [])
theorem t129612_ok : checkTreeNode 12 85 12 [1,8,0,0,6,4,11,3,0,2,5] [] [] t129612 = true := by
  decide +kernel
def t129611 : CertTree := (.branch false t165918 [(2,t165919),(6,t165920),(8,t165921)])
theorem t129611_ok : checkTreeNode 12 85 12 [1,8,0,11,6,4,0,3,0,2,5] [] [] t129611 = true := by
  dsimp only [t129611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165918_ok,t165919_ok,t165920_ok,t165921_ok]
  decide +kernel
def t129610 : CertTree := (.branch false t165914 [(3,t165915),(6,t165916),(8,t165917)])
theorem t129610_ok : checkTreeNode 12 85 12 [1,8,11,0,6,4,0,3,0,2,5] [] [] t129610 = true := by
  dsimp only [t129610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165914_ok,t165915_ok,t165916_ok,t165917_ok]
  decide +kernel
def t129609 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t129609_ok : checkTreeNode 12 85 12 [1,8,0,0,6,4,0,3,0,2,5] [11] [] t129609 = true := by
  decide +kernel
def t129608 : CertTree := (.conflictDup 1 3 8 11)
theorem t129608_ok : checkTreeNode 12 85 12 [1,8,10,6,0,4,0,3,11,2,5] [] [] t129608 = true := by
  decide +kernel
def t129607 : CertTree := (.conflictDup 1 3 5 8)
theorem t129607_ok : checkTreeNode 12 85 12 [1,8,10,6,0,4,11,3,0,2,5] [] [] t129607 = true := by
  decide +kernel
def t129606 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t129606_ok : checkTreeNode 12 85 12 [1,8,10,6,11,4,0,3,0,2,5] [] [] t129606 = true := by
  decide +kernel
def t129605 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129605_ok : checkTreeNode 12 85 12 [1,8,10,6,0,4,0,3,0,2,5] [11] [] t129605 = true := by
  decide +kernel
def t129604 : CertTree := (.conflictDup 0 3 7 10)
theorem t129604_ok : checkTreeNode 12 85 12 [1,9,6,0,8,4,0,3,11,2,5] [] [] t129604 = true := by
  decide +kernel
def t129603 : CertTree := (.conflictDup 1 3 5 7)
theorem t129603_ok : checkTreeNode 12 85 12 [1,9,6,0,8,4,11,3,0,2,5] [] [] t129603 = true := by
  decide +kernel
def t129602 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t129602_ok : checkTreeNode 12 85 12 [1,9,6,11,8,4,0,3,0,2,5] [] [] t129602 = true := by
  decide +kernel
def t129601 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129601_ok : checkTreeNode 12 85 12 [1,9,6,0,8,4,0,3,0,2,5] [11] [] t129601 = true := by
  decide +kernel
def t129600 : CertTree := (.conflictDup 2 4 7 10)
theorem t129600_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,0,3,11,2,5] [] [] t129600 = true := by
  decide +kernel
def t129599 : CertTree := (.conflictDup 1 3 6 8)
theorem t129599_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,11,3,0,2,5] [] [] t129599 = true := by
  decide +kernel
def t129598 : CertTree := (.conflictDup 0 3 4 6)
theorem t129598_ok : checkTreeNode 12 85 12 [1,8,6,10,11,4,0,3,0,2,5] [] [] t129598 = true := by
  decide +kernel
def t129597 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129597_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,0,3,0,2,5] [11] [] t129597 = true := by
  decide +kernel
def t129596 : CertTree := (.dual 5 [(1,p 0x131ce60e728d24318818c2),(1,p 0x1218c6)] [])
theorem t129596_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,0,3,11,2,5] [] [] t129596 = true := by
  decide +kernel
def t129595 : CertTree := (.dual 9999 [(526,p 0x5cb4a05a4e2d261492913c618830c2),(527,p 0xb94940d24318818c2)] [])
theorem t129595_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,11,3,0,2,5] [] [] t129595 = true := by
  decide +kernel
def t129594 : CertTree := (.branch false t165910 [(2,t165911),(6,t165912),(8,t165913)])
theorem t129594_ok : checkTreeNode 12 85 12 [1,8,0,11,4,6,0,3,0,2,5] [] [] t129594 = true := by
  dsimp only [t129594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165910_ok,t165911_ok,t165912_ok,t165913_ok]
  decide +kernel
def t129593 : CertTree := (.branch false t165906 [(3,t165907),(6,t165908),(8,t165909)])
theorem t129593_ok : checkTreeNode 12 85 12 [1,8,11,0,4,6,0,3,0,2,5] [] [] t129593 = true := by
  dsimp only [t129593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165906_ok,t165907_ok,t165908_ok,t165909_ok]
  decide +kernel
def t129592 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t129592_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,0,3,0,2,5] [11] [] t129592 = true := by
  decide +kernel
def t129591 : CertTree := (.conflictDup 0 3 7 10)
theorem t129591_ok : checkTreeNode 12 85 12 [1,9,6,0,4,8,0,3,11,2,5] [] [] t129591 = true := by
  decide +kernel
def t129590 : CertTree := (.advance 4 6 t165905)
theorem t129590_ok : checkTreeNode 12 85 12 [1,9,6,0,4,8,11,3,0,2,5] [] [] t129590 = true := by
  dsimp only [t129590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165905_ok]
  decide +kernel
def t129589 : CertTree := (.conflictDup 1 3 3 5)
theorem t129589_ok : checkTreeNode 12 85 12 [1,9,6,11,4,8,0,3,0,2,5] [] [] t129589 = true := by
  decide +kernel
def t129588 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129588_ok : checkTreeNode 12 85 12 [1,9,6,0,4,8,0,3,0,2,5] [11] [] t129588 = true := by
  decide +kernel
def t129587 : CertTree := (.conflictDup 6 8 8 10)
theorem t129587_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,10,3,11,2,5] [] [] t129587 = true := by
  decide +kernel
def t129586 : CertTree := (.conflictDup 0 3 4 6)
theorem t129586_ok : checkTreeNode 12 85 12 [1,8,6,0,4,11,10,3,0,2,5] [] [] t129586 = true := by
  decide +kernel
def t129585 : CertTree := (.conflictDup 0 3 3 5)
theorem t129585_ok : checkTreeNode 12 85 12 [1,8,6,11,4,0,10,3,0,2,5] [] [] t129585 = true := by
  decide +kernel
def t129584 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t129584_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,10,3,0,2,5] [11] [] t129584 = true := by
  decide +kernel
def t92001 : CertTree := (.branch false t129609 [(2,t129610),(3,t129611),(6,t129612),(8,t129613)])
theorem t92001_ok : checkTreeNode 12 85 11 [1,8,0,0,6,4,0,3,0,2,5] [] [] t92001 = true := by
  dsimp only [t92001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129609_ok,t129610_ok,t129611_ok,t129612_ok,t129613_ok]
  decide +kernel
def t92000 : CertTree := (.dual 8 [(1,p 0x1320e61a314824418820c2),(1,p 0x2239cc34629020c6)] [])
theorem t92000_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,0,3,10,2,5] [] [] t92000 = true := by
  decide +kernel
def t91999 : CertTree := (.dual 12 [(1,p 0x5cb4a05a4e2d2622414834518828c2)] [])
theorem t91999_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,10,3,0,2,5] [] [] t91999 = true := by
  decide +kernel
def t91998 : CertTree := (.dual 42 [(2,p 0x5cb4a0b96730839441c834618830c2),(2,p 0x2e5a5044839839ca2c418820c2),(1,p 0x172d282241cc24318818c2)] [])
theorem t91998_ok : checkTreeNode 12 85 11 [1,8,0,6,10,4,0,3,0,2,5] [] [] t91998 = true := by
  decide +kernel
def t91997 : CertTree := (.branch false t129605 [(4,t129606),(6,t129607),(8,t129608)])
theorem t91997_ok : checkTreeNode 12 85 11 [1,8,10,6,0,4,0,3,0,2,5] [] [] t91997 = true := by
  dsimp only [t91997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129605_ok,t129606_ok,t129607_ok,t129608_ok]
  decide +kernel
def t91996 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91996_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,0,3,0,2,5] [10] [] t91996 = true := by
  decide +kernel
def t91995 : CertTree := (.branch false t129601 [(3,t129602),(6,t129603),(8,t129604)])
theorem t91995_ok : checkTreeNode 12 85 11 [1,9,6,0,8,4,0,3,0,2,5] [] [] t91995 = true := by
  dsimp only [t91995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129601_ok,t129602_ok,t129603_ok,t129604_ok]
  decide +kernel
def t91994 : CertTree := (.conflictDup 0 3 7 10)
theorem t91994_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,0,3,10,2,5] [] [] t91994 = true := by
  decide +kernel
def t91993 : CertTree := (.conflictDup 1 3 5 7)
theorem t91993_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,10,3,0,2,5] [] [] t91993 = true := by
  decide +kernel
def t91992 : CertTree := (.conflictDup 1 3 4 6)
theorem t91992_ok : checkTreeNode 12 85 11 [1,8,6,0,10,4,0,3,0,2,5] [] [] t91992 = true := by
  decide +kernel
def t91991 : CertTree := (.branch false t129597 [(4,t129598),(6,t129599),(8,t129600)])
theorem t91991_ok : checkTreeNode 12 85 11 [1,8,6,10,0,4,0,3,0,2,5] [] [] t91991 = true := by
  dsimp only [t91991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129597_ok,t129598_ok,t129599_ok,t129600_ok]
  decide +kernel
def t91990 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t91990_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,0,3,0,2,5] [10] [] t91990 = true := by
  decide +kernel
def t91989 : CertTree := (.branch false t129592 [(2,t129593),(3,t129594),(6,t129595),(8,t129596)])
theorem t91989_ok : checkTreeNode 12 85 11 [1,8,0,0,4,6,0,3,0,2,5] [] [] t91989 = true := by
  dsimp only [t91989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129592_ok,t129593_ok,t129594_ok,t129595_ok,t129596_ok]
  decide +kernel
def t91988 : CertTree := (.branch false t129588 [(3,t129589),(6,t129590),(8,t129591)])
theorem t91988_ok : checkTreeNode 12 85 11 [1,9,6,0,4,8,0,3,0,2,5] [] [] t91988 = true := by
  dsimp only [t91988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129588_ok,t129589_ok,t129590_ok,t129591_ok]
  decide +kernel
def t91987 : CertTree := (.conflictDup 0 3 7 10)
theorem t91987_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,0,3,10,2,5] [] [] t91987 = true := by
  decide +kernel
def t91986 : CertTree := (.branch false t129584 [(3,t129585),(5,t129586),(8,t129587)])
theorem t91986_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,10,3,0,2,5] [] [] t91986 = true := by
  dsimp only [t91986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129584_ok,t129585_ok,t129586_ok,t129587_ok]
  decide +kernel
def t91985 : CertTree := (.conflictDup 1 3 4 6)
theorem t91985_ok : checkTreeNode 12 85 11 [1,8,6,0,4,10,0,3,0,2,5] [] [] t91985 = true := by
  decide +kernel
def t91984 : CertTree := (.conflictDup 1 3 3 5)
theorem t91984_ok : checkTreeNode 12 85 11 [1,8,6,10,4,0,0,3,0,2,5] [] [] t91984 = true := by
  decide +kernel
def t91983 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t91983_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,0,3,0,2,5] [10] [] t91983 = true := by
  decide +kernel
def t55527 : CertTree := (.advance 4 6 t92001)
theorem t55527_ok : checkTreeNode 12 85 10 [1,8,0,0,6,4,0,3,0,2,5] [] [] t55527 = true := by
  dsimp only [t55527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92001_ok]
  decide +kernel
def t55526 : CertTree := (.branch false t91996 [(2,t91997),(4,t91998),(6,t91999),(8,t92000)])
theorem t55526_ok : checkTreeNode 12 85 10 [1,8,0,6,0,4,0,3,0,2,5] [] [] t55526 = true := by
  dsimp only [t55526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91996_ok,t91997_ok,t91998_ok,t91999_ok,t92000_ok]
  decide +kernel
def t55525 : CertTree := (.conflictDup 4 6 7 9)
theorem t55525_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,0,3,9,2,5] [] [] t55525 = true := by
  decide +kernel
def t55524 : CertTree := (.conflictDup 4 6 6 8)
theorem t55524_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,9,3,0,2,5] [] [] t55524 = true := by
  decide +kernel
def t55523 : CertTree := (.dual 80 [(1,p 0x5cb4a0b96730a39441c81ce31a3082),(4,p 0x2e5a5044839841ca1ce4122082),(7,p 0x172d282241cc1ce50e1882)] [])
theorem t55523_ok : checkTreeNode 12 85 10 [1,0,6,9,8,4,0,3,0,2,5] [] [] t55523 = true := by
  decide +kernel
def t55522 : CertTree := (.advance 0 2 t91995)
theorem t55522_ok : checkTreeNode 12 85 10 [1,9,6,0,8,4,0,3,0,2,5] [] [] t55522 = true := by
  dsimp only [t55522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91995_ok]
  decide +kernel
def t55521 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55521_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,0,3,0,2,5] [9] [] t55521 = true := by
  decide +kernel
def t55520 : CertTree := (.branch false t91990 [(3,t91991),(4,t91992),(6,t91993),(8,t91994)])
theorem t55520_ok : checkTreeNode 12 85 10 [1,8,6,0,0,4,0,3,0,2,5] [] [] t55520 = true := by
  dsimp only [t55520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91990_ok,t91991_ok,t91992_ok,t91993_ok,t91994_ok]
  decide +kernel
def t55519 : CertTree := (.advance 4 6 t91989)
theorem t55519_ok : checkTreeNode 12 85 10 [1,8,0,0,4,6,0,3,0,2,5] [] [] t55519 = true := by
  dsimp only [t55519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91989_ok]
  decide +kernel
def t55518 : CertTree := (.conflictDup 4 6 7 9)
theorem t55518_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,0,3,9,2,5] [] [] t55518 = true := by
  decide +kernel
def t55517 : CertTree := (.conflictDup 4 6 6 8)
theorem t55517_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,9,3,0,2,5] [] [] t55517 = true := by
  decide +kernel
def t55516 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t55516_ok : checkTreeNode 12 85 10 [1,0,6,9,4,8,0,3,0,2,5] [] [] t55516 = true := by
  decide +kernel
def t55515 : CertTree := (.advance 0 2 t91988)
theorem t55515_ok : checkTreeNode 12 85 10 [1,9,6,0,4,8,0,3,0,2,5] [] [] t55515 = true := by
  dsimp only [t55515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91988_ok]
  decide +kernel
def t55514 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55514_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,0,3,0,2,5] [9] [] t55514 = true := by
  decide +kernel
def t55513 : CertTree := (.branch false t91983 [(3,t91984),(5,t91985),(6,t91986),(8,t91987)])
theorem t55513_ok : checkTreeNode 12 85 10 [1,8,6,0,4,0,0,3,0,2,5] [] [] t55513 = true := by
  dsimp only [t55513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91983_ok,t91984_ok,t91985_ok,t91986_ok,t91987_ok]
  decide +kernel
def t29732 : CertTree := (.conflictDup 4 6 8 10)
theorem t29732_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,0,3,8,2,5] [] [] t29732 = true := by
  decide +kernel
def t29731 : CertTree := (.dual 10005 [(556,p 0xb96940b49c5a4c2d25227962882),(555,p 0x2d291638e1882),(1667,p 0x10840a1082)] [])
theorem t29731_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,8,3,0,2,5] [] [] t29731 = true := by
  decide +kernel
def t29730 : CertTree := (.dual 40 [(1,p 0xb9694172ce612728839069a3082),(3,p 0x5cb4a099073083946922082),(1,p 0x2e5a5044839848e1882)] [])
theorem t29730_ok : checkTreeNode 12 85 9 [1,0,0,8,6,4,0,3,0,2,5] [] [] t29730 = true := by
  decide +kernel
def t29729 : CertTree := (.dual 10002 [(833,p 0xb96941120e610728d1883122082),(834,p 0xb96941120e610728d10830e1882),(833,p 0xa1082)] [])
theorem t29729_ok : checkTreeNode 12 85 9 [1,0,8,0,6,4,0,3,0,2,5] [] [] t29729 = true := by
  decide +kernel
def t29728 : CertTree := (.advance 0 2 t55527)
theorem t29728_ok : checkTreeNode 12 85 9 [1,8,0,0,6,4,0,3,0,2,5] [] [] t29728 = true := by
  dsimp only [t29728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55527_ok]
  decide +kernel
def t29727 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t29727_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,0,3,0,2,5] [8] [] t29727 = true := by
  decide +kernel
def t29726 : CertTree := (.dual 48 [(2,p 0x2e49cc4472906962882),(1,p 0x2641cc3c62905922082),(2,p 0x2241cc3c62904922082),(3,p 0x2239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t29726_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,0,3,8,2,5] [] [] t29726 = true := by
  decide +kernel
def t29725 : CertTree := (.dual 9999 [(556,p 0xb96940b49c5a4c4482907962882),(277,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t29725_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,8,3,0,2,5] [] [] t29725 = true := by
  decide +kernel
def t29724 : CertTree := (.dual 40 [(1,p 0xb9694172ce612728839069a3082),(3,p 0x5cb4a099073083946922082),(1,p 0x2e5a5044839848e1882)] [])
theorem t29724_ok : checkTreeNode 12 85 9 [1,0,0,6,8,4,0,3,0,2,5] [] [] t29724 = true := by
  decide +kernel
def t29723 : CertTree := (.dual 10002 [(357,p 0xb9694172ce62241481ca31a3082),(179,p 0xb96941320e61e314814a3122082),(893,p 0x5ca4a0890730d18a4122082)] [])
theorem t29723_ok : checkTreeNode 12 85 9 [1,0,8,6,0,4,0,3,0,2,5] [] [] t29723 = true := by
  decide +kernel
def t29722 : CertTree := (.advance 0 2 t55526)
theorem t29722_ok : checkTreeNode 12 85 9 [1,8,0,6,0,4,0,3,0,2,5] [] [] t29722 = true := by
  dsimp only [t29722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55526_ok]
  decide +kernel
def t29721 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t29721_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,0,3,0,2,5] [8] [] t29721 = true := by
  decide +kernel
def t29720 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29720_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,0,3,8,2,5] [] [] t29720 = true := by
  decide +kernel
def t29719 : CertTree := (.dual 10000 [(455,p 0xb96940b49c524c44f1883122082),(454,p 0xb96940b49c524c44f1483122082),(2273,p 0xb10840a1082)] [])
theorem t29719_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,8,3,0,2,5] [] [] t29719 = true := by
  decide +kernel
def t29718 : CertTree := (.branch false t55521 [(1,t55522),(3,t55523),(6,t55524),(8,t55525)])
theorem t29718_ok : checkTreeNode 12 85 9 [1,0,6,0,8,4,0,3,0,2,5] [] [] t29718 = true := by
  dsimp only [t29718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55521_ok,t55522_ok,t55523_ok,t55524_ok,t55525_ok]
  decide +kernel
def t29717 : CertTree := (.dual 10002 [(357,p 0xb9694172ce62241481ca31a3082),(179,p 0xb96941320e61e314814a3122082),(893,p 0x5ca4a0890730d18a4122082)] [])
theorem t29717_ok : checkTreeNode 12 85 9 [1,0,6,8,0,4,0,3,0,2,5] [] [] t29717 = true := by
  decide +kernel
def t29716 : CertTree := (.advance 0 2 t55520)
theorem t29716_ok : checkTreeNode 12 85 9 [1,8,6,0,0,4,0,3,0,2,5] [] [] t29716 = true := by
  dsimp only [t29716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55520_ok]
  decide +kernel
def t29715 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29715_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,0,3,0,2,5] [8] [] t29715 = true := by
  decide +kernel
def t29714 : CertTree := (.conflictDup 4 6 8 10)
theorem t29714_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,0,3,8,2,5] [] [] t29714 = true := by
  decide +kernel
def t29713 : CertTree := (.dual 10005 [(556,p 0xb96940b49c5a4c2d25227962882),(555,p 0x2d291638e1882),(1667,p 0x10840a1082)] [])
theorem t29713_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,8,3,0,2,5] [] [] t29713 = true := by
  decide +kernel
def t29712 : CertTree := (.dual 20 [(1,p 0xb96941520e61072883906962882),(2,p 0x5cb4a0890730739458e1882),(2,p 0xa1082)] [])
theorem t29712_ok : checkTreeNode 12 85 9 [1,0,0,8,4,6,0,3,0,2,5] [] [] t29712 = true := by
  decide +kernel
def t29711 : CertTree := (.dual 9998 [(769,p 0xb96941320e610728d1883122082),(769,p 0xb96941120e610728d14830e1882),(1154,p 0xa1082)] [])
theorem t29711_ok : checkTreeNode 12 85 9 [1,0,8,0,4,6,0,3,0,2,5] [] [] t29711 = true := by
  decide +kernel
def t29710 : CertTree := (.advance 0 2 t55519)
theorem t29710_ok : checkTreeNode 12 85 9 [1,8,0,0,4,6,0,3,0,2,5] [] [] t29710 = true := by
  dsimp only [t29710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55519_ok]
  decide +kernel
def t29709 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t29709_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,0,3,0,2,5] [8] [] t29709 = true := by
  decide +kernel
def t29708 : CertTree := (.dual 48 [(2,p 0x2e990628f1883162882),(1,p 0x2688e628d1483122082),(2,p 0x2288e628d1083122082),(3,p 0x89e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29708_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,0,3,8,2,5] [] [] t29708 = true := by
  decide +kernel
def t29707 : CertTree := (.dual 9998 [(588,p 0xb96940b49c990628f1883162882),(196,p 0xb96940b49c890628d1483162882),(294,p 0xb96940a49c890628b1483122082),(981,p 0x18c60a1082)] [])
theorem t29707_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,8,3,0,2,5] [] [] t29707 = true := by
  decide +kernel
def t29706 : CertTree := (.branch false t55514 [(1,t55515),(3,t55516),(6,t55517),(8,t55518)])
theorem t29706_ok : checkTreeNode 12 85 9 [1,0,6,0,4,8,0,3,0,2,5] [] [] t29706 = true := by
  dsimp only [t29706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55514_ok,t55515_ok,t55516_ok,t55517_ok,t55518_ok]
  decide +kernel
def t29705 : CertTree := (.dual 10002 [(385,p 0xb9694174c8314398818c3162882),(769,p 0xb969415447314318818c3162882),(384,p 0xf18c60a1082)] [])
theorem t29705_ok : checkTreeNode 12 85 9 [1,0,6,8,4,0,0,3,0,2,5] [] [] t29705 = true := by
  decide +kernel
def t29704 : CertTree := (.advance 0 2 t55513)
theorem t29704_ok : checkTreeNode 12 85 9 [1,8,6,0,4,0,0,3,0,2,5] [] [] t29704 = true := by
  dsimp only [t29704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55513_ok]
  decide +kernel
def t29703 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29703_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,0,3,0,2,5] [8] [] t29703 = true := by
  decide +kernel
def t15135 : CertTree := (.branch false t29727 [(1,t29728),(2,t29729),(3,t29730),(6,t29731),(8,t29732)])
theorem t15135_ok : checkTreeNode 12 85 8 [1,0,0,0,6,4,0,3,0,2,5] [] [] t15135 = true := by
  dsimp only [t15135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29727_ok,t29728_ok,t29729_ok,t29730_ok,t29731_ok,t29732_ok]
  decide +kernel
def t15134 : CertTree := (.branch false t29721 [(1,t29722),(2,t29723),(4,t29724),(6,t29725),(8,t29726)])
theorem t15134_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,0,3,0,2,5] [] [] t15134 = true := by
  dsimp only [t15134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29721_ok,t29722_ok,t29723_ok,t29724_ok,t29725_ok,t29726_ok]
  decide +kernel
def t15133 : CertTree := (.branch false t29715 [(1,t29716),(3,t29717),(4,t29718),(6,t29719),(8,t29720)])
theorem t15133_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,0,3,0,2,5] [] [] t15133 = true := by
  dsimp only [t15133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29715_ok,t29716_ok,t29717_ok,t29718_ok,t29719_ok,t29720_ok]
  decide +kernel
def t15132 : CertTree := (.branch false t29709 [(1,t29710),(2,t29711),(3,t29712),(6,t29713),(8,t29714)])
theorem t15132_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,0,3,0,2,5] [] [] t15132 = true := by
  dsimp only [t15132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29709_ok,t29710_ok,t29711_ok,t29712_ok,t29713_ok,t29714_ok]
  decide +kernel
def t15131 : CertTree := (.branch false t29703 [(1,t29704),(3,t29705),(5,t29706),(6,t29707),(8,t29708)])
theorem t15131_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,0,3,0,2,5] [] [] t15131 = true := by
  dsimp only [t15131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29703_ok,t29704_ok,t29705_ok,t29706_ok,t29707_ok,t29708_ok]
  decide +kernel
def t7140 : CertTree := (.dual 48 [(2,p 0x5c939889e6962882),(1,p 0x4c839879a5922082),(2,p 0x44839879a4922082),(3,p 0x44739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t7140_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,3,6,2,5] [] [] t7140 = true := by
  decide +kernel
def t7139 : CertTree := (.dual 10000 [(175,p 0x172d2816938b49889e6962882),(614,p 0x172d2816938949889e6962882),(176,p 0x172d2816938949889a4922082),(263,p 0x59238a1082),(790,p 0x38a1082),(263,p 0xa1082)] [])
theorem t7139_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,6,3,0,2,5] [] [] t7139 = true := by
  decide +kernel
def t7138 : CertTree := (.advance 9 11 t15135)
theorem t7138_ok : checkTreeNode 12 85 7 [1,0,0,0,6,4,0,3,0,2,5] [] [] t7138 = true := by
  dsimp only [t7138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15135_ok]
  decide +kernel
def t7137 : CertTree := (.advance 9 11 t15134)
theorem t7137_ok : checkTreeNode 12 85 7 [1,0,0,6,0,4,0,3,0,2,5] [] [] t7137 = true := by
  dsimp only [t7137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15134_ok]
  decide +kernel
def t7136 : CertTree := (.advance 9 11 t15133)
theorem t7136_ok : checkTreeNode 12 85 7 [1,0,6,0,0,4,0,3,0,2,5] [] [] t7136 = true := by
  dsimp only [t7136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15133_ok]
  decide +kernel
def t7135 : CertTree := (.conflictDup 0 2 9 11)
theorem t7135_ok : checkTreeNode 12 85 7 [1,6,0,0,0,4,0,3,0,2,5] [] [] t7135 = true := by
  decide +kernel
def t7134 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t7134_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,3,0,2,5] [6] [] t7134 = true := by
  decide +kernel
def t7133 : CertTree := (.dual 48 [(2,p 0x5d320c51e6962882),(1,p 0x4d11cc51a5922082),(2,p 0x4511cc51a4922082),(3,p 0x44f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t7133_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,3,6,2,5] [] [] t7133 = true := by
  decide +kernel
def t7132 : CertTree := (.dual 10003 [(526,p 0x172d2816939320c51e6962882),(527,p 0x172d2816939120c51a5922082),(526,p 0x18c61238a1082),(526,p 0x631838a1082),(263,p 0xa1082)] [])
theorem t7132_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,6,3,0,2,5] [] [] t7132 = true := by
  decide +kernel
def t7131 : CertTree := (.advance 9 11 t15132)
theorem t7131_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,0,3,0,2,5] [] [] t7131 = true := by
  dsimp only [t7131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15132_ok]
  decide +kernel
def t7130 : CertTree := (.dual 10004 [(488,p 0x172d282e99062873106962882),(488,p 0x172d282a89062873106962882),(244,p 0x1729281e68c628631038a1082),(853,p 0xa1082)] [])
theorem t7130_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,0,3,0,2,5] [] [] t7130 = true := by
  decide +kernel
def t7129 : CertTree := (.advance 9 11 t15131)
theorem t7129_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,0,3,0,2,5] [] [] t7129 = true := by
  dsimp only [t7129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15131_ok]
  decide +kernel
def t7128 : CertTree := (.conflictDup 0 2 9 11)
theorem t7128_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,0,3,0,2,5] [] [] t7128 = true := by
  decide +kernel
def t7127 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t7127_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,3,0,2,5] [6] [] t7127 = true := by
  decide +kernel
def t7126 : CertTree := (.dual 48 [(2,p 0x5d34472906962882),(1,p 0x4d13c62905922082),(2,p 0x4513c62904922082),(3,p 0x44f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t7126_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,0,3,6,2,5] [] [] t7126 = true := by
  decide +kernel
def t7125 : CertTree := (.dual 10004 [(741,p 0x172d281693934472906962882),(92,p 0x172d281693934472905922082),(186,p 0x172d281693913c62905922082),(648,p 0x631838a1082),(555,p 0xa1082)] [])
theorem t7125_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,6,3,0,2,5] [] [] t7125 = true := by
  decide +kernel
def t7124 : CertTree := (.dual 10002 [(417,p 0x172d282e51cc4482906962882),(416,p 0x172d282641cc3c62905922082),(417,p 0x172d282241cc3c62905922082),(833,p 0xa1082)] [])
theorem t7124_ok : checkTreeNode 12 85 7 [1,0,0,4,0,6,0,3,0,2,5] [] [] t7124 = true := by
  decide +kernel
def t7123 : CertTree := (.dual 10004 [(488,p 0x172d282e99062873106962882),(488,p 0x172d282a89062873106962882),(244,p 0x1729281e68c628631038a1082),(853,p 0xa1082)] [])
theorem t7123_ok : checkTreeNode 12 85 7 [1,0,0,4,6,0,0,3,0,2,5] [] [] t7123 = true := by
  decide +kernel
def t7122 : CertTree := (.dual 10005 [(455,p 0x172d282e9a2414818a3162882),(909,p 0x172d282289a314814a3122082),(454,p 0x1118c60a1082)] [])
theorem t7122_ok : checkTreeNode 12 85 7 [1,0,6,4,0,0,0,3,0,2,5] [] [] t7122 = true := by
  decide +kernel
def t7121 : CertTree := (.conflictDup 0 2 9 11)
theorem t7121_ok : checkTreeNode 12 85 7 [1,6,0,4,0,0,0,3,0,2,5] [] [] t7121 = true := by
  decide +kernel
def t7120 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t7120_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,0,3,0,2,5] [6] [] t7120 = true := by
  decide +kernel
def t2847 : CertTree := (.conflictDup 2 4 9 11)
theorem t2847_ok : checkTreeNode 12 85 6 [1,0,3,4,0,0,0,0,0,5,2] [] [] t2847 = true := by
  decide +kernel
def t2846 : CertTree := (.dual 10000 [(424,p 0x5cb524baa99e39481ca3162882),(847,p 0x5cb524ba689e314814a3122082),(254,p 0xb96a4913cf14a5122082),(170,p 0x2d4a1e318c)] [])
theorem t2846_ok : checkTreeNode 12 85 6 [1,0,3,4,0,0,0,0,5,0,2] [] [] t2846 = true := by
  decide +kernel
def t2845 : CertTree := (.dual 10002 [(217,p 0x5d72d282e9a2394818a3162882),(218,p 0x5d72d282689e314818a3162882),(652,p 0x5d72d282689e314814a3122082),(435,p 0x5d725282289a294814a3122082),(652,p 0x2d4a1e318c)] [])
theorem t2845_ok : checkTreeNode 12 85 6 [1,0,3,4,0,0,0,5,0,0,2] [] [] t2845 = true := by
  decide +kernel
def t2844 : CertTree := (.dual 10003 [(435,p 0x5d75cb41c99e39481ca3162882),(435,p 0x5d75c941c89e314814a3122082),(652,p 0x5d74c841c89a294814a3122082),(435,p 0xb528318c)] [])
theorem t2844_ok : checkTreeNode 12 85 6 [1,0,3,4,0,0,5,0,0,0,2] [] [] t2844 = true := by
  decide +kernel
def t2843 : CertTree := (.dual 10002 [(417,p 0x5d75d320e61e314818a3122082),(416,p 0x5d75d320e61e314814a3122082),(417,p 0x5d755320e61e314814a3122082),(417,p 0x5d74d120e61a314814a3122082),(625,p 0xb52839ce)] [])
theorem t2843_ok : checkTreeNode 12 85 6 [1,0,3,4,0,5,0,0,0,0,2] [] [] t2843 = true := by
  decide +kernel
def t2842 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t2842_ok : checkTreeNode 12 85 6 [1,0,3,4,5,0,0,0,0,0,2] [] [] t2842 = true := by
  decide +kernel
def t2841 : CertTree := (.dual 48 [(2,p 0x5d75d74d11ca40c51852882942),(1,p 0x175d74d13c62902946),(2,p 0xbaeba289e3148),(3,p 0xbae8a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t2841_ok : checkTreeNode 12 85 6 [1,5,3,4,0,0,0,0,0,0,2] [] [] t2841 = true := by
  decide +kernel
def t2840 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394818a3162882),(1,p 0xbaeba689e314814a3122082),(2,p 0x5d75d144f18a4122082),(3,p 0x5d74513cd14a40e1882),(1,p 0x16a5113cd14a50a1082)] [])
theorem t2840_ok : checkTreeNode 12 85 6 [1,0,3,4,0,0,0,0,0,0,2] [5] [] t2840 = true := by
  decide +kernel
def t2816 : CertTree := (.branch false t7134 [(1,t7135),(2,t7136),(3,t7137),(4,t7138),(6,t7139),(8,t7140)])
theorem t2816_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,3,0,2,5] [] [] t2816 = true := by
  dsimp only [t2816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7134_ok,t7135_ok,t7136_ok,t7137_ok,t7138_ok,t7139_ok,t7140_ok]
  decide +kernel
def t2815 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05c939889e6962882),(1,p 0xb96b50b5a45ad04c839879a5922082),(2,p 0xb96b50b5a45ad044839879a4922082),(3,p 0x5cb5a85ad244739869638e1882),(1,p 0x172d6a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t2815_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,3,5,2,0] [] [] t2815 = true := by
  decide +kernel
def t2814 : CertTree := (.dual 9998 [(526,p 0xb96b5172d2816938949889e6962882),(181,p 0xb96b5172d281693894988965962882),(115,p 0xb96b5172d281693894988965922082),(181,p 0x5cb5a8b96940b49c8965922082),(148,p 0xb96b5094a459248e1882),(148,p 0x5cb5a859238e1882),(543,p 0xb96b50b10840a1082),(148,p 0x2e5ad414a50a1082)] [])
theorem t2814_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,5,3,0,2,0] [] [] t2814 = true := by
  decide +kernel
def t2813 : CertTree := (.dual 10000 [(357,p 0xb96b5172d282e51cc28e52269a3082),(179,p 0xb96b5172d282241cc20e51a6922082),(714,p 0xb96b5172d282241cc1ce51a58e1882),(714,p 0x5cb5a838a1082),(536,p 0x172d6a0a1082)] [])
theorem t2813_ok : checkTreeNode 12 85 6 [1,0,0,0,5,4,0,3,0,2,0] [] [] t2813 = true := by
  decide +kernel
def t2812 : CertTree := (.dual 10002 [(147,p 0xb96b5172d282e59cc44829069a3082),(147,p 0xb96b5172d282a51cc44829069a3082),(147,p 0xb96b5172d282a51cc4482906922082),(883,p 0xb96b5172d282241cc3c62904922082)] [])
theorem t2812_ok : checkTreeNode 12 85 6 [1,0,0,5,0,4,0,3,0,2,0] [] [] t2812 = true := by
  decide +kernel
def t2811 : CertTree := (.dual 16 [(2,p 0xb96b5172d282241cc44d1483122082),(1,p 0xb96b51529282241cc34910830e1882)] [])
theorem t2811_ok : checkTreeNode 12 85 6 [1,0,5,0,0,4,0,3,0,2,0] [] [] t2811 = true := by
  decide +kernel
def t2810 : CertTree := (.dual 10002 [(1667,p 0xb96b5172d282241cc44d24418820c2),(3333,p 0x5ad6)] [])
theorem t2810_ok : checkTreeNode 12 85 6 [1,5,0,0,0,4,0,3,0,2,0] [] [] t2810 = true := by
  decide +kernel
def t2809 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505c939889e6962882),(1,p 0x172d6a2e5a504c839879a5922082),(2,p 0x172d6a2e5a5044839879a4922082),(3,p 0x5cb5a85a5244739869638e1882),(1,p 0x172d6a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t2809_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,3,0,2,0] [5] [] t2809 = true := by
  decide +kernel
def t2808 : CertTree := (.branch false t7127 [(1,t7128),(2,t7129),(3,t7130),(5,t7131),(6,t7132),(8,t7133)])
theorem t2808_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,3,0,2,5] [] [] t2808 = true := by
  dsimp only [t2808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7127_ok,t7128_ok,t7129_ok,t7130_ok,t7131_ok,t7132_ok,t7133_ok]
  decide +kernel
def t2807 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d320c51e6962882),(1,p 0xb96b50b5a45ad04d11cc51a5922082),(2,p 0xb96b50b5a45ad04511cc51a4922082),(3,p 0x5cb5a85ad244f18c51638e1882),(1,p 0x172d6a1e318c10840a1082),(15,p 0x5ad6)] [])
theorem t2807_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,3,5,2,0] [] [] t2807 = true := by
  decide +kernel
def t2806 : CertTree := (.dual 10004 [(870,p 0xb96b5172d2816939320c51e6962882),(217,p 0xb96b517292812939120c51638e1882),(652,p 0x5cb5a838a1082)] [])
theorem t2806_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,5,3,0,2,0] [] [] t2806 = true := by
  decide +kernel
def t2805 : CertTree := (.dual 10000 [(357,p 0xb96b5172d282e51cc28e52269a3082),(179,p 0xb96b5172d282241cc20e51a6922082),(714,p 0xb96b5172d282241cc1ce51a58e1882),(714,p 0x5cb5a838a1082),(536,p 0x172d6a0a1082)] [])
theorem t2805_ok : checkTreeNode 12 85 6 [1,0,0,0,4,5,0,3,0,2,0] [] [] t2805 = true := by
  decide +kernel
def t2804 : CertTree := (.dual 10002 [(531,p 0xb96b5172d282e99062873106962882),(439,p 0xb96b5172d282688e62873106962882),(151,p 0xb96b51729281e68c628631048a1082),(19,p 0x2e5ad45c94a079a318a18c40a1082),(15,p 0x2e5ad45494a079a318a18c40a1082),(19,p 0xb96b50a4a479a318a18c40a1082),(351,p 0x172d6a14948f18c60a1082),(215,p 0xb96b50f18c60a1082),(317,p 0x2e5ad41ce70a1082),(34,p 0x172d6a0a1082)] [])
theorem t2804_ok : checkTreeNode 12 85 6 [1,0,0,5,4,0,0,3,0,2,0] [] [] t2804 = true := by
  decide +kernel
def t2803 : CertTree := (.dual 100 [(1,p 0xb96b5172d282e890628d1883162882),(7,p 0xb96b5172d282a890628d1883162882),(1,p 0xb96b5172d282a890628b1483162882),(4,p 0xb96b5172d2822890628b10830e1882),(3,p 0x5cb5a84a523cd18c50e1882)] [])
theorem t2803_ok : checkTreeNode 12 85 6 [1,0,5,0,4,0,0,3,0,2,0] [] [] t2803 = true := by
  decide +kernel
def t2802 : CertTree := (.dual 10001 [(417,p 0xb96b5172d282a890628d34518828c2),(833,p 0xb96b5172d282a890628d2c418820c2),(833,p 0xb5ac318c),(4167,p 0x5ad6)] [])
theorem t2802_ok : checkTreeNode 12 85 6 [1,5,0,0,4,0,0,3,0,2,0] [] [] t2802 = true := by
  decide +kernel
def t2801 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d320c51e6962882),(1,p 0x172d6a2e5a504d11cc51a5922082),(2,p 0x172d6a2e5a504511cc51a4922082),(3,p 0x5cb5a85a5244f18c51638e1882),(1,p 0x172d6a1e318c10840a1082),(15,p 0x5ad6)] [])
theorem t2801_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,3,0,2,0] [5] [] t2801 = true := by
  decide +kernel
def t2800 : CertTree := (.branch false t7120 [(1,t7121),(2,t7122),(4,t7123),(5,t7124),(6,t7125),(8,t7126)])
theorem t2800_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,3,0,2,5] [] [] t2800 = true := by
  dsimp only [t2800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7120_ok,t7121_ok,t7122_ok,t7123_ok,t7124_ok,t7125_ok,t7126_ok]
  decide +kernel
def t2799 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d34472906962882),(1,p 0xb96b50b5a45ad04d13c62905922082),(2,p 0xb96b50b5a45ad04513c62904922082),(3,p 0x5cb5a85ad244f34529038e1882),(1,p 0x2e5ad43cd14a50a1082),(15,p 0x5ad6)] [])
theorem t2799_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,3,5,2,0] [] [] t2799 = true := by
  decide +kernel
def t2798 : CertTree := (.dual 10000 [(682,p 0xb96b5172d281693934472906962882),(227,p 0xb96b5172d281493913c62905922082),(227,p 0xb96b51729281293913c62904922082),(228,p 0xb96b50731838a1082)] [])
theorem t2798_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,5,3,0,2,0] [] [] t2798 = true := by
  decide +kernel
def t2797 : CertTree := (.dual 10002 [(147,p 0xb96b5172d282e59cc44829069a3082),(147,p 0xb96b5172d282a51cc44829069a3082),(147,p 0xb96b5172d282a51cc4482906922082),(883,p 0xb96b5172d282241cc3c62904922082)] [])
theorem t2797_ok : checkTreeNode 12 85 6 [1,0,0,4,0,5,0,3,0,2,0] [] [] t2797 = true := by
  decide +kernel
def t2796 : CertTree := (.dual 10002 [(531,p 0xb96b5172d282e99062873106962882),(439,p 0xb96b5172d282688e62873106962882),(151,p 0xb96b51729281e68c628631048a1082),(19,p 0x2e5ad45c94a079a318a18c40a1082),(15,p 0x2e5ad45494a079a318a18c40a1082),(19,p 0xb96b50a4a479a318a18c40a1082),(351,p 0x172d6a14948f18c60a1082),(215,p 0xb96b50f18c60a1082),(317,p 0x2e5ad41ce70a1082),(34,p 0x172d6a0a1082)] [])
theorem t2796_ok : checkTreeNode 12 85 6 [1,0,0,4,5,0,0,3,0,2,0] [] [] t2796 = true := by
  decide +kernel
def t2795 : CertTree := (.dual 10001 [(60,p 0xb96b5172d282689e39481ca3162882),(181,p 0xb96b5172d282689e39481ca3122082),(964,p 0xb96b5172d282689e314814a3122082),(60,p 0xb96b51729282689e314814a3122082),(181,p 0xb96b51725282289e314814a3122082),(120,p 0x172d6a1694913cd14a4122082),(121,p 0x5cb5a84a5244f14a50e1882)] [])
theorem t2795_ok : checkTreeNode 12 85 6 [1,0,5,4,0,0,0,3,0,2,0] [] [] t2795 = true := by
  decide +kernel
def t2794 : CertTree := (.dual 10000 [(833,p 0xb96b5172d282a8a231482c518828c2),(417,p 0xb96b5172d282a8a2314824418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t2794_ok : checkTreeNode 12 85 6 [1,5,0,4,0,0,0,3,0,2,0] [] [] t2794 = true := by
  decide +kernel
def t2793 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d34472906962882),(1,p 0x172d6a2e5a504d13c62905922082),(2,p 0x172d6a2e5a504513c62904922082),(3,p 0x5cb5a85a5244f34529038e1882),(1,p 0x2e5ad43cd14a50a1082),(15,p 0x5ad6)] [])
theorem t2793_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,3,0,2,0] [5] [] t2793 = true := by
  decide +kernel
def t859 : CertTree := (.branch false t2840 [(1,t2841),(4,t2842),(5,t2843),(6,t2844),(7,t2845),(8,t2846),(9,t2847)])
theorem t859_ok : checkTreeNode 12 85 5 [1,0,3,4,0,0,0,0,0,0,2] [] [] t859 = true := by
  dsimp only [t859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2840_ok,t2841_ok,t2842_ok,t2843_ok,t2844_ok,t2845_ok,t2846_ok,t2847_ok]
  decide +kernel
def t858 : CertTree := (.dual 10000 [(312,p 0xbaeba689e68c41852082902),(313,p 0xbae9a689e58a41842082102),(625,p 0xbaa9a279a48841842082102),(2500,p 0xba689e6962108),(1875,p 0x9a279a294a)] [])
theorem t858_ok : checkTreeNode 12 85 5 [1,4,3,0,0,0,0,0,0,0,2] [] [] t858 = true := by
  decide +kernel
def t857 : CertTree := (.dual 48 [(2,p 0x175d75d344f1883162882),(1,p 0x175d74d13cd1483122082),(2,p 0x175d74513cd1083122082),(3,p 0x5d74513cd14840e1882),(1,p 0x5a9444f34b10840a1082)] [])
theorem t857_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,0,0,0,0,2] [4] [] t857 = true := by
  decide +kernel
def t855 : CertTree := (.dual 10001 [(88,p 0x2ebaa79e6922082),(87,p 0x2eba279a5922082),(176,p 0x2ea9e79a58e1882),(526,p 0x2e89e69648e1882),(439,p 0x2e79e69648a1082),(2631,p 0x2279a59238a1082),(2193,p 0x79a59218c6)] [])
theorem t855_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,0,4,2,3] [] [] t855 = true := by
  decide +kernel
def t848 : CertTree := (.conflictDup 0 2 9 11)
theorem t848_ok : checkTreeNode 12 85 5 [1,4,0,0,0,0,0,0,0,2,3] [] [] t848 = true := by
  decide +kernel
def t847 : CertTree := (.dual 48 [(2,p 0xbaeba689e6962882),(1,p 0xbae9a279a5922082),(2,p 0xbae8a279a4922082),(3,p 0xba289e69638e1882),(1,p 0x44f34b10840a1082)] [])
theorem t847_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,0,0,2,3] [4] [] t847 = true := by
  decide +kernel
def t845 : CertTree := (.dual 48 [(2,p 0x172d6a16b48b5a0ba689e6962882),(1,p 0x172d6a16b48b5a09a279a5922082),(2,p 0x172d6a16b48b5a08a279a4922082),(3,p 0xb96b50b5a489e69638e1882),(1,p 0xb96b50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t845_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,3,4,2,0] [] [] t845 = true := by
  decide +kernel
def t844 : CertTree := (.dual 9999 [(165,p 0x172d6a2e5a502d272a8a26962882),(331,p 0x172d6a2e5a502d272289e5962882),(578,p 0x172d6a2e5a502d272289a5922082),(83,p 0x172d6a1e59238e1082),(579,p 0x172d6a1a59238a1082),(578,p 0xb96b50631838a1082)] [])
theorem t844_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,4,3,0,2,0] [] [] t844 = true := by
  decide +kernel
def t843 : CertTree := (.branch false t2809 [(1,t2810),(2,t2811),(3,t2812),(4,t2813),(6,t2814),(8,t2815),(10,t2816)])
theorem t843_ok : checkTreeNode 12 85 5 [1,0,0,0,0,4,0,3,0,2,0] [] [] t843 = true := by
  dsimp only [t843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2809_ok,t2810_ok,t2811_ok,t2812_ok,t2813_ok,t2814_ok,t2815_ok,t2816_ok]
  decide +kernel
def t842 : CertTree := (.branch false t2801 [(1,t2802),(2,t2803),(3,t2804),(5,t2805),(6,t2806),(8,t2807),(10,t2808)])
theorem t842_ok : checkTreeNode 12 85 5 [1,0,0,0,4,0,0,3,0,2,0] [] [] t842 = true := by
  dsimp only [t842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2801_ok,t2802_ok,t2803_ok,t2804_ok,t2805_ok,t2806_ok,t2807_ok,t2808_ok]
  decide +kernel
def t841 : CertTree := (.branch false t2793 [(1,t2794),(2,t2795),(4,t2796),(5,t2797),(6,t2798),(8,t2799),(10,t2800)])
theorem t841_ok : checkTreeNode 12 85 5 [1,0,0,4,0,0,0,3,0,2,0] [] [] t841 = true := by
  dsimp only [t841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2793_ok,t2794_ok,t2795_ok,t2796_ok,t2797_ok,t2798_ok,t2799_ok,t2800_ok]
  decide +kernel
end Pure12L85
