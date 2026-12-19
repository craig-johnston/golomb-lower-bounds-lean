import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210740 : CertTree := (.conflictDup 1 4 7 10)
theorem t210740_ok : checkTreeNode 12 85 17 [1,5,13,8,14,11,4,16,3,7,2] [] [] t210740 = true := by
  decide +kernel
def t210739 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210739_ok : checkTreeNode 12 85 17 [1,5,13,8,14,11,4,0,3,7,2] [16] [] t210739 = true := by
  decide +kernel
def t210738 : CertTree := (.conflictDup 0 4 7 10)
theorem t210738_ok : checkTreeNode 12 85 17 [1,5,9,12,7,0,4,16,3,8,2] [] [] t210738 = true := by
  decide +kernel
def t210737 : CertTree := (.conflictDup 0 4 4 7)
theorem t210737_ok : checkTreeNode 12 85 17 [1,5,9,12,7,16,4,0,3,8,2] [] [] t210737 = true := by
  decide +kernel
def t210736 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t210736_ok : checkTreeNode 12 85 17 [1,5,9,12,7,0,4,0,3,8,2] [16] [] t210736 = true := by
  decide +kernel
def t209766 : CertTree := (.conflictDup 5 7 7 9)
theorem t209766_ok : checkTreeNode 12 85 16 [1,5,11,13,8,14,4,15,3,7,2] [] [] t209766 = true := by
  decide +kernel
def t209765 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t209765_ok : checkTreeNode 12 85 16 [1,5,11,13,8,14,4,0,3,7,2] [15] [] t209765 = true := by
  decide +kernel
def t209764 : CertTree := (.branch false t210739 [(7,t210740)])
theorem t209764_ok : checkTreeNode 12 85 16 [1,5,13,8,14,11,4,0,3,7,2] [] [] t209764 = true := by
  dsimp only [t209764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210739_ok,t210740_ok]
  decide +kernel
def t209763 : CertTree := (.branch false t210736 [(5,t210737),(7,t210738)])
theorem t209763_ok : checkTreeNode 12 85 16 [1,5,9,12,7,0,4,0,3,8,2] [] [] t209763 = true := by
  dsimp only [t209763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210736_ok,t210737_ok,t210738_ok]
  decide +kernel
def t206355 : CertTree := (.conflictDup 3 5 6 9)
theorem t206355_ok : checkTreeNode 12 85 15 [1,5,0,13,8,11,4,14,3,7,2] [] [] t206355 = true := by
  decide +kernel
def t206354 : CertTree := (.conflictDup 1 3 4 6)
theorem t206354_ok : checkTreeNode 12 85 15 [1,5,14,13,8,11,4,0,3,7,2] [] [] t206354 = true := by
  decide +kernel
def t206353 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206353_ok : checkTreeNode 12 85 15 [1,5,0,13,8,11,4,0,3,7,2] [14] [] t206353 = true := by
  decide +kernel
def t206352 : CertTree := (.conflictDup 5 7 7 9)
theorem t206352_ok : checkTreeNode 12 85 15 [1,5,0,11,8,13,4,14,3,7,2] [] [] t206352 = true := by
  decide +kernel
def t206351 : CertTree := (.conflictDup 2 4 4 7)
theorem t206351_ok : checkTreeNode 12 85 15 [1,5,14,11,8,13,4,0,3,7,2] [] [] t206351 = true := by
  decide +kernel
def t206350 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206350_ok : checkTreeNode 12 85 15 [1,5,0,11,8,13,4,0,3,7,2] [14] [] t206350 = true := by
  decide +kernel
def t206349 : CertTree := (.conflictDup 2 4 7 10)
theorem t206349_ok : checkTreeNode 12 85 15 [1,5,11,13,8,0,4,14,3,7,2] [] [] t206349 = true := by
  decide +kernel
def t206348 : CertTree := (.branch false t209765 [(7,t209766)])
theorem t206348_ok : checkTreeNode 12 85 15 [1,5,11,13,8,14,4,0,3,7,2] [] [] t206348 = true := by
  dsimp only [t206348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209765_ok,t209766_ok]
  decide +kernel
def t206347 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206347_ok : checkTreeNode 12 85 15 [1,5,11,13,8,0,4,0,3,7,2] [14] [] t206347 = true := by
  decide +kernel
def t206346 : CertTree := (.conflictDup 4 6 7 10)
theorem t206346_ok : checkTreeNode 12 85 15 [1,5,0,8,13,11,4,14,3,7,2] [] [] t206346 = true := by
  decide +kernel
def t206345 : CertTree := (.conflictDup 0 4 4 7)
theorem t206345_ok : checkTreeNode 12 85 15 [1,5,14,8,13,11,4,0,3,7,2] [] [] t206345 = true := by
  decide +kernel
def t206344 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206344_ok : checkTreeNode 12 85 15 [1,5,0,8,13,11,4,0,3,7,2] [14] [] t206344 = true := by
  decide +kernel
def t206343 : CertTree := (.conflictDup 1 4 7 11)
theorem t206343_ok : checkTreeNode 12 85 15 [1,5,13,8,0,11,4,14,3,7,2] [] [] t206343 = true := by
  decide +kernel
def t206342 : CertTree := (.advance 5 7 t209764)
theorem t206342_ok : checkTreeNode 12 85 15 [1,5,13,8,14,11,4,0,3,7,2] [] [] t206342 = true := by
  dsimp only [t206342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209764_ok]
  decide +kernel
def t206341 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t206341_ok : checkTreeNode 12 85 15 [1,5,13,8,0,11,4,0,3,7,2] [14] [] t206341 = true := by
  decide +kernel
def t206340 : CertTree := (.conflictDup 4 6 7 10)
theorem t206340_ok : checkTreeNode 12 85 15 [1,5,0,8,11,13,4,14,3,7,2] [] [] t206340 = true := by
  decide +kernel
def t206339 : CertTree := (.conflictDup 0 4 4 7)
theorem t206339_ok : checkTreeNode 12 85 15 [1,5,14,8,11,13,4,0,3,7,2] [] [] t206339 = true := by
  decide +kernel
def t206338 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206338_ok : checkTreeNode 12 85 15 [1,5,0,8,11,13,4,0,3,7,2] [14] [] t206338 = true := by
  decide +kernel
def t206337 : CertTree := (.conflictDup 3 5 7 9)
theorem t206337_ok : checkTreeNode 12 85 15 [1,5,0,8,9,7,4,14,3,10,2] [] [] t206337 = true := by
  decide +kernel
def t206336 : CertTree := (.conflictDup 0 3 4 7)
theorem t206336_ok : checkTreeNode 12 85 15 [1,5,14,8,9,7,4,0,3,10,2] [] [] t206336 = true := by
  decide +kernel
def t206335 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206335_ok : checkTreeNode 12 85 15 [1,5,0,8,9,7,4,0,3,10,2] [14] [] t206335 = true := by
  decide +kernel
def t206334 : CertTree := (.conflictDup 0 4 7 11)
theorem t206334_ok : checkTreeNode 12 85 15 [1,5,12,9,7,0,4,14,3,8,2] [] [] t206334 = true := by
  decide +kernel
def t206333 : CertTree := (.conflictDup 0 3 5 7)
theorem t206333_ok : checkTreeNode 12 85 15 [1,5,12,9,7,14,4,0,3,8,2] [] [] t206333 = true := by
  decide +kernel
def t206332 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206332_ok : checkTreeNode 12 85 15 [1,5,12,9,7,0,4,0,3,8,2] [14] [] t206332 = true := by
  decide +kernel
def t206331 : CertTree := (.advance 0 3 t209763)
theorem t206331_ok : checkTreeNode 12 85 15 [1,5,9,12,7,0,4,0,3,8,2] [] [] t206331 = true := by
  dsimp only [t206331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209763_ok]
  decide +kernel
def t206330 : CertTree := (.conflictDup 0 4 7 10)
theorem t206330_ok : checkTreeNode 12 85 15 [1,5,12,7,9,0,4,14,3,8,2] [] [] t206330 = true := by
  decide +kernel
def t206329 : CertTree := (.conflictDup 0 3 5 7)
theorem t206329_ok : checkTreeNode 12 85 15 [1,5,12,7,9,14,4,0,3,8,2] [] [] t206329 = true := by
  decide +kernel
def t206328 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206328_ok : checkTreeNode 12 85 15 [1,5,12,7,9,0,4,0,3,8,2] [14] [] t206328 = true := by
  decide +kernel
def t196924 : CertTree := (.conflictDup 4 7 7 10)
theorem t196924_ok : checkTreeNode 12 85 14 [1,5,0,0,8,11,4,13,3,7,2] [] [] t196924 = true := by
  decide +kernel
def t196923 : CertTree := (.branch false t206353 [(2,t206354),(7,t206355)])
theorem t196923_ok : checkTreeNode 12 85 14 [1,5,0,13,8,11,4,0,3,7,2] [] [] t196923 = true := by
  dsimp only [t196923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206353_ok,t206354_ok,t206355_ok]
  decide +kernel
def t196922 : CertTree := (.conflictDup 0 3 4 6)
theorem t196922_ok : checkTreeNode 12 85 14 [1,5,13,0,8,11,4,0,3,7,2] [] [] t196922 = true := by
  decide +kernel
def t196921 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t196921_ok : checkTreeNode 12 85 14 [1,5,0,0,8,11,4,0,3,7,2] [13] [] t196921 = true := by
  decide +kernel
def t196920 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t196920_ok : checkTreeNode 12 85 14 [1,5,0,11,8,0,4,13,3,7,2] [] [] t196920 = true := by
  decide +kernel
def t196919 : CertTree := (.branch false t206350 [(2,t206351),(7,t206352)])
theorem t196919_ok : checkTreeNode 12 85 14 [1,5,0,11,8,13,4,0,3,7,2] [] [] t196919 = true := by
  dsimp only [t196919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206350_ok,t206351_ok,t206352_ok]
  decide +kernel
def t196918 : CertTree := (.conflictDup 0 3 3 5)
theorem t196918_ok : checkTreeNode 12 85 14 [1,5,13,11,8,0,4,0,3,7,2] [] [] t196918 = true := by
  decide +kernel
def t196917 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t196917_ok : checkTreeNode 12 85 14 [1,5,0,11,8,0,4,0,3,7,2] [13] [] t196917 = true := by
  decide +kernel
def t196916 : CertTree := (.conflictDup 1 3 7 9)
theorem t196916_ok : checkTreeNode 12 85 14 [1,5,11,0,8,0,4,13,3,7,2] [] [] t196916 = true := by
  decide +kernel
def t196915 : CertTree := (.conflictDup 0 3 5 7)
theorem t196915_ok : checkTreeNode 12 85 14 [1,5,11,0,8,13,4,0,3,7,2] [] [] t196915 = true := by
  decide +kernel
def t196914 : CertTree := (.branch false t206347 [(5,t206348),(7,t206349)])
theorem t196914_ok : checkTreeNode 12 85 14 [1,5,11,13,8,0,4,0,3,7,2] [] [] t196914 = true := by
  dsimp only [t196914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206347_ok,t206348_ok,t206349_ok]
  decide +kernel
def t196913 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t196913_ok : checkTreeNode 12 85 14 [1,5,11,0,8,0,4,0,3,7,2] [13] [] t196913 = true := by
  decide +kernel
def t196912 : CertTree := (.dual 10002 [(1667,p 0x1a294824418820c2),(5000,p 0x294a)] [])
theorem t196912_ok : checkTreeNode 12 85 14 [1,5,0,8,0,11,4,13,3,7,2] [] [] t196912 = true := by
  decide +kernel
def t196911 : CertTree := (.branch false t206344 [(2,t206345),(7,t206346)])
theorem t196911_ok : checkTreeNode 12 85 14 [1,5,0,8,13,11,4,0,3,7,2] [] [] t196911 = true := by
  dsimp only [t196911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206344_ok,t206345_ok,t206346_ok]
  decide +kernel
def t196910 : CertTree := (.branch false t206341 [(4,t206342),(7,t206343)])
theorem t196910_ok : checkTreeNode 12 85 14 [1,5,13,8,0,11,4,0,3,7,2] [] [] t196910 = true := by
  dsimp only [t196910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206341_ok,t206342_ok,t206343_ok]
  decide +kernel
def t196909 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t196909_ok : checkTreeNode 12 85 14 [1,5,0,8,0,11,4,0,3,7,2] [13] [] t196909 = true := by
  decide +kernel
def t196908 : CertTree := (.dual 6 [(1,p 0x447314318824418820c2)] [])
theorem t196908_ok : checkTreeNode 12 85 14 [1,5,0,8,11,0,4,13,3,7,2] [] [] t196908 = true := by
  decide +kernel
def t196907 : CertTree := (.branch false t206338 [(2,t206339),(7,t206340)])
theorem t196907_ok : checkTreeNode 12 85 14 [1,5,0,8,11,13,4,0,3,7,2] [] [] t196907 = true := by
  dsimp only [t196907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206338_ok,t206339_ok,t206340_ok]
  decide +kernel
def t196906 : CertTree := (.conflictDup 0 3 3 5)
theorem t196906_ok : checkTreeNode 12 85 14 [1,5,13,8,11,0,4,0,3,7,2] [] [] t196906 = true := by
  decide +kernel
def t196905 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t196905_ok : checkTreeNode 12 85 14 [1,5,0,8,11,0,4,0,3,7,2] [13] [] t196905 = true := by
  decide +kernel
def t196904 : CertTree := (.branch false t206335 [(2,t206336),(7,t206337)])
theorem t196904_ok : checkTreeNode 12 85 14 [1,5,0,8,9,7,4,0,3,10,2] [] [] t196904 = true := by
  dsimp only [t196904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206335_ok,t206336_ok,t206337_ok]
  decide +kernel
def t196903 : CertTree := (.branch false t206332 [(5,t206333),(7,t206334)])
theorem t196903_ok : checkTreeNode 12 85 14 [1,5,12,9,7,0,4,0,3,8,2] [] [] t196903 = true := by
  dsimp only [t196903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206332_ok,t206333_ok,t206334_ok]
  decide +kernel
def t196902 : CertTree := (.advance 1 3 t206331)
theorem t196902_ok : checkTreeNode 12 85 14 [1,5,9,12,7,0,4,0,3,8,2] [] [] t196902 = true := by
  dsimp only [t196902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206331_ok]
  decide +kernel
def t196901 : CertTree := (.branch false t206328 [(5,t206329),(7,t206330)])
theorem t196901_ok : checkTreeNode 12 85 14 [1,5,12,7,9,0,4,0,3,8,2] [] [] t196901 = true := by
  dsimp only [t196901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206328_ok,t206329_ok,t206330_ok]
  decide +kernel
def t176946 : CertTree := (.branch false t196921 [(2,t196922),(3,t196923),(7,t196924)])
theorem t176946_ok : checkTreeNode 12 85 13 [1,5,0,0,8,11,4,0,3,7,2] [] [] t176946 = true := by
  dsimp only [t176946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196921_ok,t196922_ok,t196923_ok,t196924_ok]
  decide +kernel
def t176945 : CertTree := (.branch false t196917 [(2,t196918),(5,t196919),(7,t196920)])
theorem t176945_ok : checkTreeNode 12 85 13 [1,5,0,11,8,0,4,0,3,7,2] [] [] t176945 = true := by
  dsimp only [t176945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196917_ok,t196918_ok,t196919_ok,t196920_ok]
  decide +kernel
def t176944 : CertTree := (.branch false t196913 [(3,t196914),(5,t196915),(7,t196916)])
theorem t176944_ok : checkTreeNode 12 85 13 [1,5,11,0,8,0,4,0,3,7,2] [] [] t176944 = true := by
  dsimp only [t176944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196913_ok,t196914_ok,t196915_ok,t196916_ok]
  decide +kernel
def t176943 : CertTree := (.branch false t196909 [(2,t196910),(4,t196911),(7,t196912)])
theorem t176943_ok : checkTreeNode 12 85 13 [1,5,0,8,0,11,4,0,3,7,2] [] [] t176943 = true := by
  dsimp only [t176943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196909_ok,t196910_ok,t196911_ok,t196912_ok]
  decide +kernel
def t176942 : CertTree := (.branch false t196905 [(2,t196906),(5,t196907),(7,t196908)])
theorem t176942_ok : checkTreeNode 12 85 13 [1,5,0,8,11,0,4,0,3,7,2] [] [] t176942 = true := by
  dsimp only [t176942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196905_ok,t196906_ok,t196907_ok,t196908_ok]
  decide +kernel
def t176941 : CertTree := (.advance 8 10 t196904)
theorem t176941_ok : checkTreeNode 12 85 13 [1,5,0,8,9,7,4,0,3,10,2] [] [] t176941 = true := by
  dsimp only [t176941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196904_ok]
  decide +kernel
def t176940 : CertTree := (.conflictDup 3 5 6 8)
theorem t176940_ok : checkTreeNode 12 85 13 [1,5,0,9,7,0,4,12,3,8,2] [] [] t176940 = true := by
  decide +kernel
def t176939 : CertTree := (.conflictDup 3 5 5 7)
theorem t176939_ok : checkTreeNode 12 85 13 [1,5,0,9,7,12,4,0,3,8,2] [] [] t176939 = true := by
  decide +kernel
def t176938 : CertTree := (.advance 8 11 t196903)
theorem t176938_ok : checkTreeNode 12 85 13 [1,5,12,9,7,0,4,0,3,8,2] [] [] t176938 = true := by
  dsimp only [t176938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196903_ok]
  decide +kernel
def t176937 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t176937_ok : checkTreeNode 12 85 13 [1,5,0,9,7,0,4,0,3,8,2] [12] [] t176937 = true := by
  decide +kernel
def t176936 : CertTree := (.conflictDup 0 3 7 9)
theorem t176936_ok : checkTreeNode 12 85 13 [1,5,9,0,7,0,4,12,3,8,2] [] [] t176936 = true := by
  decide +kernel
def t176935 : CertTree := (.dual 5 [(1,p 0x152507162106),(2,p 0x2108)] [])
theorem t176935_ok : checkTreeNode 12 85 13 [1,5,9,0,7,12,4,0,3,8,2] [] [] t176935 = true := by
  decide +kernel
def t176934 : CertTree := (.advance 8 11 t196902)
theorem t176934_ok : checkTreeNode 12 85 13 [1,5,9,12,7,0,4,0,3,8,2] [] [] t176934 = true := by
  dsimp only [t176934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196902_ok]
  decide +kernel
def t176933 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t176933_ok : checkTreeNode 12 85 13 [1,5,9,0,7,0,4,0,3,8,2] [12] [] t176933 = true := by
  decide +kernel
def t176932 : CertTree := (.conflictDup 3 5 6 8)
theorem t176932_ok : checkTreeNode 12 85 13 [1,5,0,7,9,0,4,12,3,8,2] [] [] t176932 = true := by
  decide +kernel
def t176931 : CertTree := (.conflictDup 3 5 5 7)
theorem t176931_ok : checkTreeNode 12 85 13 [1,5,0,7,9,12,4,0,3,8,2] [] [] t176931 = true := by
  decide +kernel
def t176930 : CertTree := (.advance 8 11 t196901)
theorem t176930_ok : checkTreeNode 12 85 13 [1,5,12,7,9,0,4,0,3,8,2] [] [] t176930 = true := by
  dsimp only [t176930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196901_ok]
  decide +kernel
def t176929 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t176929_ok : checkTreeNode 12 85 13 [1,5,0,7,9,0,4,0,3,8,2] [12] [] t176929 = true := by
  decide +kernel
def t143785 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t143785_ok : checkTreeNode 12 85 12 [1,5,0,0,8,0,4,11,3,7,2] [] [] t143785 = true := by
  decide +kernel
def t143784 : CertTree := (.advance 8 11 t176946)
theorem t143784_ok : checkTreeNode 12 85 12 [1,5,0,0,8,11,4,0,3,7,2] [] [] t143784 = true := by
  dsimp only [t143784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176946_ok]
  decide +kernel
def t143783 : CertTree := (.advance 8 11 t176945)
theorem t143783_ok : checkTreeNode 12 85 12 [1,5,0,11,8,0,4,0,3,7,2] [] [] t143783 = true := by
  dsimp only [t143783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176945_ok]
  decide +kernel
def t143782 : CertTree := (.advance 8 11 t176944)
theorem t143782_ok : checkTreeNode 12 85 12 [1,5,11,0,8,0,4,0,3,7,2] [] [] t143782 = true := by
  dsimp only [t143782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176944_ok]
  decide +kernel
def t143781 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t143781_ok : checkTreeNode 12 85 12 [1,5,0,0,8,0,4,0,3,7,2] [11] [] t143781 = true := by
  decide +kernel
def t143780 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t143780_ok : checkTreeNode 12 85 12 [1,5,0,8,0,0,4,11,3,7,2] [] [] t143780 = true := by
  decide +kernel
def t143779 : CertTree := (.advance 8 11 t176943)
theorem t143779_ok : checkTreeNode 12 85 12 [1,5,0,8,0,11,4,0,3,7,2] [] [] t143779 = true := by
  dsimp only [t143779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176943_ok]
  decide +kernel
def t143778 : CertTree := (.advance 8 11 t176942)
theorem t143778_ok : checkTreeNode 12 85 12 [1,5,0,8,11,0,4,0,3,7,2] [] [] t143778 = true := by
  dsimp only [t143778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176942_ok]
  decide +kernel
def t143777 : CertTree := (.dual 10000 [(3333,p 0x4c841c7962948),(3334,p 0x1a294a)] [])
theorem t143777_ok : checkTreeNode 12 85 12 [1,5,11,8,0,0,4,0,3,7,2] [] [] t143777 = true := by
  decide +kernel
def t143776 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t143776_ok : checkTreeNode 12 85 12 [1,5,0,8,0,0,4,0,3,7,2] [11] [] t143776 = true := by
  decide +kernel
def t143775 : CertTree := (.advance 9 11 t176941)
theorem t143775_ok : checkTreeNode 12 85 12 [1,5,0,8,9,7,4,0,3,10,2] [] [] t143775 = true := by
  dsimp only [t143775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176941_ok]
  decide +kernel
def t143774 : CertTree := (.branch false t176937 [(2,t176938),(5,t176939),(7,t176940)])
theorem t143774_ok : checkTreeNode 12 85 12 [1,5,0,9,7,0,4,0,3,8,2] [] [] t143774 = true := by
  dsimp only [t143774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176937_ok,t176938_ok,t176939_ok,t176940_ok]
  decide +kernel
def t143773 : CertTree := (.branch false t176933 [(3,t176934),(5,t176935),(7,t176936)])
theorem t143773_ok : checkTreeNode 12 85 12 [1,5,9,0,7,0,4,0,3,8,2] [] [] t143773 = true := by
  dsimp only [t143773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176933_ok,t176934_ok,t176935_ok,t176936_ok]
  decide +kernel
def t143772 : CertTree := (.branch false t176929 [(2,t176930),(5,t176931),(7,t176932)])
theorem t143772_ok : checkTreeNode 12 85 12 [1,5,0,7,9,0,4,0,3,8,2] [] [] t143772 = true := by
  dsimp only [t143772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176929_ok,t176930_ok,t176931_ok,t176932_ok]
  decide +kernel
def t104770 : CertTree := (.branch false t143781 [(2,t143782),(3,t143783),(5,t143784),(7,t143785)])
theorem t104770_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,4,0,3,7,2] [] [] t104770 = true := by
  dsimp only [t104770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143781_ok,t143782_ok,t143783_ok,t143784_ok,t143785_ok]
  decide +kernel
def t104769 : CertTree := (.branch false t143776 [(2,t143777),(4,t143778),(5,t143779),(7,t143780)])
theorem t104769_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,4,0,3,7,2] [] [] t104769 = true := by
  dsimp only [t104769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143776_ok,t143777_ok,t143778_ok,t143779_ok,t143780_ok]
  decide +kernel
def t104768 : CertTree := (.conflictDup 4 6 8 11)
theorem t104768_ok : checkTreeNode 12 85 11 [1,5,0,9,8,7,4,0,3,10,2] [] [] t104768 = true := by
  decide +kernel
def t104767 : CertTree := (.conflictDup 3 5 6 9)
theorem t104767_ok : checkTreeNode 12 85 11 [1,5,0,9,8,7,4,10,3,0,2] [] [] t104767 = true := by
  decide +kernel
def t104766 : CertTree := (.conflictDup 2 4 4 7)
theorem t104766_ok : checkTreeNode 12 85 11 [1,5,10,9,8,7,4,0,3,0,2] [] [] t104766 = true := by
  decide +kernel
def t104765 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104765_ok : checkTreeNode 12 85 11 [1,5,0,9,8,7,4,0,3,0,2] [10] [] t104765 = true := by
  decide +kernel
def t104764 : CertTree := (.advance 5 7 t143775)
theorem t104764_ok : checkTreeNode 12 85 11 [1,5,0,8,9,7,4,0,3,10,2] [] [] t104764 = true := by
  dsimp only [t104764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143775_ok]
  decide +kernel
def t104763 : CertTree := (.conflictDup 3 5 6 9)
theorem t104763_ok : checkTreeNode 12 85 11 [1,5,0,8,9,7,4,10,3,0,2] [] [] t104763 = true := by
  decide +kernel
def t104762 : CertTree := (.conflictDup 0 3 4 6)
theorem t104762_ok : checkTreeNode 12 85 11 [1,5,10,8,9,7,4,0,3,0,2] [] [] t104762 = true := by
  decide +kernel
def t104761 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104761_ok : checkTreeNode 12 85 11 [1,5,0,8,9,7,4,0,3,0,2] [10] [] t104761 = true := by
  decide +kernel
def t104760 : CertTree := (.conflictDup 1 3 8 10)
theorem t104760_ok : checkTreeNode 12 85 11 [1,5,8,0,9,7,4,0,3,10,2] [] [] t104760 = true := by
  decide +kernel
def t104759 : CertTree := (.conflictDup 1 3 7 9)
theorem t104759_ok : checkTreeNode 12 85 11 [1,5,8,0,9,7,4,10,3,0,2] [] [] t104759 = true := by
  decide +kernel
def t104758 : CertTree := (.dual 16 [(3,p 0x2e5a924c941c420c),(1,p 0x5cb5244210)] [])
theorem t104758_ok : checkTreeNode 12 85 11 [1,5,8,10,9,7,4,0,3,0,2] [] [] t104758 = true := by
  decide +kernel
def t104757 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104757_ok : checkTreeNode 12 85 11 [1,5,8,0,9,7,4,0,3,0,2] [10] [] t104757 = true := by
  decide +kernel
def t104756 : CertTree := (.advance 8 10 t143774)
theorem t104756_ok : checkTreeNode 12 85 11 [1,5,0,9,7,0,4,0,3,8,2] [] [] t104756 = true := by
  dsimp only [t104756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143774_ok]
  decide +kernel
def t104755 : CertTree := (.advance 8 10 t143773)
theorem t104755_ok : checkTreeNode 12 85 11 [1,5,9,0,7,0,4,0,3,8,2] [] [] t104755 = true := by
  dsimp only [t104755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143773_ok]
  decide +kernel
def t104754 : CertTree := (.conflictDup 5 7 9 11)
theorem t104754_ok : checkTreeNode 12 85 11 [1,5,0,9,7,8,4,0,3,10,2] [] [] t104754 = true := by
  decide +kernel
def t104753 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t104753_ok : checkTreeNode 12 85 11 [1,5,0,9,7,8,4,10,3,0,2] [] [] t104753 = true := by
  decide +kernel
def t104752 : CertTree := (.conflictDup 2 4 4 7)
theorem t104752_ok : checkTreeNode 12 85 11 [1,5,10,9,7,8,4,0,3,0,2] [] [] t104752 = true := by
  decide +kernel
def t104751 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104751_ok : checkTreeNode 12 85 11 [1,5,0,9,7,8,4,0,3,0,2] [10] [] t104751 = true := by
  decide +kernel
def t104750 : CertTree := (.conflictDup 6 8 8 11)
theorem t104750_ok : checkTreeNode 12 85 11 [1,5,0,8,7,0,4,10,3,9,2] [] [] t104750 = true := by
  decide +kernel
def t104749 : CertTree := (.conflictDup 5 7 8 11)
theorem t104749_ok : checkTreeNode 12 85 11 [1,5,0,8,7,10,4,0,3,9,2] [] [] t104749 = true := by
  decide +kernel
def t104748 : CertTree := (.conflictDup 1 3 3 5)
theorem t104748_ok : checkTreeNode 12 85 11 [1,5,10,8,7,0,4,0,3,9,2] [] [] t104748 = true := by
  decide +kernel
def t104747 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t104747_ok : checkTreeNode 12 85 11 [1,5,0,8,7,0,4,0,3,9,2] [10] [] t104747 = true := by
  decide +kernel
def t104746 : CertTree := (.conflictDup 3 5 8 11)
theorem t104746_ok : checkTreeNode 12 85 11 [1,5,0,8,7,9,4,0,3,10,2] [] [] t104746 = true := by
  decide +kernel
def t104745 : CertTree := (.conflictDup 5 7 7 9)
theorem t104745_ok : checkTreeNode 12 85 11 [1,5,0,8,7,9,4,10,3,0,2] [] [] t104745 = true := by
  decide +kernel
def t104744 : CertTree := (.conflictDup 0 3 4 6)
theorem t104744_ok : checkTreeNode 12 85 11 [1,5,10,8,7,9,4,0,3,0,2] [] [] t104744 = true := by
  decide +kernel
def t104743 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104743_ok : checkTreeNode 12 85 11 [1,5,0,8,7,9,4,0,3,0,2] [10] [] t104743 = true := by
  decide +kernel
def t104742 : CertTree := (.advance 8 10 t143772)
theorem t104742_ok : checkTreeNode 12 85 11 [1,5,0,7,9,0,4,0,3,8,2] [] [] t104742 = true := by
  dsimp only [t104742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143772_ok]
  decide +kernel
def t104741 : CertTree := (.conflictDup 5 7 9 11)
theorem t104741_ok : checkTreeNode 12 85 11 [1,5,0,7,9,8,4,0,3,10,2] [] [] t104741 = true := by
  decide +kernel
def t104740 : CertTree := (.conflictDup 4 6 6 9)
theorem t104740_ok : checkTreeNode 12 85 11 [1,5,0,7,9,8,4,10,3,0,2] [] [] t104740 = true := by
  decide +kernel
def t104739 : CertTree := (.conflictDup 2 4 4 6)
theorem t104739_ok : checkTreeNode 12 85 11 [1,5,10,7,9,8,4,0,3,0,2] [] [] t104739 = true := by
  decide +kernel
def t104738 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104738_ok : checkTreeNode 12 85 11 [1,5,0,7,9,8,4,0,3,0,2] [10] [] t104738 = true := by
  decide +kernel
def t104737 : CertTree := (.conflictDup 6 8 8 11)
theorem t104737_ok : checkTreeNode 12 85 11 [1,5,0,7,8,0,4,10,3,9,2] [] [] t104737 = true := by
  decide +kernel
def t104736 : CertTree := (.conflictDup 5 7 8 11)
theorem t104736_ok : checkTreeNode 12 85 11 [1,5,0,7,8,10,4,0,3,9,2] [] [] t104736 = true := by
  decide +kernel
def t104735 : CertTree := (.conflictDup 1 3 3 5)
theorem t104735_ok : checkTreeNode 12 85 11 [1,5,10,7,8,0,4,0,3,9,2] [] [] t104735 = true := by
  decide +kernel
def t104734 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t104734_ok : checkTreeNode 12 85 11 [1,5,0,7,8,0,4,0,3,9,2] [10] [] t104734 = true := by
  decide +kernel
def t104733 : CertTree := (.conflictDup 3 5 8 11)
theorem t104733_ok : checkTreeNode 12 85 11 [1,5,0,7,8,9,4,0,3,10,2] [] [] t104733 = true := by
  decide +kernel
def t104732 : CertTree := (.conflictDup 5 7 7 9)
theorem t104732_ok : checkTreeNode 12 85 11 [1,5,0,7,8,9,4,10,3,0,2] [] [] t104732 = true := by
  decide +kernel
def t104731 : CertTree := (.conflictDup 2 4 4 6)
theorem t104731_ok : checkTreeNode 12 85 11 [1,5,10,7,8,9,4,0,3,0,2] [] [] t104731 = true := by
  decide +kernel
def t104730 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104730_ok : checkTreeNode 12 85 11 [1,5,0,7,8,9,4,0,3,0,2] [10] [] t104730 = true := by
  decide +kernel
def t66946 : CertTree := (.advance 8 10 t104770)
theorem t66946_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,4,0,3,7,2] [] [] t66946 = true := by
  dsimp only [t66946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104770_ok]
  decide +kernel
def t66945 : CertTree := (.advance 8 10 t104769)
theorem t66945_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,4,0,3,7,2] [] [] t66945 = true := by
  dsimp only [t66945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104769_ok]
  decide +kernel
def t66944 : CertTree := (.conflictDup 5 7 9 11)
theorem t66944_ok : checkTreeNode 12 85 10 [1,5,0,0,8,7,4,0,3,9,2] [] [] t66944 = true := by
  decide +kernel
def t66943 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t66943_ok : checkTreeNode 12 85 10 [1,5,0,0,8,7,4,9,3,0,2] [] [] t66943 = true := by
  decide +kernel
def t66942 : CertTree := (.branch false t104765 [(2,t104766),(7,t104767),(9,t104768)])
theorem t66942_ok : checkTreeNode 12 85 10 [1,5,0,9,8,7,4,0,3,0,2] [] [] t66942 = true := by
  dsimp only [t66942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104765_ok,t104766_ok,t104767_ok,t104768_ok]
  decide +kernel
def t66941 : CertTree := (.conflictDup 0 3 4 6)
theorem t66941_ok : checkTreeNode 12 85 10 [1,5,9,0,8,7,4,0,3,0,2] [] [] t66941 = true := by
  decide +kernel
def t66940 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t66940_ok : checkTreeNode 12 85 10 [1,5,0,0,8,7,4,0,3,0,2] [9] [] t66940 = true := by
  decide +kernel
def t66939 : CertTree := (.conflictDup 5 7 9 11)
theorem t66939_ok : checkTreeNode 12 85 10 [1,5,0,8,0,7,4,0,3,9,2] [] [] t66939 = true := by
  decide +kernel
def t66938 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t66938_ok : checkTreeNode 12 85 10 [1,5,0,8,0,7,4,9,3,0,2] [] [] t66938 = true := by
  decide +kernel
def t66937 : CertTree := (.branch false t104761 [(2,t104762),(7,t104763),(9,t104764)])
theorem t66937_ok : checkTreeNode 12 85 10 [1,5,0,8,9,7,4,0,3,0,2] [] [] t66937 = true := by
  dsimp only [t66937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104761_ok,t104762_ok,t104763_ok,t104764_ok]
  decide +kernel
def t66936 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t66936_ok : checkTreeNode 12 85 10 [1,5,9,8,0,7,4,0,3,0,2] [] [] t66936 = true := by
  decide +kernel
def t66935 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66935_ok : checkTreeNode 12 85 10 [1,5,0,8,0,7,4,0,3,0,2] [9] [] t66935 = true := by
  decide +kernel
def t66934 : CertTree := (.conflictDup 5 7 9 11)
theorem t66934_ok : checkTreeNode 12 85 10 [1,5,8,0,0,7,4,0,3,9,2] [] [] t66934 = true := by
  decide +kernel
def t66933 : CertTree := (.conflictDup 1 3 6 8)
theorem t66933_ok : checkTreeNode 12 85 10 [1,5,8,0,0,7,4,9,3,0,2] [] [] t66933 = true := by
  decide +kernel
def t66932 : CertTree := (.branch false t104757 [(3,t104758),(7,t104759),(9,t104760)])
theorem t66932_ok : checkTreeNode 12 85 10 [1,5,8,0,9,7,4,0,3,0,2] [] [] t66932 = true := by
  dsimp only [t66932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104757_ok,t104758_ok,t104759_ok,t104760_ok]
  decide +kernel
def t66931 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a49321071e2948)] [])
theorem t66931_ok : checkTreeNode 12 85 10 [1,5,8,9,0,7,4,0,3,0,2] [] [] t66931 = true := by
  decide +kernel
def t66930 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t66930_ok : checkTreeNode 12 85 10 [1,5,8,0,0,7,4,0,3,0,2] [9] [] t66930 = true := by
  decide +kernel
def t66929 : CertTree := (.conflictDup 6 8 8 11)
theorem t66929_ok : checkTreeNode 12 85 10 [1,5,0,0,7,0,4,9,3,8,2] [] [] t66929 = true := by
  decide +kernel
def t66928 : CertTree := (.conflictDup 5 7 8 11)
theorem t66928_ok : checkTreeNode 12 85 10 [1,5,0,0,7,9,4,0,3,8,2] [] [] t66928 = true := by
  decide +kernel
def t66927 : CertTree := (.advance 9 11 t104756)
theorem t66927_ok : checkTreeNode 12 85 10 [1,5,0,9,7,0,4,0,3,8,2] [] [] t66927 = true := by
  dsimp only [t66927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104756_ok]
  decide +kernel
def t66926 : CertTree := (.advance 9 11 t104755)
theorem t66926_ok : checkTreeNode 12 85 10 [1,5,9,0,7,0,4,0,3,8,2] [] [] t66926 = true := by
  dsimp only [t66926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104755_ok]
  decide +kernel
def t66925 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t66925_ok : checkTreeNode 12 85 10 [1,5,0,0,7,0,4,0,3,8,2] [9] [] t66925 = true := by
  decide +kernel
def t66924 : CertTree := (.conflictDup 5 7 8 10)
theorem t66924_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,4,0,3,9,2] [] [] t66924 = true := by
  decide +kernel
def t66923 : CertTree := (.conflictDup 5 7 7 9)
theorem t66923_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,4,9,3,0,2] [] [] t66923 = true := by
  decide +kernel
def t66922 : CertTree := (.branch false t104751 [(2,t104752),(7,t104753),(9,t104754)])
theorem t66922_ok : checkTreeNode 12 85 10 [1,5,0,9,7,8,4,0,3,0,2] [] [] t66922 = true := by
  dsimp only [t66922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104751_ok,t104752_ok,t104753_ok,t104754_ok]
  decide +kernel
def t66921 : CertTree := (.conflictDup 0 3 4 6)
theorem t66921_ok : checkTreeNode 12 85 10 [1,5,9,0,7,8,4,0,3,0,2] [] [] t66921 = true := by
  decide +kernel
def t66920 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t66920_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,4,0,3,0,2] [9] [] t66920 = true := by
  decide +kernel
def t66919 : CertTree := (.branch false t104747 [(2,t104748),(5,t104749),(7,t104750)])
theorem t66919_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,4,0,3,9,2] [] [] t66919 = true := by
  dsimp only [t66919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104747_ok,t104748_ok,t104749_ok,t104750_ok]
  decide +kernel
def t66918 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t66918_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,4,9,3,0,2] [] [] t66918 = true := by
  decide +kernel
def t66917 : CertTree := (.branch false t104743 [(2,t104744),(7,t104745),(9,t104746)])
theorem t66917_ok : checkTreeNode 12 85 10 [1,5,0,8,7,9,4,0,3,0,2] [] [] t66917 = true := by
  dsimp only [t66917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104743_ok,t104744_ok,t104745_ok,t104746_ok]
  decide +kernel
def t66916 : CertTree := (.conflictDup 0 3 3 5)
theorem t66916_ok : checkTreeNode 12 85 10 [1,5,9,8,7,0,4,0,3,0,2] [] [] t66916 = true := by
  decide +kernel
def t66915 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66915_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,4,0,3,0,2] [9] [] t66915 = true := by
  decide +kernel
def t66914 : CertTree := (.conflictDup 0 3 8 11)
theorem t66914_ok : checkTreeNode 12 85 10 [1,5,8,0,7,0,4,0,3,9,2] [] [] t66914 = true := by
  decide +kernel
def t66913 : CertTree := (.conflictDup 1 3 6 8)
theorem t66913_ok : checkTreeNode 12 85 10 [1,5,8,0,7,0,4,9,3,0,2] [] [] t66913 = true := by
  decide +kernel
def t66912 : CertTree := (.conflictDup 1 3 5 7)
theorem t66912_ok : checkTreeNode 12 85 10 [1,5,8,0,7,9,4,0,3,0,2] [] [] t66912 = true := by
  decide +kernel
def t66911 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66911_ok : checkTreeNode 12 85 10 [1,5,8,9,7,0,4,0,3,0,2] [] [] t66911 = true := by
  decide +kernel
def t66910 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66910_ok : checkTreeNode 12 85 10 [1,5,8,0,7,0,4,0,3,0,2] [9] [] t66910 = true := by
  decide +kernel
def t66909 : CertTree := (.conflictDup 6 8 8 11)
theorem t66909_ok : checkTreeNode 12 85 10 [1,5,0,7,0,0,4,9,3,8,2] [] [] t66909 = true := by
  decide +kernel
def t66908 : CertTree := (.conflictDup 5 7 8 11)
theorem t66908_ok : checkTreeNode 12 85 10 [1,5,0,7,0,9,4,0,3,8,2] [] [] t66908 = true := by
  decide +kernel
def t66907 : CertTree := (.advance 9 11 t104742)
theorem t66907_ok : checkTreeNode 12 85 10 [1,5,0,7,9,0,4,0,3,8,2] [] [] t66907 = true := by
  dsimp only [t66907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104742_ok]
  decide +kernel
def t66906 : CertTree := (.dual 4 [(2,p 0x44841c7962948)] [])
theorem t66906_ok : checkTreeNode 12 85 10 [1,5,9,7,0,0,4,0,3,8,2] [] [] t66906 = true := by
  decide +kernel
def t66905 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t66905_ok : checkTreeNode 12 85 10 [1,5,0,7,0,0,4,0,3,8,2] [9] [] t66905 = true := by
  decide +kernel
def t66904 : CertTree := (.conflictDup 5 7 8 10)
theorem t66904_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,4,0,3,9,2] [] [] t66904 = true := by
  decide +kernel
def t66903 : CertTree := (.conflictDup 5 7 7 9)
theorem t66903_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,4,9,3,0,2] [] [] t66903 = true := by
  decide +kernel
def t66902 : CertTree := (.branch false t104738 [(2,t104739),(7,t104740),(9,t104741)])
theorem t66902_ok : checkTreeNode 12 85 10 [1,5,0,7,9,8,4,0,3,0,2] [] [] t66902 = true := by
  dsimp only [t66902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104738_ok,t104739_ok,t104740_ok,t104741_ok]
  decide +kernel
def t66901 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t66901_ok : checkTreeNode 12 85 10 [1,5,9,7,0,8,4,0,3,0,2] [] [] t66901 = true := by
  decide +kernel
def t66900 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66900_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,4,0,3,0,2] [9] [] t66900 = true := by
  decide +kernel
def t66899 : CertTree := (.branch false t104734 [(2,t104735),(5,t104736),(7,t104737)])
theorem t66899_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,4,0,3,9,2] [] [] t66899 = true := by
  dsimp only [t66899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104734_ok,t104735_ok,t104736_ok,t104737_ok]
  decide +kernel
def t66898 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t66898_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,4,9,3,0,2] [] [] t66898 = true := by
  decide +kernel
def t66897 : CertTree := (.branch false t104730 [(2,t104731),(7,t104732),(9,t104733)])
theorem t66897_ok : checkTreeNode 12 85 10 [1,5,0,7,8,9,4,0,3,0,2] [] [] t66897 = true := by
  dsimp only [t66897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104730_ok,t104731_ok,t104732_ok,t104733_ok]
  decide +kernel
def t66896 : CertTree := (.conflictDup 0 3 3 5)
theorem t66896_ok : checkTreeNode 12 85 10 [1,5,9,7,8,0,4,0,3,0,2] [] [] t66896 = true := by
  decide +kernel
def t66895 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66895_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,4,0,3,0,2] [9] [] t66895 = true := by
  decide +kernel
def t66894 : CertTree := (.conflictDup 1 3 8 10)
theorem t66894_ok : checkTreeNode 12 85 10 [1,5,7,0,8,0,4,0,3,9,2] [] [] t66894 = true := by
  decide +kernel
def t66893 : CertTree := (.conflictDup 1 3 7 9)
theorem t66893_ok : checkTreeNode 12 85 10 [1,5,7,0,8,0,4,9,3,0,2] [] [] t66893 = true := by
  decide +kernel
def t66892 : CertTree := (.conflictDup 0 3 5 7)
theorem t66892_ok : checkTreeNode 12 85 10 [1,5,7,0,8,9,4,0,3,0,2] [] [] t66892 = true := by
  decide +kernel
def t66891 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66891_ok : checkTreeNode 12 85 10 [1,5,7,9,8,0,4,0,3,0,2] [] [] t66891 = true := by
  decide +kernel
def t66890 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66890_ok : checkTreeNode 12 85 10 [1,5,7,0,8,0,4,0,3,0,2] [9] [] t66890 = true := by
  decide +kernel
def t36008 : CertTree := (.conflictDup 6 8 8 11)
theorem t36008_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,4,8,3,7,2] [] [] t36008 = true := by
  decide +kernel
def t36007 : CertTree := (.conflictDup 5 7 8 11)
theorem t36007_ok : checkTreeNode 12 85 9 [1,5,0,0,0,8,4,0,3,7,2] [] [] t36007 = true := by
  decide +kernel
def t36006 : CertTree := (.advance 9 11 t66946)
theorem t36006_ok : checkTreeNode 12 85 9 [1,5,0,0,8,0,4,0,3,7,2] [] [] t36006 = true := by
  dsimp only [t36006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66946_ok]
  decide +kernel
def t36005 : CertTree := (.advance 9 11 t66945)
theorem t36005_ok : checkTreeNode 12 85 9 [1,5,0,8,0,0,4,0,3,7,2] [] [] t36005 = true := by
  dsimp only [t36005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66945_ok]
  decide +kernel
def t36004 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t36004_ok : checkTreeNode 12 85 9 [1,5,8,0,0,0,4,0,3,7,2] [] [] t36004 = true := by
  decide +kernel
def t36003 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t36003_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,4,0,3,7,2] [8] [] t36003 = true := by
  decide +kernel
def t36002 : CertTree := (.conflictDup 5 7 8 10)
theorem t36002_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,4,0,3,8,2] [] [] t36002 = true := by
  decide +kernel
def t36001 : CertTree := (.conflictDup 5 7 7 9)
theorem t36001_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,4,8,3,0,2] [] [] t36001 = true := by
  decide +kernel
def t36000 : CertTree := (.branch false t66940 [(2,t66941),(3,t66942),(7,t66943),(9,t66944)])
theorem t36000_ok : checkTreeNode 12 85 9 [1,5,0,0,8,7,4,0,3,0,2] [] [] t36000 = true := by
  dsimp only [t36000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66940_ok,t66941_ok,t66942_ok,t66943_ok,t66944_ok]
  decide +kernel
def t35999 : CertTree := (.branch false t66935 [(2,t66936),(4,t66937),(7,t66938),(9,t66939)])
theorem t35999_ok : checkTreeNode 12 85 9 [1,5,0,8,0,7,4,0,3,0,2] [] [] t35999 = true := by
  dsimp only [t35999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66935_ok,t66936_ok,t66937_ok,t66938_ok,t66939_ok]
  decide +kernel
def t35998 : CertTree := (.branch false t66930 [(3,t66931),(4,t66932),(7,t66933),(9,t66934)])
theorem t35998_ok : checkTreeNode 12 85 9 [1,5,8,0,0,7,4,0,3,0,2] [] [] t35998 = true := by
  dsimp only [t35998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66930_ok,t66931_ok,t66932_ok,t66933_ok,t66934_ok]
  decide +kernel
def t35997 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t35997_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,4,0,3,0,2] [8] [] t35997 = true := by
  decide +kernel
def t35996 : CertTree := (.branch false t66925 [(2,t66926),(3,t66927),(5,t66928),(7,t66929)])
theorem t35996_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,4,0,3,8,2] [] [] t35996 = true := by
  dsimp only [t35996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66925_ok,t66926_ok,t66927_ok,t66928_ok,t66929_ok]
  decide +kernel
def t35995 : CertTree := (.dual 10001 [(88,p 0x172d4916a40b51cb92629134518828c2),(131,p 0x172d4916a40b51c992628f34518828c2),(307,p 0x172d4916a40b51c990628f34518828c2),(88,p 0x172d4916a40b51c990628f2c418820c2),(132,p 0x172d4916a40b51c990628d2c418820c2),(350,p 0x172d4916a40b51c88e628b2c418820c2),(132,p 0x172d4916a40b51c88e628b24318818c2)] [])
theorem t35995_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,4,8,3,0,2] [] [] t35995 = true := by
  decide +kernel
def t35994 : CertTree := (.branch false t66920 [(2,t66921),(3,t66922),(7,t66923),(9,t66924)])
theorem t35994_ok : checkTreeNode 12 85 9 [1,5,0,0,7,8,4,0,3,0,2] [] [] t35994 = true := by
  dsimp only [t35994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66920_ok,t66921_ok,t66922_ok,t66923_ok,t66924_ok]
  decide +kernel
def t35993 : CertTree := (.branch false t66915 [(2,t66916),(5,t66917),(7,t66918),(9,t66919)])
theorem t35993_ok : checkTreeNode 12 85 9 [1,5,0,8,7,0,4,0,3,0,2] [] [] t35993 = true := by
  dsimp only [t35993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66915_ok,t66916_ok,t66917_ok,t66918_ok,t66919_ok]
  decide +kernel
def t35992 : CertTree := (.branch false t66910 [(3,t66911),(5,t66912),(7,t66913),(9,t66914)])
theorem t35992_ok : checkTreeNode 12 85 9 [1,5,8,0,7,0,4,0,3,0,2] [] [] t35992 = true := by
  dsimp only [t35992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66910_ok,t66911_ok,t66912_ok,t66913_ok,t66914_ok]
  decide +kernel
def t35991 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t35991_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,4,0,3,0,2] [8] [] t35991 = true := by
  decide +kernel
def t35990 : CertTree := (.branch false t66905 [(2,t66906),(4,t66907),(5,t66908),(7,t66909)])
theorem t35990_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,4,0,3,8,2] [] [] t35990 = true := by
  dsimp only [t35990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66905_ok,t66906_ok,t66907_ok,t66908_ok,t66909_ok]
  decide +kernel
def t35989 : CertTree := (.dual 10001 [(88,p 0x172d4916a40b51cba6414834518828c2),(131,p 0x172d4916a40b51c9a6394834518828c2),(307,p 0x172d4916a40b51c9a2394834518828c2),(88,p 0x172d4916a40b51c9a239482c418820c2),(132,p 0x172d4916a40b51c9a231482c418820c2),(350,p 0x172d4916a40b51c89e29482c418820c2),(132,p 0x172d4916a40b51c89e294824318818c2)] [])
theorem t35989_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,4,8,3,0,2] [] [] t35989 = true := by
  decide +kernel
def t35988 : CertTree := (.branch false t66900 [(2,t66901),(4,t66902),(7,t66903),(9,t66904)])
theorem t35988_ok : checkTreeNode 12 85 9 [1,5,0,7,0,8,4,0,3,0,2] [] [] t35988 = true := by
  dsimp only [t35988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66900_ok,t66901_ok,t66902_ok,t66903_ok,t66904_ok]
  decide +kernel
def t35987 : CertTree := (.branch false t66895 [(2,t66896),(5,t66897),(7,t66898),(9,t66899)])
theorem t35987_ok : checkTreeNode 12 85 9 [1,5,0,7,8,0,4,0,3,0,2] [] [] t35987 = true := by
  dsimp only [t35987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66895_ok,t66896_ok,t66897_ok,t66898_ok,t66899_ok]
  decide +kernel
def t35986 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t35986_ok : checkTreeNode 12 85 9 [1,5,8,7,0,0,4,0,3,0,2] [] [] t35986 = true := by
  decide +kernel
def t35985 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t35985_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,4,0,3,0,2] [8] [] t35985 = true := by
  decide +kernel
def t35984 : CertTree := (.conflictDup 0 3 8 11)
theorem t35984_ok : checkTreeNode 12 85 9 [1,5,7,0,0,0,4,0,3,8,2] [] [] t35984 = true := by
  decide +kernel
def t35983 : CertTree := (.conflictDup 1 3 6 8)
theorem t35983_ok : checkTreeNode 12 85 9 [1,5,7,0,0,0,4,8,3,0,2] [] [] t35983 = true := by
  decide +kernel
def t35982 : CertTree := (.conflictDup 1 3 5 7)
theorem t35982_ok : checkTreeNode 12 85 9 [1,5,7,0,0,8,4,0,3,0,2] [] [] t35982 = true := by
  decide +kernel
def t35981 : CertTree := (.branch false t66890 [(3,t66891),(5,t66892),(7,t66893),(9,t66894)])
theorem t35981_ok : checkTreeNode 12 85 9 [1,5,7,0,8,0,4,0,3,0,2] [] [] t35981 = true := by
  dsimp only [t35981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66890_ok,t66891_ok,t66892_ok,t66893_ok,t66894_ok]
  decide +kernel
def t35980 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t35980_ok : checkTreeNode 12 85 9 [1,5,7,8,0,0,4,0,3,0,2] [] [] t35980 = true := by
  decide +kernel
def t35979 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t35979_ok : checkTreeNode 12 85 9 [1,5,7,0,0,0,4,0,3,0,2] [8] [] t35979 = true := by
  decide +kernel
def t18281 : CertTree := (.branch false t36003 [(2,t36004),(3,t36005),(4,t36006),(5,t36007),(7,t36008)])
theorem t18281_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,4,0,3,7,2] [] [] t18281 = true := by
  dsimp only [t18281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36003_ok,t36004_ok,t36005_ok,t36006_ok,t36007_ok,t36008_ok]
  decide +kernel
def t18280 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a39344d2c518828c2),(417,p 0x2e5a922d4816a39344d24418820c2)] [])
theorem t18280_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,4,7,3,0,2] [] [] t18280 = true := by
  decide +kernel
def t18279 : CertTree := (.branch false t35997 [(2,t35998),(3,t35999),(4,t36000),(7,t36001),(9,t36002)])
theorem t18279_ok : checkTreeNode 12 85 8 [1,5,0,0,0,7,4,0,3,0,2] [] [] t18279 = true := by
  dsimp only [t18279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35997_ok,t35998_ok,t35999_ok,t36000_ok,t36001_ok,t36002_ok]
  decide +kernel
def t18278 : CertTree := (.branch false t35991 [(2,t35992),(3,t35993),(5,t35994),(7,t35995),(9,t35996)])
theorem t18278_ok : checkTreeNode 12 85 8 [1,5,0,0,7,0,4,0,3,0,2] [] [] t18278 = true := by
  dsimp only [t18278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35991_ok,t35992_ok,t35993_ok,t35994_ok,t35995_ok,t35996_ok]
  decide +kernel
def t18277 : CertTree := (.branch false t35985 [(2,t35986),(4,t35987),(5,t35988),(7,t35989),(9,t35990)])
theorem t18277_ok : checkTreeNode 12 85 8 [1,5,0,7,0,0,4,0,3,0,2] [] [] t18277 = true := by
  dsimp only [t18277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35985_ok,t35986_ok,t35987_ok,t35988_ok,t35989_ok,t35990_ok]
  decide +kernel
def t18276 : CertTree := (.branch false t35979 [(3,t35980),(4,t35981),(5,t35982),(7,t35983),(9,t35984)])
theorem t18276_ok : checkTreeNode 12 85 8 [1,5,7,0,0,0,4,0,3,0,2] [] [] t18276 = true := by
  dsimp only [t18276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35979_ok,t35980_ok,t35981_ok,t35982_ok,t35983_ok,t35984_ok]
  decide +kernel
def t18275 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t18275_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,4,0,3,0,2] [7] [] t18275 = true := by
  decide +kernel
def t8568 : CertTree := (.branch false t18275 [(2,t18276),(3,t18277),(4,t18278),(5,t18279),(7,t18280),(9,t18281)])
theorem t8568_ok : checkTreeNode 12 85 7 [1,5,0,0,0,0,4,0,3,0,2] [] [] t8568 = true := by
  dsimp only [t8568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18275_ok,t18276_ok,t18277_ok,t18278_ok,t18279_ok,t18280_ok,t18281_ok]
  decide +kernel
def t3215 : CertTree := (.advance 0 2 t8568)
theorem t3215_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,4,0,3,0,2] [] [] t3215 = true := by
  dsimp only [t3215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8568_ok]
  decide +kernel
end Pure12L85
