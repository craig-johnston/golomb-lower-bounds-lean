import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208581 : CertTree := (.conflictDup 3 7 7 11)
theorem t208581_ok : checkTreeNode 12 85 16 [1,7,0,4,13,10,2,15,5,6,3] [] [] t208581 = true := by
  decide +kernel
def t208580 : CertTree := (.conflictDup 0 3 4 6)
theorem t208580_ok : checkTreeNode 12 85 16 [1,7,15,4,13,10,2,0,5,6,3] [] [] t208580 = true := by
  decide +kernel
def t208579 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208579_ok : checkTreeNode 12 85 16 [1,7,0,4,13,10,2,0,5,6,3] [15] [] t208579 = true := by
  decide +kernel
def t208578 : CertTree := (.conflictDup 1 3 7 9)
theorem t208578_ok : checkTreeNode 12 85 16 [1,7,13,4,0,10,2,15,5,6,3] [] [] t208578 = true := by
  decide +kernel
def t208577 : CertTree := (.conflictDup 0 4 4 6)
theorem t208577_ok : checkTreeNode 12 85 16 [1,7,13,4,15,10,2,0,5,6,3] [] [] t208577 = true := by
  decide +kernel
def t208576 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t208576_ok : checkTreeNode 12 85 16 [1,7,13,4,0,10,2,0,5,6,3] [15] [] t208576 = true := by
  decide +kernel
def t202729 : CertTree := (.conflictDup 4 6 7 9)
theorem t202729_ok : checkTreeNode 12 85 15 [1,6,0,4,13,10,2,9,14,5,3] [] [] t202729 = true := by
  decide +kernel
def t202728 : CertTree := (.conflictDup 0 3 5 8)
theorem t202728_ok : checkTreeNode 12 85 15 [1,6,14,4,13,10,2,9,0,5,3] [] [] t202728 = true := by
  decide +kernel
def t202727 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202727_ok : checkTreeNode 12 85 15 [1,6,0,4,13,10,2,9,0,5,3] [14] [] t202727 = true := by
  decide +kernel
def t202726 : CertTree := (.conflictDup 1 3 8 10)
theorem t202726_ok : checkTreeNode 12 85 15 [1,6,13,4,0,10,2,9,14,5,3] [] [] t202726 = true := by
  decide +kernel
def t202725 : CertTree := (.conflictDup 0 4 4 6)
theorem t202725_ok : checkTreeNode 12 85 15 [1,6,13,4,14,10,2,9,0,5,3] [] [] t202725 = true := by
  decide +kernel
def t202724 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t202724_ok : checkTreeNode 12 85 15 [1,6,13,4,0,10,2,9,0,5,3] [14] [] t202724 = true := by
  decide +kernel
def t202723 : CertTree := (.conflictDup 4 6 8 11)
theorem t202723_ok : checkTreeNode 12 85 15 [1,6,0,4,13,9,2,10,14,5,3] [] [] t202723 = true := by
  decide +kernel
def t202722 : CertTree := (.conflictDup 0 3 5 8)
theorem t202722_ok : checkTreeNode 12 85 15 [1,6,14,4,13,9,2,10,0,5,3] [] [] t202722 = true := by
  decide +kernel
def t202721 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202721_ok : checkTreeNode 12 85 15 [1,6,0,4,13,9,2,10,0,5,3] [14] [] t202721 = true := by
  decide +kernel
def t202720 : CertTree := (.conflictDup 1 3 8 10)
theorem t202720_ok : checkTreeNode 12 85 15 [1,6,13,4,0,9,2,10,14,5,3] [] [] t202720 = true := by
  decide +kernel
def t202719 : CertTree := (.conflictDup 1 4 4 6)
theorem t202719_ok : checkTreeNode 12 85 15 [1,6,13,4,14,9,2,10,0,5,3] [] [] t202719 = true := by
  decide +kernel
def t202718 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t202718_ok : checkTreeNode 12 85 15 [1,6,13,4,0,9,2,10,0,5,3] [14] [] t202718 = true := by
  decide +kernel
def t202717 : CertTree := (.branch false t208579 [(2,t208580),(7,t208581)])
theorem t202717_ok : checkTreeNode 12 85 15 [1,7,0,4,13,10,2,0,5,6,3] [] [] t202717 = true := by
  dsimp only [t202717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208579_ok,t208580_ok,t208581_ok]
  decide +kernel
def t202716 : CertTree := (.branch false t208576 [(4,t208577),(7,t208578)])
theorem t202716_ok : checkTreeNode 12 85 15 [1,7,13,4,0,10,2,0,5,6,3] [] [] t202716 = true := by
  dsimp only [t202716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208576_ok,t208577_ok,t208578_ok]
  decide +kernel
def t189349 : CertTree := (.conflictDup 1 4 8 11)
theorem t189349_ok : checkTreeNode 12 85 14 [1,11,6,4,0,7,2,0,13,5,3] [] [] t189349 = true := by
  decide +kernel
def t189348 : CertTree := (.conflictDup 0 4 5 8)
theorem t189348_ok : checkTreeNode 12 85 14 [1,11,6,4,0,7,2,13,0,5,3] [] [] t189348 = true := by
  decide +kernel
def t189347 : CertTree := (.conflictDup 0 4 4 7)
theorem t189347_ok : checkTreeNode 12 85 14 [1,11,6,4,13,7,2,0,0,5,3] [] [] t189347 = true := by
  decide +kernel
def t189346 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t189346_ok : checkTreeNode 12 85 14 [1,11,6,4,0,7,2,0,0,5,3] [13] [] t189346 = true := by
  decide +kernel
def t189345 : CertTree := (.conflictDup 3 7 7 10)
theorem t189345_ok : checkTreeNode 12 85 14 [1,6,0,4,11,10,2,13,9,5,3] [] [] t189345 = true := by
  decide +kernel
def t189344 : CertTree := (.conflictDup 2 4 8 11)
theorem t189344_ok : checkTreeNode 12 85 14 [1,6,13,4,11,10,2,0,9,5,3] [] [] t189344 = true := by
  decide +kernel
def t189343 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189343_ok : checkTreeNode 12 85 14 [1,6,0,4,11,10,2,0,9,5,3] [13] [] t189343 = true := by
  decide +kernel
def t189342 : CertTree := (.conflictDup 5 8 8 11)
theorem t189342_ok : checkTreeNode 12 85 14 [1,6,0,4,0,10,2,9,13,5,3] [] [] t189342 = true := by
  decide +kernel
def t189341 : CertTree := (.branch false t202727 [(2,t202728),(8,t202729)])
theorem t189341_ok : checkTreeNode 12 85 14 [1,6,0,4,13,10,2,9,0,5,3] [] [] t189341 = true := by
  dsimp only [t189341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202727_ok,t202728_ok,t202729_ok]
  decide +kernel
def t189340 : CertTree := (.branch false t202724 [(4,t202725),(8,t202726)])
theorem t189340_ok : checkTreeNode 12 85 14 [1,6,13,4,0,10,2,9,0,5,3] [] [] t189340 = true := by
  dsimp only [t189340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202724_ok,t202725_ok,t202726_ok]
  decide +kernel
def t189339 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t189339_ok : checkTreeNode 12 85 14 [1,6,0,4,0,10,2,9,0,5,3] [13] [] t189339 = true := by
  decide +kernel
def t189338 : CertTree := (.conflictDup 6 8 8 10)
theorem t189338_ok : checkTreeNode 12 85 14 [1,6,0,4,12,9,2,13,10,5,3] [] [] t189338 = true := by
  decide +kernel
def t189337 : CertTree := (.conflictDup 1 4 4 7)
theorem t189337_ok : checkTreeNode 12 85 14 [1,6,13,4,12,9,2,0,10,5,3] [] [] t189337 = true := by
  decide +kernel
def t189336 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189336_ok : checkTreeNode 12 85 14 [1,6,0,4,12,9,2,0,10,5,3] [13] [] t189336 = true := by
  decide +kernel
def t189335 : CertTree := (.conflictDup 5 8 8 11)
theorem t189335_ok : checkTreeNode 12 85 14 [1,6,0,4,0,9,2,10,13,5,3] [] [] t189335 = true := by
  decide +kernel
def t189334 : CertTree := (.branch false t202721 [(2,t202722),(8,t202723)])
theorem t189334_ok : checkTreeNode 12 85 14 [1,6,0,4,13,9,2,10,0,5,3] [] [] t189334 = true := by
  dsimp only [t189334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202721_ok,t202722_ok,t202723_ok]
  decide +kernel
def t189333 : CertTree := (.branch false t202718 [(4,t202719),(8,t202720)])
theorem t189333_ok : checkTreeNode 12 85 14 [1,6,13,4,0,9,2,10,0,5,3] [] [] t189333 = true := by
  dsimp only [t189333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202718_ok,t202719_ok,t202720_ok]
  decide +kernel
def t189332 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t189332_ok : checkTreeNode 12 85 14 [1,6,0,4,0,9,2,10,0,5,3] [13] [] t189332 = true := by
  decide +kernel
def t189331 : CertTree := (.conflictDup 3 7 7 9)
theorem t189331_ok : checkTreeNode 12 85 14 [1,6,0,4,10,9,2,13,12,5,3] [] [] t189331 = true := by
  decide +kernel
def t189330 : CertTree := (.conflictDup 0 3 8 11)
theorem t189330_ok : checkTreeNode 12 85 14 [1,6,13,4,10,9,2,0,12,5,3] [] [] t189330 = true := by
  decide +kernel
def t189329 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189329_ok : checkTreeNode 12 85 14 [1,6,0,4,10,9,2,0,12,5,3] [13] [] t189329 = true := by
  decide +kernel
def t189328 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189328_ok : checkTreeNode 12 85 14 [1,7,0,4,0,10,2,13,5,6,3] [] [] t189328 = true := by
  decide +kernel
def t189327 : CertTree := (.advance 8 11 t202717)
theorem t189327_ok : checkTreeNode 12 85 14 [1,7,0,4,13,10,2,0,5,6,3] [] [] t189327 = true := by
  dsimp only [t189327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202717_ok]
  decide +kernel
def t189326 : CertTree := (.advance 8 11 t202716)
theorem t189326_ok : checkTreeNode 12 85 14 [1,7,13,4,0,10,2,0,5,6,3] [] [] t189326 = true := by
  dsimp only [t189326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202716_ok]
  decide +kernel
def t189325 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t189325_ok : checkTreeNode 12 85 14 [1,7,0,4,0,10,2,0,5,6,3] [13] [] t189325 = true := by
  decide +kernel
def t189324 : CertTree := (.conflictDup 3 5 6 8)
theorem t189324_ok : checkTreeNode 12 85 14 [1,6,0,4,11,8,2,13,5,9,3] [] [] t189324 = true := by
  decide +kernel
def t189323 : CertTree := (.conflictDup 2 4 8 11)
theorem t189323_ok : checkTreeNode 12 85 14 [1,6,13,4,11,8,2,0,5,9,3] [] [] t189323 = true := by
  decide +kernel
def t189322 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189322_ok : checkTreeNode 12 85 14 [1,6,0,4,11,8,2,0,5,9,3] [13] [] t189322 = true := by
  decide +kernel
def t162868 : CertTree := (.branch false t189346 [(4,t189347),(7,t189348),(8,t189349)])
theorem t162868_ok : checkTreeNode 12 85 13 [1,11,6,4,0,7,2,0,0,5,3] [] [] t162868 = true := by
  dsimp only [t162868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189346_ok,t189347_ok,t189348_ok,t189349_ok]
  decide +kernel
def t162867 : CertTree := (.branch false t189343 [(2,t189344),(7,t189345)])
theorem t162867_ok : checkTreeNode 12 85 13 [1,6,0,4,11,10,2,0,9,5,3] [] [] t162867 = true := by
  dsimp only [t162867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189343_ok,t189344_ok,t189345_ok]
  decide +kernel
def t162866 : CertTree := (.branch false t189339 [(2,t189340),(4,t189341),(8,t189342)])
theorem t162866_ok : checkTreeNode 12 85 13 [1,6,0,4,0,10,2,9,0,5,3] [] [] t162866 = true := by
  dsimp only [t162866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189339_ok,t189340_ok,t189341_ok,t189342_ok]
  decide +kernel
def t162865 : CertTree := (.conflictDup 1 4 8 11)
theorem t162865_ok : checkTreeNode 12 85 13 [1,6,10,4,0,0,2,9,12,5,3] [] [] t162865 = true := by
  decide +kernel
def t162864 : CertTree := (.conflictDup 2 4 5 7)
theorem t162864_ok : checkTreeNode 12 85 13 [1,6,10,4,0,12,2,9,0,5,3] [] [] t162864 = true := by
  decide +kernel
def t162863 : CertTree := (.conflictDup 1 3 3 5)
theorem t162863_ok : checkTreeNode 12 85 13 [1,6,10,4,12,0,2,9,0,5,3] [] [] t162863 = true := by
  decide +kernel
def t162862 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t162862_ok : checkTreeNode 12 85 13 [1,6,10,4,0,0,2,9,0,5,3] [12] [] t162862 = true := by
  decide +kernel
def t162861 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t162861_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,2,12,10,5,3] [] [] t162861 = true := by
  decide +kernel
def t162860 : CertTree := (.branch false t189336 [(2,t189337),(7,t189338)])
theorem t162860_ok : checkTreeNode 12 85 13 [1,6,0,4,12,9,2,0,10,5,3] [] [] t162860 = true := by
  dsimp only [t162860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189336_ok,t189337_ok,t189338_ok]
  decide +kernel
def t162859 : CertTree := (.conflictDup 1 3 8 11)
theorem t162859_ok : checkTreeNode 12 85 13 [1,6,12,4,0,9,2,0,10,5,3] [] [] t162859 = true := by
  decide +kernel
def t162858 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162858_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,2,0,10,5,3] [12] [] t162858 = true := by
  decide +kernel
def t162857 : CertTree := (.branch false t189332 [(2,t189333),(4,t189334),(8,t189335)])
theorem t162857_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,2,10,0,5,3] [] [] t162857 = true := by
  dsimp only [t162857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189332_ok,t189333_ok,t189334_ok,t189335_ok]
  decide +kernel
def t162856 : CertTree := (.branch false t189329 [(2,t189330),(7,t189331)])
theorem t162856_ok : checkTreeNode 12 85 13 [1,6,0,4,10,9,2,0,12,5,3] [] [] t162856 = true := by
  dsimp only [t162856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189329_ok,t189330_ok,t189331_ok]
  decide +kernel
def t162855 : CertTree := (.conflictDup 3 5 6 8)
theorem t162855_ok : checkTreeNode 12 85 13 [1,6,0,4,10,9,2,12,0,5,3] [] [] t162855 = true := by
  decide +kernel
def t162854 : CertTree := (.conflictDup 0 3 4 6)
theorem t162854_ok : checkTreeNode 12 85 13 [1,6,12,4,10,9,2,0,0,5,3] [] [] t162854 = true := by
  decide +kernel
def t162853 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162853_ok : checkTreeNode 12 85 13 [1,6,0,4,10,9,2,0,0,5,3] [12] [] t162853 = true := by
  decide +kernel
def t162852 : CertTree := (.conflictDup 1 4 8 11)
theorem t162852_ok : checkTreeNode 12 85 13 [1,6,10,4,0,9,2,0,12,5,3] [] [] t162852 = true := by
  decide +kernel
def t162851 : CertTree := (.conflictDup 2 4 6 8)
theorem t162851_ok : checkTreeNode 12 85 13 [1,6,10,4,0,9,2,12,0,5,3] [] [] t162851 = true := by
  decide +kernel
def t162850 : CertTree := (.conflictDup 0 4 4 6)
theorem t162850_ok : checkTreeNode 12 85 13 [1,6,10,4,12,9,2,0,0,5,3] [] [] t162850 = true := by
  decide +kernel
def t162849 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162849_ok : checkTreeNode 12 85 13 [1,6,10,4,0,9,2,0,0,5,3] [12] [] t162849 = true := by
  decide +kernel
def t162848 : CertTree := (.branch false t189325 [(2,t189326),(4,t189327),(7,t189328)])
theorem t162848_ok : checkTreeNode 12 85 13 [1,7,0,4,0,10,2,0,5,6,3] [] [] t162848 = true := by
  dsimp only [t162848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189325_ok,t189326_ok,t189327_ok,t189328_ok]
  decide +kernel
def t162847 : CertTree := (.branch false t189322 [(2,t189323),(7,t189324)])
theorem t162847_ok : checkTreeNode 12 85 13 [1,6,0,4,11,8,2,0,5,9,3] [] [] t162847 = true := by
  dsimp only [t162847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189322_ok,t189323_ok,t189324_ok]
  decide +kernel
def t124935 : CertTree := (.dual 12 [(1,p 0x2e5a0e29062239481ca3162882)] [])
theorem t124935_ok : checkTreeNode 12 85 12 [1,0,6,4,0,7,2,0,11,5,3] [] [] t124935 = true := by
  decide +kernel
def t124934 : CertTree := (.dual 9998 [(588,p 0x5cb4a05a4e2d262241481ca31a3082),(147,p 0x5cb4a0524e25261e394818a3122082),(1618,p 0x25290a1082)] [])
theorem t124934_ok : checkTreeNode 12 85 12 [1,0,6,4,0,7,2,11,0,5,3] [] [] t124934 = true := by
  decide +kernel
def t124933 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t124933_ok : checkTreeNode 12 85 12 [1,0,6,4,11,7,2,0,0,5,3] [] [] t124933 = true := by
  decide +kernel
def t124932 : CertTree := (.advance 0 2 t162868)
theorem t124932_ok : checkTreeNode 12 85 12 [1,11,6,4,0,7,2,0,0,5,3] [] [] t124932 = true := by
  dsimp only [t124932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162868_ok]
  decide +kernel
def t124931 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t124931_ok : checkTreeNode 12 85 12 [1,0,6,4,0,7,2,0,0,5,3] [11] [] t124931 = true := by
  decide +kernel
def t124930 : CertTree := (.dual 10000 [(741,p 0x22394824418820c2),(740,p 0x1e314824418820c2),(371,p 0x394a1c318818c2)] [])
theorem t124930_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,2,11,9,5,3] [] [] t124930 = true := by
  decide +kernel
def t124929 : CertTree := (.advance 5 7 t162867)
theorem t124929_ok : checkTreeNode 12 85 12 [1,6,0,4,11,10,2,0,9,5,3] [] [] t124929 = true := by
  dsimp only [t124929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162867_ok]
  decide +kernel
def t124928 : CertTree := (.conflictDup 1 3 8 11)
theorem t124928_ok : checkTreeNode 12 85 12 [1,6,11,4,0,10,2,0,9,5,3] [] [] t124928 = true := by
  decide +kernel
def t124927 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124927_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,2,0,9,5,3] [11] [] t124927 = true := by
  decide +kernel
def t124926 : CertTree := (.advance 5 7 t162866)
theorem t124926_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,2,9,0,5,3] [] [] t124926 = true := by
  dsimp only [t124926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162866_ok]
  decide +kernel
def t124925 : CertTree := (.branch false t162862 [(4,t162863),(5,t162864),(8,t162865)])
theorem t124925_ok : checkTreeNode 12 85 12 [1,6,10,4,0,0,2,9,0,5,3] [] [] t124925 = true := by
  dsimp only [t124925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162862_ok,t162863_ok,t162864_ok,t162865_ok]
  decide +kernel
def t124924 : CertTree := (.branch false t162858 [(2,t162859),(4,t162860),(7,t162861)])
theorem t124924_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,2,0,10,5,3] [] [] t124924 = true := by
  dsimp only [t124924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162858_ok,t162859_ok,t162860_ok,t162861_ok]
  decide +kernel
def t124923 : CertTree := (.advance 6 8 t162857)
theorem t124923_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,2,10,0,5,3] [] [] t124923 = true := by
  dsimp only [t124923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162857_ok]
  decide +kernel
def t124922 : CertTree := (.branch false t162853 [(2,t162854),(7,t162855),(8,t162856)])
theorem t124922_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,2,0,0,5,3] [] [] t124922 = true := by
  dsimp only [t124922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162853_ok,t162854_ok,t162855_ok,t162856_ok]
  decide +kernel
def t124921 : CertTree := (.branch false t162849 [(4,t162850),(7,t162851),(8,t162852)])
theorem t124921_ok : checkTreeNode 12 85 12 [1,6,10,4,0,9,2,0,0,5,3] [] [] t124921 = true := by
  dsimp only [t124921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162849_ok,t162850_ok,t162851_ok,t162852_ok]
  decide +kernel
def t124920 : CertTree := (.conflictDup 3 5 6 8)
theorem t124920_ok : checkTreeNode 12 85 12 [1,6,0,4,9,0,2,11,10,5,3] [] [] t124920 = true := by
  decide +kernel
def t124919 : CertTree := (.conflictDup 3 5 5 7)
theorem t124919_ok : checkTreeNode 12 85 12 [1,6,0,4,9,11,2,0,10,5,3] [] [] t124919 = true := by
  decide +kernel
def t124918 : CertTree := (.conflictDup 0 3 8 11)
theorem t124918_ok : checkTreeNode 12 85 12 [1,6,11,4,9,0,2,0,10,5,3] [] [] t124918 = true := by
  decide +kernel
def t124917 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124917_ok : checkTreeNode 12 85 12 [1,6,0,4,9,0,2,0,10,5,3] [11] [] t124917 = true := by
  decide +kernel
def t124916 : CertTree := (.conflictDup 4 6 8 11)
theorem t124916_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,2,0,11,5,3] [] [] t124916 = true := by
  decide +kernel
def t124915 : CertTree := (.conflictDup 3 5 6 8)
theorem t124915_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,2,11,0,5,3] [] [] t124915 = true := by
  decide +kernel
def t124914 : CertTree := (.conflictDup 1 4 4 7)
theorem t124914_ok : checkTreeNode 12 85 12 [1,6,11,4,9,10,2,0,0,5,3] [] [] t124914 = true := by
  decide +kernel
def t124913 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t124913_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,2,0,0,5,3] [11] [] t124913 = true := by
  decide +kernel
def t124912 : CertTree := (.advance 5 7 t162848)
theorem t124912_ok : checkTreeNode 12 85 12 [1,7,0,4,0,10,2,0,5,6,3] [] [] t124912 = true := by
  dsimp only [t124912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162848_ok]
  decide +kernel
def t124911 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t124911_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,2,11,5,9,3] [] [] t124911 = true := by
  decide +kernel
def t124910 : CertTree := (.advance 9 11 t162847)
theorem t124910_ok : checkTreeNode 12 85 12 [1,6,0,4,11,8,2,0,5,9,3] [] [] t124910 = true := by
  dsimp only [t124910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162847_ok]
  decide +kernel
def t124909 : CertTree := (.conflictDup 1 3 8 11)
theorem t124909_ok : checkTreeNode 12 85 12 [1,6,11,4,0,8,2,0,5,9,3] [] [] t124909 = true := by
  decide +kernel
def t124908 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124908_ok : checkTreeNode 12 85 12 [1,6,0,4,0,8,2,0,5,9,3] [11] [] t124908 = true := by
  decide +kernel
def t88003 : CertTree := (.branch false t124931 [(1,t124932),(4,t124933),(7,t124934),(8,t124935)])
theorem t88003_ok : checkTreeNode 12 85 11 [1,0,6,4,0,7,2,0,0,5,3] [] [] t88003 = true := by
  dsimp only [t88003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124931_ok,t124932_ok,t124933_ok,t124934_ok,t124935_ok]
  decide +kernel
def t88002 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2)] [])
theorem t88002_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,2,10,9,5,3] [] [] t88002 = true := by
  decide +kernel
def t88001 : CertTree := (.branch false t124927 [(2,t124928),(4,t124929),(7,t124930)])
theorem t88001_ok : checkTreeNode 12 85 11 [1,6,0,4,0,10,2,0,9,5,3] [] [] t88001 = true := by
  dsimp only [t88001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124927_ok,t124928_ok,t124929_ok,t124930_ok]
  decide +kernel
def t88000 : CertTree := (.conflictDup 3 5 8 10)
theorem t88000_ok : checkTreeNode 12 85 11 [1,6,0,4,10,0,2,0,9,5,3] [] [] t88000 = true := by
  decide +kernel
def t87999 : CertTree := (.conflictDup 0 3 8 11)
theorem t87999_ok : checkTreeNode 12 85 11 [1,6,10,4,0,0,2,0,9,5,3] [] [] t87999 = true := by
  decide +kernel
def t87998 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t87998_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,2,0,9,5,3] [10] [] t87998 = true := by
  decide +kernel
def t87997 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2)] [])
theorem t87997_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,2,9,10,5,3] [] [] t87997 = true := by
  decide +kernel
def t87996 : CertTree := (.advance 6 8 t124926)
theorem t87996_ok : checkTreeNode 12 85 11 [1,6,0,4,0,10,2,9,0,5,3] [] [] t87996 = true := by
  dsimp only [t87996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124926_ok]
  decide +kernel
def t87995 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t87995_ok : checkTreeNode 12 85 11 [1,6,0,4,10,0,2,9,0,5,3] [] [] t87995 = true := by
  decide +kernel
def t87994 : CertTree := (.advance 6 8 t124925)
theorem t87994_ok : checkTreeNode 12 85 11 [1,6,10,4,0,0,2,9,0,5,3] [] [] t87994 = true := by
  dsimp only [t87994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124925_ok]
  decide +kernel
def t87993 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t87993_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,2,9,0,5,3] [10] [] t87993 = true := by
  decide +kernel
def t87992 : CertTree := (.advance 5 7 t124924)
theorem t87992_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,2,0,10,5,3] [] [] t87992 = true := by
  dsimp only [t87992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124924_ok]
  decide +kernel
def t87991 : CertTree := (.advance 5 7 t124923)
theorem t87991_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,2,10,0,5,3] [] [] t87991 = true := by
  dsimp only [t87991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124923_ok]
  decide +kernel
def t87990 : CertTree := (.advance 5 7 t124922)
theorem t87990_ok : checkTreeNode 12 85 11 [1,6,0,4,10,9,2,0,0,5,3] [] [] t87990 = true := by
  dsimp only [t87990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124922_ok]
  decide +kernel
def t87989 : CertTree := (.advance 5 7 t124921)
theorem t87989_ok : checkTreeNode 12 85 11 [1,6,10,4,0,9,2,0,0,5,3] [] [] t87989 = true := by
  dsimp only [t87989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124921_ok]
  decide +kernel
def t87988 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t87988_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,2,0,0,5,3] [10] [] t87988 = true := by
  decide +kernel
def t87987 : CertTree := (.branch false t124917 [(2,t124918),(5,t124919),(7,t124920)])
theorem t87987_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,2,0,10,5,3] [] [] t87987 = true := by
  dsimp only [t87987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124917_ok,t124918_ok,t124919_ok,t124920_ok]
  decide +kernel
def t87986 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t87986_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,2,10,0,5,3] [] [] t87986 = true := by
  decide +kernel
def t87985 : CertTree := (.branch false t124913 [(2,t124914),(7,t124915),(8,t124916)])
theorem t87985_ok : checkTreeNode 12 85 11 [1,6,0,4,9,10,2,0,0,5,3] [] [] t87985 = true := by
  dsimp only [t87985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124913_ok,t124914_ok,t124915_ok,t124916_ok]
  decide +kernel
def t87984 : CertTree := (.dual 10003 [(714,p 0xbae520e4473143988),(715,p 0xbaa4a0e4473143988)] [])
theorem t87984_ok : checkTreeNode 12 85 11 [1,6,10,4,9,0,2,0,0,5,3] [] [] t87984 = true := by
  decide +kernel
def t87983 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87983_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,2,0,0,5,3] [10] [] t87983 = true := by
  decide +kernel
def t87982 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t87982_ok : checkTreeNode 12 85 11 [1,7,0,4,0,0,2,10,5,6,3] [] [] t87982 = true := by
  decide +kernel
def t87981 : CertTree := (.advance 8 10 t124912)
theorem t87981_ok : checkTreeNode 12 85 11 [1,7,0,4,0,10,2,0,5,6,3] [] [] t87981 = true := by
  dsimp only [t87981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124912_ok]
  decide +kernel
def t87980 : CertTree := (.conflictDup 3 5 8 11)
theorem t87980_ok : checkTreeNode 12 85 11 [1,7,0,4,10,0,2,0,5,6,3] [] [] t87980 = true := by
  decide +kernel
def t87979 : CertTree := (.conflictDup 2 4 8 11)
theorem t87979_ok : checkTreeNode 12 85 11 [1,7,10,4,0,0,2,0,5,6,3] [] [] t87979 = true := by
  decide +kernel
def t87978 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t87978_ok : checkTreeNode 12 85 11 [1,7,0,4,0,0,2,0,5,6,3] [10] [] t87978 = true := by
  decide +kernel
def t87977 : CertTree := (.branch false t124908 [(2,t124909),(4,t124910),(7,t124911)])
theorem t87977_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,2,0,5,9,3] [] [] t87977 = true := by
  dsimp only [t87977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124908_ok,t124909_ok,t124910_ok,t124911_ok]
  decide +kernel
def t52051 : CertTree := (.dual 48 [(2,p 0x99062873106962882),(1,p 0x88e62863105922082),(2,p 0x88e62863104922082),(3,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t52051_ok : checkTreeNode 12 85 10 [1,0,0,4,6,0,2,9,7,5,3] [] [] t52051 = true := by
  decide +kernel
def t52050 : CertTree := (.conflictDup 4 6 8 11)
theorem t52050_ok : checkTreeNode 12 85 10 [1,0,0,4,6,9,2,0,7,5,3] [] [] t52050 = true := by
  decide +kernel
def t52049 : CertTree := (.dual 10001 [(417,p 0x2e5a0e44831439881cc3162882),(833,p 0x2e520e3c7314398818c3162882)] [])
theorem t52049_ok : checkTreeNode 12 85 10 [1,0,9,4,6,0,2,0,7,5,3] [] [] t52049 = true := by
  decide +kernel
def t52048 : CertTree := (.conflictDup 0 2 3 5)
theorem t52048_ok : checkTreeNode 12 85 10 [1,9,0,4,6,0,2,0,7,5,3] [] [] t52048 = true := by
  decide +kernel
def t52047 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t52047_ok : checkTreeNode 12 85 10 [1,0,0,4,6,0,2,0,7,5,3] [9] [] t52047 = true := by
  decide +kernel
def t52046 : CertTree := (.advance 2 4 t88003)
theorem t52046_ok : checkTreeNode 12 85 10 [1,0,6,4,0,7,2,0,0,5,3] [] [] t52046 = true := by
  dsimp only [t52046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88003_ok]
  decide +kernel
def t52045 : CertTree := (.branch false t87998 [(2,t87999),(4,t88000),(5,t88001),(7,t88002)])
theorem t52045_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,2,0,9,5,3] [] [] t52045 = true := by
  dsimp only [t52045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87998_ok,t87999_ok,t88000_ok,t88001_ok,t88002_ok]
  decide +kernel
def t52044 : CertTree := (.branch false t87993 [(2,t87994),(4,t87995),(5,t87996),(8,t87997)])
theorem t52044_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,2,9,0,5,3] [] [] t52044 = true := by
  dsimp only [t52044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87993_ok,t87994_ok,t87995_ok,t87996_ok,t87997_ok]
  decide +kernel
def t52043 : CertTree := (.branch false t87988 [(2,t87989),(4,t87990),(7,t87991),(8,t87992)])
theorem t52043_ok : checkTreeNode 12 85 10 [1,6,0,4,0,9,2,0,0,5,3] [] [] t52043 = true := by
  dsimp only [t52043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87988_ok,t87989_ok,t87990_ok,t87991_ok,t87992_ok]
  decide +kernel
def t52042 : CertTree := (.branch false t87983 [(2,t87984),(5,t87985),(7,t87986),(8,t87987)])
theorem t52042_ok : checkTreeNode 12 85 10 [1,6,0,4,9,0,2,0,0,5,3] [] [] t52042 = true := by
  dsimp only [t52042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87983_ok,t87984_ok,t87985_ok,t87986_ok,t87987_ok]
  decide +kernel
def t52041 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t52041_ok : checkTreeNode 12 85 10 [1,6,9,4,0,0,2,0,0,5,3] [] [] t52041 = true := by
  decide +kernel
def t52040 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t52040_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,2,0,0,5,3] [9] [] t52040 = true := by
  decide +kernel
def t52039 : CertTree := (.branch false t87978 [(2,t87979),(4,t87980),(5,t87981),(7,t87982)])
theorem t52039_ok : checkTreeNode 12 85 10 [1,7,0,4,0,0,2,0,5,6,3] [] [] t52039 = true := by
  dsimp only [t52039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87978_ok,t87979_ok,t87980_ok,t87981_ok,t87982_ok]
  decide +kernel
def t52038 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t52038_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,2,9,5,7,3] [] [] t52038 = true := by
  decide +kernel
def t52037 : CertTree := (.conflictDup 4 6 8 11)
theorem t52037_ok : checkTreeNode 12 85 10 [1,0,0,4,9,6,2,0,5,7,3] [] [] t52037 = true := by
  decide +kernel
def t52036 : CertTree := (.dual 10000 [(417,p 0x2e5a0e2d062239481ca3162882),(416,p 0x2e5a0e29061e394818a3122082),(1667,p 0x14a50a1082),(417,p 0xa1082)] [])
theorem t52036_ok : checkTreeNode 12 85 10 [1,0,9,4,0,6,2,0,5,7,3] [] [] t52036 = true := by
  decide +kernel
def t52035 : CertTree := (.conflictDup 0 2 9 11)
theorem t52035_ok : checkTreeNode 12 85 10 [1,9,0,4,0,6,2,0,5,7,3] [] [] t52035 = true := by
  decide +kernel
def t52034 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t52034_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,2,0,5,7,3] [9] [] t52034 = true := by
  decide +kernel
def t52033 : CertTree := (.conflictDup 6 8 9 11)
theorem t52033_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,2,9,5,8,3] [] [] t52033 = true := by
  decide +kernel
def t52032 : CertTree := (.conflictDup 5 7 9 11)
theorem t52032_ok : checkTreeNode 12 85 10 [1,6,0,4,0,9,2,0,5,8,3] [] [] t52032 = true := by
  decide +kernel
def t52031 : CertTree := (.conflictDup 3 5 8 10)
theorem t52031_ok : checkTreeNode 12 85 10 [1,6,0,4,9,0,2,0,5,8,3] [] [] t52031 = true := by
  decide +kernel
def t52030 : CertTree := (.conflictDup 0 3 8 11)
theorem t52030_ok : checkTreeNode 12 85 10 [1,6,9,4,0,0,2,0,5,8,3] [] [] t52030 = true := by
  decide +kernel
def t52029 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t52029_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,2,0,5,8,3] [9] [] t52029 = true := by
  decide +kernel
def t52028 : CertTree := (.advance 5 7 t87977)
theorem t52028_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,2,0,5,9,3] [] [] t52028 = true := by
  dsimp only [t52028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87977_ok]
  decide +kernel
def t52027 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t52027_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,2,9,5,0,3] [] [] t52027 = true := by
  decide +kernel
def t52026 : CertTree := (.dual 4999 [(238,p 0xb96a4972d071683094144a083c718838c2),(238,p 0x2e5a924c941c420c24418820c2),(1667,p 0x5294)] [])
theorem t52026_ok : checkTreeNode 12 85 10 [1,6,0,4,9,8,2,0,5,0,3] [] [] t52026 = true := by
  decide +kernel
def t52025 : CertTree := (.dual 9998 [(227,p 0xb96a4972d0716831320a40e51872883942),(1137,p 0x172d49264a0e21061e2948),(454,p 0xb96a49121071a2948)] [])
theorem t52025_ok : checkTreeNode 12 85 10 [1,6,9,4,0,8,2,0,5,0,3] [] [] t52025 = true := by
  decide +kernel
def t52024 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t52024_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,2,0,5,0,3] [9] [] t52024 = true := by
  decide +kernel
def t52023 : CertTree := (.conflictDup 3 5 9 11)
theorem t52023_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,2,0,5,9,3] [] [] t52023 = true := by
  decide +kernel
def t52022 : CertTree := (.dual 10001 [(417,p 0xb96a48b5205a8e4c8314398834518828c2),(833,p 0x5cb5245a902d4726418a2c418820c2)] [])
theorem t52022_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,2,9,5,0,3] [] [] t52022 = true := by
  decide +kernel
def t52021 : CertTree := (.dual 4999 [(238,p 0xb96a4972d071683094144a083c718838c2),(238,p 0x2e5a924c941c420c24418820c2),(1667,p 0x5294)] [])
theorem t52021_ok : checkTreeNode 12 85 10 [1,6,0,4,8,9,2,0,5,0,3] [] [] t52021 = true := by
  decide +kernel
def t52020 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t52020_ok : checkTreeNode 12 85 10 [1,6,9,4,8,0,2,0,5,0,3] [] [] t52020 = true := by
  decide +kernel
def t52019 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t52019_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,2,0,5,0,3] [9] [] t52019 = true := by
  decide +kernel
def t27405 : CertTree := (.branch false t52047 [(1,t52048),(2,t52049),(5,t52050),(7,t52051)])
theorem t27405_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,2,0,7,5,3] [] [] t27405 = true := by
  dsimp only [t27405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52047_ok,t52048_ok,t52049_ok,t52050_ok,t52051_ok]
  decide +kernel
def t27404 : CertTree := (.advance 5 7 t52046)
theorem t27404_ok : checkTreeNode 12 85 9 [1,0,6,4,0,7,2,0,0,5,3] [] [] t27404 = true := by
  dsimp only [t27404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52046_ok]
  decide +kernel
def t27403 : CertTree := (.branch false t52040 [(2,t52041),(4,t52042),(5,t52043),(7,t52044),(8,t52045)])
theorem t27403_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,2,0,0,5,3] [] [] t27403 = true := by
  dsimp only [t27403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52040_ok,t52041_ok,t52042_ok,t52043_ok,t52044_ok,t52045_ok]
  decide +kernel
def t27402 : CertTree := (.advance 9 11 t52039)
theorem t27402_ok : checkTreeNode 12 85 9 [1,7,0,4,0,0,2,0,5,6,3] [] [] t27402 = true := by
  dsimp only [t27402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52039_ok]
  decide +kernel
def t27401 : CertTree := (.branch false t52034 [(1,t52035),(2,t52036),(4,t52037),(7,t52038)])
theorem t27401_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,2,0,5,7,3] [] [] t27401 = true := by
  dsimp only [t27401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52034_ok,t52035_ok,t52036_ok,t52037_ok,t52038_ok]
  decide +kernel
def t27400 : CertTree := (.branch false t52029 [(2,t52030),(4,t52031),(5,t52032),(7,t52033)])
theorem t27400_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,2,0,5,8,3] [] [] t27400 = true := by
  dsimp only [t27400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52029_ok,t52030_ok,t52031_ok,t52032_ok,t52033_ok]
  decide +kernel
def t27399 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t27399_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,2,8,5,0,3] [] [] t27399 = true := by
  decide +kernel
def t27398 : CertTree := (.branch false t52024 [(2,t52025),(4,t52026),(7,t52027),(9,t52028)])
theorem t27398_ok : checkTreeNode 12 85 9 [1,6,0,4,0,8,2,0,5,0,3] [] [] t27398 = true := by
  dsimp only [t27398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52024_ok,t52025_ok,t52026_ok,t52027_ok,t52028_ok]
  decide +kernel
def t27397 : CertTree := (.branch false t52019 [(2,t52020),(5,t52021),(7,t52022),(9,t52023)])
theorem t27397_ok : checkTreeNode 12 85 9 [1,6,0,4,8,0,2,0,5,0,3] [] [] t27397 = true := by
  dsimp only [t27397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52019_ok,t52020_ok,t52021_ok,t52022_ok,t52023_ok]
  decide +kernel
def t27396 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t27396_ok : checkTreeNode 12 85 9 [1,6,8,4,0,0,2,0,5,0,3] [] [] t27396 = true := by
  decide +kernel
def t27395 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t27395_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,2,0,5,0,3] [8] [] t27395 = true := by
  decide +kernel
def t13750 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t13750_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,2,7,6,5,3] [] [] t13750 = true := by
  decide +kernel
def t13749 : CertTree := (.dual 20 [(2,p 0x5cb41c4a0c3c72905922082),(3,p 0x2c529048a1082),(1,p 0xa1082)] [])
theorem t13749_ok : checkTreeNode 12 85 8 [1,0,0,4,0,7,2,0,6,5,3] [] [] t13749 = true := by
  decide +kernel
def t13748 : CertTree := (.conflictDup 3 5 8 10)
theorem t13748_ok : checkTreeNode 12 85 8 [1,0,0,4,7,0,2,0,6,5,3] [] [] t13748 = true := by
  decide +kernel
def t13747 : CertTree := (.conflictDup 2 4 8 10)
theorem t13747_ok : checkTreeNode 12 85 8 [1,0,7,4,0,0,2,0,6,5,3] [] [] t13747 = true := by
  decide +kernel
def t13746 : CertTree := (.conflictDup 0 2 9 11)
theorem t13746_ok : checkTreeNode 12 85 8 [1,7,0,4,0,0,2,0,6,5,3] [] [] t13746 = true := by
  decide +kernel
def t13745 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t13745_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,2,0,6,5,3] [7] [] t13745 = true := by
  decide +kernel
def t13744 : CertTree := (.advance 9 11 t27405)
theorem t13744_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,2,0,7,5,3] [] [] t13744 = true := by
  dsimp only [t13744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27405_ok]
  decide +kernel
def t13743 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t13743_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,2,7,0,5,3] [] [] t13743 = true := by
  decide +kernel
def t13742 : CertTree := (.dual 10006 [(385,p 0xbae5a0e2d0616828a41079e3882),(1153,p 0x1744841c38e1882),(385,p 0x21080a1082)] [])
theorem t13742_ok : checkTreeNode 12 85 8 [1,0,0,4,6,7,2,0,0,5,3] [] [] t13742 = true := by
  decide +kernel
def t13741 : CertTree := (.dual 10000 [(117,p 0xbae5a0e4c831439881cc3162882),(430,p 0xbae5a0e4c8314398818c3162882),(117,p 0xbae5a0e448314398818c3162882),(78,p 0x2eb9683911cc5122082),(860,p 0x2e890838f18c50e1882),(195,p 0x9a2420e1cc60e1882)] [])
theorem t13741_ok : checkTreeNode 12 85 8 [1,0,7,4,6,0,2,0,0,5,3] [] [] t13741 = true := by
  decide +kernel
def t13740 : CertTree := (.conflictDup 0 2 9 11)
theorem t13740_ok : checkTreeNode 12 85 8 [1,7,0,4,6,0,2,0,0,5,3] [] [] t13740 = true := by
  decide +kernel
def t13739 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t13739_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,2,0,0,5,3] [7] [] t13739 = true := by
  decide +kernel
def t13738 : CertTree := (.dual 10000 [(667,p 0x5cb41c99e39481ca3162882),(266,p 0x5ca41c89e394814a3122082),(400,p 0x26420e3cb14a4122082),(334,p 0x1cc60a1082)] [])
theorem t13738_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,2,0,7,5,3] [] [] t13738 = true := by
  decide +kernel
def t13737 : CertTree := (.dual 10002 [(625,p 0xb96940b49c9a2394818a3162882),(625,p 0xb94940949c89e294814a3122082),(313,p 0x1cc60e1882)] [])
theorem t13737_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,2,7,0,5,3] [] [] t13737 = true := by
  decide +kernel
def t13736 : CertTree := (.advance 9 11 t27404)
theorem t13736_ok : checkTreeNode 12 85 8 [1,0,6,4,0,7,2,0,0,5,3] [] [] t13736 = true := by
  dsimp only [t13736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27404_ok]
  decide +kernel
def t13735 : CertTree := (.dual 10000 [(117,p 0xbae5a0e4c831439881cc3162882),(430,p 0xbae5a0e4c8314398818c3162882),(117,p 0xbae5a0e448314398818c3162882),(78,p 0x2eb9683911cc5122082),(860,p 0x2e890838f18c50e1882),(195,p 0x9a2420e1cc60e1882)] [])
theorem t13735_ok : checkTreeNode 12 85 8 [1,0,6,4,7,0,2,0,0,5,3] [] [] t13735 = true := by
  decide +kernel
def t13734 : CertTree := (.conflictDup 0 2 9 11)
theorem t13734_ok : checkTreeNode 12 85 8 [1,7,6,4,0,0,2,0,0,5,3] [] [] t13734 = true := by
  decide +kernel
def t13733 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t13733_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,2,0,0,5,3] [7] [] t13733 = true := by
  decide +kernel
def t13732 : CertTree := (.advance 9 11 t27403)
theorem t13732_ok : checkTreeNode 12 85 8 [1,6,0,4,0,0,2,0,0,5,3] [] [] t13732 = true := by
  dsimp only [t13732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27403_ok]
  decide +kernel
def t13731 : CertTree := (.conflictDup 6 8 9 11)
theorem t13731_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,2,7,5,6,3] [] [] t13731 = true := by
  decide +kernel
def t13730 : CertTree := (.conflictDup 5 7 9 11)
theorem t13730_ok : checkTreeNode 12 85 8 [1,0,0,4,0,7,2,0,5,6,3] [] [] t13730 = true := by
  decide +kernel
def t13729 : CertTree := (.conflictDup 3 5 8 10)
theorem t13729_ok : checkTreeNode 12 85 8 [1,0,0,4,7,0,2,0,5,6,3] [] [] t13729 = true := by
  decide +kernel
def t13728 : CertTree := (.conflictDup 2 4 8 10)
theorem t13728_ok : checkTreeNode 12 85 8 [1,0,7,4,0,0,2,0,5,6,3] [] [] t13728 = true := by
  decide +kernel
def t13727 : CertTree := (.advance 0 2 t27402)
theorem t13727_ok : checkTreeNode 12 85 8 [1,7,0,4,0,0,2,0,5,6,3] [] [] t13727 = true := by
  dsimp only [t13727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27402_ok]
  decide +kernel
def t13726 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t13726_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,2,0,5,6,3] [7] [] t13726 = true := by
  decide +kernel
def t13725 : CertTree := (.advance 5 7 t27401)
theorem t13725_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,2,0,5,7,3] [] [] t13725 = true := by
  dsimp only [t13725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27401_ok]
  decide +kernel
def t13724 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t13724_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,2,7,5,0,3] [] [] t13724 = true := by
  decide +kernel
def t13723 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d0616828941079e3882),(1250,p 0x2e5a9244841c38e1882)] [])
theorem t13723_ok : checkTreeNode 12 85 8 [1,0,0,4,7,6,2,0,5,0,3] [] [] t13723 = true := by
  decide +kernel
def t13722 : CertTree := (.dual 9999 [(417,p 0x172d492e520e25061e39481ca3122082),(520,p 0x172d492e4a0e21061e314814a3122082),(521,p 0x172d49264a0e21061e314814a3122082),(625,p 0x1729490a1082)] [])
theorem t13722_ok : checkTreeNode 12 85 8 [1,0,7,4,0,6,2,0,5,0,3] [] [] t13722 = true := by
  decide +kernel
def t13721 : CertTree := (.conflictDup 0 2 5 7)
theorem t13721_ok : checkTreeNode 12 85 8 [1,7,0,4,0,6,2,0,5,0,3] [] [] t13721 = true := by
  decide +kernel
def t13720 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t13720_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,2,0,5,0,3] [7] [] t13720 = true := by
  decide +kernel
def t13719 : CertTree := (.branch false t27395 [(2,t27396),(4,t27397),(5,t27398),(7,t27399),(9,t27400)])
theorem t13719_ok : checkTreeNode 12 85 8 [1,6,0,4,0,0,2,0,5,0,3] [] [] t13719 = true := by
  dsimp only [t13719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27395_ok,t27396_ok,t27397_ok,t27398_ok,t27399_ok,t27400_ok]
  decide +kernel
def t6209 : CertTree := (.branch false t13745 [(1,t13746),(2,t13747),(4,t13748),(5,t13749),(7,t13750)])
theorem t6209_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,2,0,6,5,3] [] [] t6209 = true := by
  dsimp only [t6209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13745_ok,t13746_ok,t13747_ok,t13748_ok,t13749_ok,t13750_ok]
  decide +kernel
def t6208 : CertTree := (.conflictDup 6 8 9 11)
theorem t6208_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,2,6,0,5,3] [] [] t6208 = true := by
  decide +kernel
def t6207 : CertTree := (.conflictDup 5 7 9 11)
theorem t6207_ok : checkTreeNode 12 85 7 [1,0,0,4,0,6,2,0,0,5,3] [] [] t6207 = true := by
  decide +kernel
def t6206 : CertTree := (.branch false t13739 [(1,t13740),(2,t13741),(5,t13742),(7,t13743),(8,t13744)])
theorem t6206_ok : checkTreeNode 12 85 7 [1,0,0,4,6,0,2,0,0,5,3] [] [] t6206 = true := by
  dsimp only [t6206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13739_ok,t13740_ok,t13741_ok,t13742_ok,t13743_ok,t13744_ok]
  decide +kernel
def t6205 : CertTree := (.branch false t13733 [(1,t13734),(4,t13735),(5,t13736),(7,t13737),(8,t13738)])
theorem t6205_ok : checkTreeNode 12 85 7 [1,0,6,4,0,0,2,0,0,5,3] [] [] t6205 = true := by
  dsimp only [t6205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13733_ok,t13734_ok,t13735_ok,t13736_ok,t13737_ok,t13738_ok]
  decide +kernel
def t6204 : CertTree := (.advance 0 2 t13732)
theorem t6204_ok : checkTreeNode 12 85 7 [1,6,0,4,0,0,2,0,0,5,3] [] [] t6204 = true := by
  dsimp only [t6204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13732_ok]
  decide +kernel
def t6203 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t6203_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,2,0,0,5,3] [6] [] t6203 = true := by
  decide +kernel
def t6202 : CertTree := (.branch false t13726 [(1,t13727),(2,t13728),(4,t13729),(5,t13730),(7,t13731)])
theorem t6202_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,2,0,5,6,3] [] [] t6202 = true := by
  dsimp only [t6202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13726_ok,t13727_ok,t13728_ok,t13729_ok,t13730_ok,t13731_ok]
  decide +kernel
def t6201 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a3934472906962882),(1,p 0x172d4916a4113c62905922082),(2,p 0x172d4916a4113c62904922082),(3,p 0xb96a48f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t6201_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,2,6,5,0,3] [] [] t6201 = true := by
  decide +kernel
def t6200 : CertTree := (.branch false t13720 [(1,t13721),(2,t13722),(4,t13723),(7,t13724),(9,t13725)])
theorem t6200_ok : checkTreeNode 12 85 7 [1,0,0,4,0,6,2,0,5,0,3] [] [] t6200 = true := by
  dsimp only [t6200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13720_ok,t13721_ok,t13722_ok,t13723_ok,t13724_ok,t13725_ok]
  decide +kernel
def t6199 : CertTree := (.dual 10000 [(909,p 0x2e5a925cb41c99062873107962882),(1364,p 0x2d4a0a1082)] [])
theorem t6199_ok : checkTreeNode 12 85 7 [1,0,0,4,6,0,2,0,5,0,3] [] [] t6199 = true := by
  decide +kernel
def t6198 : CertTree := (.dual 10000 [(435,p 0x2e5a925cb41c99e39481ca3162882),(724,p 0x2e5a925c941c89e314814a3122082),(290,p 0x172d4922420e3cd14a4122082),(218,p 0x2e52921cc60a1082)] [])
theorem t6198_ok : checkTreeNode 12 85 7 [1,0,6,4,0,0,2,0,5,0,3] [] [] t6198 = true := by
  decide +kernel
def t6197 : CertTree := (.advance 0 2 t13719)
theorem t6197_ok : checkTreeNode 12 85 7 [1,6,0,4,0,0,2,0,5,0,3] [] [] t6197 = true := by
  dsimp only [t6197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13719_ok]
  decide +kernel
def t6196 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t6196_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,2,0,5,0,3] [6] [] t6196 = true := by
  decide +kernel
def t2301 : CertTree := (.dual 48 [(2,p 0xbaeb96839320c51e6962882),(1,p 0xbaeb9283911cc51a5922082),(2,p 0xbaeb9083911cc51a4922082),(3,p 0xbae890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t2301_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,2,0,0,0,3] [5] [] t2301 = true := by
  decide +kernel
def t2300 : CertTree := (.branch false t6203 [(1,t6204),(2,t6205),(4,t6206),(5,t6207),(7,t6208),(8,t6209)])
theorem t2300_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,2,0,0,5,3] [] [] t2300 = true := by
  dsimp only [t2300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6203_ok,t6204_ok,t6205_ok,t6206_ok,t6207_ok,t6208_ok,t6209_ok]
  decide +kernel
def t2299 : CertTree := (.branch false t6196 [(1,t6197),(2,t6198),(4,t6199),(5,t6200),(7,t6201),(9,t6202)])
theorem t2299_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,2,0,5,0,3] [] [] t2299 = true := by
  dsimp only [t2299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6196_ok,t6197_ok,t6198_ok,t6199_ok,t6200_ok,t6201_ok,t6202_ok]
  decide +kernel
end Pure12L85
