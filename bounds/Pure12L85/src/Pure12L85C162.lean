import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208363 : CertTree := (.conflictDup 3 7 7 11)
theorem t208363_ok : checkTreeNode 12 85 16 [1,7,0,2,10,13,4,15,5,6,3] [] [] t208363 = true := by
  decide +kernel
def t208362 : CertTree := (.conflictDup 2 4 5 7)
theorem t208362_ok : checkTreeNode 12 85 16 [1,7,15,2,10,13,4,0,5,6,3] [] [] t208362 = true := by
  decide +kernel
def t208361 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208361_ok : checkTreeNode 12 85 16 [1,7,0,2,10,13,4,0,5,6,3] [15] [] t208361 = true := by
  decide +kernel
def t202038 : CertTree := (.conflictDup 4 6 8 10)
theorem t202038_ok : checkTreeNode 12 85 15 [1,6,0,2,10,9,4,11,14,5,3] [] [] t202038 = true := by
  decide +kernel
def t202037 : CertTree := (.conflictDup 0 4 4 7)
theorem t202037_ok : checkTreeNode 12 85 15 [1,6,14,2,10,9,4,11,0,5,3] [] [] t202037 = true := by
  decide +kernel
def t202036 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202036_ok : checkTreeNode 12 85 15 [1,6,0,2,10,9,4,11,0,5,3] [14] [] t202036 = true := by
  decide +kernel
def t202035 : CertTree := (.branch false t208361 [(2,t208362),(7,t208363)])
theorem t202035_ok : checkTreeNode 12 85 15 [1,7,0,2,10,13,4,0,5,6,3] [] [] t202035 = true := by
  dsimp only [t202035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208361_ok,t208362_ok,t208363_ok]
  decide +kernel
def t187691 : CertTree := (.conflictDup 6 8 8 11)
theorem t187691_ok : checkTreeNode 12 85 14 [1,6,0,2,10,11,4,13,9,5,3] [] [] t187691 = true := by
  decide +kernel
def t187690 : CertTree := (.conflictDup 2 4 5 7)
theorem t187690_ok : checkTreeNode 12 85 14 [1,6,13,2,10,11,4,0,9,5,3] [] [] t187690 = true := by
  decide +kernel
def t187689 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187689_ok : checkTreeNode 12 85 14 [1,6,0,2,10,11,4,0,9,5,3] [13] [] t187689 = true := by
  decide +kernel
def t187688 : CertTree := (.branch false t202036 [(2,t202037),(8,t202038)])
theorem t187688_ok : checkTreeNode 12 85 14 [1,6,0,2,10,9,4,11,0,5,3] [] [] t187688 = true := by
  dsimp only [t187688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202036_ok,t202037_ok,t202038_ok]
  decide +kernel
def t187687 : CertTree := (.conflictDup 4 6 7 9)
theorem t187687_ok : checkTreeNode 12 85 14 [1,6,0,2,9,13,4,12,10,5,3] [] [] t187687 = true := by
  decide +kernel
def t187686 : CertTree := (.conflictDup 2 4 8 10)
theorem t187686_ok : checkTreeNode 12 85 14 [1,6,13,2,9,0,4,12,10,5,3] [] [] t187686 = true := by
  decide +kernel
def t187685 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187685_ok : checkTreeNode 12 85 14 [1,6,0,2,9,0,4,12,10,5,3] [13] [] t187685 = true := by
  decide +kernel
def t187684 : CertTree := (.conflictDup 3 6 7 9)
theorem t187684_ok : checkTreeNode 12 85 14 [1,6,0,2,9,12,4,13,10,5,3] [] [] t187684 = true := by
  decide +kernel
def t187683 : CertTree := (.conflictDup 2 4 8 10)
theorem t187683_ok : checkTreeNode 12 85 14 [1,6,13,2,9,12,4,0,10,5,3] [] [] t187683 = true := by
  decide +kernel
def t187682 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187682_ok : checkTreeNode 12 85 14 [1,6,0,2,9,12,4,0,10,5,3] [13] [] t187682 = true := by
  decide +kernel
def t187681 : CertTree := (.conflictDup 6 8 8 10)
theorem t187681_ok : checkTreeNode 12 85 14 [1,6,0,2,9,10,4,13,12,5,3] [] [] t187681 = true := by
  decide +kernel
def t187680 : CertTree := (.conflictDup 0 3 8 11)
theorem t187680_ok : checkTreeNode 12 85 14 [1,6,13,2,9,10,4,0,12,5,3] [] [] t187680 = true := by
  decide +kernel
def t187679 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187679_ok : checkTreeNode 12 85 14 [1,6,0,2,9,10,4,0,12,5,3] [13] [] t187679 = true := by
  decide +kernel
def t187678 : CertTree := (.conflictDup 3 6 8 11)
theorem t187678_ok : checkTreeNode 12 85 14 [1,6,0,2,9,10,4,12,13,5,3] [] [] t187678 = true := by
  decide +kernel
def t187677 : CertTree := (.conflictDup 1 3 4 6)
theorem t187677_ok : checkTreeNode 12 85 14 [1,6,13,2,9,10,4,12,0,5,3] [] [] t187677 = true := by
  decide +kernel
def t187676 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187676_ok : checkTreeNode 12 85 14 [1,6,0,2,9,10,4,12,0,5,3] [13] [] t187676 = true := by
  decide +kernel
def t187675 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] [])
theorem t187675_ok : checkTreeNode 12 85 14 [1,7,0,2,10,0,4,13,5,6,3] [] [] t187675 = true := by
  decide +kernel
def t187674 : CertTree := (.advance 8 11 t202035)
theorem t187674_ok : checkTreeNode 12 85 14 [1,7,0,2,10,13,4,0,5,6,3] [] [] t187674 = true := by
  dsimp only [t187674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202035_ok]
  decide +kernel
def t187673 : CertTree := (.dual 8 [(1,p 0x2e5a0e3c73143988),(2,p 0x318c)] [])
theorem t187673_ok : checkTreeNode 12 85 14 [1,7,13,2,10,0,4,0,5,6,3] [] [] t187673 = true := by
  decide +kernel
def t187672 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t187672_ok : checkTreeNode 12 85 14 [1,7,0,2,10,0,4,0,5,6,3] [13] [] t187672 = true := by
  decide +kernel
def t187671 : CertTree := (.conflictDup 6 8 8 11)
theorem t187671_ok : checkTreeNode 12 85 14 [1,6,0,2,8,11,4,13,5,9,3] [] [] t187671 = true := by
  decide +kernel
def t187670 : CertTree := (.conflictDup 2 4 5 7)
theorem t187670_ok : checkTreeNode 12 85 14 [1,6,13,2,8,11,4,0,5,9,3] [] [] t187670 = true := by
  decide +kernel
def t187669 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187669_ok : checkTreeNode 12 85 14 [1,6,0,2,8,11,4,0,5,9,3] [13] [] t187669 = true := by
  decide +kernel
def t160273 : CertTree := (.branch false t187689 [(2,t187690),(7,t187691)])
theorem t160273_ok : checkTreeNode 12 85 13 [1,6,0,2,10,11,4,0,9,5,3] [] [] t160273 = true := by
  dsimp only [t160273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187689_ok,t187690_ok,t187691_ok]
  decide +kernel
def t160272 : CertTree := (.advance 5 7 t187688)
theorem t160272_ok : checkTreeNode 12 85 13 [1,6,0,2,10,9,4,11,0,5,3] [] [] t160272 = true := by
  dsimp only [t160272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187688_ok]
  decide +kernel
def t160271 : CertTree := (.branch false t187685 [(2,t187686),(5,t187687)])
theorem t160271_ok : checkTreeNode 12 85 13 [1,6,0,2,9,0,4,12,10,5,3] [] [] t160271 = true := by
  dsimp only [t160271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187685_ok,t187686_ok,t187687_ok]
  decide +kernel
def t160270 : CertTree := (.branch false t187682 [(2,t187683),(7,t187684)])
theorem t160270_ok : checkTreeNode 12 85 13 [1,6,0,2,9,12,4,0,10,5,3] [] [] t160270 = true := by
  dsimp only [t160270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187682_ok,t187683_ok,t187684_ok]
  decide +kernel
def t160269 : CertTree := (.conflictDup 1 3 8 11)
theorem t160269_ok : checkTreeNode 12 85 13 [1,6,12,2,9,0,4,0,10,5,3] [] [] t160269 = true := by
  decide +kernel
def t160268 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160268_ok : checkTreeNode 12 85 13 [1,6,0,2,9,0,4,0,10,5,3] [12] [] t160268 = true := by
  decide +kernel
def t160267 : CertTree := (.branch false t187679 [(2,t187680),(7,t187681)])
theorem t160267_ok : checkTreeNode 12 85 13 [1,6,0,2,9,10,4,0,12,5,3] [] [] t160267 = true := by
  dsimp only [t160267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187679_ok,t187680_ok,t187681_ok]
  decide +kernel
def t160266 : CertTree := (.branch false t187676 [(2,t187677),(8,t187678)])
theorem t160266_ok : checkTreeNode 12 85 13 [1,6,0,2,9,10,4,12,0,5,3] [] [] t160266 = true := by
  dsimp only [t160266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187676_ok,t187677_ok,t187678_ok]
  decide +kernel
def t160265 : CertTree := (.conflictDup 2 4 5 7)
theorem t160265_ok : checkTreeNode 12 85 13 [1,6,12,2,9,10,4,0,0,5,3] [] [] t160265 = true := by
  decide +kernel
def t160264 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t160264_ok : checkTreeNode 12 85 13 [1,6,0,2,9,10,4,0,0,5,3] [12] [] t160264 = true := by
  decide +kernel
def t160263 : CertTree := (.branch false t187672 [(2,t187673),(5,t187674),(7,t187675)])
theorem t160263_ok : checkTreeNode 12 85 13 [1,7,0,2,10,0,4,0,5,6,3] [] [] t160263 = true := by
  dsimp only [t160263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187672_ok,t187673_ok,t187674_ok,t187675_ok]
  decide +kernel
def t160262 : CertTree := (.branch false t187669 [(2,t187670),(7,t187671)])
theorem t160262_ok : checkTreeNode 12 85 13 [1,6,0,2,8,11,4,0,5,9,3] [] [] t160262 = true := by
  dsimp only [t160262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187669_ok,t187670_ok,t187671_ok]
  decide +kernel
def t121874 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t121874_ok : checkTreeNode 12 85 12 [1,6,0,2,10,0,4,11,9,5,3] [] [] t121874 = true := by
  decide +kernel
def t121873 : CertTree := (.advance 3 5 t160273)
theorem t121873_ok : checkTreeNode 12 85 12 [1,6,0,2,10,11,4,0,9,5,3] [] [] t121873 = true := by
  dsimp only [t121873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160273_ok]
  decide +kernel
def t121872 : CertTree := (.conflictDup 1 3 8 11)
theorem t121872_ok : checkTreeNode 12 85 12 [1,6,11,2,10,0,4,0,9,5,3] [] [] t121872 = true := by
  decide +kernel
def t121871 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t121871_ok : checkTreeNode 12 85 12 [1,6,0,2,10,0,4,0,9,5,3] [11] [] t121871 = true := by
  decide +kernel
def t121870 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t121870_ok : checkTreeNode 12 85 12 [1,6,0,2,0,10,4,9,11,5,3] [] [] t121870 = true := by
  decide +kernel
def t121869 : CertTree := (.conflictDup 3 5 6 8)
theorem t121869_ok : checkTreeNode 12 85 12 [1,6,0,2,11,10,4,9,0,5,3] [] [] t121869 = true := by
  decide +kernel
def t121868 : CertTree := (.conflictDup 2 4 6 8)
theorem t121868_ok : checkTreeNode 12 85 12 [1,6,11,2,0,10,4,9,0,5,3] [] [] t121868 = true := by
  decide +kernel
def t121867 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121867_ok : checkTreeNode 12 85 12 [1,6,0,2,0,10,4,9,0,5,3] [11] [] t121867 = true := by
  decide +kernel
def t121866 : CertTree := (.conflictDup 6 8 8 10)
theorem t121866_ok : checkTreeNode 12 85 12 [1,6,0,2,0,9,4,11,10,5,3] [] [] t121866 = true := by
  decide +kernel
def t121865 : CertTree := (.conflictDup 3 5 5 7)
theorem t121865_ok : checkTreeNode 12 85 12 [1,6,0,2,11,9,4,0,10,5,3] [] [] t121865 = true := by
  decide +kernel
def t121864 : CertTree := (.conflictDup 0 3 8 11)
theorem t121864_ok : checkTreeNode 12 85 12 [1,6,11,2,0,9,4,0,10,5,3] [] [] t121864 = true := by
  decide +kernel
def t121863 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121863_ok : checkTreeNode 12 85 12 [1,6,0,2,0,9,4,0,10,5,3] [11] [] t121863 = true := by
  decide +kernel
def t121862 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t121862_ok : checkTreeNode 12 85 12 [1,6,0,2,0,9,4,10,11,5,3] [] [] t121862 = true := by
  decide +kernel
def t121861 : CertTree := (.conflictDup 3 5 5 7)
theorem t121861_ok : checkTreeNode 12 85 12 [1,6,0,2,11,9,4,10,0,5,3] [] [] t121861 = true := by
  decide +kernel
def t121860 : CertTree := (.conflictDup 2 4 5 7)
theorem t121860_ok : checkTreeNode 12 85 12 [1,6,11,2,0,9,4,10,0,5,3] [] [] t121860 = true := by
  decide +kernel
def t121859 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121859_ok : checkTreeNode 12 85 12 [1,6,0,2,0,9,4,10,0,5,3] [11] [] t121859 = true := by
  decide +kernel
def t121858 : CertTree := (.conflictDup 4 6 8 11)
theorem t121858_ok : checkTreeNode 12 85 12 [1,6,0,2,10,9,4,0,11,5,3] [] [] t121858 = true := by
  decide +kernel
def t121857 : CertTree := (.advance 3 5 t160272)
theorem t121857_ok : checkTreeNode 12 85 12 [1,6,0,2,10,9,4,11,0,5,3] [] [] t121857 = true := by
  dsimp only [t121857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160272_ok]
  decide +kernel
def t121856 : CertTree := (.conflictDup 2 4 5 7)
theorem t121856_ok : checkTreeNode 12 85 12 [1,6,11,2,10,9,4,0,0,5,3] [] [] t121856 = true := by
  decide +kernel
def t121855 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t121855_ok : checkTreeNode 12 85 12 [1,6,0,2,10,9,4,0,0,5,3] [11] [] t121855 = true := by
  decide +kernel
def t121854 : CertTree := (.branch false t160268 [(2,t160269),(5,t160270),(7,t160271)])
theorem t121854_ok : checkTreeNode 12 85 12 [1,6,0,2,9,0,4,0,10,5,3] [] [] t121854 = true := by
  dsimp only [t121854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160268_ok,t160269_ok,t160270_ok,t160271_ok]
  decide +kernel
def t121853 : CertTree := (.branch false t160264 [(2,t160265),(7,t160266),(8,t160267)])
theorem t121853_ok : checkTreeNode 12 85 12 [1,6,0,2,9,10,4,0,0,5,3] [] [] t121853 = true := by
  dsimp only [t121853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160264_ok,t160265_ok,t160266_ok,t160267_ok]
  decide +kernel
def t121852 : CertTree := (.advance 3 5 t160263)
theorem t121852_ok : checkTreeNode 12 85 12 [1,7,0,2,10,0,4,0,5,6,3] [] [] t121852 = true := by
  dsimp only [t121852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160263_ok]
  decide +kernel
def t121851 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t121851_ok : checkTreeNode 12 85 12 [1,6,0,2,8,0,4,11,5,9,3] [] [] t121851 = true := by
  decide +kernel
def t121850 : CertTree := (.advance 9 11 t160262)
theorem t121850_ok : checkTreeNode 12 85 12 [1,6,0,2,8,11,4,0,5,9,3] [] [] t121850 = true := by
  dsimp only [t121850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160262_ok]
  decide +kernel
def t121849 : CertTree := (.conflictDup 1 3 8 11)
theorem t121849_ok : checkTreeNode 12 85 12 [1,6,11,2,8,0,4,0,5,9,3] [] [] t121849 = true := by
  decide +kernel
def t121848 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t121848_ok : checkTreeNode 12 85 12 [1,6,0,2,8,0,4,0,5,9,3] [11] [] t121848 = true := by
  decide +kernel
def t84893 : CertTree := (.conflictDup 6 8 8 10)
theorem t84893_ok : checkTreeNode 12 85 11 [1,6,0,2,0,0,4,10,9,5,3] [] [] t84893 = true := by
  decide +kernel
def t84892 : CertTree := (.conflictDup 5 7 8 10)
theorem t84892_ok : checkTreeNode 12 85 11 [1,6,0,2,0,10,4,0,9,5,3] [] [] t84892 = true := by
  decide +kernel
def t84891 : CertTree := (.branch false t121871 [(2,t121872),(5,t121873),(7,t121874)])
theorem t84891_ok : checkTreeNode 12 85 11 [1,6,0,2,10,0,4,0,9,5,3] [] [] t84891 = true := by
  dsimp only [t84891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121871_ok,t121872_ok,t121873_ok,t121874_ok]
  decide +kernel
def t84890 : CertTree := (.conflictDup 0 3 8 11)
theorem t84890_ok : checkTreeNode 12 85 11 [1,6,10,2,0,0,4,0,9,5,3] [] [] t84890 = true := by
  decide +kernel
def t84889 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t84889_ok : checkTreeNode 12 85 11 [1,6,0,2,0,0,4,0,9,5,3] [10] [] t84889 = true := by
  decide +kernel
def t84888 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2)] [])
theorem t84888_ok : checkTreeNode 12 85 11 [1,6,0,2,0,0,4,9,10,5,3] [] [] t84888 = true := by
  decide +kernel
def t84887 : CertTree := (.branch false t121867 [(2,t121868),(4,t121869),(8,t121870)])
theorem t84887_ok : checkTreeNode 12 85 11 [1,6,0,2,0,10,4,9,0,5,3] [] [] t84887 = true := by
  dsimp only [t84887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121867_ok,t121868_ok,t121869_ok,t121870_ok]
  decide +kernel
def t84886 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t84886_ok : checkTreeNode 12 85 11 [1,6,0,2,10,0,4,9,0,5,3] [] [] t84886 = true := by
  decide +kernel
def t84885 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t84885_ok : checkTreeNode 12 85 11 [1,6,10,2,0,0,4,9,0,5,3] [] [] t84885 = true := by
  decide +kernel
def t84884 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t84884_ok : checkTreeNode 12 85 11 [1,6,0,2,0,0,4,9,0,5,3] [10] [] t84884 = true := by
  decide +kernel
def t84883 : CertTree := (.branch false t121863 [(2,t121864),(4,t121865),(7,t121866)])
theorem t84883_ok : checkTreeNode 12 85 11 [1,6,0,2,0,9,4,0,10,5,3] [] [] t84883 = true := by
  dsimp only [t84883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121863_ok,t121864_ok,t121865_ok,t121866_ok]
  decide +kernel
def t84882 : CertTree := (.branch false t121859 [(2,t121860),(4,t121861),(8,t121862)])
theorem t84882_ok : checkTreeNode 12 85 11 [1,6,0,2,0,9,4,10,0,5,3] [] [] t84882 = true := by
  dsimp only [t84882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121859_ok,t121860_ok,t121861_ok,t121862_ok]
  decide +kernel
def t84881 : CertTree := (.branch false t121855 [(2,t121856),(7,t121857),(8,t121858)])
theorem t84881_ok : checkTreeNode 12 85 11 [1,6,0,2,10,9,4,0,0,5,3] [] [] t84881 = true := by
  dsimp only [t84881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121855_ok,t121856_ok,t121857_ok,t121858_ok]
  decide +kernel
def t84880 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t84880_ok : checkTreeNode 12 85 11 [1,6,10,2,0,9,4,0,0,5,3] [] [] t84880 = true := by
  decide +kernel
def t84879 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84879_ok : checkTreeNode 12 85 11 [1,6,0,2,0,9,4,0,0,5,3] [10] [] t84879 = true := by
  decide +kernel
def t84878 : CertTree := (.advance 3 5 t121854)
theorem t84878_ok : checkTreeNode 12 85 11 [1,6,0,2,9,0,4,0,10,5,3] [] [] t84878 = true := by
  dsimp only [t84878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121854_ok]
  decide +kernel
def t84877 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t84877_ok : checkTreeNode 12 85 11 [1,6,0,2,9,0,4,10,0,5,3] [] [] t84877 = true := by
  decide +kernel
def t84876 : CertTree := (.advance 3 5 t121853)
theorem t84876_ok : checkTreeNode 12 85 11 [1,6,0,2,9,10,4,0,0,5,3] [] [] t84876 = true := by
  dsimp only [t84876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121853_ok]
  decide +kernel
def t84875 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t84875_ok : checkTreeNode 12 85 11 [1,6,10,2,9,0,4,0,0,5,3] [] [] t84875 = true := by
  decide +kernel
def t84874 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t84874_ok : checkTreeNode 12 85 11 [1,6,0,2,9,0,4,0,0,5,3] [10] [] t84874 = true := by
  decide +kernel
def t84873 : CertTree := (.conflictDup 6 8 8 11)
theorem t84873_ok : checkTreeNode 12 85 11 [1,7,0,2,0,0,4,10,5,6,3] [] [] t84873 = true := by
  decide +kernel
def t84872 : CertTree := (.conflictDup 5 7 8 11)
theorem t84872_ok : checkTreeNode 12 85 11 [1,7,0,2,0,10,4,0,5,6,3] [] [] t84872 = true := by
  decide +kernel
def t84871 : CertTree := (.advance 8 10 t121852)
theorem t84871_ok : checkTreeNode 12 85 11 [1,7,0,2,10,0,4,0,5,6,3] [] [] t84871 = true := by
  dsimp only [t84871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121852_ok]
  decide +kernel
def t84870 : CertTree := (.dual 9 [(1,p 0xb9283913c62902946),(1,p 0x44841c79a2948)] [])
theorem t84870_ok : checkTreeNode 12 85 11 [1,7,10,2,0,0,4,0,5,6,3] [] [] t84870 = true := by
  decide +kernel
def t84869 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t84869_ok : checkTreeNode 12 85 11 [1,7,0,2,0,0,4,0,5,6,3] [10] [] t84869 = true := by
  decide +kernel
def t84868 : CertTree := (.branch false t121848 [(2,t121849),(5,t121850),(7,t121851)])
theorem t84868_ok : checkTreeNode 12 85 11 [1,6,0,2,8,0,4,0,5,9,3] [] [] t84868 = true := by
  dsimp only [t84868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121848_ok,t121849_ok,t121850_ok,t121851_ok]
  decide +kernel
def t48903 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t48903_ok : checkTreeNode 12 85 10 [1,0,0,2,0,6,4,9,7,5,3] [] [] t48903 = true := by
  decide +kernel
def t48902 : CertTree := (.conflictDup 4 6 8 11)
theorem t48902_ok : checkTreeNode 12 85 10 [1,0,0,2,9,6,4,0,7,5,3] [] [] t48902 = true := by
  decide +kernel
def t48901 : CertTree := (.dual 8 [(1,p 0x2e520e21061e394818a3122082),(1,p 0xa1082)] [])
theorem t48901_ok : checkTreeNode 12 85 10 [1,0,9,2,0,6,4,0,7,5,3] [] [] t48901 = true := by
  decide +kernel
def t48900 : CertTree := (.conflictDup 0 2 5 7)
theorem t48900_ok : checkTreeNode 12 85 10 [1,9,0,2,0,6,4,0,7,5,3] [] [] t48900 = true := by
  decide +kernel
def t48899 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t48899_ok : checkTreeNode 12 85 10 [1,0,0,2,0,6,4,0,7,5,3] [9] [] t48899 = true := by
  decide +kernel
def t48898 : CertTree := (.branch false t84889 [(2,t84890),(4,t84891),(5,t84892),(7,t84893)])
theorem t48898_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,4,0,9,5,3] [] [] t48898 = true := by
  dsimp only [t48898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84889_ok,t84890_ok,t84891_ok,t84892_ok,t84893_ok]
  decide +kernel
def t48897 : CertTree := (.branch false t84884 [(2,t84885),(4,t84886),(5,t84887),(8,t84888)])
theorem t48897_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,4,9,0,5,3] [] [] t48897 = true := by
  dsimp only [t48897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84884_ok,t84885_ok,t84886_ok,t84887_ok,t84888_ok]
  decide +kernel
def t48896 : CertTree := (.branch false t84879 [(2,t84880),(4,t84881),(7,t84882),(8,t84883)])
theorem t48896_ok : checkTreeNode 12 85 10 [1,6,0,2,0,9,4,0,0,5,3] [] [] t48896 = true := by
  dsimp only [t48896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84879_ok,t84880_ok,t84881_ok,t84882_ok,t84883_ok]
  decide +kernel
def t48895 : CertTree := (.branch false t84874 [(2,t84875),(5,t84876),(7,t84877),(8,t84878)])
theorem t48895_ok : checkTreeNode 12 85 10 [1,6,0,2,9,0,4,0,0,5,3] [] [] t48895 = true := by
  dsimp only [t48895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84874_ok,t84875_ok,t84876_ok,t84877_ok,t84878_ok]
  decide +kernel
def t48894 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t48894_ok : checkTreeNode 12 85 10 [1,6,9,2,0,0,4,0,0,5,3] [] [] t48894 = true := by
  decide +kernel
def t48893 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48893_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,4,0,0,5,3] [9] [] t48893 = true := by
  decide +kernel
def t48892 : CertTree := (.branch false t84869 [(2,t84870),(4,t84871),(5,t84872),(7,t84873)])
theorem t48892_ok : checkTreeNode 12 85 10 [1,7,0,2,0,0,4,0,5,6,3] [] [] t48892 = true := by
  dsimp only [t48892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84869_ok,t84870_ok,t84871_ok,t84872_ok,t84873_ok]
  decide +kernel
def t48891 : CertTree := (.conflictDup 6 8 8 10)
theorem t48891_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,4,9,5,8,3] [] [] t48891 = true := by
  decide +kernel
def t48890 : CertTree := (.conflictDup 5 7 8 10)
theorem t48890_ok : checkTreeNode 12 85 10 [1,6,0,2,0,9,4,0,5,8,3] [] [] t48890 = true := by
  decide +kernel
def t48889 : CertTree := (.conflictDup 3 5 9 11)
theorem t48889_ok : checkTreeNode 12 85 10 [1,6,0,2,9,0,4,0,5,8,3] [] [] t48889 = true := by
  decide +kernel
def t48888 : CertTree := (.conflictDup 2 4 9 11)
theorem t48888_ok : checkTreeNode 12 85 10 [1,6,9,2,0,0,4,0,5,8,3] [] [] t48888 = true := by
  decide +kernel
def t48887 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48887_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,4,0,5,8,3] [9] [] t48887 = true := by
  decide +kernel
def t48886 : CertTree := (.conflictDup 5 7 9 11)
theorem t48886_ok : checkTreeNode 12 85 10 [1,6,0,2,0,8,4,0,5,9,3] [] [] t48886 = true := by
  decide +kernel
def t48885 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48885_ok : checkTreeNode 12 85 10 [1,6,0,2,0,8,4,9,5,0,3] [] [] t48885 = true := by
  decide +kernel
def t48884 : CertTree := (.dual 10005 [(667,p 0xb96a4972d071483094144a083c718838c2),(4000,p 0x5294)] [])
theorem t48884_ok : checkTreeNode 12 85 10 [1,6,0,2,9,8,4,0,5,0,3] [] [] t48884 = true := by
  decide +kernel
def t48883 : CertTree := (.dual 5000 [(111,p 0xb96a495250712830f1ca40a51852882942),(667,p 0x172d49264a0e21061e2948),(444,p 0xb96a49121071a2948)] [])
theorem t48883_ok : checkTreeNode 12 85 10 [1,6,9,2,0,8,4,0,5,0,3] [] [] t48883 = true := by
  decide +kernel
def t48882 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48882_ok : checkTreeNode 12 85 10 [1,6,0,2,0,8,4,0,5,0,3] [9] [] t48882 = true := by
  decide +kernel
def t48881 : CertTree := (.advance 3 5 t84868)
theorem t48881_ok : checkTreeNode 12 85 10 [1,6,0,2,8,0,4,0,5,9,3] [] [] t48881 = true := by
  dsimp only [t48881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84868_ok]
  decide +kernel
def t48880 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t48880_ok : checkTreeNode 12 85 10 [1,6,0,2,8,0,4,9,5,0,3] [] [] t48880 = true := by
  decide +kernel
def t48879 : CertTree := (.dual 4999 [(238,p 0xb96a4972d07128309414420834618830c2),(238,p 0x2e5a925c941c4a0c2c518828c2),(1667,p 0x5294)] [])
theorem t48879_ok : checkTreeNode 12 85 10 [1,6,0,2,8,9,4,0,5,0,3] [] [] t48879 = true := by
  decide +kernel
def t48878 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t48878_ok : checkTreeNode 12 85 10 [1,6,9,2,8,0,4,0,5,0,3] [] [] t48878 = true := by
  decide +kernel
def t48877 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t48877_ok : checkTreeNode 12 85 10 [1,6,0,2,8,0,4,0,5,0,3] [9] [] t48877 = true := by
  decide +kernel
def t25138 : CertTree := (.branch false t48899 [(1,t48900),(2,t48901),(4,t48902),(7,t48903)])
theorem t25138_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,4,0,7,5,3] [] [] t25138 = true := by
  dsimp only [t25138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48899_ok,t48900_ok,t48901_ok,t48902_ok,t48903_ok]
  decide +kernel
def t25137 : CertTree := (.branch false t48893 [(2,t48894),(4,t48895),(5,t48896),(7,t48897),(8,t48898)])
theorem t25137_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,4,0,0,5,3] [] [] t25137 = true := by
  dsimp only [t25137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48893_ok,t48894_ok,t48895_ok,t48896_ok,t48897_ok,t48898_ok]
  decide +kernel
def t25136 : CertTree := (.advance 9 11 t48892)
theorem t25136_ok : checkTreeNode 12 85 9 [1,7,0,2,0,0,4,0,5,6,3] [] [] t25136 = true := by
  dsimp only [t25136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48892_ok]
  decide +kernel
def t25135 : CertTree := (.branch false t48887 [(2,t48888),(4,t48889),(5,t48890),(7,t48891)])
theorem t25135_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,4,0,5,8,3] [] [] t25135 = true := by
  dsimp only [t25135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48887_ok,t48888_ok,t48889_ok,t48890_ok,t48891_ok]
  decide +kernel
def t25134 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t25134_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,4,8,5,0,3] [] [] t25134 = true := by
  decide +kernel
def t25133 : CertTree := (.branch false t48882 [(2,t48883),(4,t48884),(7,t48885),(9,t48886)])
theorem t25133_ok : checkTreeNode 12 85 9 [1,6,0,2,0,8,4,0,5,0,3] [] [] t25133 = true := by
  dsimp only [t25133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48882_ok,t48883_ok,t48884_ok,t48885_ok,t48886_ok]
  decide +kernel
def t25132 : CertTree := (.branch false t48877 [(2,t48878),(5,t48879),(7,t48880),(9,t48881)])
theorem t25132_ok : checkTreeNode 12 85 9 [1,6,0,2,8,0,4,0,5,0,3] [] [] t25132 = true := by
  dsimp only [t25132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48877_ok,t48878_ok,t48879_ok,t48880_ok,t48881_ok]
  decide +kernel
def t25131 : CertTree := (.dual 10001 [(263,p 0x172d492e5a0e4d11ca40c51852882942),(790,p 0x5cb524b9283913c62902946),(789,p 0x2e5a9244841c79a2948)] [])
theorem t25131_ok : checkTreeNode 12 85 9 [1,6,8,2,0,0,4,0,5,0,3] [] [] t25131 = true := by
  decide +kernel
def t25130 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t25130_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,4,0,5,0,3] [8] [] t25130 = true := by
  decide +kernel
def t12259 : CertTree := (.conflictDup 6 8 8 10)
theorem t12259_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,4,7,6,5,3] [] [] t12259 = true := by
  decide +kernel
def t12258 : CertTree := (.conflictDup 5 7 8 10)
theorem t12258_ok : checkTreeNode 12 85 8 [1,0,0,2,0,7,4,0,6,5,3] [] [] t12258 = true := by
  decide +kernel
def t12257 : CertTree := (.dual 20 [(1,p 0x5cb41c99062873106962882),(1,p 0x5cb41c88e62873106962882),(2,p 0x18c60a1082)] [])
theorem t12257_ok : checkTreeNode 12 85 8 [1,0,0,2,7,0,4,0,6,5,3] [] [] t12257 = true := by
  decide +kernel
def t12256 : CertTree := (.dual 10000 [(667,p 0x5cb41c99e39481ca3162882),(266,p 0x5ca41c89e394814a3122082),(400,p 0x26420e3cb14a4122082),(334,p 0x1cc60a1082)] [])
theorem t12256_ok : checkTreeNode 12 85 8 [1,0,7,2,0,0,4,0,6,5,3] [] [] t12256 = true := by
  decide +kernel
def t12255 : CertTree := (.conflictDup 0 2 9 11)
theorem t12255_ok : checkTreeNode 12 85 8 [1,7,0,2,0,0,4,0,6,5,3] [] [] t12255 = true := by
  decide +kernel
def t12254 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t12254_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,4,0,6,5,3] [7] [] t12254 = true := by
  decide +kernel
def t12253 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t12253_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,4,6,7,5,3] [] [] t12253 = true := by
  decide +kernel
def t12252 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(1667,p 0x38a1082)] [])
theorem t12252_ok : checkTreeNode 12 85 8 [1,0,0,2,0,7,4,6,0,5,3] [] [] t12252 = true := by
  decide +kernel
def t12251 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t12251_ok : checkTreeNode 12 85 8 [1,0,0,2,7,0,4,6,0,5,3] [] [] t12251 = true := by
  decide +kernel
def t12250 : CertTree := (.dual 10000 [(769,p 0xb96940b49c9a2394818a3162882),(385,p 0xb94940949c89a294814a3122082),(384,p 0x1cc60e1882)] [])
theorem t12250_ok : checkTreeNode 12 85 8 [1,0,7,2,0,0,4,6,0,5,3] [] [] t12250 = true := by
  decide +kernel
def t12249 : CertTree := (.conflictDup 0 2 9 11)
theorem t12249_ok : checkTreeNode 12 85 8 [1,7,0,2,0,0,4,6,0,5,3] [] [] t12249 = true := by
  decide +kernel
def t12248 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t12248_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,4,6,0,5,3] [7] [] t12248 = true := by
  decide +kernel
def t12247 : CertTree := (.advance 9 11 t25138)
theorem t12247_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,4,0,7,5,3] [] [] t12247 = true := by
  dsimp only [t12247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25138_ok]
  decide +kernel
def t12246 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(1667,p 0x38a1082)] [])
theorem t12246_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,4,7,0,5,3] [] [] t12246 = true := by
  decide +kernel
def t12245 : CertTree := (.dual 9998 [(294,p 0xbae5a0e290614828841079a3082),(294,p 0x5d7290712830941469a3082),(294,p 0x174c841c38e1882),(294,p 0x5c942038e1882),(883,p 0x4c842038a1082)] [])
theorem t12245_ok : checkTreeNode 12 85 8 [1,0,0,2,7,6,4,0,0,5,3] [] [] t12245 = true := by
  decide +kernel
def t12244 : CertTree := (.dual 10001 [(278,p 0xbae520e25061e394818a3122082),(1111,p 0xbaa4a0e21061e394814a3122082),(833,p 0x1321080a1082)] [])
theorem t12244_ok : checkTreeNode 12 85 8 [1,0,7,2,0,6,4,0,0,5,3] [] [] t12244 = true := by
  decide +kernel
def t12243 : CertTree := (.conflictDup 0 2 9 11)
theorem t12243_ok : checkTreeNode 12 85 8 [1,7,0,2,0,6,4,0,0,5,3] [] [] t12243 = true := by
  decide +kernel
def t12242 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t12242_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,4,0,0,5,3] [7] [] t12242 = true := by
  decide +kernel
def t12241 : CertTree := (.advance 9 11 t25137)
theorem t12241_ok : checkTreeNode 12 85 8 [1,6,0,2,0,0,4,0,0,5,3] [] [] t12241 = true := by
  dsimp only [t12241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25137_ok]
  decide +kernel
def t12240 : CertTree := (.conflictDup 6 8 8 10)
theorem t12240_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,4,7,5,6,3] [] [] t12240 = true := by
  decide +kernel
def t12239 : CertTree := (.conflictDup 5 7 8 10)
theorem t12239_ok : checkTreeNode 12 85 8 [1,0,0,2,0,7,4,0,5,6,3] [] [] t12239 = true := by
  decide +kernel
def t12238 : CertTree := (.conflictDup 3 5 9 11)
theorem t12238_ok : checkTreeNode 12 85 8 [1,0,0,2,7,0,4,0,5,6,3] [] [] t12238 = true := by
  decide +kernel
def t12237 : CertTree := (.conflictDup 2 4 9 11)
theorem t12237_ok : checkTreeNode 12 85 8 [1,0,7,2,0,0,4,0,5,6,3] [] [] t12237 = true := by
  decide +kernel
def t12236 : CertTree := (.advance 0 2 t25136)
theorem t12236_ok : checkTreeNode 12 85 8 [1,7,0,2,0,0,4,0,5,6,3] [] [] t12236 = true := by
  dsimp only [t12236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25136_ok]
  decide +kernel
def t12235 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t12235_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,4,0,5,6,3] [7] [] t12235 = true := by
  decide +kernel
def t12234 : CertTree := (.conflictDup 5 7 9 11)
theorem t12234_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,4,0,5,7,3] [] [] t12234 = true := by
  decide +kernel
def t12233 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t12233_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,4,7,5,0,3] [] [] t12233 = true := by
  decide +kernel
def t12232 : CertTree := (.dual 9998 [(294,p 0x172d492e5a0e290614828841079a3082),(294,p 0xb96a497290712830941469a3082),(294,p 0x2e5a924c841c38e1882),(294,p 0xb96a48942038e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t12232_ok : checkTreeNode 12 85 8 [1,0,0,2,7,6,4,0,5,0,3] [] [] t12232 = true := by
  decide +kernel
def t12231 : CertTree := (.dual 10002 [(882,p 0x172d492e4a0e25061e394818a3122082),(294,p 0x172d492e4a0e21061e314814a3122082),(295,p 0x5cb524990838d18a4122082),(588,p 0x1729490a1082)] [])
theorem t12231_ok : checkTreeNode 12 85 8 [1,0,7,2,0,6,4,0,5,0,3] [] [] t12231 = true := by
  decide +kernel
def t12230 : CertTree := (.dual 10003 [(1429,p 0x172d492a4a0e25061e39482c418820c2),(2857,p 0x5294)] [])
theorem t12230_ok : checkTreeNode 12 85 8 [1,7,0,2,0,6,4,0,5,0,3] [] [] t12230 = true := by
  decide +kernel
def t12229 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t12229_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,4,0,5,0,3] [7] [] t12229 = true := by
  decide +kernel
def t12228 : CertTree := (.branch false t25130 [(2,t25131),(4,t25132),(5,t25133),(7,t25134),(9,t25135)])
theorem t12228_ok : checkTreeNode 12 85 8 [1,6,0,2,0,0,4,0,5,0,3] [] [] t12228 = true := by
  dsimp only [t12228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25130_ok,t25131_ok,t25132_ok,t25133_ok,t25134_ok,t25135_ok]
  decide +kernel
def t5159 : CertTree := (.branch false t12254 [(1,t12255),(2,t12256),(4,t12257),(5,t12258),(7,t12259)])
theorem t5159_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,4,0,6,5,3] [] [] t5159 = true := by
  dsimp only [t5159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12254_ok,t12255_ok,t12256_ok,t12257_ok,t12258_ok,t12259_ok]
  decide +kernel
def t5158 : CertTree := (.branch false t12248 [(1,t12249),(2,t12250),(4,t12251),(5,t12252),(8,t12253)])
theorem t5158_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,4,6,0,5,3] [] [] t5158 = true := by
  dsimp only [t5158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12248_ok,t12249_ok,t12250_ok,t12251_ok,t12252_ok,t12253_ok]
  decide +kernel
def t5157 : CertTree := (.branch false t12242 [(1,t12243),(2,t12244),(4,t12245),(7,t12246),(8,t12247)])
theorem t5157_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,4,0,0,5,3] [] [] t5157 = true := by
  dsimp only [t5157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12242_ok,t12243_ok,t12244_ok,t12245_ok,t12246_ok,t12247_ok]
  decide +kernel
def t5156 : CertTree := (.conflictDup 3 5 9 11)
theorem t5156_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,4,0,0,5,3] [] [] t5156 = true := by
  decide +kernel
def t5155 : CertTree := (.conflictDup 2 4 9 11)
theorem t5155_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,4,0,0,5,3] [] [] t5155 = true := by
  decide +kernel
def t5154 : CertTree := (.advance 0 2 t12241)
theorem t5154_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,4,0,0,5,3] [] [] t5154 = true := by
  dsimp only [t5154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12241_ok]
  decide +kernel
def t5153 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t5153_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,4,0,0,5,3] [6] [] t5153 = true := by
  decide +kernel
def t5152 : CertTree := (.branch false t12235 [(1,t12236),(2,t12237),(4,t12238),(5,t12239),(7,t12240)])
theorem t5152_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,4,0,5,6,3] [] [] t5152 = true := by
  dsimp only [t5152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12235_ok,t12236_ok,t12237_ok,t12238_ok,t12239_ok,t12240_ok]
  decide +kernel
def t5151 : CertTree := (.dual 10003 [(357,p 0x2e5a922d4816a3934462905922082),(1072,p 0x172d4916a4113c62905922082),(357,p 0x14a50d18a50a1082),(357,p 0x529414a50a1082)] [])
theorem t5151_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,4,6,5,0,3] [] [] t5151 = true := by
  decide +kernel
def t5150 : CertTree := (.branch false t12229 [(1,t12230),(2,t12231),(4,t12232),(7,t12233),(9,t12234)])
theorem t5150_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,4,0,5,0,3] [] [] t5150 = true := by
  dsimp only [t5150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12229_ok,t12230_ok,t12231_ok,t12232_ok,t12233_ok,t12234_ok]
  decide +kernel
def t5149 : CertTree := (.dual 10001 [(631,p 0x2e5a925cb41c99062873106962882),(270,p 0x2e5a925ca41c88e62873105962882),(180,p 0x2e5a9254941c78e62873105922082),(721,p 0x2e529218c60a1082)] [])
theorem t5149_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,4,0,5,0,3] [] [] t5149 = true := by
  decide +kernel
def t5148 : CertTree := (.dual 10002 [(417,p 0x2e5a925cb41c99e39481ca3162882),(833,p 0x2e5a925c941c89e314814a3122082),(417,p 0xb96a48f14a50e1882)] [])
theorem t5148_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,4,0,5,0,3] [] [] t5148 = true := by
  decide +kernel
def t5147 : CertTree := (.advance 0 2 t12228)
theorem t5147_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,4,0,5,0,3] [] [] t5147 = true := by
  dsimp only [t5147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12228_ok]
  decide +kernel
def t5146 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t5146_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,4,0,5,0,3] [6] [] t5146 = true := by
  decide +kernel
def t1825 : CertTree := (.dual 48 [(2,p 0xbae5a505d34472906962882),(1,p 0xbae5a504d13c62905922082),(2,p 0xbae5a504513c62904922082),(3,p 0x2e5a5244f34529038e1882),(1,p 0x5a943cd14a50a1082)] [])
theorem t1825_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,4,0,0,3] [5] [] t1825 = true := by
  decide +kernel
def t1824 : CertTree := (.branch false t5153 [(1,t5154),(2,t5155),(4,t5156),(5,t5157),(7,t5158),(8,t5159)])
theorem t1824_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,4,0,0,5,3] [] [] t1824 = true := by
  dsimp only [t1824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5153_ok,t5154_ok,t5155_ok,t5156_ok,t5157_ok,t5158_ok,t5159_ok]
  decide +kernel
def t1823 : CertTree := (.branch false t5146 [(1,t5147),(2,t5148),(4,t5149),(5,t5150),(7,t5151),(9,t5152)])
theorem t1823_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,4,0,5,0,3] [] [] t1823 = true := by
  dsimp only [t1823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5146_ok,t5147_ok,t5148_ok,t5149_ok,t5150_ok,t5151_ok,t5152_ok]
  decide +kernel
end Pure12L85
