import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211205 : CertTree := (.conflictDup 1 4 7 11)
theorem t211205_ok : checkTreeNode 12 85 19 [3,1,18,8,5,7,14,10,6,9,2] [] [] t211205 = true := by
  decide +kernel
def t211204 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211204_ok : checkTreeNode 12 85 19 [3,1,0,8,5,7,14,10,6,9,2] [18] [] t211204 = true := by
  decide +kernel
def t211102 : CertTree := (.branch false t211204 [(2,t211205)])
theorem t211102_ok : checkTreeNode 12 85 18 [3,1,0,8,5,7,14,10,6,9,2] [] [] t211102 = true := by
  dsimp only [t211102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211204_ok,t211205_ok]
  decide +kernel
def t210833 : CertTree := (.advance 8 11 t211102)
theorem t210833_ok : checkTreeNode 12 85 17 [3,1,0,8,5,7,14,10,6,9,2] [] [] t210833 = true := by
  dsimp only [t210833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211102_ok]
  decide +kernel
def t210008 : CertTree := (.advance 7 9 t210833)
theorem t210008_ok : checkTreeNode 12 85 16 [3,1,0,8,5,7,14,10,6,9,2] [] [] t210008 = true := by
  dsimp only [t210008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210833_ok]
  decide +kernel
def t207273 : CertTree := (.advance 8 10 t210008)
theorem t207273_ok : checkTreeNode 12 85 15 [3,1,0,8,5,7,14,10,6,9,2] [] [] t207273 = true := by
  dsimp only [t207273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210008_ok]
  decide +kernel
def t207272 : CertTree := (.conflictDup 1 3 8 10)
theorem t207272_ok : checkTreeNode 12 85 15 [3,1,14,8,5,7,0,10,6,9,2] [] [] t207272 = true := by
  decide +kernel
def t207271 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207271_ok : checkTreeNode 12 85 15 [3,1,0,8,5,7,0,10,6,9,2] [14] [] t207271 = true := by
  decide +kernel
def t207270 : CertTree := (.conflictDup 4 7 7 11)
theorem t207270_ok : checkTreeNode 12 85 15 [3,1,0,7,5,8,14,10,6,9,2] [] [] t207270 = true := by
  decide +kernel
def t207269 : CertTree := (.conflictDup 1 3 8 10)
theorem t207269_ok : checkTreeNode 12 85 15 [3,1,14,7,5,8,0,10,6,9,2] [] [] t207269 = true := by
  decide +kernel
def t207268 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207268_ok : checkTreeNode 12 85 15 [3,1,0,7,5,8,0,10,6,9,2] [14] [] t207268 = true := by
  decide +kernel
def t207267 : CertTree := (.conflictDup 3 6 7 9)
theorem t207267_ok : checkTreeNode 12 85 15 [3,1,0,7,5,8,10,14,6,9,2] [] [] t207267 = true := by
  decide +kernel
def t207266 : CertTree := (.conflictDup 1 3 8 10)
theorem t207266_ok : checkTreeNode 12 85 15 [3,1,14,7,5,8,10,0,6,9,2] [] [] t207266 = true := by
  decide +kernel
def t207265 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207265_ok : checkTreeNode 12 85 15 [3,1,0,7,5,8,10,0,6,9,2] [14] [] t207265 = true := by
  decide +kernel
def t199676 : CertTree := (.branch false t207271 [(2,t207272),(6,t207273)])
theorem t199676_ok : checkTreeNode 12 85 14 [3,1,0,8,5,7,0,10,6,9,2] [] [] t199676 = true := by
  dsimp only [t199676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207271_ok,t207272_ok,t207273_ok]
  decide +kernel
def t199675 : CertTree := (.conflictDup 3 6 7 11)
theorem t199675_ok : checkTreeNode 12 85 14 [3,1,0,7,5,13,11,9,6,8,2] [] [] t199675 = true := by
  decide +kernel
def t199674 : CertTree := (.conflictDup 1 3 8 10)
theorem t199674_ok : checkTreeNode 12 85 14 [3,1,13,7,5,0,11,9,6,8,2] [] [] t199674 = true := by
  decide +kernel
def t199673 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199673_ok : checkTreeNode 12 85 14 [3,1,0,7,5,0,11,9,6,8,2] [13] [] t199673 = true := by
  decide +kernel
def t199672 : CertTree := (.conflictDup 4 7 7 11)
theorem t199672_ok : checkTreeNode 12 85 14 [3,1,0,7,5,13,9,11,6,8,2] [] [] t199672 = true := by
  decide +kernel
def t199671 : CertTree := (.conflictDup 1 3 8 10)
theorem t199671_ok : checkTreeNode 12 85 14 [3,1,13,7,5,0,9,11,6,8,2] [] [] t199671 = true := by
  decide +kernel
def t199670 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199670_ok : checkTreeNode 12 85 14 [3,1,0,7,5,0,9,11,6,8,2] [13] [] t199670 = true := by
  decide +kernel
def t199669 : CertTree := (.conflictDup 3 6 7 11)
theorem t199669_ok : checkTreeNode 12 85 14 [3,1,0,7,5,13,10,8,6,9,2] [] [] t199669 = true := by
  decide +kernel
def t199668 : CertTree := (.conflictDup 0 3 8 11)
theorem t199668_ok : checkTreeNode 12 85 14 [3,1,13,7,5,0,10,8,6,9,2] [] [] t199668 = true := by
  decide +kernel
def t199667 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199667_ok : checkTreeNode 12 85 14 [3,1,0,7,5,0,10,8,6,9,2] [13] [] t199667 = true := by
  decide +kernel
def t199666 : CertTree := (.conflictDup 3 6 7 10)
theorem t199666_ok : checkTreeNode 12 85 14 [3,1,0,7,5,13,8,10,6,9,2] [] [] t199666 = true := by
  decide +kernel
def t199665 : CertTree := (.conflictDup 0 3 8 11)
theorem t199665_ok : checkTreeNode 12 85 14 [3,1,13,7,5,0,8,10,6,9,2] [] [] t199665 = true := by
  decide +kernel
def t199664 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199664_ok : checkTreeNode 12 85 14 [3,1,0,7,5,0,8,10,6,9,2] [13] [] t199664 = true := by
  decide +kernel
def t199663 : CertTree := (.branch false t207268 [(2,t207269),(6,t207270)])
theorem t199663_ok : checkTreeNode 12 85 14 [3,1,0,7,5,8,0,10,6,9,2] [] [] t199663 = true := by
  dsimp only [t199663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207268_ok,t207269_ok,t207270_ok]
  decide +kernel
def t199662 : CertTree := (.branch false t207265 [(2,t207266),(7,t207267)])
theorem t199662_ok : checkTreeNode 12 85 14 [3,1,0,7,5,8,10,0,6,9,2] [] [] t199662 = true := by
  dsimp only [t199662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207265_ok,t207266_ok,t207267_ok]
  decide +kernel
def t199661 : CertTree := (.conflictDup 5 7 7 9)
theorem t199661_ok : checkTreeNode 12 85 14 [3,1,7,0,5,10,9,13,6,12,2] [] [] t199661 = true := by
  decide +kernel
def t199660 : CertTree := (.conflictDup 2 4 8 11)
theorem t199660_ok : checkTreeNode 12 85 14 [3,1,7,13,5,10,9,0,6,12,2] [] [] t199660 = true := by
  decide +kernel
def t199659 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t199659_ok : checkTreeNode 12 85 14 [3,1,7,0,5,10,9,0,6,12,2] [13] [] t199659 = true := by
  decide +kernel
def t199658 : CertTree := (.conflictDup 4 6 9 11)
theorem t199658_ok : checkTreeNode 12 85 14 [3,1,7,0,5,10,9,12,6,13,2] [] [] t199658 = true := by
  decide +kernel
def t199657 : CertTree := (.conflictDup 3 5 7 9)
theorem t199657_ok : checkTreeNode 12 85 14 [3,1,7,13,5,10,9,12,6,0,2] [] [] t199657 = true := by
  decide +kernel
def t199656 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t199656_ok : checkTreeNode 12 85 14 [3,1,7,0,5,10,9,12,6,0,2] [13] [] t199656 = true := by
  decide +kernel
def t199655 : CertTree := (.conflictDup 5 7 8 10)
theorem t199655_ok : checkTreeNode 12 85 14 [3,1,7,0,5,9,10,12,6,13,2] [] [] t199655 = true := by
  decide +kernel
def t199654 : CertTree := (.conflictDup 3 5 7 9)
theorem t199654_ok : checkTreeNode 12 85 14 [3,1,7,13,5,9,10,12,6,0,2] [] [] t199654 = true := by
  decide +kernel
def t199653 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t199653_ok : checkTreeNode 12 85 14 [3,1,7,0,5,9,10,12,6,0,2] [13] [] t199653 = true := by
  decide +kernel
def t182391 : CertTree := (.advance 3 5 t199676)
theorem t182391_ok : checkTreeNode 12 85 13 [3,1,0,8,5,7,0,10,6,9,2] [] [] t182391 = true := by
  dsimp only [t182391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199676_ok]
  decide +kernel
def t182390 : CertTree := (.branch false t199673 [(2,t199674),(5,t199675)])
theorem t182390_ok : checkTreeNode 12 85 13 [3,1,0,7,5,0,11,9,6,8,2] [] [] t182390 = true := by
  dsimp only [t182390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199673_ok,t199674_ok,t199675_ok]
  decide +kernel
def t182389 : CertTree := (.branch false t199670 [(2,t199671),(5,t199672)])
theorem t182389_ok : checkTreeNode 12 85 13 [3,1,0,7,5,0,9,11,6,8,2] [] [] t182389 = true := by
  dsimp only [t182389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199670_ok,t199671_ok,t199672_ok]
  decide +kernel
def t182388 : CertTree := (.branch false t199667 [(2,t199668),(5,t199669)])
theorem t182388_ok : checkTreeNode 12 85 13 [3,1,0,7,5,0,10,8,6,9,2] [] [] t182388 = true := by
  dsimp only [t182388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199667_ok,t199668_ok,t199669_ok]
  decide +kernel
def t182387 : CertTree := (.branch false t199664 [(2,t199665),(5,t199666)])
theorem t182387_ok : checkTreeNode 12 85 13 [3,1,0,7,5,0,8,10,6,9,2] [] [] t182387 = true := by
  dsimp only [t182387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199664_ok,t199665_ok,t199666_ok]
  decide +kernel
def t182386 : CertTree := (.advance 4 6 t199663)
theorem t182386_ok : checkTreeNode 12 85 13 [3,1,0,7,5,8,0,10,6,9,2] [] [] t182386 = true := by
  dsimp only [t182386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199663_ok]
  decide +kernel
def t182385 : CertTree := (.advance 4 6 t199662)
theorem t182385_ok : checkTreeNode 12 85 13 [3,1,0,7,5,8,10,0,6,9,2] [] [] t182385 = true := by
  dsimp only [t182385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199662_ok]
  decide +kernel
def t182384 : CertTree := (.branch false t199659 [(3,t199660),(7,t199661)])
theorem t182384_ok : checkTreeNode 12 85 13 [3,1,7,0,5,10,9,0,6,12,2] [] [] t182384 = true := by
  dsimp only [t182384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199659_ok,t199660_ok,t199661_ok]
  decide +kernel
def t182383 : CertTree := (.branch false t199656 [(3,t199657),(9,t199658)])
theorem t182383_ok : checkTreeNode 12 85 13 [3,1,7,0,5,10,9,12,6,0,2] [] [] t182383 = true := by
  dsimp only [t182383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199656_ok,t199657_ok,t199658_ok]
  decide +kernel
def t182382 : CertTree := (.conflictDup 2 4 5 7)
theorem t182382_ok : checkTreeNode 12 85 13 [3,1,7,12,5,10,9,0,6,0,2] [] [] t182382 = true := by
  decide +kernel
def t182381 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t182381_ok : checkTreeNode 12 85 13 [3,1,7,0,5,10,9,0,6,0,2] [12] [] t182381 = true := by
  decide +kernel
def t182380 : CertTree := (.conflictDup 4 6 9 11)
theorem t182380_ok : checkTreeNode 12 85 13 [3,1,7,0,5,9,10,0,6,12,2] [] [] t182380 = true := by
  decide +kernel
def t182379 : CertTree := (.branch false t199653 [(3,t199654),(9,t199655)])
theorem t182379_ok : checkTreeNode 12 85 13 [3,1,7,0,5,9,10,12,6,0,2] [] [] t182379 = true := by
  dsimp only [t182379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199653_ok,t199654_ok,t199655_ok]
  decide +kernel
def t182378 : CertTree := (.conflictDup 2 4 5 7)
theorem t182378_ok : checkTreeNode 12 85 13 [3,1,7,12,5,9,10,0,6,0,2] [] [] t182378 = true := by
  decide +kernel
def t182377 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t182377_ok : checkTreeNode 12 85 13 [3,1,7,0,5,9,10,0,6,0,2] [12] [] t182377 = true := by
  decide +kernel
def t152034 : CertTree := (.conflictDup 4 6 7 9)
theorem t152034_ok : checkTreeNode 12 85 12 [3,1,0,0,5,11,8,10,6,7,2] [] [] t152034 = true := by
  decide +kernel
def t152033 : CertTree := (.conflictDup 3 5 7 9)
theorem t152033_ok : checkTreeNode 12 85 12 [3,1,0,11,5,0,8,10,6,7,2] [] [] t152033 = true := by
  decide +kernel
def t152032 : CertTree := (.conflictDup 0 3 8 11)
theorem t152032_ok : checkTreeNode 12 85 12 [3,1,11,0,5,0,8,10,6,7,2] [] [] t152032 = true := by
  decide +kernel
def t152031 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t152031_ok : checkTreeNode 12 85 12 [3,1,0,0,5,0,8,10,6,7,2] [11] [] t152031 = true := by
  decide +kernel
def t152030 : CertTree := (.conflictDup 6 8 8 11)
theorem t152030_ok : checkTreeNode 12 85 12 [3,1,0,9,5,8,7,11,6,10,2] [] [] t152030 = true := by
  decide +kernel
def t152029 : CertTree := (.conflictDup 1 3 9 11)
theorem t152029_ok : checkTreeNode 12 85 12 [3,1,11,9,5,8,7,0,6,10,2] [] [] t152029 = true := by
  decide +kernel
def t152028 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t152028_ok : checkTreeNode 12 85 12 [3,1,0,9,5,8,7,0,6,10,2] [11] [] t152028 = true := by
  decide +kernel
def t152027 : CertTree := (.conflictDup 6 8 8 10)
theorem t152027_ok : checkTreeNode 12 85 12 [3,1,8,0,5,0,7,10,6,11,2] [] [] t152027 = true := by
  decide +kernel
def t152026 : CertTree := (.conflictDup 4 6 7 9)
theorem t152026_ok : checkTreeNode 12 85 12 [3,1,8,0,5,11,7,10,6,0,2] [] [] t152026 = true := by
  decide +kernel
def t152025 : CertTree := (.conflictDup 3 5 7 9)
theorem t152025_ok : checkTreeNode 12 85 12 [3,1,8,11,5,0,7,10,6,0,2] [] [] t152025 = true := by
  decide +kernel
def t152024 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t152024_ok : checkTreeNode 12 85 12 [3,1,8,0,5,0,7,10,6,0,2] [11] [] t152024 = true := by
  decide +kernel
def t152023 : CertTree := (.conflictDup 5 7 8 10)
theorem t152023_ok : checkTreeNode 12 85 12 [3,1,8,0,5,10,7,0,6,11,2] [] [] t152023 = true := by
  decide +kernel
def t152022 : CertTree := (.conflictDup 5 7 7 9)
theorem t152022_ok : checkTreeNode 12 85 12 [3,1,8,0,5,10,7,11,6,0,2] [] [] t152022 = true := by
  decide +kernel
def t152021 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t152021_ok : checkTreeNode 12 85 12 [3,1,8,11,5,10,7,0,6,0,2] [] [] t152021 = true := by
  decide +kernel
def t152020 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t152020_ok : checkTreeNode 12 85 12 [3,1,8,0,5,10,7,0,6,0,2] [11] [] t152020 = true := by
  decide +kernel
def t152019 : CertTree := (.conflictDup 4 7 7 10)
theorem t152019_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,11,9,6,8,2] [] [] t152019 = true := by
  decide +kernel
def t152018 : CertTree := (.conflictDup 3 5 8 11)
theorem t152018_ok : checkTreeNode 12 85 12 [3,1,0,11,5,7,0,9,6,8,2] [] [] t152018 = true := by
  decide +kernel
def t152017 : CertTree := (.conflictDup 0 3 7 9)
theorem t152017_ok : checkTreeNode 12 85 12 [3,1,11,0,5,7,0,9,6,8,2] [] [] t152017 = true := by
  decide +kernel
def t152016 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t152016_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,0,9,6,8,2] [11] [] t152016 = true := by
  decide +kernel
def t152015 : CertTree := (.conflictDup 0 3 9 11)
theorem t152015_ok : checkTreeNode 12 85 12 [3,1,9,0,5,7,0,8,6,11,2] [] [] t152015 = true := by
  decide +kernel
def t152014 : CertTree := (.dual 10000 [(1111,p 0xb96a48b52068a41852082902),(1667,p 0x5a94)] [])
theorem t152014_ok : checkTreeNode 12 85 12 [3,1,9,0,5,7,11,8,6,0,2] [] [] t152014 = true := by
  decide +kernel
def t152013 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t152013_ok : checkTreeNode 12 85 12 [3,1,9,11,5,7,0,8,6,0,2] [] [] t152013 = true := by
  decide +kernel
def t152012 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t152012_ok : checkTreeNode 12 85 12 [3,1,9,0,5,7,0,8,6,0,2] [11] [] t152012 = true := by
  decide +kernel
def t152011 : CertTree := (.conflictDup 0 3 9 11)
theorem t152011_ok : checkTreeNode 12 85 12 [3,1,9,0,5,7,8,0,6,11,2] [] [] t152011 = true := by
  decide +kernel
def t152010 : CertTree := (.dual 2501 [(139,p 0x172d4916a40b51c78c41862083102),(347,p 0x5cb5242908)] [])
theorem t152010_ok : checkTreeNode 12 85 12 [3,1,9,0,5,7,8,11,6,0,2] [] [] t152010 = true := by
  decide +kernel
def t152009 : CertTree := (.conflictDup 2 4 4 7)
theorem t152009_ok : checkTreeNode 12 85 12 [3,1,9,11,5,7,8,0,6,0,2] [] [] t152009 = true := by
  decide +kernel
def t152008 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t152008_ok : checkTreeNode 12 85 12 [3,1,9,0,5,7,8,0,6,0,2] [11] [] t152008 = true := by
  decide +kernel
def t152007 : CertTree := (.advance 4 6 t182391)
theorem t152007_ok : checkTreeNode 12 85 12 [3,1,0,8,5,7,0,10,6,9,2] [] [] t152007 = true := by
  dsimp only [t152007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182391_ok]
  decide +kernel
def t152006 : CertTree := (.advance 3 5 t182390)
theorem t152006_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,11,9,6,8,2] [] [] t152006 = true := by
  dsimp only [t152006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182390_ok]
  decide +kernel
def t152005 : CertTree := (.conflictDup 4 6 8 11)
theorem t152005_ok : checkTreeNode 12 85 12 [3,1,0,7,5,11,0,9,6,8,2] [] [] t152005 = true := by
  decide +kernel
def t152004 : CertTree := (.conflictDup 2 5 7 10)
theorem t152004_ok : checkTreeNode 12 85 12 [3,1,11,7,5,0,0,9,6,8,2] [] [] t152004 = true := by
  decide +kernel
def t152003 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t152003_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,0,9,6,8,2] [11] [] t152003 = true := by
  decide +kernel
def t152002 : CertTree := (.advance 3 5 t182389)
theorem t152002_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,9,11,6,8,2] [] [] t152002 = true := by
  dsimp only [t152002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182389_ok]
  decide +kernel
def t152001 : CertTree := (.conflictDup 4 6 8 11)
theorem t152001_ok : checkTreeNode 12 85 12 [3,1,0,7,5,11,9,0,6,8,2] [] [] t152001 = true := by
  decide +kernel
def t152000 : CertTree := (.conflictDup 1 3 3 5)
theorem t152000_ok : checkTreeNode 12 85 12 [3,1,11,7,5,0,9,0,6,8,2] [] [] t152000 = true := by
  decide +kernel
def t151999 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t151999_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,9,0,6,8,2] [11] [] t151999 = true := by
  decide +kernel
def t151998 : CertTree := (.advance 3 5 t182388)
theorem t151998_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,10,8,6,9,2] [] [] t151998 = true := by
  dsimp only [t151998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182388_ok]
  decide +kernel
def t151997 : CertTree := (.advance 3 5 t182387)
theorem t151997_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,8,10,6,9,2] [] [] t151997 = true := by
  dsimp only [t151997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182387_ok]
  decide +kernel
def t151996 : CertTree := (.advance 3 5 t182386)
theorem t151996_ok : checkTreeNode 12 85 12 [3,1,0,7,5,8,0,10,6,9,2] [] [] t151996 = true := by
  dsimp only [t151996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182386_ok]
  decide +kernel
def t151995 : CertTree := (.advance 3 5 t182385)
theorem t151995_ok : checkTreeNode 12 85 12 [3,1,0,7,5,8,10,0,6,9,2] [] [] t151995 = true := by
  dsimp only [t151995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182385_ok]
  decide +kernel
def t151994 : CertTree := (.branch false t182381 [(3,t182382),(7,t182383),(9,t182384)])
theorem t151994_ok : checkTreeNode 12 85 12 [3,1,7,0,5,10,9,0,6,0,2] [] [] t151994 = true := by
  dsimp only [t151994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182381_ok,t182382_ok,t182383_ok,t182384_ok]
  decide +kernel
def t151993 : CertTree := (.branch false t182377 [(3,t182378),(7,t182379),(9,t182380)])
theorem t151993_ok : checkTreeNode 12 85 12 [3,1,7,0,5,9,10,0,6,0,2] [] [] t151993 = true := by
  dsimp only [t151993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182377_ok,t182378_ok,t182379_ok,t182380_ok]
  decide +kernel
def t112374 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t112374_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,10,8,6,7,2] [] [] t112374 = true := by
  decide +kernel
def t112373 : CertTree := (.conflictDup 4 6 8 11)
theorem t112373_ok : checkTreeNode 12 85 11 [3,1,0,0,5,10,0,8,6,7,2] [] [] t112373 = true := by
  decide +kernel
def t112372 : CertTree := (.conflictDup 3 5 8 11)
theorem t112372_ok : checkTreeNode 12 85 11 [3,1,0,10,5,0,0,8,6,7,2] [] [] t112372 = true := by
  decide +kernel
def t112371 : CertTree := (.conflictDup 0 3 7 9)
theorem t112371_ok : checkTreeNode 12 85 11 [3,1,10,0,5,0,0,8,6,7,2] [] [] t112371 = true := by
  decide +kernel
def t112370 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t112370_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,0,8,6,7,2] [10] [] t112370 = true := by
  decide +kernel
def t112369 : CertTree := (.branch false t152031 [(2,t152032),(3,t152033),(5,t152034)])
theorem t112369_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,8,10,6,7,2] [] [] t112369 = true := by
  dsimp only [t112369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152031_ok,t152032_ok,t152033_ok,t152034_ok]
  decide +kernel
def t112368 : CertTree := (.conflictDup 4 6 8 11)
theorem t112368_ok : checkTreeNode 12 85 11 [3,1,0,0,5,10,8,0,6,7,2] [] [] t112368 = true := by
  decide +kernel
def t112367 : CertTree := (.conflictDup 3 5 8 11)
theorem t112367_ok : checkTreeNode 12 85 11 [3,1,0,10,5,0,8,0,6,7,2] [] [] t112367 = true := by
  decide +kernel
def t112366 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t112366_ok : checkTreeNode 12 85 11 [3,1,10,0,5,0,8,0,6,7,2] [] [] t112366 = true := by
  decide +kernel
def t112365 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t112365_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,8,0,6,7,2] [10] [] t112365 = true := by
  decide +kernel
def t112364 : CertTree := (.conflictDup 0 3 9 11)
theorem t112364_ok : checkTreeNode 12 85 11 [3,1,8,0,5,0,0,7,6,10,2] [] [] t112364 = true := by
  decide +kernel
def t112363 : CertTree := (.dual 10000 [(1111,p 0xb96a48b5205a8e4c831468a41852082902),(556,p 0xb528318c)] [])
theorem t112363_ok : checkTreeNode 12 85 11 [3,1,8,0,5,0,10,7,6,0,2] [] [] t112363 = true := by
  decide +kernel
def t112362 : CertTree := (.dual 9998 [(833,p 0xb96a48b520992730839468a41852082902),(2500,p 0x16a50739c2108)] [])
theorem t112362_ok : checkTreeNode 12 85 11 [3,1,8,0,5,10,0,7,6,0,2] [] [] t112362 = true := by
  decide +kernel
def t112361 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t112361_ok : checkTreeNode 12 85 11 [3,1,8,10,5,0,0,7,6,0,2] [] [] t112361 = true := by
  decide +kernel
def t112360 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t112360_ok : checkTreeNode 12 85 11 [3,1,8,0,5,0,0,7,6,0,2] [10] [] t112360 = true := by
  decide +kernel
def t112359 : CertTree := (.branch false t152028 [(2,t152029),(7,t152030)])
theorem t112359_ok : checkTreeNode 12 85 11 [3,1,0,9,5,8,7,0,6,10,2] [] [] t112359 = true := by
  dsimp only [t112359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152028_ok,t152029_ok,t152030_ok]
  decide +kernel
def t112358 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t112358_ok : checkTreeNode 12 85 11 [3,1,0,9,5,8,7,10,6,0,2] [] [] t112358 = true := by
  decide +kernel
def t112357 : CertTree := (.conflictDup 1 4 4 7)
theorem t112357_ok : checkTreeNode 12 85 11 [3,1,10,9,5,8,7,0,6,0,2] [] [] t112357 = true := by
  decide +kernel
def t112356 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112356_ok : checkTreeNode 12 85 11 [3,1,0,9,5,8,7,0,6,0,2] [10] [] t112356 = true := by
  decide +kernel
def t112355 : CertTree := (.conflictDup 6 8 8 11)
theorem t112355_ok : checkTreeNode 12 85 11 [3,1,0,8,5,0,7,10,6,9,2] [] [] t112355 = true := by
  decide +kernel
def t112354 : CertTree := (.conflictDup 5 7 8 11)
theorem t112354_ok : checkTreeNode 12 85 11 [3,1,0,8,5,10,7,0,6,9,2] [] [] t112354 = true := by
  decide +kernel
def t112353 : CertTree := (.conflictDup 1 3 9 11)
theorem t112353_ok : checkTreeNode 12 85 11 [3,1,10,8,5,0,7,0,6,9,2] [] [] t112353 = true := by
  decide +kernel
def t112352 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t112352_ok : checkTreeNode 12 85 11 [3,1,0,8,5,0,7,0,6,9,2] [10] [] t112352 = true := by
  decide +kernel
def t112351 : CertTree := (.conflictDup 5 7 8 10)
theorem t112351_ok : checkTreeNode 12 85 11 [3,1,0,8,5,9,7,0,6,10,2] [] [] t112351 = true := by
  decide +kernel
def t112350 : CertTree := (.conflictDup 5 7 7 9)
theorem t112350_ok : checkTreeNode 12 85 11 [3,1,0,8,5,9,7,10,6,0,2] [] [] t112350 = true := by
  decide +kernel
def t112349 : CertTree := (.conflictDup 0 3 4 6)
theorem t112349_ok : checkTreeNode 12 85 11 [3,1,10,8,5,9,7,0,6,0,2] [] [] t112349 = true := by
  decide +kernel
def t112348 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112348_ok : checkTreeNode 12 85 11 [3,1,0,8,5,9,7,0,6,0,2] [10] [] t112348 = true := by
  decide +kernel
def t112347 : CertTree := (.conflictDup 0 3 9 11)
theorem t112347_ok : checkTreeNode 12 85 11 [3,1,8,0,5,0,7,0,6,10,2] [] [] t112347 = true := by
  decide +kernel
def t112346 : CertTree := (.branch false t152024 [(3,t152025),(5,t152026),(9,t152027)])
theorem t112346_ok : checkTreeNode 12 85 11 [3,1,8,0,5,0,7,10,6,0,2] [] [] t112346 = true := by
  dsimp only [t112346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152024_ok,t152025_ok,t152026_ok,t152027_ok]
  decide +kernel
def t112345 : CertTree := (.branch false t152020 [(3,t152021),(7,t152022),(9,t152023)])
theorem t112345_ok : checkTreeNode 12 85 11 [3,1,8,0,5,10,7,0,6,0,2] [] [] t112345 = true := by
  dsimp only [t112345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152020_ok,t152021_ok,t152022_ok,t152023_ok]
  decide +kernel
def t112344 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t112344_ok : checkTreeNode 12 85 11 [3,1,8,10,5,0,7,0,6,0,2] [] [] t112344 = true := by
  decide +kernel
def t112343 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t112343_ok : checkTreeNode 12 85 11 [3,1,8,0,5,0,7,0,6,0,2] [10] [] t112343 = true := by
  decide +kernel
def t112342 : CertTree := (.branch false t152016 [(2,t152017),(3,t152018),(6,t152019)])
theorem t112342_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,0,9,6,8,2] [] [] t112342 = true := by
  dsimp only [t112342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152016_ok,t152017_ok,t152018_ok,t152019_ok]
  decide +kernel
def t112341 : CertTree := (.conflictDup 5 7 8 11)
theorem t112341_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,10,8,6,9,2] [] [] t112341 = true := by
  decide +kernel
def t112340 : CertTree := (.conflictDup 3 5 8 10)
theorem t112340_ok : checkTreeNode 12 85 11 [3,1,0,10,5,7,0,8,6,9,2] [] [] t112340 = true := by
  decide +kernel
def t112339 : CertTree := (.conflictDup 1 3 9 11)
theorem t112339_ok : checkTreeNode 12 85 11 [3,1,10,0,5,7,0,8,6,9,2] [] [] t112339 = true := by
  decide +kernel
def t112338 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112338_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,0,8,6,9,2] [10] [] t112338 = true := by
  decide +kernel
def t112337 : CertTree := (.branch false t152012 [(3,t152013),(6,t152014),(9,t152015)])
theorem t112337_ok : checkTreeNode 12 85 11 [3,1,9,0,5,7,0,8,6,0,2] [] [] t112337 = true := by
  dsimp only [t112337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152012_ok,t152013_ok,t152014_ok,t152015_ok]
  decide +kernel
def t112336 : CertTree := (.conflictDup 4 6 9 11)
theorem t112336_ok : checkTreeNode 12 85 11 [3,1,0,9,5,7,8,0,6,10,2] [] [] t112336 = true := by
  decide +kernel
def t112335 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t112335_ok : checkTreeNode 12 85 11 [3,1,0,9,5,7,8,10,6,0,2] [] [] t112335 = true := by
  decide +kernel
def t112334 : CertTree := (.conflictDup 1 4 4 7)
theorem t112334_ok : checkTreeNode 12 85 11 [3,1,10,9,5,7,8,0,6,0,2] [] [] t112334 = true := by
  decide +kernel
def t112333 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112333_ok : checkTreeNode 12 85 11 [3,1,0,9,5,7,8,0,6,0,2] [10] [] t112333 = true := by
  decide +kernel
def t112332 : CertTree := (.branch false t152008 [(3,t152009),(7,t152010),(9,t152011)])
theorem t112332_ok : checkTreeNode 12 85 11 [3,1,9,0,5,7,8,0,6,0,2] [] [] t112332 = true := by
  dsimp only [t112332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152008_ok,t152009_ok,t152010_ok,t152011_ok]
  decide +kernel
def t112331 : CertTree := (.advance 9 11 t152007)
theorem t112331_ok : checkTreeNode 12 85 11 [3,1,0,8,5,7,0,10,6,9,2] [] [] t112331 = true := by
  dsimp only [t112331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152007_ok]
  decide +kernel
def t112330 : CertTree := (.conflictDup 5 7 8 11)
theorem t112330_ok : checkTreeNode 12 85 11 [3,1,0,8,5,7,10,0,6,9,2] [] [] t112330 = true := by
  decide +kernel
def t112329 : CertTree := (.conflictDup 1 3 9 11)
theorem t112329_ok : checkTreeNode 12 85 11 [3,1,10,8,5,7,0,0,6,9,2] [] [] t112329 = true := by
  decide +kernel
def t112328 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t112328_ok : checkTreeNode 12 85 11 [3,1,0,8,5,7,0,0,6,9,2] [10] [] t112328 = true := by
  decide +kernel
def t112327 : CertTree := (.conflictDup 4 6 9 11)
theorem t112327_ok : checkTreeNode 12 85 11 [3,1,0,8,5,7,0,9,6,10,2] [] [] t112327 = true := by
  decide +kernel
def t112326 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t112326_ok : checkTreeNode 12 85 11 [3,1,0,8,5,7,10,9,6,0,2] [] [] t112326 = true := by
  decide +kernel
def t112325 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t112325_ok : checkTreeNode 12 85 11 [3,1,10,8,5,7,0,9,6,0,2] [] [] t112325 = true := by
  decide +kernel
def t112324 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112324_ok : checkTreeNode 12 85 11 [3,1,0,8,5,7,0,9,6,0,2] [10] [] t112324 = true := by
  decide +kernel
def t112323 : CertTree := (.conflictDup 4 6 9 11)
theorem t112323_ok : checkTreeNode 12 85 11 [3,1,0,8,5,7,9,0,6,10,2] [] [] t112323 = true := by
  decide +kernel
def t112322 : CertTree := (.conflictDup 5 7 7 9)
theorem t112322_ok : checkTreeNode 12 85 11 [3,1,0,8,5,7,9,10,6,0,2] [] [] t112322 = true := by
  decide +kernel
def t112321 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t112321_ok : checkTreeNode 12 85 11 [3,1,10,8,5,7,9,0,6,0,2] [] [] t112321 = true := by
  decide +kernel
def t112320 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112320_ok : checkTreeNode 12 85 11 [3,1,0,8,5,7,9,0,6,0,2] [10] [] t112320 = true := by
  decide +kernel
def t112319 : CertTree := (.branch false t152003 [(2,t152004),(5,t152005),(6,t152006)])
theorem t112319_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,0,9,6,8,2] [] [] t112319 = true := by
  dsimp only [t112319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152003_ok,t152004_ok,t152005_ok,t152006_ok]
  decide +kernel
def t112318 : CertTree := (.branch false t151999 [(2,t152000),(5,t152001),(7,t152002)])
theorem t112318_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,9,0,6,8,2] [] [] t112318 = true := by
  dsimp only [t112318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151999_ok,t152000_ok,t152001_ok,t152002_ok]
  decide +kernel
def t112317 : CertTree := (.advance 9 11 t151998)
theorem t112317_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,10,8,6,9,2] [] [] t112317 = true := by
  dsimp only [t112317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151998_ok]
  decide +kernel
def t112316 : CertTree := (.conflictDup 4 6 8 10)
theorem t112316_ok : checkTreeNode 12 85 11 [3,1,0,7,5,10,0,8,6,9,2] [] [] t112316 = true := by
  decide +kernel
def t112315 : CertTree := (.conflictDup 1 3 9 11)
theorem t112315_ok : checkTreeNode 12 85 11 [3,1,10,7,5,0,0,8,6,9,2] [] [] t112315 = true := by
  decide +kernel
def t112314 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t112314_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,0,8,6,9,2] [10] [] t112314 = true := by
  decide +kernel
def t112313 : CertTree := (.advance 9 11 t151997)
theorem t112313_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,8,10,6,9,2] [] [] t112313 = true := by
  dsimp only [t112313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151997_ok]
  decide +kernel
def t112312 : CertTree := (.conflictDup 4 6 8 10)
theorem t112312_ok : checkTreeNode 12 85 11 [3,1,0,7,5,10,8,0,6,9,2] [] [] t112312 = true := by
  decide +kernel
def t112311 : CertTree := (.conflictDup 1 3 9 11)
theorem t112311_ok : checkTreeNode 12 85 11 [3,1,10,7,5,0,8,0,6,9,2] [] [] t112311 = true := by
  decide +kernel
def t112310 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t112310_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,8,0,6,9,2] [10] [] t112310 = true := by
  decide +kernel
def t112309 : CertTree := (.conflictDup 3 5 9 11)
theorem t112309_ok : checkTreeNode 12 85 11 [3,1,0,7,5,9,8,0,6,10,2] [] [] t112309 = true := by
  decide +kernel
def t112308 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t112308_ok : checkTreeNode 12 85 11 [3,1,0,7,5,9,8,10,6,0,2] [] [] t112308 = true := by
  decide +kernel
def t112307 : CertTree := (.conflictDup 2 4 5 7)
theorem t112307_ok : checkTreeNode 12 85 11 [3,1,10,7,5,9,8,0,6,0,2] [] [] t112307 = true := by
  decide +kernel
def t112306 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112306_ok : checkTreeNode 12 85 11 [3,1,0,7,5,9,8,0,6,0,2] [10] [] t112306 = true := by
  decide +kernel
def t112305 : CertTree := (.advance 9 11 t151996)
theorem t112305_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,0,10,6,9,2] [] [] t112305 = true := by
  dsimp only [t112305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151996_ok]
  decide +kernel
def t112304 : CertTree := (.advance 9 11 t151995)
theorem t112304_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,10,0,6,9,2] [] [] t112304 = true := by
  dsimp only [t112304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151995_ok]
  decide +kernel
def t112303 : CertTree := (.conflictDup 1 3 9 11)
theorem t112303_ok : checkTreeNode 12 85 11 [3,1,10,7,5,8,0,0,6,9,2] [] [] t112303 = true := by
  decide +kernel
def t112302 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t112302_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,0,0,6,9,2] [10] [] t112302 = true := by
  decide +kernel
def t112301 : CertTree := (.conflictDup 3 5 9 11)
theorem t112301_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,0,9,6,10,2] [] [] t112301 = true := by
  decide +kernel
def t112300 : CertTree := (.dual 10000 [(81,p 0xb96a48b5205a8e34618830c2),(651,p 0xb96a48b5205a8e34518828c2),(81,p 0x5cb5245a9034518828c2),(163,p 0x5cb5245a902c418820c2),(81,p 0x5cb52452902c418820c2),(163,p 0x2e5a92)] [])
theorem t112300_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,10,9,6,0,2] [] [] t112300 = true := by
  decide +kernel
def t112299 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t112299_ok : checkTreeNode 12 85 11 [3,1,10,7,5,8,0,9,6,0,2] [] [] t112299 = true := by
  decide +kernel
def t112298 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112298_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,0,9,6,0,2] [10] [] t112298 = true := by
  decide +kernel
def t112297 : CertTree := (.conflictDup 3 5 9 11)
theorem t112297_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,9,0,6,10,2] [] [] t112297 = true := by
  decide +kernel
def t112296 : CertTree := (.dual 10000 [(81,p 0xb96a48b5205a8e34618830c2),(651,p 0xb96a48b5205a8e34518828c2),(81,p 0x5cb5245a9034518828c2),(163,p 0x5cb5245a902c418820c2),(81,p 0x5cb52452902c418820c2),(163,p 0x2e5a92)] [])
theorem t112296_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,9,10,6,0,2] [] [] t112296 = true := by
  decide +kernel
def t112295 : CertTree := (.conflictDup 2 4 5 7)
theorem t112295_ok : checkTreeNode 12 85 11 [3,1,10,7,5,8,9,0,6,0,2] [] [] t112295 = true := by
  decide +kernel
def t112294 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112294_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,9,0,6,0,2] [10] [] t112294 = true := by
  decide +kernel
def t112293 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t112293_ok : checkTreeNode 12 85 11 [3,1,7,0,5,0,9,0,6,10,2] [] [] t112293 = true := by
  decide +kernel
def t112292 : CertTree := (.dual 9 [(1,p 0x5cb5245a9044731468a41852082902),(3,p 0xa528318c)] [])
theorem t112292_ok : checkTreeNode 12 85 11 [3,1,7,0,5,0,9,10,6,0,2] [] [] t112292 = true := by
  decide +kernel
def t112291 : CertTree := (.advance 0 3 t151994)
theorem t112291_ok : checkTreeNode 12 85 11 [3,1,7,0,5,10,9,0,6,0,2] [] [] t112291 = true := by
  dsimp only [t112291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151994_ok]
  decide +kernel
def t112290 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t112290_ok : checkTreeNode 12 85 11 [3,1,7,10,5,0,9,0,6,0,2] [] [] t112290 = true := by
  decide +kernel
def t112289 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t112289_ok : checkTreeNode 12 85 11 [3,1,7,0,5,0,9,0,6,0,2] [10] [] t112289 = true := by
  decide +kernel
def t112288 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t112288_ok : checkTreeNode 12 85 11 [3,1,7,0,5,9,0,0,6,10,2] [] [] t112288 = true := by
  decide +kernel
def t112287 : CertTree := (.dual 9998 [(833,p 0xb96a48b520990730739468a41852082902),(2500,p 0x16a50739c2108)] [])
theorem t112287_ok : checkTreeNode 12 85 11 [3,1,7,0,5,9,0,10,6,0,2] [] [] t112287 = true := by
  decide +kernel
def t112286 : CertTree := (.advance 0 3 t151993)
theorem t112286_ok : checkTreeNode 12 85 11 [3,1,7,0,5,9,10,0,6,0,2] [] [] t112286 = true := by
  dsimp only [t112286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151993_ok]
  decide +kernel
def t112285 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t112285_ok : checkTreeNode 12 85 11 [3,1,7,10,5,9,0,0,6,0,2] [] [] t112285 = true := by
  decide +kernel
def t112284 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t112284_ok : checkTreeNode 12 85 11 [3,1,7,0,5,9,0,0,6,0,2] [10] [] t112284 = true := by
  decide +kernel
def t73811 : CertTree := (.branch false t112370 [(2,t112371),(3,t112372),(5,t112373),(6,t112374)])
theorem t73811_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,0,8,6,7,2] [] [] t73811 = true := by
  dsimp only [t73811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112370_ok,t112371_ok,t112372_ok,t112373_ok,t112374_ok]
  decide +kernel
def t73810 : CertTree := (.branch false t112365 [(2,t112366),(3,t112367),(5,t112368),(7,t112369)])
theorem t73810_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,8,0,6,7,2] [] [] t73810 = true := by
  dsimp only [t73810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112365_ok,t112366_ok,t112367_ok,t112368_ok,t112369_ok]
  decide +kernel
def t73809 : CertTree := (.conflictDup 6 8 8 11)
theorem t73809_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,9,7,6,8,2] [] [] t73809 = true := by
  decide +kernel
def t73808 : CertTree := (.conflictDup 4 6 8 10)
theorem t73808_ok : checkTreeNode 12 85 10 [3,1,0,0,5,9,0,7,6,8,2] [] [] t73808 = true := by
  decide +kernel
def t73807 : CertTree := (.conflictDup 3 5 8 10)
theorem t73807_ok : checkTreeNode 12 85 10 [3,1,0,9,5,0,0,7,6,8,2] [] [] t73807 = true := by
  decide +kernel
def t73806 : CertTree := (.conflictDup 1 3 9 11)
theorem t73806_ok : checkTreeNode 12 85 10 [3,1,9,0,5,0,0,7,6,8,2] [] [] t73806 = true := by
  decide +kernel
def t73805 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t73805_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,0,7,6,8,2] [9] [] t73805 = true := by
  decide +kernel
def t73804 : CertTree := (.branch false t112360 [(3,t112361),(5,t112362),(6,t112363),(9,t112364)])
theorem t73804_ok : checkTreeNode 12 85 10 [3,1,8,0,5,0,0,7,6,0,2] [] [] t73804 = true := by
  dsimp only [t73804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112360_ok,t112361_ok,t112362_ok,t112363_ok,t112364_ok]
  decide +kernel
def t73803 : CertTree := (.conflictDup 6 8 8 11)
theorem t73803_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,7,9,6,8,2] [] [] t73803 = true := by
  decide +kernel
def t73802 : CertTree := (.conflictDup 5 7 8 11)
theorem t73802_ok : checkTreeNode 12 85 10 [3,1,0,0,5,9,7,0,6,8,2] [] [] t73802 = true := by
  decide +kernel
def t73801 : CertTree := (.conflictDup 3 5 8 10)
theorem t73801_ok : checkTreeNode 12 85 10 [3,1,0,9,5,0,7,0,6,8,2] [] [] t73801 = true := by
  decide +kernel
def t73800 : CertTree := (.conflictDup 1 3 9 11)
theorem t73800_ok : checkTreeNode 12 85 10 [3,1,9,0,5,0,7,0,6,8,2] [] [] t73800 = true := by
  decide +kernel
def t73799 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t73799_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,7,0,6,8,2] [9] [] t73799 = true := by
  decide +kernel
def t73798 : CertTree := (.conflictDup 5 7 8 10)
theorem t73798_ok : checkTreeNode 12 85 10 [3,1,0,0,5,8,7,0,6,9,2] [] [] t73798 = true := by
  decide +kernel
def t73797 : CertTree := (.conflictDup 5 7 7 9)
theorem t73797_ok : checkTreeNode 12 85 10 [3,1,0,0,5,8,7,9,6,0,2] [] [] t73797 = true := by
  decide +kernel
def t73796 : CertTree := (.branch false t112356 [(2,t112357),(7,t112358),(9,t112359)])
theorem t73796_ok : checkTreeNode 12 85 10 [3,1,0,9,5,8,7,0,6,0,2] [] [] t73796 = true := by
  dsimp only [t73796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112356_ok,t112357_ok,t112358_ok,t112359_ok]
  decide +kernel
def t73795 : CertTree := (.conflictDup 0 3 4 6)
theorem t73795_ok : checkTreeNode 12 85 10 [3,1,9,0,5,8,7,0,6,0,2] [] [] t73795 = true := by
  decide +kernel
def t73794 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t73794_ok : checkTreeNode 12 85 10 [3,1,0,0,5,8,7,0,6,0,2] [9] [] t73794 = true := by
  decide +kernel
def t73793 : CertTree := (.branch false t112352 [(2,t112353),(5,t112354),(7,t112355)])
theorem t73793_ok : checkTreeNode 12 85 10 [3,1,0,8,5,0,7,0,6,9,2] [] [] t73793 = true := by
  dsimp only [t73793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112352_ok,t112353_ok,t112354_ok,t112355_ok]
  decide +kernel
def t73792 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t73792_ok : checkTreeNode 12 85 10 [3,1,0,8,5,0,7,9,6,0,2] [] [] t73792 = true := by
  decide +kernel
def t73791 : CertTree := (.branch false t112348 [(2,t112349),(7,t112350),(9,t112351)])
theorem t73791_ok : checkTreeNode 12 85 10 [3,1,0,8,5,9,7,0,6,0,2] [] [] t73791 = true := by
  dsimp only [t73791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112348_ok,t112349_ok,t112350_ok,t112351_ok]
  decide +kernel
def t73790 : CertTree := (.conflictDup 0 3 3 5)
theorem t73790_ok : checkTreeNode 12 85 10 [3,1,9,8,5,0,7,0,6,0,2] [] [] t73790 = true := by
  decide +kernel
def t73789 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t73789_ok : checkTreeNode 12 85 10 [3,1,0,8,5,0,7,0,6,0,2] [9] [] t73789 = true := by
  decide +kernel
def t73788 : CertTree := (.branch false t112343 [(3,t112344),(5,t112345),(7,t112346),(9,t112347)])
theorem t73788_ok : checkTreeNode 12 85 10 [3,1,8,0,5,0,7,0,6,0,2] [] [] t73788 = true := by
  dsimp only [t73788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112343_ok,t112344_ok,t112345_ok,t112346_ok,t112347_ok]
  decide +kernel
def t73787 : CertTree := (.advance 9 11 t112342)
theorem t73787_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,0,9,6,8,2] [] [] t73787 = true := by
  dsimp only [t73787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112342_ok]
  decide +kernel
def t73786 : CertTree := (.conflictDup 5 7 8 11)
theorem t73786_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,9,0,6,8,2] [] [] t73786 = true := by
  decide +kernel
def t73785 : CertTree := (.conflictDup 3 5 8 10)
theorem t73785_ok : checkTreeNode 12 85 10 [3,1,0,9,5,7,0,0,6,8,2] [] [] t73785 = true := by
  decide +kernel
def t73784 : CertTree := (.conflictDup 1 3 9 11)
theorem t73784_ok : checkTreeNode 12 85 10 [3,1,9,0,5,7,0,0,6,8,2] [] [] t73784 = true := by
  decide +kernel
def t73783 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t73783_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,0,0,6,8,2] [9] [] t73783 = true := by
  decide +kernel
def t73782 : CertTree := (.branch false t112338 [(2,t112339),(3,t112340),(6,t112341)])
theorem t73782_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,0,8,6,9,2] [] [] t73782 = true := by
  dsimp only [t73782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112338_ok,t112339_ok,t112340_ok,t112341_ok]
  decide +kernel
def t73781 : CertTree := (.dual 10000 [(417,p 0x2e5a922d4816a38f34518828c2),(416,p 0x2e5a922d4816a38f2c518820c2),(834,p 0xb96a48b1c318818c2)] [])
theorem t73781_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,9,8,6,0,2] [] [] t73781 = true := by
  decide +kernel
def t73780 : CertTree := (.conflictDup 3 5 7 9)
theorem t73780_ok : checkTreeNode 12 85 10 [3,1,0,9,5,7,0,8,6,0,2] [] [] t73780 = true := by
  decide +kernel
def t73779 : CertTree := (.advance 1 3 t112337)
theorem t73779_ok : checkTreeNode 12 85 10 [3,1,9,0,5,7,0,8,6,0,2] [] [] t73779 = true := by
  dsimp only [t73779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112337_ok]
  decide +kernel
def t73778 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t73778_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,0,8,6,0,2] [9] [] t73778 = true := by
  decide +kernel
def t73777 : CertTree := (.conflictDup 5 7 8 10)
theorem t73777_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,8,0,6,9,2] [] [] t73777 = true := by
  decide +kernel
def t73776 : CertTree := (.conflictDup 5 7 7 9)
theorem t73776_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,8,9,6,0,2] [] [] t73776 = true := by
  decide +kernel
def t73775 : CertTree := (.branch false t112333 [(2,t112334),(7,t112335),(9,t112336)])
theorem t73775_ok : checkTreeNode 12 85 10 [3,1,0,9,5,7,8,0,6,0,2] [] [] t73775 = true := by
  dsimp only [t73775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112333_ok,t112334_ok,t112335_ok,t112336_ok]
  decide +kernel
def t73774 : CertTree := (.advance 1 3 t112332)
theorem t73774_ok : checkTreeNode 12 85 10 [3,1,9,0,5,7,8,0,6,0,2] [] [] t73774 = true := by
  dsimp only [t73774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112332_ok]
  decide +kernel
def t73773 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t73773_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,8,0,6,0,2] [9] [] t73773 = true := by
  decide +kernel
def t73772 : CertTree := (.branch false t112328 [(2,t112329),(6,t112330),(7,t112331)])
theorem t73772_ok : checkTreeNode 12 85 10 [3,1,0,8,5,7,0,0,6,9,2] [] [] t73772 = true := by
  dsimp only [t73772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112328_ok,t112329_ok,t112330_ok,t112331_ok]
  decide +kernel
def t73771 : CertTree := (.branch false t112324 [(2,t112325),(6,t112326),(9,t112327)])
theorem t73771_ok : checkTreeNode 12 85 10 [3,1,0,8,5,7,0,9,6,0,2] [] [] t73771 = true := by
  dsimp only [t73771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112324_ok,t112325_ok,t112326_ok,t112327_ok]
  decide +kernel
def t73770 : CertTree := (.branch false t112320 [(2,t112321),(7,t112322),(9,t112323)])
theorem t73770_ok : checkTreeNode 12 85 10 [3,1,0,8,5,7,9,0,6,0,2] [] [] t73770 = true := by
  dsimp only [t73770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112320_ok,t112321_ok,t112322_ok,t112323_ok]
  decide +kernel
def t73769 : CertTree := (.conflictDup 0 3 3 5)
theorem t73769_ok : checkTreeNode 12 85 10 [3,1,9,8,5,7,0,0,6,0,2] [] [] t73769 = true := by
  decide +kernel
def t73768 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t73768_ok : checkTreeNode 12 85 10 [3,1,0,8,5,7,0,0,6,0,2] [9] [] t73768 = true := by
  decide +kernel
def t73767 : CertTree := (.advance 9 11 t112319)
theorem t73767_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,0,9,6,8,2] [] [] t73767 = true := by
  dsimp only [t73767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112319_ok]
  decide +kernel
def t73766 : CertTree := (.advance 9 11 t112318)
theorem t73766_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,9,0,6,8,2] [] [] t73766 = true := by
  dsimp only [t73766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112318_ok]
  decide +kernel
def t73765 : CertTree := (.conflictDup 4 6 8 10)
theorem t73765_ok : checkTreeNode 12 85 10 [3,1,0,7,5,9,0,0,6,8,2] [] [] t73765 = true := by
  decide +kernel
def t73764 : CertTree := (.conflictDup 1 3 9 11)
theorem t73764_ok : checkTreeNode 12 85 10 [3,1,9,7,5,0,0,0,6,8,2] [] [] t73764 = true := by
  decide +kernel
def t73763 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t73763_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,0,0,6,8,2] [9] [] t73763 = true := by
  decide +kernel
def t73762 : CertTree := (.branch false t112314 [(2,t112315),(5,t112316),(6,t112317)])
theorem t73762_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,0,8,6,9,2] [] [] t73762 = true := by
  dsimp only [t73762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112314_ok,t112315_ok,t112316_ok,t112317_ok]
  decide +kernel
def t73761 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t73761_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,9,8,6,0,2] [] [] t73761 = true := by
  decide +kernel
def t73760 : CertTree := (.conflictDup 4 6 7 9)
theorem t73760_ok : checkTreeNode 12 85 10 [3,1,0,7,5,9,0,8,6,0,2] [] [] t73760 = true := by
  decide +kernel
def t73759 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t73759_ok : checkTreeNode 12 85 10 [3,1,9,7,5,0,0,8,6,0,2] [] [] t73759 = true := by
  decide +kernel
def t73758 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t73758_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,0,8,6,0,2] [9] [] t73758 = true := by
  decide +kernel
def t73757 : CertTree := (.branch false t112310 [(2,t112311),(5,t112312),(7,t112313)])
theorem t73757_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,8,0,6,9,2] [] [] t73757 = true := by
  dsimp only [t73757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112310_ok,t112311_ok,t112312_ok,t112313_ok]
  decide +kernel
def t73756 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t73756_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,8,9,6,0,2] [] [] t73756 = true := by
  decide +kernel
def t73755 : CertTree := (.branch false t112306 [(2,t112307),(7,t112308),(9,t112309)])
theorem t73755_ok : checkTreeNode 12 85 10 [3,1,0,7,5,9,8,0,6,0,2] [] [] t73755 = true := by
  dsimp only [t73755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112306_ok,t112307_ok,t112308_ok,t112309_ok]
  decide +kernel
def t73754 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t73754_ok : checkTreeNode 12 85 10 [3,1,9,7,5,0,8,0,6,0,2] [] [] t73754 = true := by
  decide +kernel
def t73753 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t73753_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,8,0,6,0,2] [9] [] t73753 = true := by
  decide +kernel
def t73752 : CertTree := (.branch false t112302 [(2,t112303),(6,t112304),(7,t112305)])
theorem t73752_ok : checkTreeNode 12 85 10 [3,1,0,7,5,8,0,0,6,9,2] [] [] t73752 = true := by
  dsimp only [t73752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112302_ok,t112303_ok,t112304_ok,t112305_ok]
  decide +kernel
def t73751 : CertTree := (.branch false t112298 [(2,t112299),(6,t112300),(9,t112301)])
theorem t73751_ok : checkTreeNode 12 85 10 [3,1,0,7,5,8,0,9,6,0,2] [] [] t73751 = true := by
  dsimp only [t73751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112298_ok,t112299_ok,t112300_ok,t112301_ok]
  decide +kernel
def t73750 : CertTree := (.branch false t112294 [(2,t112295),(7,t112296),(9,t112297)])
theorem t73750_ok : checkTreeNode 12 85 10 [3,1,0,7,5,8,9,0,6,0,2] [] [] t73750 = true := by
  dsimp only [t73750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112294_ok,t112295_ok,t112296_ok,t112297_ok]
  decide +kernel
def t73749 : CertTree := (.conflictDup 0 3 4 6)
theorem t73749_ok : checkTreeNode 12 85 10 [3,1,9,7,5,8,0,0,6,0,2] [] [] t73749 = true := by
  decide +kernel
def t73748 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t73748_ok : checkTreeNode 12 85 10 [3,1,0,7,5,8,0,0,6,0,2] [9] [] t73748 = true := by
  decide +kernel
def t73747 : CertTree := (.conflictDup 0 3 9 11)
theorem t73747_ok : checkTreeNode 12 85 10 [3,1,7,0,5,0,0,0,6,9,2] [] [] t73747 = true := by
  decide +kernel
def t73746 : CertTree := (.dual 9 [(1,p 0x172d4916a41344731468a41852082902),(3,p 0x294a1e318c)] [])
theorem t73746_ok : checkTreeNode 12 85 10 [3,1,7,0,5,0,0,9,6,0,2] [] [] t73746 = true := by
  decide +kernel
def t73745 : CertTree := (.branch false t112289 [(3,t112290),(5,t112291),(7,t112292),(9,t112293)])
theorem t73745_ok : checkTreeNode 12 85 10 [3,1,7,0,5,0,9,0,6,0,2] [] [] t73745 = true := by
  dsimp only [t73745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112289_ok,t112290_ok,t112291_ok,t112292_ok,t112293_ok]
  decide +kernel
def t73744 : CertTree := (.branch false t112284 [(3,t112285),(6,t112286),(7,t112287),(9,t112288)])
theorem t73744_ok : checkTreeNode 12 85 10 [3,1,7,0,5,9,0,0,6,0,2] [] [] t73744 = true := by
  dsimp only [t73744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112284_ok,t112285_ok,t112286_ok,t112287_ok,t112288_ok]
  decide +kernel
def t73743 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t73743_ok : checkTreeNode 12 85 10 [3,1,7,9,5,0,0,0,6,0,2] [] [] t73743 = true := by
  decide +kernel
def t73742 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t73742_ok : checkTreeNode 12 85 10 [3,1,7,0,5,0,0,0,6,0,2] [9] [] t73742 = true := by
  decide +kernel
def t39795 : CertTree := (.advance 9 11 t73811)
theorem t39795_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,0,8,6,7,2] [] [] t39795 = true := by
  dsimp only [t39795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73811_ok]
  decide +kernel
def t39794 : CertTree := (.advance 9 11 t73810)
theorem t39794_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,8,0,6,7,2] [] [] t39794 = true := by
  dsimp only [t39794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73810_ok]
  decide +kernel
def t39793 : CertTree := (.conflictDup 4 6 8 10)
theorem t39793_ok : checkTreeNode 12 85 9 [3,1,0,0,5,8,0,0,6,7,2] [] [] t39793 = true := by
  decide +kernel
def t39792 : CertTree := (.conflictDup 3 5 8 10)
theorem t39792_ok : checkTreeNode 12 85 9 [3,1,0,8,5,0,0,0,6,7,2] [] [] t39792 = true := by
  decide +kernel
def t39791 : CertTree := (.conflictDup 1 3 9 11)
theorem t39791_ok : checkTreeNode 12 85 9 [3,1,8,0,5,0,0,0,6,7,2] [] [] t39791 = true := by
  decide +kernel
def t39790 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t39790_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,0,0,6,7,2] [8] [] t39790 = true := by
  decide +kernel
def t39789 : CertTree := (.branch false t73805 [(2,t73806),(3,t73807),(5,t73808),(6,t73809)])
theorem t39789_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,0,7,6,8,2] [] [] t39789 = true := by
  dsimp only [t39789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73805_ok,t73806_ok,t73807_ok,t73808_ok,t73809_ok]
  decide +kernel
def t39788 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t39788_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,8,7,6,0,2] [] [] t39788 = true := by
  decide +kernel
def t39787 : CertTree := (.conflictDup 4 6 7 9)
theorem t39787_ok : checkTreeNode 12 85 9 [3,1,0,0,5,8,0,7,6,0,2] [] [] t39787 = true := by
  decide +kernel
def t39786 : CertTree := (.conflictDup 3 5 7 9)
theorem t39786_ok : checkTreeNode 12 85 9 [3,1,0,8,5,0,0,7,6,0,2] [] [] t39786 = true := by
  decide +kernel
def t39785 : CertTree := (.advance 1 3 t73804)
theorem t39785_ok : checkTreeNode 12 85 9 [3,1,8,0,5,0,0,7,6,0,2] [] [] t39785 = true := by
  dsimp only [t39785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73804_ok]
  decide +kernel
def t39784 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t39784_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,0,7,6,0,2] [8] [] t39784 = true := by
  decide +kernel
def t39783 : CertTree := (.branch false t73799 [(2,t73800),(3,t73801),(5,t73802),(7,t73803)])
theorem t39783_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,7,0,6,8,2] [] [] t39783 = true := by
  dsimp only [t39783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73799_ok,t73800_ok,t73801_ok,t73802_ok,t73803_ok]
  decide +kernel
def t39782 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t39782_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,7,8,6,0,2] [] [] t39782 = true := by
  decide +kernel
def t39781 : CertTree := (.branch false t73794 [(2,t73795),(3,t73796),(7,t73797),(9,t73798)])
theorem t39781_ok : checkTreeNode 12 85 9 [3,1,0,0,5,8,7,0,6,0,2] [] [] t39781 = true := by
  dsimp only [t39781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73794_ok,t73795_ok,t73796_ok,t73797_ok,t73798_ok]
  decide +kernel
def t39780 : CertTree := (.branch false t73789 [(2,t73790),(5,t73791),(7,t73792),(9,t73793)])
theorem t39780_ok : checkTreeNode 12 85 9 [3,1,0,8,5,0,7,0,6,0,2] [] [] t39780 = true := by
  dsimp only [t39780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73789_ok,t73790_ok,t73791_ok,t73792_ok,t73793_ok]
  decide +kernel
def t39779 : CertTree := (.advance 1 3 t73788)
theorem t39779_ok : checkTreeNode 12 85 9 [3,1,8,0,5,0,7,0,6,0,2] [] [] t39779 = true := by
  dsimp only [t39779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73788_ok]
  decide +kernel
def t39778 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t39778_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,7,0,6,0,2] [8] [] t39778 = true := by
  decide +kernel
def t39777 : CertTree := (.branch false t73783 [(2,t73784),(3,t73785),(6,t73786),(7,t73787)])
theorem t39777_ok : checkTreeNode 12 85 9 [3,1,0,0,5,7,0,0,6,8,2] [] [] t39777 = true := by
  dsimp only [t39777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73783_ok,t73784_ok,t73785_ok,t73786_ok,t73787_ok]
  decide +kernel
def t39776 : CertTree := (.branch false t73778 [(2,t73779),(3,t73780),(6,t73781),(9,t73782)])
theorem t39776_ok : checkTreeNode 12 85 9 [3,1,0,0,5,7,0,8,6,0,2] [] [] t39776 = true := by
  dsimp only [t39776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73778_ok,t73779_ok,t73780_ok,t73781_ok,t73782_ok]
  decide +kernel
def t39775 : CertTree := (.branch false t73773 [(2,t73774),(3,t73775),(7,t73776),(9,t73777)])
theorem t39775_ok : checkTreeNode 12 85 9 [3,1,0,0,5,7,8,0,6,0,2] [] [] t39775 = true := by
  dsimp only [t39775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73773_ok,t73774_ok,t73775_ok,t73776_ok,t73777_ok]
  decide +kernel
def t39774 : CertTree := (.branch false t73768 [(2,t73769),(6,t73770),(7,t73771),(9,t73772)])
theorem t39774_ok : checkTreeNode 12 85 9 [3,1,0,8,5,7,0,0,6,0,2] [] [] t39774 = true := by
  dsimp only [t39774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73768_ok,t73769_ok,t73770_ok,t73771_ok,t73772_ok]
  decide +kernel
def t39773 : CertTree := (.conflictDup 0 3 4 6)
theorem t39773_ok : checkTreeNode 12 85 9 [3,1,8,0,5,7,0,0,6,0,2] [] [] t39773 = true := by
  decide +kernel
def t39772 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t39772_ok : checkTreeNode 12 85 9 [3,1,0,0,5,7,0,0,6,0,2] [8] [] t39772 = true := by
  decide +kernel
def t39771 : CertTree := (.branch false t73763 [(2,t73764),(5,t73765),(6,t73766),(7,t73767)])
theorem t39771_ok : checkTreeNode 12 85 9 [3,1,0,7,5,0,0,0,6,8,2] [] [] t39771 = true := by
  dsimp only [t39771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73763_ok,t73764_ok,t73765_ok,t73766_ok,t73767_ok]
  decide +kernel
def t39770 : CertTree := (.branch false t73758 [(2,t73759),(5,t73760),(6,t73761),(9,t73762)])
theorem t39770_ok : checkTreeNode 12 85 9 [3,1,0,7,5,0,0,8,6,0,2] [] [] t39770 = true := by
  dsimp only [t39770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73758_ok,t73759_ok,t73760_ok,t73761_ok,t73762_ok]
  decide +kernel
def t39769 : CertTree := (.branch false t73753 [(2,t73754),(5,t73755),(7,t73756),(9,t73757)])
theorem t39769_ok : checkTreeNode 12 85 9 [3,1,0,7,5,0,8,0,6,0,2] [] [] t39769 = true := by
  dsimp only [t39769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73753_ok,t73754_ok,t73755_ok,t73756_ok,t73757_ok]
  decide +kernel
def t39768 : CertTree := (.branch false t73748 [(2,t73749),(6,t73750),(7,t73751),(9,t73752)])
theorem t39768_ok : checkTreeNode 12 85 9 [3,1,0,7,5,8,0,0,6,0,2] [] [] t39768 = true := by
  dsimp only [t39768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73748_ok,t73749_ok,t73750_ok,t73751_ok,t73752_ok]
  decide +kernel
def t39767 : CertTree := (.conflictDup 0 3 3 5)
theorem t39767_ok : checkTreeNode 12 85 9 [3,1,8,7,5,0,0,0,6,0,2] [] [] t39767 = true := by
  decide +kernel
def t39766 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t39766_ok : checkTreeNode 12 85 9 [3,1,0,7,5,0,0,0,6,0,2] [8] [] t39766 = true := by
  decide +kernel
def t39765 : CertTree := (.branch false t73742 [(3,t73743),(5,t73744),(6,t73745),(7,t73746),(9,t73747)])
theorem t39765_ok : checkTreeNode 12 85 9 [3,1,7,0,5,0,0,0,6,0,2] [] [] t39765 = true := by
  dsimp only [t39765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73742_ok,t73743_ok,t73744_ok,t73745_ok,t73746_ok,t73747_ok]
  decide +kernel
def t19685 : CertTree := (.branch false t39790 [(2,t39791),(3,t39792),(5,t39793),(6,t39794),(7,t39795)])
theorem t19685_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,0,0,6,7,2] [] [] t19685 = true := by
  dsimp only [t19685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39790_ok,t39791_ok,t39792_ok,t39793_ok,t39794_ok,t39795_ok]
  decide +kernel
def t19684 : CertTree := (.branch false t39784 [(2,t39785),(3,t39786),(5,t39787),(6,t39788),(9,t39789)])
theorem t19684_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,0,7,6,0,2] [] [] t19684 = true := by
  dsimp only [t19684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39784_ok,t39785_ok,t39786_ok,t39787_ok,t39788_ok,t39789_ok]
  decide +kernel
def t19683 : CertTree := (.branch false t39778 [(2,t39779),(3,t39780),(5,t39781),(7,t39782),(9,t39783)])
theorem t19683_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,7,0,6,0,2] [] [] t19683 = true := by
  dsimp only [t19683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39778_ok,t39779_ok,t39780_ok,t39781_ok,t39782_ok,t39783_ok]
  decide +kernel
def t19682 : CertTree := (.branch false t39772 [(2,t39773),(3,t39774),(6,t39775),(7,t39776),(9,t39777)])
theorem t19682_ok : checkTreeNode 12 85 8 [3,1,0,0,5,7,0,0,6,0,2] [] [] t19682 = true := by
  dsimp only [t19682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39772_ok,t39773_ok,t39774_ok,t39775_ok,t39776_ok,t39777_ok]
  decide +kernel
def t19681 : CertTree := (.branch false t39766 [(2,t39767),(5,t39768),(6,t39769),(7,t39770),(9,t39771)])
theorem t19681_ok : checkTreeNode 12 85 8 [3,1,0,7,5,0,0,0,6,0,2] [] [] t19681 = true := by
  dsimp only [t19681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39766_ok,t39767_ok,t39768_ok,t39769_ok,t39770_ok,t39771_ok]
  decide +kernel
def t19680 : CertTree := (.advance 1 3 t39765)
theorem t19680_ok : checkTreeNode 12 85 8 [3,1,7,0,5,0,0,0,6,0,2] [] [] t19680 = true := by
  dsimp only [t19680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39765_ok]
  decide +kernel
def t19679 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t19679_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,0,0,6,0,2] [7] [] t19679 = true := by
  decide +kernel
def t9066 : CertTree := (.dual 40 [(1,p 0x5d75d320e61e68c41862082902),(4,p 0x5d74d120e61a58841842082102),(8,p 0x5d34cf1ce61a2108),(1,p 0x5d344f1ce61a2108)] [])
theorem t9066_ok : checkTreeNode 12 85 7 [3,1,6,0,0,5,0,0,0,0,2] [] [] t9066 = true := by
  decide +kernel
def t9065 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f34518828c2),(1,p 0xbaeba641cc3cd2c418820c2),(2,p 0xbaeba241cc3cd24418820c2),(3,p 0xbae8a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t9065_ok : checkTreeNode 12 85 7 [3,1,0,0,0,5,0,0,0,0,2] [6] [] t9065 = true := by
  decide +kernel
def t9063 : CertTree := (.branch false t19679 [(2,t19680),(3,t19681),(5,t19682),(6,t19683),(7,t19684),(9,t19685)])
theorem t9063_ok : checkTreeNode 12 85 7 [3,1,0,0,5,0,0,0,6,0,2] [] [] t9063 = true := by
  dsimp only [t9063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19679_ok,t19680_ok,t19681_ok,t19682_ok,t19683_ok,t19684_ok,t19685_ok]
  decide +kernel
end Pure12L85
