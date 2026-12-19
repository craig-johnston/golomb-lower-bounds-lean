import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205050 : CertTree := (.conflictDup 3 6 6 8)
theorem t205050_ok : checkTreeNode 12 85 15 [1,6,0,3,5,14,10,12,4,9,2] [] [] t205050 = true := by
  decide +kernel
def t205049 : CertTree := (.conflictDup 2 5 6 8)
theorem t205049_ok : checkTreeNode 12 85 15 [1,6,14,3,5,0,10,12,4,9,2] [] [] t205049 = true := by
  decide +kernel
def t205048 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205048_ok : checkTreeNode 12 85 15 [1,6,0,3,5,0,10,12,4,9,2] [14] [] t205048 = true := by
  decide +kernel
def t205047 : CertTree := (.conflictDup 4 7 7 10)
theorem t205047_ok : checkTreeNode 12 85 15 [1,6,0,3,5,12,10,14,4,9,2] [] [] t205047 = true := by
  decide +kernel
def t205046 : CertTree := (.conflictDup 2 5 5 7)
theorem t205046_ok : checkTreeNode 12 85 15 [1,6,14,3,5,12,10,0,4,9,2] [] [] t205046 = true := by
  decide +kernel
def t205045 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205045_ok : checkTreeNode 12 85 15 [1,6,0,3,5,12,10,0,4,9,2] [14] [] t205045 = true := by
  decide +kernel
def t194113 : CertTree := (.branch false t205048 [(2,t205049),(5,t205050)])
theorem t194113_ok : checkTreeNode 12 85 14 [1,6,0,3,5,0,10,12,4,9,2] [] [] t194113 = true := by
  dsimp only [t194113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205048_ok,t205049_ok,t205050_ok]
  decide +kernel
def t194112 : CertTree := (.branch false t205045 [(2,t205046),(7,t205047)])
theorem t194112_ok : checkTreeNode 12 85 14 [1,6,0,3,5,12,10,0,4,9,2] [] [] t194112 = true := by
  dsimp only [t194112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205045_ok,t205046_ok,t205047_ok]
  decide +kernel
def t194111 : CertTree := (.conflictDup 4 7 7 11)
theorem t194111_ok : checkTreeNode 12 85 14 [1,6,0,3,5,13,9,11,4,10,2] [] [] t194111 = true := by
  decide +kernel
def t194110 : CertTree := (.conflictDup 2 4 8 11)
theorem t194110_ok : checkTreeNode 12 85 14 [1,6,13,3,5,0,9,11,4,10,2] [] [] t194110 = true := by
  decide +kernel
def t194109 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194109_ok : checkTreeNode 12 85 14 [1,6,0,3,5,0,9,11,4,10,2] [13] [] t194109 = true := by
  decide +kernel
def t172419 : CertTree := (.advance 8 10 t194113)
theorem t172419_ok : checkTreeNode 12 85 13 [1,6,0,3,5,0,10,12,4,9,2] [] [] t172419 = true := by
  dsimp only [t172419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194113_ok]
  decide +kernel
def t172418 : CertTree := (.advance 8 10 t194112)
theorem t172418_ok : checkTreeNode 12 85 13 [1,6,0,3,5,12,10,0,4,9,2] [] [] t172418 = true := by
  dsimp only [t172418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194112_ok]
  decide +kernel
def t172417 : CertTree := (.conflictDup 2 4 8 11)
theorem t172417_ok : checkTreeNode 12 85 13 [1,6,12,3,5,0,10,0,4,9,2] [] [] t172417 = true := by
  decide +kernel
def t172416 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172416_ok : checkTreeNode 12 85 13 [1,6,0,3,5,0,10,0,4,9,2] [12] [] t172416 = true := by
  decide +kernel
def t172415 : CertTree := (.branch false t194109 [(2,t194110),(5,t194111)])
theorem t172415_ok : checkTreeNode 12 85 13 [1,6,0,3,5,0,9,11,4,10,2] [] [] t172415 = true := by
  dsimp only [t172415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194109_ok,t194110_ok,t194111_ok]
  decide +kernel
def t137943 : CertTree := (.conflictDup 6 8 8 11)
theorem t137943_ok : checkTreeNode 12 85 12 [1,7,0,3,6,0,5,11,4,10,2] [] [] t137943 = true := by
  decide +kernel
def t137942 : CertTree := (.conflictDup 5 7 8 11)
theorem t137942_ok : checkTreeNode 12 85 12 [1,7,0,3,6,11,5,0,4,10,2] [] [] t137942 = true := by
  decide +kernel
def t137941 : CertTree := (.conflictDup 2 4 8 10)
theorem t137941_ok : checkTreeNode 12 85 12 [1,7,11,3,6,0,5,0,4,10,2] [] [] t137941 = true := by
  decide +kernel
def t137940 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t137940_ok : checkTreeNode 12 85 12 [1,7,0,3,6,0,5,0,4,10,2] [11] [] t137940 = true := by
  decide +kernel
def t137939 : CertTree := (.conflictDup 3 6 8 11)
theorem t137939_ok : checkTreeNode 12 85 12 [1,7,0,3,9,5,0,6,4,11,2] [] [] t137939 = true := by
  decide +kernel
def t137938 : CertTree := (.conflictDup 3 6 6 8)
theorem t137938_ok : checkTreeNode 12 85 12 [1,7,0,3,9,5,11,6,4,0,2] [] [] t137938 = true := by
  decide +kernel
def t137937 : CertTree := (.conflictDup 2 4 4 6)
theorem t137937_ok : checkTreeNode 12 85 12 [1,7,11,3,9,5,0,6,4,0,2] [] [] t137937 = true := by
  decide +kernel
def t137936 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t137936_ok : checkTreeNode 12 85 12 [1,7,0,3,9,5,0,6,4,0,2] [11] [] t137936 = true := by
  decide +kernel
def t137935 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137935_ok : checkTreeNode 12 85 12 [1,6,0,3,0,5,11,9,4,8,2] [] [] t137935 = true := by
  decide +kernel
def t137934 : CertTree := (.conflictDup 3 5 8 11)
theorem t137934_ok : checkTreeNode 12 85 12 [1,6,0,3,11,5,0,9,4,8,2] [] [] t137934 = true := by
  decide +kernel
def t137933 : CertTree := (.conflictDup 2 4 8 11)
theorem t137933_ok : checkTreeNode 12 85 12 [1,6,11,3,0,5,0,9,4,8,2] [] [] t137933 = true := by
  decide +kernel
def t137932 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137932_ok : checkTreeNode 12 85 12 [1,6,0,3,0,5,0,9,4,8,2] [11] [] t137932 = true := by
  decide +kernel
def t137931 : CertTree := (.branch false t172416 [(2,t172417),(5,t172418),(7,t172419)])
theorem t137931_ok : checkTreeNode 12 85 12 [1,6,0,3,5,0,10,0,4,9,2] [] [] t137931 = true := by
  dsimp only [t137931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172416_ok,t172417_ok,t172418_ok,t172419_ok]
  decide +kernel
def t137930 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t137930_ok : checkTreeNode 12 85 12 [1,6,0,3,5,0,11,9,4,10,2] [] [] t137930 = true := by
  decide +kernel
def t137929 : CertTree := (.conflictDup 4 6 8 11)
theorem t137929_ok : checkTreeNode 12 85 12 [1,6,0,3,5,11,0,9,4,10,2] [] [] t137929 = true := by
  decide +kernel
def t137928 : CertTree := (.conflictDup 2 4 8 10)
theorem t137928_ok : checkTreeNode 12 85 12 [1,6,11,3,5,0,0,9,4,10,2] [] [] t137928 = true := by
  decide +kernel
def t137927 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t137927_ok : checkTreeNode 12 85 12 [1,6,0,3,5,0,0,9,4,10,2] [11] [] t137927 = true := by
  decide +kernel
def t137926 : CertTree := (.conflictDup 7 9 9 11)
theorem t137926_ok : checkTreeNode 12 85 12 [1,6,0,3,5,10,0,9,4,11,2] [] [] t137926 = true := by
  decide +kernel
def t137925 : CertTree := (.dual 12 [(1,p 0xb96a48b5205a8e34618830c2)] [])
theorem t137925_ok : checkTreeNode 12 85 12 [1,6,0,3,5,10,11,9,4,0,2] [] [] t137925 = true := by
  decide +kernel
def t137924 : CertTree := (.conflictDup 0 3 3 6)
theorem t137924_ok : checkTreeNode 12 85 12 [1,6,11,3,5,10,0,9,4,0,2] [] [] t137924 = true := by
  decide +kernel
def t137923 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t137923_ok : checkTreeNode 12 85 12 [1,6,0,3,5,10,0,9,4,0,2] [11] [] t137923 = true := by
  decide +kernel
def t137922 : CertTree := (.advance 9 11 t172415)
theorem t137922_ok : checkTreeNode 12 85 12 [1,6,0,3,5,0,9,11,4,10,2] [] [] t137922 = true := by
  dsimp only [t137922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172415_ok]
  decide +kernel
def t137921 : CertTree := (.conflictDup 4 6 8 11)
theorem t137921_ok : checkTreeNode 12 85 12 [1,6,0,3,5,11,9,0,4,10,2] [] [] t137921 = true := by
  decide +kernel
def t137920 : CertTree := (.conflictDup 2 4 8 10)
theorem t137920_ok : checkTreeNode 12 85 12 [1,6,11,3,5,0,9,0,4,10,2] [] [] t137920 = true := by
  decide +kernel
def t137919 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t137919_ok : checkTreeNode 12 85 12 [1,6,0,3,5,0,9,0,4,10,2] [11] [] t137919 = true := by
  decide +kernel
def t137918 : CertTree := (.conflictDup 4 6 8 10)
theorem t137918_ok : checkTreeNode 12 85 12 [1,6,0,3,5,10,9,0,4,11,2] [] [] t137918 = true := by
  decide +kernel
def t137917 : CertTree := (.conflictDup 4 6 7 9)
theorem t137917_ok : checkTreeNode 12 85 12 [1,6,0,3,5,10,9,11,4,0,2] [] [] t137917 = true := by
  decide +kernel
def t137916 : CertTree := (.conflictDup 2 5 5 7)
theorem t137916_ok : checkTreeNode 12 85 12 [1,6,11,3,5,10,9,0,4,0,2] [] [] t137916 = true := by
  decide +kernel
def t137915 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t137915_ok : checkTreeNode 12 85 12 [1,6,0,3,5,10,9,0,4,0,2] [11] [] t137915 = true := by
  decide +kernel
def t137914 : CertTree := (.conflictDup 3 6 8 11)
theorem t137914_ok : checkTreeNode 12 85 12 [1,6,0,3,5,9,10,0,4,11,2] [] [] t137914 = true := by
  decide +kernel
def t137913 : CertTree := (.dual 12 [(1,p 0xb96a48b5205a8e34618830c2)] [])
theorem t137913_ok : checkTreeNode 12 85 12 [1,6,0,3,5,9,10,11,4,0,2] [] [] t137913 = true := by
  decide +kernel
def t137912 : CertTree := (.conflictDup 2 5 5 7)
theorem t137912_ok : checkTreeNode 12 85 12 [1,6,11,3,5,9,10,0,4,0,2] [] [] t137912 = true := by
  decide +kernel
def t137911 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t137911_ok : checkTreeNode 12 85 12 [1,6,0,3,5,9,10,0,4,0,2] [11] [] t137911 = true := by
  decide +kernel
def t99397 : CertTree := (.branch false t137940 [(2,t137941),(5,t137942),(7,t137943)])
theorem t99397_ok : checkTreeNode 12 85 11 [1,7,0,3,6,0,5,0,4,10,2] [] [] t99397 = true := by
  dsimp only [t99397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137940_ok,t137941_ok,t137942_ok,t137943_ok]
  decide +kernel
def t99396 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t99396_ok : checkTreeNode 12 85 11 [1,7,0,3,6,0,5,10,4,0,2] [] [] t99396 = true := by
  decide +kernel
def t99395 : CertTree := (.dual 13 [(1,p 0xb96a4972d0712830941442083c618830c2)] [])
theorem t99395_ok : checkTreeNode 12 85 11 [1,7,0,3,6,10,5,0,4,0,2] [] [] t99395 = true := by
  decide +kernel
def t99394 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t99394_ok : checkTreeNode 12 85 11 [1,7,10,3,6,0,5,0,4,0,2] [] [] t99394 = true := by
  decide +kernel
def t99393 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t99393_ok : checkTreeNode 12 85 11 [1,7,0,3,6,0,5,0,4,0,2] [10] [] t99393 = true := by
  decide +kernel
def t99392 : CertTree := (.conflictDup 3 5 9 11)
theorem t99392_ok : checkTreeNode 12 85 11 [1,6,0,3,9,8,5,0,4,10,2] [] [] t99392 = true := by
  decide +kernel
def t99391 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t99391_ok : checkTreeNode 12 85 11 [1,6,0,3,9,8,5,10,4,0,2] [] [] t99391 = true := by
  decide +kernel
def t99390 : CertTree := (.conflictDup 2 4 5 7)
theorem t99390_ok : checkTreeNode 12 85 11 [1,6,10,3,9,8,5,0,4,0,2] [] [] t99390 = true := by
  decide +kernel
def t99389 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t99389_ok : checkTreeNode 12 85 11 [1,6,0,3,9,8,5,0,4,0,2] [10] [] t99389 = true := by
  decide +kernel
def t99388 : CertTree := (.conflictDup 5 7 8 10)
theorem t99388_ok : checkTreeNode 12 85 11 [1,6,0,3,8,9,5,0,4,10,2] [] [] t99388 = true := by
  decide +kernel
def t99387 : CertTree := (.conflictDup 5 7 7 9)
theorem t99387_ok : checkTreeNode 12 85 11 [1,6,0,3,8,9,5,10,4,0,2] [] [] t99387 = true := by
  decide +kernel
def t99386 : CertTree := (.conflictDup 0 3 4 6)
theorem t99386_ok : checkTreeNode 12 85 11 [1,6,10,3,8,9,5,0,4,0,2] [] [] t99386 = true := by
  decide +kernel
def t99385 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t99385_ok : checkTreeNode 12 85 11 [1,6,0,3,8,9,5,0,4,0,2] [10] [] t99385 = true := by
  decide +kernel
def t99384 : CertTree := (.branch false t137936 [(2,t137937),(6,t137938),(9,t137939)])
theorem t99384_ok : checkTreeNode 12 85 11 [1,7,0,3,9,5,0,6,4,0,2] [] [] t99384 = true := by
  dsimp only [t99384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137936_ok,t137937_ok,t137938_ok,t137939_ok]
  decide +kernel
def t99383 : CertTree := (.branch false t137932 [(2,t137933),(4,t137934),(6,t137935)])
theorem t99383_ok : checkTreeNode 12 85 11 [1,6,0,3,0,5,0,9,4,8,2] [] [] t99383 = true := by
  dsimp only [t99383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137932_ok,t137933_ok,t137934_ok,t137935_ok]
  decide +kernel
def t99382 : CertTree := (.conflictDup 5 7 8 11)
theorem t99382_ok : checkTreeNode 12 85 11 [1,6,0,3,0,5,10,8,4,9,2] [] [] t99382 = true := by
  decide +kernel
def t99381 : CertTree := (.conflictDup 4 6 8 11)
theorem t99381_ok : checkTreeNode 12 85 11 [1,6,0,3,10,5,0,8,4,9,2] [] [] t99381 = true := by
  decide +kernel
def t99380 : CertTree := (.conflictDup 2 4 8 10)
theorem t99380_ok : checkTreeNode 12 85 11 [1,6,10,3,0,5,0,8,4,9,2] [] [] t99380 = true := by
  decide +kernel
def t99379 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99379_ok : checkTreeNode 12 85 11 [1,6,0,3,0,5,0,8,4,9,2] [10] [] t99379 = true := by
  decide +kernel
def t99378 : CertTree := (.conflictDup 3 5 9 11)
theorem t99378_ok : checkTreeNode 12 85 11 [1,6,0,3,9,5,8,0,4,10,2] [] [] t99378 = true := by
  decide +kernel
def t99377 : CertTree := (.conflictDup 4 6 7 9)
theorem t99377_ok : checkTreeNode 12 85 11 [1,6,0,3,9,5,8,10,4,0,2] [] [] t99377 = true := by
  decide +kernel
def t99376 : CertTree := (.conflictDup 2 4 5 7)
theorem t99376_ok : checkTreeNode 12 85 11 [1,6,10,3,9,5,8,0,4,0,2] [] [] t99376 = true := by
  decide +kernel
def t99375 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t99375_ok : checkTreeNode 12 85 11 [1,6,0,3,9,5,8,0,4,0,2] [10] [] t99375 = true := by
  decide +kernel
def t99374 : CertTree := (.conflictDup 3 6 8 11)
theorem t99374_ok : checkTreeNode 12 85 11 [1,6,0,3,8,5,9,0,4,10,2] [] [] t99374 = true := by
  decide +kernel
def t99373 : CertTree := (.conflictDup 5 7 7 9)
theorem t99373_ok : checkTreeNode 12 85 11 [1,6,0,3,8,5,9,10,4,0,2] [] [] t99373 = true := by
  decide +kernel
def t99372 : CertTree := (.conflictDup 2 4 4 6)
theorem t99372_ok : checkTreeNode 12 85 11 [1,6,10,3,8,5,9,0,4,0,2] [] [] t99372 = true := by
  decide +kernel
def t99371 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t99371_ok : checkTreeNode 12 85 11 [1,6,0,3,8,5,9,0,4,0,2] [10] [] t99371 = true := by
  decide +kernel
def t99370 : CertTree := (.dual 10003 [(1429,p 0x113c631431882c418820c2),(4285,p 0x1e318c),(1429,p 0x39ce)] [])
theorem t99370_ok : checkTreeNode 12 85 11 [1,6,0,3,5,0,0,10,4,9,2] [] [] t99370 = true := by
  decide +kernel
def t99369 : CertTree := (.advance 9 11 t137931)
theorem t99369_ok : checkTreeNode 12 85 11 [1,6,0,3,5,0,10,0,4,9,2] [] [] t99369 = true := by
  dsimp only [t99369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137931_ok]
  decide +kernel
def t99368 : CertTree := (.conflictDup 4 6 8 11)
theorem t99368_ok : checkTreeNode 12 85 11 [1,6,0,3,5,10,0,0,4,9,2] [] [] t99368 = true := by
  decide +kernel
def t99367 : CertTree := (.conflictDup 2 4 8 10)
theorem t99367_ok : checkTreeNode 12 85 11 [1,6,10,3,5,0,0,0,4,9,2] [] [] t99367 = true := by
  decide +kernel
def t99366 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t99366_ok : checkTreeNode 12 85 11 [1,6,0,3,5,0,0,0,4,9,2] [10] [] t99366 = true := by
  decide +kernel
def t99365 : CertTree := (.branch false t137927 [(2,t137928),(5,t137929),(6,t137930)])
theorem t99365_ok : checkTreeNode 12 85 11 [1,6,0,3,5,0,0,9,4,10,2] [] [] t99365 = true := by
  dsimp only [t99365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137927_ok,t137928_ok,t137929_ok,t137930_ok]
  decide +kernel
def t99364 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t99364_ok : checkTreeNode 12 85 11 [1,6,0,3,5,0,10,9,4,0,2] [] [] t99364 = true := by
  decide +kernel
def t99363 : CertTree := (.branch false t137923 [(2,t137924),(6,t137925),(9,t137926)])
theorem t99363_ok : checkTreeNode 12 85 11 [1,6,0,3,5,10,0,9,4,0,2] [] [] t99363 = true := by
  dsimp only [t99363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137923_ok,t137924_ok,t137925_ok,t137926_ok]
  decide +kernel
def t99362 : CertTree := (.conflictDup 2 4 7 9)
theorem t99362_ok : checkTreeNode 12 85 11 [1,6,10,3,5,0,0,9,4,0,2] [] [] t99362 = true := by
  decide +kernel
def t99361 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t99361_ok : checkTreeNode 12 85 11 [1,6,0,3,5,0,0,9,4,0,2] [10] [] t99361 = true := by
  decide +kernel
def t99360 : CertTree := (.branch false t137919 [(2,t137920),(5,t137921),(7,t137922)])
theorem t99360_ok : checkTreeNode 12 85 11 [1,6,0,3,5,0,9,0,4,10,2] [] [] t99360 = true := by
  dsimp only [t99360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137919_ok,t137920_ok,t137921_ok,t137922_ok]
  decide +kernel
def t99359 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t99359_ok : checkTreeNode 12 85 11 [1,6,0,3,5,0,9,10,4,0,2] [] [] t99359 = true := by
  decide +kernel
def t99358 : CertTree := (.branch false t137915 [(2,t137916),(7,t137917),(9,t137918)])
theorem t99358_ok : checkTreeNode 12 85 11 [1,6,0,3,5,10,9,0,4,0,2] [] [] t99358 = true := by
  dsimp only [t99358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137915_ok,t137916_ok,t137917_ok,t137918_ok]
  decide +kernel
def t99357 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t99357_ok : checkTreeNode 12 85 11 [1,6,10,3,5,0,9,0,4,0,2] [] [] t99357 = true := by
  decide +kernel
def t99356 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t99356_ok : checkTreeNode 12 85 11 [1,6,0,3,5,0,9,0,4,0,2] [10] [] t99356 = true := by
  decide +kernel
def t99355 : CertTree := (.conflictDup 4 6 8 10)
theorem t99355_ok : checkTreeNode 12 85 11 [1,6,0,3,5,9,0,0,4,10,2] [] [] t99355 = true := by
  decide +kernel
def t99354 : CertTree := (.conflictDup 4 6 7 9)
theorem t99354_ok : checkTreeNode 12 85 11 [1,6,0,3,5,9,0,10,4,0,2] [] [] t99354 = true := by
  decide +kernel
def t99353 : CertTree := (.branch false t137911 [(2,t137912),(7,t137913),(9,t137914)])
theorem t99353_ok : checkTreeNode 12 85 11 [1,6,0,3,5,9,10,0,4,0,2] [] [] t99353 = true := by
  dsimp only [t99353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137911_ok,t137912_ok,t137913_ok,t137914_ok]
  decide +kernel
def t99352 : CertTree := (.conflictDup 0 3 3 6)
theorem t99352_ok : checkTreeNode 12 85 11 [1,6,10,3,5,9,0,0,4,0,2] [] [] t99352 = true := by
  decide +kernel
def t99351 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t99351_ok : checkTreeNode 12 85 11 [1,6,0,3,5,9,0,0,4,0,2] [10] [] t99351 = true := by
  decide +kernel
def t61504 : CertTree := (.conflictDup 5 7 9 11)
theorem t61504_ok : checkTreeNode 12 85 10 [1,7,0,3,0,6,5,0,4,9,2] [] [] t61504 = true := by
  decide +kernel
def t61503 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61503_ok : checkTreeNode 12 85 10 [1,7,0,3,0,6,5,9,4,0,2] [] [] t61503 = true := by
  decide +kernel
def t61502 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t61502_ok : checkTreeNode 12 85 10 [1,7,0,3,9,6,5,0,4,0,2] [] [] t61502 = true := by
  decide +kernel
def t61501 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t61501_ok : checkTreeNode 12 85 10 [1,7,9,3,0,6,5,0,4,0,2] [] [] t61501 = true := by
  decide +kernel
def t61500 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t61500_ok : checkTreeNode 12 85 10 [1,7,0,3,0,6,5,0,4,0,2] [9] [] t61500 = true := by
  decide +kernel
def t61499 : CertTree := (.branch false t99393 [(2,t99394),(5,t99395),(7,t99396),(9,t99397)])
theorem t61499_ok : checkTreeNode 12 85 10 [1,7,0,3,6,0,5,0,4,0,2] [] [] t61499 = true := by
  dsimp only [t61499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99393_ok,t99394_ok,t99395_ok,t99396_ok,t99397_ok]
  decide +kernel
def t61498 : CertTree := (.conflictDup 6 8 8 11)
theorem t61498_ok : checkTreeNode 12 85 10 [1,6,0,3,0,0,5,9,4,8,2] [] [] t61498 = true := by
  decide +kernel
def t61497 : CertTree := (.conflictDup 5 7 8 11)
theorem t61497_ok : checkTreeNode 12 85 10 [1,6,0,3,0,9,5,0,4,8,2] [] [] t61497 = true := by
  decide +kernel
def t61496 : CertTree := (.conflictDup 3 5 8 10)
theorem t61496_ok : checkTreeNode 12 85 10 [1,6,0,3,9,0,5,0,4,8,2] [] [] t61496 = true := by
  decide +kernel
def t61495 : CertTree := (.conflictDup 2 4 8 10)
theorem t61495_ok : checkTreeNode 12 85 10 [1,6,9,3,0,0,5,0,4,8,2] [] [] t61495 = true := by
  decide +kernel
def t61494 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t61494_ok : checkTreeNode 12 85 10 [1,6,0,3,0,0,5,0,4,8,2] [9] [] t61494 = true := by
  decide +kernel
def t61493 : CertTree := (.conflictDup 5 7 8 10)
theorem t61493_ok : checkTreeNode 12 85 10 [1,6,0,3,0,8,5,0,4,9,2] [] [] t61493 = true := by
  decide +kernel
def t61492 : CertTree := (.conflictDup 5 7 7 9)
theorem t61492_ok : checkTreeNode 12 85 10 [1,6,0,3,0,8,5,9,4,0,2] [] [] t61492 = true := by
  decide +kernel
def t61491 : CertTree := (.branch false t99389 [(2,t99390),(7,t99391),(9,t99392)])
theorem t61491_ok : checkTreeNode 12 85 10 [1,6,0,3,9,8,5,0,4,0,2] [] [] t61491 = true := by
  dsimp only [t61491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99389_ok,t99390_ok,t99391_ok,t99392_ok]
  decide +kernel
def t61490 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t61490_ok : checkTreeNode 12 85 10 [1,6,9,3,0,8,5,0,4,0,2] [] [] t61490 = true := by
  decide +kernel
def t61489 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t61489_ok : checkTreeNode 12 85 10 [1,6,0,3,0,8,5,0,4,0,2] [9] [] t61489 = true := by
  decide +kernel
def t61488 : CertTree := (.conflictDup 3 5 9 11)
theorem t61488_ok : checkTreeNode 12 85 10 [1,6,0,3,8,0,5,0,4,9,2] [] [] t61488 = true := by
  decide +kernel
def t61487 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61487_ok : checkTreeNode 12 85 10 [1,6,0,3,8,0,5,9,4,0,2] [] [] t61487 = true := by
  decide +kernel
def t61486 : CertTree := (.branch false t99385 [(2,t99386),(7,t99387),(9,t99388)])
theorem t61486_ok : checkTreeNode 12 85 10 [1,6,0,3,8,9,5,0,4,0,2] [] [] t61486 = true := by
  dsimp only [t61486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99385_ok,t99386_ok,t99387_ok,t99388_ok]
  decide +kernel
def t61485 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t61485_ok : checkTreeNode 12 85 10 [1,6,9,3,8,0,5,0,4,0,2] [] [] t61485 = true := by
  decide +kernel
def t61484 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t61484_ok : checkTreeNode 12 85 10 [1,6,0,3,8,0,5,0,4,0,2] [9] [] t61484 = true := by
  decide +kernel
def t61483 : CertTree := (.dual 20 [(3,p 0x1320e61a314824418820c2),(1,p 0x2641cc34629020c6),(4,p 0x294a)] [])
theorem t61483_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,0,6,4,9,2] [] [] t61483 = true := by
  decide +kernel
def t61482 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61482_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,9,6,4,0,2] [] [] t61482 = true := by
  decide +kernel
def t61481 : CertTree := (.advance 7 9 t99384)
theorem t61481_ok : checkTreeNode 12 85 10 [1,7,0,3,9,5,0,6,4,0,2] [] [] t61481 = true := by
  dsimp only [t61481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99384_ok]
  decide +kernel
def t61480 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t61480_ok : checkTreeNode 12 85 10 [1,7,9,3,0,5,0,6,4,0,2] [] [] t61480 = true := by
  decide +kernel
def t61479 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t61479_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,0,6,4,0,2] [9] [] t61479 = true := by
  decide +kernel
def t61478 : CertTree := (.conflictDup 5 7 9 11)
theorem t61478_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,6,0,4,9,2] [] [] t61478 = true := by
  decide +kernel
def t61477 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61477_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,6,9,4,0,2] [] [] t61477 = true := by
  decide +kernel
def t61476 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t61476_ok : checkTreeNode 12 85 10 [1,7,0,3,9,5,6,0,4,0,2] [] [] t61476 = true := by
  decide +kernel
def t61475 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t61475_ok : checkTreeNode 12 85 10 [1,7,9,3,0,5,6,0,4,0,2] [] [] t61475 = true := by
  decide +kernel
def t61474 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t61474_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,6,0,4,0,2] [9] [] t61474 = true := by
  decide +kernel
def t61473 : CertTree := (.advance 9 11 t99383)
theorem t61473_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,0,9,4,8,2] [] [] t61473 = true := by
  dsimp only [t61473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99383_ok]
  decide +kernel
def t61472 : CertTree := (.conflictDup 5 7 8 11)
theorem t61472_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,9,0,4,8,2] [] [] t61472 = true := by
  decide +kernel
def t61471 : CertTree := (.conflictDup 4 6 8 11)
theorem t61471_ok : checkTreeNode 12 85 10 [1,6,0,3,9,5,0,0,4,8,2] [] [] t61471 = true := by
  decide +kernel
def t61470 : CertTree := (.conflictDup 2 4 8 10)
theorem t61470_ok : checkTreeNode 12 85 10 [1,6,9,3,0,5,0,0,4,8,2] [] [] t61470 = true := by
  decide +kernel
def t61469 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t61469_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,0,0,4,8,2] [9] [] t61469 = true := by
  decide +kernel
def t61468 : CertTree := (.branch false t99379 [(2,t99380),(4,t99381),(6,t99382)])
theorem t61468_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,0,8,4,9,2] [] [] t61468 = true := by
  dsimp only [t61468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99379_ok,t99380_ok,t99381_ok,t99382_ok]
  decide +kernel
def t61467 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61467_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,9,8,4,0,2] [] [] t61467 = true := by
  decide +kernel
def t61466 : CertTree := (.conflictDup 3 5 7 9)
theorem t61466_ok : checkTreeNode 12 85 10 [1,6,0,3,9,5,0,8,4,0,2] [] [] t61466 = true := by
  decide +kernel
def t61465 : CertTree := (.conflictDup 2 4 7 9)
theorem t61465_ok : checkTreeNode 12 85 10 [1,6,9,3,0,5,0,8,4,0,2] [] [] t61465 = true := by
  decide +kernel
def t61464 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t61464_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,0,8,4,0,2] [9] [] t61464 = true := by
  decide +kernel
def t61463 : CertTree := (.conflictDup 5 7 8 10)
theorem t61463_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,8,0,4,9,2] [] [] t61463 = true := by
  decide +kernel
def t61462 : CertTree := (.conflictDup 5 7 7 9)
theorem t61462_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,8,9,4,0,2] [] [] t61462 = true := by
  decide +kernel
def t61461 : CertTree := (.branch false t99375 [(2,t99376),(7,t99377),(9,t99378)])
theorem t61461_ok : checkTreeNode 12 85 10 [1,6,0,3,9,5,8,0,4,0,2] [] [] t61461 = true := by
  dsimp only [t61461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99375_ok,t99376_ok,t99377_ok,t99378_ok]
  decide +kernel
def t61460 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t61460_ok : checkTreeNode 12 85 10 [1,6,9,3,0,5,8,0,4,0,2] [] [] t61460 = true := by
  decide +kernel
def t61459 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t61459_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,8,0,4,0,2] [9] [] t61459 = true := by
  decide +kernel
def t61458 : CertTree := (.conflictDup 3 5 9 11)
theorem t61458_ok : checkTreeNode 12 85 10 [1,6,0,3,8,5,0,0,4,9,2] [] [] t61458 = true := by
  decide +kernel
def t61457 : CertTree := (.conflictDup 4 6 7 9)
theorem t61457_ok : checkTreeNode 12 85 10 [1,6,0,3,8,5,0,9,4,0,2] [] [] t61457 = true := by
  decide +kernel
def t61456 : CertTree := (.branch false t99371 [(2,t99372),(7,t99373),(9,t99374)])
theorem t61456_ok : checkTreeNode 12 85 10 [1,6,0,3,8,5,9,0,4,0,2] [] [] t61456 = true := by
  dsimp only [t61456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99371_ok,t99372_ok,t99373_ok,t99374_ok]
  decide +kernel
def t61455 : CertTree := (.conflictDup 0 3 3 6)
theorem t61455_ok : checkTreeNode 12 85 10 [1,6,9,3,8,5,0,0,4,0,2] [] [] t61455 = true := by
  decide +kernel
def t61454 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t61454_ok : checkTreeNode 12 85 10 [1,6,0,3,8,5,0,0,4,0,2] [9] [] t61454 = true := by
  decide +kernel
def t61453 : CertTree := (.branch false t99366 [(2,t99367),(5,t99368),(6,t99369),(7,t99370)])
theorem t61453_ok : checkTreeNode 12 85 10 [1,6,0,3,5,0,0,0,4,9,2] [] [] t61453 = true := by
  dsimp only [t61453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99366_ok,t99367_ok,t99368_ok,t99369_ok,t99370_ok]
  decide +kernel
def t61452 : CertTree := (.branch false t99361 [(2,t99362),(5,t99363),(6,t99364),(9,t99365)])
theorem t61452_ok : checkTreeNode 12 85 10 [1,6,0,3,5,0,0,9,4,0,2] [] [] t61452 = true := by
  dsimp only [t61452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99361_ok,t99362_ok,t99363_ok,t99364_ok,t99365_ok]
  decide +kernel
def t61451 : CertTree := (.branch false t99356 [(2,t99357),(5,t99358),(7,t99359),(9,t99360)])
theorem t61451_ok : checkTreeNode 12 85 10 [1,6,0,3,5,0,9,0,4,0,2] [] [] t61451 = true := by
  dsimp only [t61451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99356_ok,t99357_ok,t99358_ok,t99359_ok,t99360_ok]
  decide +kernel
def t61450 : CertTree := (.branch false t99351 [(2,t99352),(6,t99353),(7,t99354),(9,t99355)])
theorem t61450_ok : checkTreeNode 12 85 10 [1,6,0,3,5,9,0,0,4,0,2] [] [] t61450 = true := by
  dsimp only [t61450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99351_ok,t99352_ok,t99353_ok,t99354_ok,t99355_ok]
  decide +kernel
def t61449 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t61449_ok : checkTreeNode 12 85 10 [1,6,9,3,5,0,0,0,4,0,2] [] [] t61449 = true := by
  decide +kernel
def t61448 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t61448_ok : checkTreeNode 12 85 10 [1,6,0,3,5,0,0,0,4,0,2] [9] [] t61448 = true := by
  decide +kernel
def t32654 : CertTree := (.branch false t61500 [(2,t61501),(4,t61502),(7,t61503),(9,t61504)])
theorem t32654_ok : checkTreeNode 12 85 9 [1,7,0,3,0,6,5,0,4,0,2] [] [] t32654 = true := by
  dsimp only [t32654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61500_ok,t61501_ok,t61502_ok,t61503_ok,t61504_ok]
  decide +kernel
def t32653 : CertTree := (.advance 3 5 t61499)
theorem t32653_ok : checkTreeNode 12 85 9 [1,7,0,3,6,0,5,0,4,0,2] [] [] t32653 = true := by
  dsimp only [t32653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61499_ok]
  decide +kernel
def t32652 : CertTree := (.branch false t61494 [(2,t61495),(4,t61496),(5,t61497),(7,t61498)])
theorem t32652_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,5,0,4,8,2] [] [] t32652 = true := by
  dsimp only [t32652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61494_ok,t61495_ok,t61496_ok,t61497_ok,t61498_ok]
  decide +kernel
def t32651 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t32651_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,5,8,4,0,2] [] [] t32651 = true := by
  decide +kernel
def t32650 : CertTree := (.branch false t61489 [(2,t61490),(4,t61491),(7,t61492),(9,t61493)])
theorem t32650_ok : checkTreeNode 12 85 9 [1,6,0,3,0,8,5,0,4,0,2] [] [] t32650 = true := by
  dsimp only [t32650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61489_ok,t61490_ok,t61491_ok,t61492_ok,t61493_ok]
  decide +kernel
def t32649 : CertTree := (.branch false t61484 [(2,t61485),(5,t61486),(7,t61487),(9,t61488)])
theorem t32649_ok : checkTreeNode 12 85 9 [1,6,0,3,8,0,5,0,4,0,2] [] [] t32649 = true := by
  dsimp only [t32649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61484_ok,t61485_ok,t61486_ok,t61487_ok,t61488_ok]
  decide +kernel
def t32648 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t32648_ok : checkTreeNode 12 85 9 [1,6,8,3,0,0,5,0,4,0,2] [] [] t32648 = true := by
  decide +kernel
def t32647 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t32647_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,5,0,4,0,2] [8] [] t32647 = true := by
  decide +kernel
def t32646 : CertTree := (.branch false t61479 [(2,t61480),(4,t61481),(6,t61482),(9,t61483)])
theorem t32646_ok : checkTreeNode 12 85 9 [1,7,0,3,0,5,0,6,4,0,2] [] [] t32646 = true := by
  dsimp only [t32646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61479_ok,t61480_ok,t61481_ok,t61482_ok,t61483_ok]
  decide +kernel
def t32645 : CertTree := (.branch false t61474 [(2,t61475),(4,t61476),(7,t61477),(9,t61478)])
theorem t32645_ok : checkTreeNode 12 85 9 [1,7,0,3,0,5,6,0,4,0,2] [] [] t32645 = true := by
  dsimp only [t32645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61474_ok,t61475_ok,t61476_ok,t61477_ok,t61478_ok]
  decide +kernel
def t32644 : CertTree := (.branch false t61469 [(2,t61470),(4,t61471),(6,t61472),(7,t61473)])
theorem t32644_ok : checkTreeNode 12 85 9 [1,6,0,3,0,5,0,0,4,8,2] [] [] t32644 = true := by
  dsimp only [t32644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61469_ok,t61470_ok,t61471_ok,t61472_ok,t61473_ok]
  decide +kernel
def t32643 : CertTree := (.branch false t61464 [(2,t61465),(4,t61466),(6,t61467),(9,t61468)])
theorem t32643_ok : checkTreeNode 12 85 9 [1,6,0,3,0,5,0,8,4,0,2] [] [] t32643 = true := by
  dsimp only [t32643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61464_ok,t61465_ok,t61466_ok,t61467_ok,t61468_ok]
  decide +kernel
def t32642 : CertTree := (.branch false t61459 [(2,t61460),(4,t61461),(7,t61462),(9,t61463)])
theorem t32642_ok : checkTreeNode 12 85 9 [1,6,0,3,0,5,8,0,4,0,2] [] [] t32642 = true := by
  dsimp only [t32642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61459_ok,t61460_ok,t61461_ok,t61462_ok,t61463_ok]
  decide +kernel
def t32641 : CertTree := (.branch false t61454 [(2,t61455),(6,t61456),(7,t61457),(9,t61458)])
theorem t32641_ok : checkTreeNode 12 85 9 [1,6,0,3,8,5,0,0,4,0,2] [] [] t32641 = true := by
  dsimp only [t32641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61454_ok,t61455_ok,t61456_ok,t61457_ok,t61458_ok]
  decide +kernel
def t32640 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t32640_ok : checkTreeNode 12 85 9 [1,6,8,3,0,5,0,0,4,0,2] [] [] t32640 = true := by
  decide +kernel
def t32639 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t32639_ok : checkTreeNode 12 85 9 [1,6,0,3,0,5,0,0,4,0,2] [8] [] t32639 = true := by
  decide +kernel
def t32638 : CertTree := (.branch false t61448 [(2,t61449),(5,t61450),(6,t61451),(7,t61452),(9,t61453)])
theorem t32638_ok : checkTreeNode 12 85 9 [1,6,0,3,5,0,0,0,4,0,2] [] [] t32638 = true := by
  dsimp only [t32638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61448_ok,t61449_ok,t61450_ok,t61451_ok,t61452_ok,t61453_ok]
  decide +kernel
def t16392 : CertTree := (.conflictDup 6 8 8 11)
theorem t16392_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,5,7,4,6,2] [] [] t16392 = true := by
  decide +kernel
def t16391 : CertTree := (.conflictDup 5 7 8 11)
theorem t16391_ok : checkTreeNode 12 85 8 [1,0,0,3,0,7,5,0,4,6,2] [] [] t16391 = true := by
  decide +kernel
def t16390 : CertTree := (.conflictDup 3 5 8 10)
theorem t16390_ok : checkTreeNode 12 85 8 [1,0,0,3,7,0,5,0,4,6,2] [] [] t16390 = true := by
  decide +kernel
def t16389 : CertTree := (.conflictDup 2 4 8 10)
theorem t16389_ok : checkTreeNode 12 85 8 [1,0,7,3,0,0,5,0,4,6,2] [] [] t16389 = true := by
  decide +kernel
def t16388 : CertTree := (.conflictDup 0 2 9 11)
theorem t16388_ok : checkTreeNode 12 85 8 [1,7,0,3,0,0,5,0,4,6,2] [] [] t16388 = true := by
  decide +kernel
def t16387 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t16387_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,5,0,4,6,2] [7] [] t16387 = true := by
  decide +kernel
def t16386 : CertTree := (.conflictDup 5 7 8 10)
theorem t16386_ok : checkTreeNode 12 85 8 [1,0,0,3,0,6,5,0,4,7,2] [] [] t16386 = true := by
  decide +kernel
def t16385 : CertTree := (.conflictDup 5 7 7 9)
theorem t16385_ok : checkTreeNode 12 85 8 [1,0,0,3,0,6,5,7,4,0,2] [] [] t16385 = true := by
  decide +kernel
def t16384 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t16384_ok : checkTreeNode 12 85 8 [1,0,0,3,7,6,5,0,4,0,2] [] [] t16384 = true := by
  decide +kernel
def t16383 : CertTree := (.dual 10002 [(1087,p 0x172d492e4a0e25061e394818a3122082),(435,p 0x5cb524990838d14a4122082),(435,p 0x172d490a1082)] [])
theorem t16383_ok : checkTreeNode 12 85 8 [1,0,7,3,0,6,5,0,4,0,2] [] [] t16383 = true := by
  decide +kernel
def t16382 : CertTree := (.advance 0 2 t32654)
theorem t16382_ok : checkTreeNode 12 85 8 [1,7,0,3,0,6,5,0,4,0,2] [] [] t16382 = true := by
  dsimp only [t16382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32654_ok]
  decide +kernel
def t16381 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t16381_ok : checkTreeNode 12 85 8 [1,0,0,3,0,6,5,0,4,0,2] [7] [] t16381 = true := by
  decide +kernel
def t16380 : CertTree := (.conflictDup 3 5 9 11)
theorem t16380_ok : checkTreeNode 12 85 8 [1,0,0,3,6,0,5,0,4,7,2] [] [] t16380 = true := by
  decide +kernel
def t16379 : CertTree := (.dual 10002 [(531,p 0x172d4916a40b51c99062873106962882),(439,p 0xb96a48b52088e62873106962882),(151,p 0xb96a48a52068c628631048a1082),(19,p 0x172d491a318a18c40a1082),(34,p 0x1729491a318a18c40a1082),(351,p 0x2e529218c60a1082),(215,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t16379_ok : checkTreeNode 12 85 8 [1,0,0,3,6,0,5,7,4,0,2] [] [] t16379 = true := by
  decide +kernel
def t16378 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t16378_ok : checkTreeNode 12 85 8 [1,0,0,3,6,7,5,0,4,0,2] [] [] t16378 = true := by
  decide +kernel
def t16377 : CertTree := (.dual 10002 [(531,p 0x172d492e5a0e4c8314398818c3162882),(439,p 0x172d492e4a0e447314398818c3162882),(151,p 0x2e5a9229081a318a18c40a1082),(19,p 0x2e5a9225081a318a18c40a1082),(15,p 0x2e529225081a318a18c40a1082),(19,p 0x2e529221081a318a18c40a1082),(351,p 0x5ca524421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t16377_ok : checkTreeNode 12 85 8 [1,0,7,3,6,0,5,0,4,0,2] [] [] t16377 = true := by
  decide +kernel
def t16376 : CertTree := (.advance 0 2 t32653)
theorem t16376_ok : checkTreeNode 12 85 8 [1,7,0,3,6,0,5,0,4,0,2] [] [] t16376 = true := by
  dsimp only [t16376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32653_ok]
  decide +kernel
def t16375 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t16375_ok : checkTreeNode 12 85 8 [1,0,0,3,6,0,5,0,4,0,2] [7] [] t16375 = true := by
  decide +kernel
def t16374 : CertTree := (.branch false t32647 [(2,t32648),(4,t32649),(5,t32650),(7,t32651),(9,t32652)])
theorem t16374_ok : checkTreeNode 12 85 8 [1,6,0,3,0,0,5,0,4,0,2] [] [] t16374 = true := by
  dsimp only [t16374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32647_ok,t32648_ok,t32649_ok,t32650_ok,t32651_ok,t32652_ok]
  decide +kernel
def t16373 : CertTree := (.dual 10000 [(417,p 0x2649cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t16373_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,0,7,4,6,2] [] [] t16373 = true := by
  decide +kernel
def t16372 : CertTree := (.conflictDup 5 7 8 11)
theorem t16372_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,7,0,4,6,2] [] [] t16372 = true := by
  decide +kernel
def t16371 : CertTree := (.conflictDup 4 6 8 11)
theorem t16371_ok : checkTreeNode 12 85 8 [1,0,0,3,7,5,0,0,4,6,2] [] [] t16371 = true := by
  decide +kernel
def t16370 : CertTree := (.conflictDup 2 4 8 10)
theorem t16370_ok : checkTreeNode 12 85 8 [1,0,7,3,0,5,0,0,4,6,2] [] [] t16370 = true := by
  decide +kernel
def t16369 : CertTree := (.conflictDup 0 2 9 11)
theorem t16369_ok : checkTreeNode 12 85 8 [1,7,0,3,0,5,0,0,4,6,2] [] [] t16369 = true := by
  decide +kernel
def t16368 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t16368_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,0,0,4,6,2] [7] [] t16368 = true := by
  decide +kernel
def t16367 : CertTree := (.dual 10000 [(417,p 0x2649cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t16367_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,0,6,4,7,2] [] [] t16367 = true := by
  decide +kernel
def t16366 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t16366_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,7,6,4,0,2] [] [] t16366 = true := by
  decide +kernel
def t16365 : CertTree := (.conflictDup 3 5 7 9)
theorem t16365_ok : checkTreeNode 12 85 8 [1,0,0,3,7,5,0,6,4,0,2] [] [] t16365 = true := by
  decide +kernel
def t16364 : CertTree := (.conflictDup 2 4 7 9)
theorem t16364_ok : checkTreeNode 12 85 8 [1,0,7,3,0,5,0,6,4,0,2] [] [] t16364 = true := by
  decide +kernel
def t16363 : CertTree := (.advance 0 2 t32646)
theorem t16363_ok : checkTreeNode 12 85 8 [1,7,0,3,0,5,0,6,4,0,2] [] [] t16363 = true := by
  dsimp only [t16363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32646_ok]
  decide +kernel
def t16362 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc4472906962882),(1,p 0x2e5a922d482641cc3c62905922082),(2,p 0x2e5a922d482241cc3c62904922082),(3,p 0x172d492239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t16362_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,0,6,4,0,2] [7] [] t16362 = true := by
  decide +kernel
def t16361 : CertTree := (.conflictDup 5 7 8 10)
theorem t16361_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,6,0,4,7,2] [] [] t16361 = true := by
  decide +kernel
def t16360 : CertTree := (.conflictDup 5 7 7 9)
theorem t16360_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,6,7,4,0,2] [] [] t16360 = true := by
  decide +kernel
def t16359 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t16359_ok : checkTreeNode 12 85 8 [1,0,0,3,7,5,6,0,4,0,2] [] [] t16359 = true := by
  decide +kernel
def t16358 : CertTree := (.dual 8 [(1,p 0x172d492e4a0e25061e394818a3122082),(1,p 0x2d4a0a1082)] [])
theorem t16358_ok : checkTreeNode 12 85 8 [1,0,7,3,0,5,6,0,4,0,2] [] [] t16358 = true := by
  decide +kernel
def t16357 : CertTree := (.advance 0 2 t32645)
theorem t16357_ok : checkTreeNode 12 85 8 [1,7,0,3,0,5,6,0,4,0,2] [] [] t16357 = true := by
  dsimp only [t16357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32645_ok]
  decide +kernel
def t16356 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t16356_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,6,0,4,0,2] [7] [] t16356 = true := by
  decide +kernel
def t16355 : CertTree := (.branch false t32639 [(2,t32640),(4,t32641),(6,t32642),(7,t32643),(9,t32644)])
theorem t16355_ok : checkTreeNode 12 85 8 [1,6,0,3,0,5,0,0,4,0,2] [] [] t16355 = true := by
  dsimp only [t16355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32639_ok,t32640_ok,t32641_ok,t32642_ok,t32643_ok,t32644_ok]
  decide +kernel
def t16354 : CertTree := (.dual 20 [(1,p 0x5cb41c99062873106962882),(1,p 0x5cb41c88e62873106962882),(2,p 0x18c60a1082)] [])
theorem t16354_ok : checkTreeNode 12 85 8 [1,0,0,3,5,0,6,0,4,7,2] [] [] t16354 = true := by
  decide +kernel
def t16353 : CertTree := (.dual 10002 [(531,p 0x172d4916a40b51c99062873106962882),(439,p 0xb96a48b52088e62873106962882),(151,p 0xb96a48a52068c628631048a1082),(19,p 0x172d491a318a18c40a1082),(34,p 0x1729491a318a18c40a1082),(351,p 0x2e529218c60a1082),(215,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t16353_ok : checkTreeNode 12 85 8 [1,0,0,3,5,0,6,7,4,0,2] [] [] t16353 = true := by
  decide +kernel
def t16352 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t16352_ok : checkTreeNode 12 85 8 [1,0,0,3,5,7,6,0,4,0,2] [] [] t16352 = true := by
  decide +kernel
def t16351 : CertTree := (.dual 10001 [(455,p 0x172d492e5a0e4c8314398818c3162882),(454,p 0xb96a497250722398a18c4122082),(909,p 0x5cb524890838f18c50e1882)] [])
theorem t16351_ok : checkTreeNode 12 85 8 [1,0,7,3,5,0,6,0,4,0,2] [] [] t16351 = true := by
  decide +kernel
def t16350 : CertTree := (.conflictDup 0 2 3 5)
theorem t16350_ok : checkTreeNode 12 85 8 [1,7,0,3,5,0,6,0,4,0,2] [] [] t16350 = true := by
  decide +kernel
def t16349 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t16349_ok : checkTreeNode 12 85 8 [1,0,0,3,5,0,6,0,4,0,2] [7] [] t16349 = true := by
  decide +kernel
def t16348 : CertTree := (.advance 3 5 t32638)
theorem t16348_ok : checkTreeNode 12 85 8 [1,6,0,3,5,0,0,0,4,0,2] [] [] t16348 = true := by
  dsimp only [t16348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32638_ok]
  decide +kernel
def t7597 : CertTree := (.branch false t16387 [(1,t16388),(2,t16389),(4,t16390),(5,t16391),(7,t16392)])
theorem t7597_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,5,0,4,6,2] [] [] t7597 = true := by
  dsimp only [t7597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16387_ok,t16388_ok,t16389_ok,t16390_ok,t16391_ok,t16392_ok]
  decide +kernel
def t7596 : CertTree := (.dual 10001 [(625,p 0x2e5a922d4816a3934472906962882),(156,p 0x2e5a922d4816a3913c62904922082),(313,p 0x172d4916a4113c62904922082),(156,p 0x172d4916a4112c52904922082),(469,p 0x16a50d14a50a1082)] [])
theorem t7596_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,5,6,4,0,2] [] [] t7596 = true := by
  decide +kernel
def t7595 : CertTree := (.branch false t16381 [(1,t16382),(2,t16383),(4,t16384),(7,t16385),(9,t16386)])
theorem t7595_ok : checkTreeNode 12 85 7 [1,0,0,3,0,6,5,0,4,0,2] [] [] t7595 = true := by
  dsimp only [t7595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16381_ok,t16382_ok,t16383_ok,t16384_ok,t16385_ok,t16386_ok]
  decide +kernel
def t7594 : CertTree := (.branch false t16375 [(1,t16376),(2,t16377),(5,t16378),(7,t16379),(9,t16380)])
theorem t7594_ok : checkTreeNode 12 85 7 [1,0,0,3,6,0,5,0,4,0,2] [] [] t7594 = true := by
  dsimp only [t7594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16375_ok,t16376_ok,t16377_ok,t16378_ok,t16379_ok,t16380_ok]
  decide +kernel
def t7593 : CertTree := (.dual 10002 [(728,p 0x2e5a925cb41c99e39481ca3162882),(133,p 0x2e5a925cb41c99e394818a3122082),(464,p 0x172d4926420e3cb14a4122082),(298,p 0x2e5a921cc60a1082)] [])
theorem t7593_ok : checkTreeNode 12 85 7 [1,0,6,3,0,0,5,0,4,0,2] [] [] t7593 = true := by
  decide +kernel
def t7592 : CertTree := (.advance 0 2 t16374)
theorem t7592_ok : checkTreeNode 12 85 7 [1,6,0,3,0,0,5,0,4,0,2] [] [] t7592 = true := by
  dsimp only [t7592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16374_ok]
  decide +kernel
def t7591 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t7591_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,5,0,4,0,2] [6] [] t7591 = true := by
  decide +kernel
def t7590 : CertTree := (.branch false t16368 [(1,t16369),(2,t16370),(4,t16371),(6,t16372),(7,t16373)])
theorem t7590_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,0,0,4,6,2] [] [] t7590 = true := by
  dsimp only [t7590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16368_ok,t16369_ok,t16370_ok,t16371_ok,t16372_ok,t16373_ok]
  decide +kernel
def t7589 : CertTree := (.branch false t16362 [(1,t16363),(2,t16364),(4,t16365),(6,t16366),(9,t16367)])
theorem t7589_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,0,6,4,0,2] [] [] t7589 = true := by
  dsimp only [t7589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16362_ok,t16363_ok,t16364_ok,t16365_ok,t16366_ok,t16367_ok]
  decide +kernel
def t7588 : CertTree := (.branch false t16356 [(1,t16357),(2,t16358),(4,t16359),(7,t16360),(9,t16361)])
theorem t7588_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,6,0,4,0,2] [] [] t7588 = true := by
  dsimp only [t7588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16356_ok,t16357_ok,t16358_ok,t16359_ok,t16360_ok,t16361_ok]
  decide +kernel
def t7587 : CertTree := (.dual 9998 [(485,p 0x2e5a925d724e612728839069a3082),(243,p 0x2e5a925d324e60e72873906962882),(583,p 0xb96a4933c739848a1082),(582,p 0x2e5a9244739c38a1082)] [])
theorem t7587_ok : checkTreeNode 12 85 7 [1,0,0,3,6,5,0,0,4,0,2] [] [] t7587 = true := by
  decide +kernel
def t7586 : CertTree := (.dual 50 [(4,p 0x2e5a925d324e61e394818a3122082),(2,p 0x2e5a925d320e61e314814a3122082),(2,p 0x172d492678e730d14a4122082),(1,p 0xb94a48f1ce60a1082)] [])
theorem t7586_ok : checkTreeNode 12 85 7 [1,0,6,3,0,5,0,0,4,0,2] [] [] t7586 = true := by
  decide +kernel
def t7585 : CertTree := (.advance 0 2 t16355)
theorem t7585_ok : checkTreeNode 12 85 7 [1,6,0,3,0,5,0,0,4,0,2] [] [] t7585 = true := by
  dsimp only [t7585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16355_ok]
  decide +kernel
def t7584 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t7584_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,0,0,4,0,2] [6] [] t7584 = true := by
  decide +kernel
def t7583 : CertTree := (.conflictDup 3 5 9 11)
theorem t7583_ok : checkTreeNode 12 85 7 [1,0,0,3,5,0,0,0,4,6,2] [] [] t7583 = true := by
  decide +kernel
def t7582 : CertTree := (.dual 50 [(4,p 0x2e5a922d482e99062873106962882),(1,p 0x2e5a922d482678c62863105962882),(1,p 0xb96a48f34631438a1082),(1,p 0x16a50f18c60a1082),(3,p 0x5a9418c60a1082)] [])
theorem t7582_ok : checkTreeNode 12 85 7 [1,0,0,3,5,0,0,6,4,0,2] [] [] t7582 = true := by
  decide +kernel
def t7581 : CertTree := (.branch false t16349 [(1,t16350),(2,t16351),(5,t16352),(7,t16353),(9,t16354)])
theorem t7581_ok : checkTreeNode 12 85 7 [1,0,0,3,5,0,6,0,4,0,2] [] [] t7581 = true := by
  dsimp only [t7581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16349_ok,t16350_ok,t16351_ok,t16352_ok,t16353_ok,t16354_ok]
  decide +kernel
def t7580 : CertTree := (.dual 10000 [(323,p 0x2e5a925d724e610728739069a3082),(161,p 0x2e5a925d724e61072873906962882),(322,p 0x2e5a925d324e61072873906962882),(323,p 0xb96a4933c739848a1082),(323,p 0x2e5a9244739c48a1082),(806,p 0x16a5111ce70a1082)] [])
theorem t7580_ok : checkTreeNode 12 85 7 [1,0,0,3,5,6,0,0,4,0,2] [] [] t7580 = true := by
  decide +kernel
def t7579 : CertTree := (.dual 10002 [(531,p 0x2e5a925d74c8314398818c3162882),(439,p 0x2e5a925d3447314398818c3162882),(151,p 0x172d492a79a318a18c40a1082),(19,p 0x172d492679a318a18c40a1082),(15,p 0x1729492679a318a18c40a1082),(19,p 0x1729492279a318a18c40a1082),(351,p 0x2e529244f18c60a1082),(195,p 0x5a9444f18c60a1082),(20,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t7579_ok : checkTreeNode 12 85 7 [1,0,6,3,5,0,0,0,4,0,2] [] [] t7579 = true := by
  decide +kernel
def t7578 : CertTree := (.advance 0 2 t16348)
theorem t7578_ok : checkTreeNode 12 85 7 [1,6,0,3,5,0,0,0,4,0,2] [] [] t7578 = true := by
  dsimp only [t7578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16348_ok]
  decide +kernel
def t7577 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873106962882),(1,p 0x5cb524ba688e62863105922082),(2,p 0x5cb524ba288e62863104922082),(3,p 0x2e5a924513c631438e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t7577_ok : checkTreeNode 12 85 7 [1,0,0,3,5,0,0,0,4,0,2] [6] [] t7577 = true := by
  decide +kernel
def t2942 : CertTree := (.branch false t7591 [(1,t7592),(2,t7593),(4,t7594),(5,t7595),(7,t7596),(9,t7597)])
theorem t2942_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,5,0,4,0,2] [] [] t2942 = true := by
  dsimp only [t2942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7591_ok,t7592_ok,t7593_ok,t7594_ok,t7595_ok,t7596_ok,t7597_ok]
  decide +kernel
def t2941 : CertTree := (.branch false t7584 [(1,t7585),(2,t7586),(4,t7587),(6,t7588),(7,t7589),(9,t7590)])
theorem t2941_ok : checkTreeNode 12 85 6 [1,0,0,3,0,5,0,0,4,0,2] [] [] t2941 = true := by
  dsimp only [t2941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7584_ok,t7585_ok,t7586_ok,t7587_ok,t7588_ok,t7589_ok,t7590_ok]
  decide +kernel
def t2940 : CertTree := (.branch false t7577 [(1,t7578),(2,t7579),(5,t7580),(6,t7581),(7,t7582),(9,t7583)])
theorem t2940_ok : checkTreeNode 12 85 6 [1,0,0,3,5,0,0,0,4,0,2] [] [] t2940 = true := by
  dsimp only [t2940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7577_ok,t7578_ok,t7579_ok,t7580_ok,t7581_ok,t7582_ok,t7583_ok]
  decide +kernel
end Pure12L85
