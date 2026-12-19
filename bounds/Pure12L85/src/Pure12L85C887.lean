import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210832 : CertTree := (.conflictDup 2 4 8 11)
theorem t210832_ok : checkTreeNode 12 85 17 [3,1,16,5,7,6,9,14,11,8,2] [] [] t210832 = true := by
  decide +kernel
def t210831 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210831_ok : checkTreeNode 12 85 17 [3,1,0,5,7,6,9,14,11,8,2] [16] [] t210831 = true := by
  decide +kernel
def t210003 : CertTree := (.branch false t210831 [(2,t210832)])
theorem t210003_ok : checkTreeNode 12 85 16 [3,1,0,5,7,6,9,14,11,8,2] [] [] t210003 = true := by
  dsimp only [t210003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210831_ok,t210832_ok]
  decide +kernel
def t210002 : CertTree := (.conflictDup 0 3 8 11)
theorem t210002_ok : checkTreeNode 12 85 16 [3,1,15,5,7,6,10,14,8,9,2] [] [] t210002 = true := by
  decide +kernel
def t210001 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210001_ok : checkTreeNode 12 85 16 [3,1,0,5,7,6,10,14,8,9,2] [15] [] t210001 = true := by
  decide +kernel
def t207222 : CertTree := (.conflictDup 5 7 7 9)
theorem t207222_ok : checkTreeNode 12 85 15 [3,1,0,5,7,6,14,11,9,8,2] [] [] t207222 = true := by
  decide +kernel
def t207221 : CertTree := (.conflictDup 2 4 8 11)
theorem t207221_ok : checkTreeNode 12 85 15 [3,1,14,5,7,6,0,11,9,8,2] [] [] t207221 = true := by
  decide +kernel
def t207220 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207220_ok : checkTreeNode 12 85 15 [3,1,0,5,7,6,0,11,9,8,2] [14] [] t207220 = true := by
  decide +kernel
def t207219 : CertTree := (.conflictDup 5 7 7 9)
theorem t207219_ok : checkTreeNode 12 85 15 [3,1,0,5,7,6,14,9,11,8,2] [] [] t207219 = true := by
  decide +kernel
def t207218 : CertTree := (.conflictDup 2 4 8 10)
theorem t207218_ok : checkTreeNode 12 85 15 [3,1,14,5,7,6,0,9,11,8,2] [] [] t207218 = true := by
  decide +kernel
def t207217 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207217_ok : checkTreeNode 12 85 15 [3,1,0,5,7,6,0,9,11,8,2] [14] [] t207217 = true := by
  decide +kernel
def t207216 : CertTree := (.advance 5 7 t210003)
theorem t207216_ok : checkTreeNode 12 85 15 [3,1,0,5,7,6,9,14,11,8,2] [] [] t207216 = true := by
  dsimp only [t207216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210003_ok]
  decide +kernel
def t207215 : CertTree := (.conflictDup 2 4 8 10)
theorem t207215_ok : checkTreeNode 12 85 15 [3,1,14,5,7,6,9,0,11,8,2] [] [] t207215 = true := by
  decide +kernel
def t207214 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207214_ok : checkTreeNode 12 85 15 [3,1,0,5,7,6,9,0,11,8,2] [14] [] t207214 = true := by
  decide +kernel
def t207213 : CertTree := (.branch false t210001 [(2,t210002)])
theorem t207213_ok : checkTreeNode 12 85 15 [3,1,0,5,7,6,10,14,8,9,2] [] [] t207213 = true := by
  dsimp only [t207213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210001_ok,t210002_ok]
  decide +kernel
def t207212 : CertTree := (.conflictDup 2 4 8 11)
theorem t207212_ok : checkTreeNode 12 85 15 [3,1,14,5,7,6,10,0,8,9,2] [] [] t207212 = true := by
  decide +kernel
def t207211 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207211_ok : checkTreeNode 12 85 15 [3,1,0,5,7,6,10,0,8,9,2] [14] [] t207211 = true := by
  decide +kernel
def t199422 : CertTree := (.branch false t207220 [(2,t207221),(6,t207222)])
theorem t199422_ok : checkTreeNode 12 85 14 [3,1,0,5,7,6,0,11,9,8,2] [] [] t199422 = true := by
  dsimp only [t199422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207220_ok,t207221_ok,t207222_ok]
  decide +kernel
def t199421 : CertTree := (.branch false t207217 [(2,t207218),(6,t207219)])
theorem t199421_ok : checkTreeNode 12 85 14 [3,1,0,5,7,6,0,9,11,8,2] [] [] t199421 = true := by
  dsimp only [t199421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207217_ok,t207218_ok,t207219_ok]
  decide +kernel
def t199420 : CertTree := (.branch false t207214 [(2,t207215),(7,t207216)])
theorem t199420_ok : checkTreeNode 12 85 14 [3,1,0,5,7,6,9,0,11,8,2] [] [] t199420 = true := by
  dsimp only [t199420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207214_ok,t207215_ok,t207216_ok]
  decide +kernel
def t199419 : CertTree := (.branch false t207211 [(2,t207212),(7,t207213)])
theorem t199419_ok : checkTreeNode 12 85 14 [3,1,0,5,7,6,10,0,8,9,2] [] [] t199419 = true := by
  dsimp only [t199419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207211_ok,t207212_ok,t207213_ok]
  decide +kernel
def t181883 : CertTree := (.conflictDup 5 7 8 11)
theorem t181883_ok : checkTreeNode 12 85 13 [3,1,0,5,8,6,12,10,7,9,2] [] [] t181883 = true := by
  decide +kernel
def t181882 : CertTree := (.conflictDup 1 4 8 11)
theorem t181882_ok : checkTreeNode 12 85 13 [3,1,12,5,8,6,0,10,7,9,2] [] [] t181882 = true := by
  decide +kernel
def t181881 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181881_ok : checkTreeNode 12 85 13 [3,1,0,5,8,6,0,10,7,9,2] [12] [] t181881 = true := by
  decide +kernel
def t181880 : CertTree := (.conflictDup 4 6 7 9)
theorem t181880_ok : checkTreeNode 12 85 13 [3,1,0,5,12,6,9,7,11,8,2] [] [] t181880 = true := by
  decide +kernel
def t181879 : CertTree := (.conflictDup 0 4 8 11)
theorem t181879_ok : checkTreeNode 12 85 13 [3,1,12,5,0,6,9,7,11,8,2] [] [] t181879 = true := by
  decide +kernel
def t181878 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181878_ok : checkTreeNode 12 85 13 [3,1,0,5,0,6,9,7,11,8,2] [12] [] t181878 = true := by
  decide +kernel
def t181877 : CertTree := (.conflictDup 6 8 8 10)
theorem t181877_ok : checkTreeNode 12 85 13 [3,1,0,5,9,6,12,7,11,8,2] [] [] t181877 = true := by
  decide +kernel
def t181876 : CertTree := (.conflictDup 0 4 8 11)
theorem t181876_ok : checkTreeNode 12 85 13 [3,1,12,5,9,6,0,7,11,8,2] [] [] t181876 = true := by
  decide +kernel
def t181875 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181875_ok : checkTreeNode 12 85 13 [3,1,0,5,9,6,0,7,11,8,2] [12] [] t181875 = true := by
  decide +kernel
def t181874 : CertTree := (.conflictDup 3 6 8 10)
theorem t181874_ok : checkTreeNode 12 85 13 [3,1,0,5,9,6,11,7,12,8,2] [] [] t181874 = true := by
  decide +kernel
def t181873 : CertTree := (.conflictDup 1 4 6 8)
theorem t181873_ok : checkTreeNode 12 85 13 [3,1,12,5,9,6,11,7,0,8,2] [] [] t181873 = true := by
  decide +kernel
def t181872 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181872_ok : checkTreeNode 12 85 13 [3,1,0,5,9,6,11,7,0,8,2] [12] [] t181872 = true := by
  decide +kernel
def t181871 : CertTree := (.conflictDup 3 5 8 10)
theorem t181871_ok : checkTreeNode 12 85 13 [3,1,0,5,12,6,7,11,9,8,2] [] [] t181871 = true := by
  decide +kernel
def t181870 : CertTree := (.conflictDup 2 4 8 10)
theorem t181870_ok : checkTreeNode 12 85 13 [3,1,12,5,0,6,7,11,9,8,2] [] [] t181870 = true := by
  decide +kernel
def t181869 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181869_ok : checkTreeNode 12 85 13 [3,1,0,5,0,6,7,11,9,8,2] [12] [] t181869 = true := by
  decide +kernel
def t181868 : CertTree := (.conflictDup 3 7 7 11)
theorem t181868_ok : checkTreeNode 12 85 13 [3,1,0,5,12,6,7,9,11,8,2] [] [] t181868 = true := by
  decide +kernel
def t181867 : CertTree := (.conflictDup 0 4 8 11)
theorem t181867_ok : checkTreeNode 12 85 13 [3,1,12,5,0,6,7,9,11,8,2] [] [] t181867 = true := by
  decide +kernel
def t181866 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181866_ok : checkTreeNode 12 85 13 [3,1,0,5,0,6,7,9,11,8,2] [12] [] t181866 = true := by
  decide +kernel
def t181865 : CertTree := (.conflictDup 6 8 8 10)
theorem t181865_ok : checkTreeNode 12 85 13 [3,1,0,5,9,6,7,12,11,8,2] [] [] t181865 = true := by
  decide +kernel
def t181864 : CertTree := (.conflictDup 0 4 8 11)
theorem t181864_ok : checkTreeNode 12 85 13 [3,1,12,5,9,6,7,0,11,8,2] [] [] t181864 = true := by
  decide +kernel
def t181863 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181863_ok : checkTreeNode 12 85 13 [3,1,0,5,9,6,7,0,11,8,2] [12] [] t181863 = true := by
  decide +kernel
def t181862 : CertTree := (.conflictDup 4 7 8 11)
theorem t181862_ok : checkTreeNode 12 85 13 [3,1,0,5,9,6,7,11,12,8,2] [] [] t181862 = true := by
  decide +kernel
def t181861 : CertTree := (.conflictDup 1 4 6 8)
theorem t181861_ok : checkTreeNode 12 85 13 [3,1,12,5,9,6,7,11,0,8,2] [] [] t181861 = true := by
  decide +kernel
def t181860 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181860_ok : checkTreeNode 12 85 13 [3,1,0,5,9,6,7,11,0,8,2] [12] [] t181860 = true := by
  decide +kernel
def t181859 : CertTree := (.conflictDup 6 8 8 11)
theorem t181859_ok : checkTreeNode 12 85 13 [3,1,0,5,10,6,7,12,8,9,2] [] [] t181859 = true := by
  decide +kernel
def t181858 : CertTree := (.conflictDup 2 4 8 10)
theorem t181858_ok : checkTreeNode 12 85 13 [3,1,12,5,10,6,7,0,8,9,2] [] [] t181858 = true := by
  decide +kernel
def t181857 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181857_ok : checkTreeNode 12 85 13 [3,1,0,5,10,6,7,0,8,9,2] [12] [] t181857 = true := by
  decide +kernel
def t181856 : CertTree := (.advance 4 6 t199422)
theorem t181856_ok : checkTreeNode 12 85 13 [3,1,0,5,7,6,0,11,9,8,2] [] [] t181856 = true := by
  dsimp only [t181856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199422_ok]
  decide +kernel
def t181855 : CertTree := (.advance 4 6 t199421)
theorem t181855_ok : checkTreeNode 12 85 13 [3,1,0,5,7,6,0,9,11,8,2] [] [] t181855 = true := by
  dsimp only [t181855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199421_ok]
  decide +kernel
def t181854 : CertTree := (.advance 4 6 t199420)
theorem t181854_ok : checkTreeNode 12 85 13 [3,1,0,5,7,6,9,0,11,8,2] [] [] t181854 = true := by
  dsimp only [t181854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199420_ok]
  decide +kernel
def t181853 : CertTree := (.advance 4 6 t199419)
theorem t181853_ok : checkTreeNode 12 85 13 [3,1,0,5,7,6,10,0,8,9,2] [] [] t181853 = true := by
  dsimp only [t181853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199419_ok]
  decide +kernel
def t151370 : CertTree := (.conflictDup 5 7 8 11)
theorem t151370_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,11,9,7,8,2] [] [] t151370 = true := by
  decide +kernel
def t151369 : CertTree := (.conflictDup 4 6 8 11)
theorem t151369_ok : checkTreeNode 12 85 12 [3,1,0,5,11,6,0,9,7,8,2] [] [] t151369 = true := by
  decide +kernel
def t151368 : CertTree := (.conflictDup 1 4 8 11)
theorem t151368_ok : checkTreeNode 12 85 12 [3,1,11,5,0,6,0,9,7,8,2] [] [] t151368 = true := by
  decide +kernel
def t151367 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t151367_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,0,9,7,8,2] [11] [] t151367 = true := by
  decide +kernel
def t151366 : CertTree := (.branch false t181881 [(2,t181882),(6,t181883)])
theorem t151366_ok : checkTreeNode 12 85 12 [3,1,0,5,8,6,0,10,7,9,2] [] [] t151366 = true := by
  dsimp only [t151366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181881_ok,t181882_ok,t181883_ok]
  decide +kernel
def t151365 : CertTree := (.conflictDup 5 7 8 10)
theorem t151365_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,11,7,9,8,2] [] [] t151365 = true := by
  decide +kernel
def t151364 : CertTree := (.conflictDup 4 6 8 10)
theorem t151364_ok : checkTreeNode 12 85 12 [3,1,0,5,11,6,0,7,9,8,2] [] [] t151364 = true := by
  decide +kernel
def t151363 : CertTree := (.conflictDup 1 4 8 10)
theorem t151363_ok : checkTreeNode 12 85 12 [3,1,11,5,0,6,0,7,9,8,2] [] [] t151363 = true := by
  decide +kernel
def t151362 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t151362_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,0,7,9,8,2] [11] [] t151362 = true := by
  decide +kernel
def t151361 : CertTree := (.branch false t181878 [(2,t181879),(4,t181880)])
theorem t151361_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,9,7,11,8,2] [] [] t151361 = true := by
  dsimp only [t151361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181878_ok,t181879_ok,t181880_ok]
  decide +kernel
def t151360 : CertTree := (.conflictDup 3 5 6 8)
theorem t151360_ok : checkTreeNode 12 85 12 [3,1,0,5,11,6,9,7,0,8,2] [] [] t151360 = true := by
  decide +kernel
def t151359 : CertTree := (.conflictDup 2 4 6 8)
theorem t151359_ok : checkTreeNode 12 85 12 [3,1,11,5,0,6,9,7,0,8,2] [] [] t151359 = true := by
  decide +kernel
def t151358 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151358_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,9,7,0,8,2] [11] [] t151358 = true := by
  decide +kernel
def t151357 : CertTree := (.branch false t181875 [(2,t181876),(6,t181877)])
theorem t151357_ok : checkTreeNode 12 85 12 [3,1,0,5,9,6,0,7,11,8,2] [] [] t151357 = true := by
  dsimp only [t151357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181875_ok,t181876_ok,t181877_ok]
  decide +kernel
def t151356 : CertTree := (.branch false t181872 [(2,t181873),(8,t181874)])
theorem t151356_ok : checkTreeNode 12 85 12 [3,1,0,5,9,6,11,7,0,8,2] [] [] t151356 = true := by
  dsimp only [t151356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181872_ok,t181873_ok,t181874_ok]
  decide +kernel
def t151355 : CertTree := (.conflictDup 0 3 4 6)
theorem t151355_ok : checkTreeNode 12 85 12 [3,1,11,5,9,6,0,7,0,8,2] [] [] t151355 = true := by
  decide +kernel
def t151354 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151354_ok : checkTreeNode 12 85 12 [3,1,0,5,9,6,0,7,0,8,2] [11] [] t151354 = true := by
  decide +kernel
def t151353 : CertTree := (.branch false t181869 [(2,t181870),(4,t181871)])
theorem t151353_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,7,11,9,8,2] [] [] t151353 = true := by
  dsimp only [t151353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181869_ok,t181870_ok,t181871_ok]
  decide +kernel
def t151352 : CertTree := (.conflictDup 4 6 8 10)
theorem t151352_ok : checkTreeNode 12 85 12 [3,1,0,5,11,6,7,0,9,8,2] [] [] t151352 = true := by
  decide +kernel
def t151351 : CertTree := (.conflictDup 1 4 8 10)
theorem t151351_ok : checkTreeNode 12 85 12 [3,1,11,5,0,6,7,0,9,8,2] [] [] t151351 = true := by
  decide +kernel
def t151350 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t151350_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,7,0,9,8,2] [11] [] t151350 = true := by
  decide +kernel
def t151349 : CertTree := (.branch false t181866 [(2,t181867),(4,t181868)])
theorem t151349_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,7,9,11,8,2] [] [] t151349 = true := by
  dsimp only [t151349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181866_ok,t181867_ok,t181868_ok]
  decide +kernel
def t151348 : CertTree := (.conflictDup 3 5 6 8)
theorem t151348_ok : checkTreeNode 12 85 12 [3,1,0,5,11,6,7,9,0,8,2] [] [] t151348 = true := by
  decide +kernel
def t151347 : CertTree := (.conflictDup 2 4 6 8)
theorem t151347_ok : checkTreeNode 12 85 12 [3,1,11,5,0,6,7,9,0,8,2] [] [] t151347 = true := by
  decide +kernel
def t151346 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151346_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,7,9,0,8,2] [11] [] t151346 = true := by
  decide +kernel
def t151345 : CertTree := (.branch false t181863 [(2,t181864),(7,t181865)])
theorem t151345_ok : checkTreeNode 12 85 12 [3,1,0,5,9,6,7,0,11,8,2] [] [] t151345 = true := by
  dsimp only [t151345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181863_ok,t181864_ok,t181865_ok]
  decide +kernel
def t151344 : CertTree := (.branch false t181860 [(2,t181861),(8,t181862)])
theorem t151344_ok : checkTreeNode 12 85 12 [3,1,0,5,9,6,7,11,0,8,2] [] [] t151344 = true := by
  dsimp only [t151344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181860_ok,t181861_ok,t181862_ok]
  decide +kernel
def t151343 : CertTree := (.conflictDup 0 3 4 6)
theorem t151343_ok : checkTreeNode 12 85 12 [3,1,11,5,9,6,7,0,0,8,2] [] [] t151343 = true := by
  decide +kernel
def t151342 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151342_ok : checkTreeNode 12 85 12 [3,1,0,5,9,6,7,0,0,8,2] [11] [] t151342 = true := by
  decide +kernel
def t151341 : CertTree := (.branch false t181857 [(2,t181858),(7,t181859)])
theorem t151341_ok : checkTreeNode 12 85 12 [3,1,0,5,10,6,7,0,8,9,2] [] [] t151341 = true := by
  dsimp only [t151341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181857_ok,t181858_ok,t181859_ok]
  decide +kernel
def t151340 : CertTree := (.advance 3 5 t181856)
theorem t151340_ok : checkTreeNode 12 85 12 [3,1,0,5,7,6,0,11,9,8,2] [] [] t151340 = true := by
  dsimp only [t151340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181856_ok]
  decide +kernel
def t151339 : CertTree := (.conflictDup 5 7 8 10)
theorem t151339_ok : checkTreeNode 12 85 12 [3,1,0,5,7,6,11,0,9,8,2] [] [] t151339 = true := by
  decide +kernel
def t151338 : CertTree := (.conflictDup 1 4 8 10)
theorem t151338_ok : checkTreeNode 12 85 12 [3,1,11,5,7,6,0,0,9,8,2] [] [] t151338 = true := by
  decide +kernel
def t151337 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t151337_ok : checkTreeNode 12 85 12 [3,1,0,5,7,6,0,0,9,8,2] [11] [] t151337 = true := by
  decide +kernel
def t151336 : CertTree := (.advance 3 5 t181855)
theorem t151336_ok : checkTreeNode 12 85 12 [3,1,0,5,7,6,0,9,11,8,2] [] [] t151336 = true := by
  dsimp only [t151336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181855_ok]
  decide +kernel
def t151335 : CertTree := (.dual 9997 [(833,p 0xb96940b49c4a4c34618830c2),(1667,p 0x4a52)] [])
theorem t151335_ok : checkTreeNode 12 85 12 [3,1,0,5,7,6,11,9,0,8,2] [] [] t151335 = true := by
  decide +kernel
def t151334 : CertTree := (.conflictDup 1 3 3 5)
theorem t151334_ok : checkTreeNode 12 85 12 [3,1,11,5,7,6,0,9,0,8,2] [] [] t151334 = true := by
  decide +kernel
def t151333 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151333_ok : checkTreeNode 12 85 12 [3,1,0,5,7,6,0,9,0,8,2] [11] [] t151333 = true := by
  decide +kernel
def t151332 : CertTree := (.advance 3 5 t181854)
theorem t151332_ok : checkTreeNode 12 85 12 [3,1,0,5,7,6,9,0,11,8,2] [] [] t151332 = true := by
  dsimp only [t151332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181854_ok]
  decide +kernel
def t151331 : CertTree := (.dual 9997 [(833,p 0xb96940b49c4a4c34618830c2),(1667,p 0x4a52)] [])
theorem t151331_ok : checkTreeNode 12 85 12 [3,1,0,5,7,6,9,11,0,8,2] [] [] t151331 = true := by
  decide +kernel
def t151330 : CertTree := (.conflictDup 0 3 5 7)
theorem t151330_ok : checkTreeNode 12 85 12 [3,1,11,5,7,6,9,0,0,8,2] [] [] t151330 = true := by
  decide +kernel
def t151329 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151329_ok : checkTreeNode 12 85 12 [3,1,0,5,7,6,9,0,0,8,2] [11] [] t151329 = true := by
  decide +kernel
def t151328 : CertTree := (.advance 3 5 t181853)
theorem t151328_ok : checkTreeNode 12 85 12 [3,1,0,5,7,6,10,0,8,9,2] [] [] t151328 = true := by
  dsimp only [t151328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181853_ok]
  decide +kernel
def t111704 : CertTree := (.branch false t151367 [(2,t151368),(4,t151369),(6,t151370)])
theorem t111704_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,0,9,7,8,2] [] [] t111704 = true := by
  dsimp only [t111704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151367_ok,t151368_ok,t151369_ok,t151370_ok]
  decide +kernel
def t111703 : CertTree := (.conflictDup 6 8 8 11)
theorem t111703_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,10,8,7,9,2] [] [] t111703 = true := by
  decide +kernel
def t111702 : CertTree := (.conflictDup 4 6 8 10)
theorem t111702_ok : checkTreeNode 12 85 11 [3,1,0,5,10,6,0,8,7,9,2] [] [] t111702 = true := by
  decide +kernel
def t111701 : CertTree := (.conflictDup 1 3 9 11)
theorem t111701_ok : checkTreeNode 12 85 11 [3,1,10,5,0,6,0,8,7,9,2] [] [] t111701 = true := by
  decide +kernel
def t111700 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111700_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,0,8,7,9,2] [10] [] t111700 = true := by
  decide +kernel
def t111699 : CertTree := (.conflictDup 6 8 8 11)
theorem t111699_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,8,10,7,9,2] [] [] t111699 = true := by
  decide +kernel
def t111698 : CertTree := (.conflictDup 4 6 8 10)
theorem t111698_ok : checkTreeNode 12 85 11 [3,1,0,5,10,6,8,0,7,9,2] [] [] t111698 = true := by
  decide +kernel
def t111697 : CertTree := (.conflictDup 1 3 9 11)
theorem t111697_ok : checkTreeNode 12 85 11 [3,1,10,5,0,6,8,0,7,9,2] [] [] t111697 = true := by
  decide +kernel
def t111696 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111696_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,8,0,7,9,2] [10] [] t111696 = true := by
  decide +kernel
def t111695 : CertTree := (.advance 9 11 t151366)
theorem t111695_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,0,10,7,9,2] [] [] t111695 = true := by
  dsimp only [t111695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151366_ok]
  decide +kernel
def t111694 : CertTree := (.conflictDup 5 7 8 10)
theorem t111694_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,10,0,7,9,2] [] [] t111694 = true := by
  decide +kernel
def t111693 : CertTree := (.conflictDup 1 3 9 11)
theorem t111693_ok : checkTreeNode 12 85 11 [3,1,10,5,8,6,0,0,7,9,2] [] [] t111693 = true := by
  decide +kernel
def t111692 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t111692_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,0,0,7,9,2] [10] [] t111692 = true := by
  decide +kernel
def t111691 : CertTree := (.conflictDup 3 6 8 11)
theorem t111691_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,0,9,7,10,2] [] [] t111691 = true := by
  decide +kernel
def t111690 : CertTree := (.conflictDup 5 7 7 9)
theorem t111690_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,10,9,7,0,2] [] [] t111690 = true := by
  decide +kernel
def t111689 : CertTree := (.conflictDup 1 4 7 9)
theorem t111689_ok : checkTreeNode 12 85 11 [3,1,10,5,8,6,0,9,7,0,2] [] [] t111689 = true := by
  decide +kernel
def t111688 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t111688_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,0,9,7,0,2] [10] [] t111688 = true := by
  decide +kernel
def t111687 : CertTree := (.conflictDup 3 6 8 11)
theorem t111687_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,9,0,7,10,2] [] [] t111687 = true := by
  decide +kernel
def t111686 : CertTree := (.conflictDup 3 6 6 8)
theorem t111686_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,9,10,7,0,2] [] [] t111686 = true := by
  decide +kernel
def t111685 : CertTree := (.conflictDup 2 4 5 7)
theorem t111685_ok : checkTreeNode 12 85 11 [3,1,10,5,8,6,9,0,7,0,2] [] [] t111685 = true := by
  decide +kernel
def t111684 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111684_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,9,0,7,0,2] [10] [] t111684 = true := by
  decide +kernel
def t111683 : CertTree := (.branch false t151362 [(2,t151363),(4,t151364),(6,t151365)])
theorem t111683_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,0,7,9,8,2] [] [] t111683 = true := by
  dsimp only [t111683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151362_ok,t151363_ok,t151364_ok,t151365_ok]
  decide +kernel
def t111682 : CertTree := (.branch false t151358 [(2,t151359),(4,t151360),(8,t151361)])
theorem t111682_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,9,7,0,8,2] [] [] t111682 = true := by
  dsimp only [t111682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151358_ok,t151359_ok,t151360_ok,t151361_ok]
  decide +kernel
def t111681 : CertTree := (.branch false t151354 [(2,t151355),(6,t151356),(8,t151357)])
theorem t111681_ok : checkTreeNode 12 85 11 [3,1,0,5,9,6,0,7,0,8,2] [] [] t111681 = true := by
  dsimp only [t111681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151354_ok,t151355_ok,t151356_ok,t151357_ok]
  decide +kernel
def t111680 : CertTree := (.conflictDup 6 8 8 10)
theorem t111680_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,10,7,8,9,2] [] [] t111680 = true := by
  decide +kernel
def t111679 : CertTree := (.conflictDup 3 5 7 9)
theorem t111679_ok : checkTreeNode 12 85 11 [3,1,0,5,10,6,0,7,8,9,2] [] [] t111679 = true := by
  decide +kernel
def t111678 : CertTree := (.conflictDup 1 3 9 11)
theorem t111678_ok : checkTreeNode 12 85 11 [3,1,10,5,0,6,0,7,8,9,2] [] [] t111678 = true := by
  decide +kernel
def t111677 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111677_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,0,7,8,9,2] [10] [] t111677 = true := by
  decide +kernel
def t111676 : CertTree := (.conflictDup 5 8 8 11)
theorem t111676_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,8,7,10,9,2] [] [] t111676 = true := by
  decide +kernel
def t111675 : CertTree := (.conflictDup 3 5 6 8)
theorem t111675_ok : checkTreeNode 12 85 11 [3,1,0,5,10,6,8,7,0,9,2] [] [] t111675 = true := by
  decide +kernel
def t111674 : CertTree := (.conflictDup 1 3 9 11)
theorem t111674_ok : checkTreeNode 12 85 11 [3,1,10,5,0,6,8,7,0,9,2] [] [] t111674 = true := by
  decide +kernel
def t111673 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t111673_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,8,7,0,9,2] [10] [] t111673 = true := by
  decide +kernel
def t111672 : CertTree := (.conflictDup 3 6 8 10)
theorem t111672_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,0,7,10,9,2] [] [] t111672 = true := by
  decide +kernel
def t111671 : CertTree := (.dual 9998 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940b49c4a4c34618830c2)] [])
theorem t111671_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,10,7,0,9,2] [] [] t111671 = true := by
  decide +kernel
def t111670 : CertTree := (.conflictDup 1 3 9 11)
theorem t111670_ok : checkTreeNode 12 85 11 [3,1,10,5,8,6,0,7,0,9,2] [] [] t111670 = true := by
  decide +kernel
def t111669 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t111669_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,0,7,0,9,2] [10] [] t111669 = true := by
  decide +kernel
def t111668 : CertTree := (.conflictDup 3 6 8 10)
theorem t111668_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,0,7,9,10,2] [] [] t111668 = true := by
  decide +kernel
def t111667 : CertTree := (.conflictDup 5 7 7 9)
theorem t111667_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,10,7,9,0,2] [] [] t111667 = true := by
  decide +kernel
def t111666 : CertTree := (.conflictDup 1 4 7 9)
theorem t111666_ok : checkTreeNode 12 85 11 [3,1,10,5,8,6,0,7,9,0,2] [] [] t111666 = true := by
  decide +kernel
def t111665 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t111665_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,0,7,9,0,2] [10] [] t111665 = true := by
  decide +kernel
def t111664 : CertTree := (.branch false t151350 [(2,t151351),(4,t151352),(7,t151353)])
theorem t111664_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,7,0,9,8,2] [] [] t111664 = true := by
  dsimp only [t111664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151350_ok,t151351_ok,t151352_ok,t151353_ok]
  decide +kernel
def t111663 : CertTree := (.branch false t151346 [(2,t151347),(4,t151348),(8,t151349)])
theorem t111663_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,7,9,0,8,2] [] [] t111663 = true := by
  dsimp only [t111663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151346_ok,t151347_ok,t151348_ok,t151349_ok]
  decide +kernel
def t111662 : CertTree := (.branch false t151342 [(2,t151343),(7,t151344),(8,t151345)])
theorem t111662_ok : checkTreeNode 12 85 11 [3,1,0,5,9,6,7,0,0,8,2] [] [] t111662 = true := by
  dsimp only [t111662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151342_ok,t151343_ok,t151344_ok,t151345_ok]
  decide +kernel
def t111661 : CertTree := (.conflictDup 6 8 8 10)
theorem t111661_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,7,10,8,9,2] [] [] t111661 = true := by
  decide +kernel
def t111660 : CertTree := (.advance 9 11 t151341)
theorem t111660_ok : checkTreeNode 12 85 11 [3,1,0,5,10,6,7,0,8,9,2] [] [] t111660 = true := by
  dsimp only [t111660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151341_ok]
  decide +kernel
def t111659 : CertTree := (.conflictDup 1 3 9 11)
theorem t111659_ok : checkTreeNode 12 85 11 [3,1,10,5,0,6,7,0,8,9,2] [] [] t111659 = true := by
  decide +kernel
def t111658 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111658_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,7,0,8,9,2] [10] [] t111658 = true := by
  decide +kernel
def t111657 : CertTree := (.conflictDup 3 6 8 11)
theorem t111657_ok : checkTreeNode 12 85 11 [3,1,0,5,9,6,7,0,8,10,2] [] [] t111657 = true := by
  decide +kernel
def t111656 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t111656_ok : checkTreeNode 12 85 11 [3,1,0,5,9,6,7,10,8,0,2] [] [] t111656 = true := by
  decide +kernel
def t111655 : CertTree := (.conflictDup 2 4 4 6)
theorem t111655_ok : checkTreeNode 12 85 11 [3,1,10,5,9,6,7,0,8,0,2] [] [] t111655 = true := by
  decide +kernel
def t111654 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111654_ok : checkTreeNode 12 85 11 [3,1,0,5,9,6,7,0,8,0,2] [10] [] t111654 = true := by
  decide +kernel
def t111653 : CertTree := (.conflictDup 5 8 8 11)
theorem t111653_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,7,8,10,9,2] [] [] t111653 = true := by
  decide +kernel
def t111652 : CertTree := (.conflictDup 3 5 6 8)
theorem t111652_ok : checkTreeNode 12 85 11 [3,1,0,5,10,6,7,8,0,9,2] [] [] t111652 = true := by
  decide +kernel
def t111651 : CertTree := (.conflictDup 1 3 9 11)
theorem t111651_ok : checkTreeNode 12 85 11 [3,1,10,5,0,6,7,8,0,9,2] [] [] t111651 = true := by
  decide +kernel
def t111650 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t111650_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,7,8,0,9,2] [10] [] t111650 = true := by
  decide +kernel
def t111649 : CertTree := (.branch false t151337 [(2,t151338),(6,t151339),(7,t151340)])
theorem t111649_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,0,0,9,8,2] [] [] t111649 = true := by
  dsimp only [t111649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151337_ok,t151338_ok,t151339_ok,t151340_ok]
  decide +kernel
def t111648 : CertTree := (.branch false t151333 [(2,t151334),(6,t151335),(8,t151336)])
theorem t111648_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,0,9,0,8,2] [] [] t111648 = true := by
  dsimp only [t111648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151333_ok,t151334_ok,t151335_ok,t151336_ok]
  decide +kernel
def t111647 : CertTree := (.branch false t151329 [(2,t151330),(7,t151331),(8,t151332)])
theorem t111647_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,9,0,0,8,2] [] [] t111647 = true := by
  dsimp only [t111647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151329_ok,t151330_ok,t151331_ok,t151332_ok]
  decide +kernel
def t111646 : CertTree := (.conflictDup 3 6 7 9)
theorem t111646_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,0,10,8,9,2] [] [] t111646 = true := by
  decide +kernel
def t111645 : CertTree := (.advance 9 11 t151328)
theorem t111645_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,10,0,8,9,2] [] [] t111645 = true := by
  dsimp only [t111645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151328_ok]
  decide +kernel
def t111644 : CertTree := (.conflictDup 1 3 9 11)
theorem t111644_ok : checkTreeNode 12 85 11 [3,1,10,5,7,6,0,0,8,9,2] [] [] t111644 = true := by
  decide +kernel
def t111643 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t111643_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,0,0,8,9,2] [10] [] t111643 = true := by
  decide +kernel
def t111642 : CertTree := (.conflictDup 3 5 9 11)
theorem t111642_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,0,9,8,10,2] [] [] t111642 = true := by
  decide +kernel
def t111641 : CertTree := (.dual 9998 [(333,p 0xb96a48b5205a8e34518828c2),(667,p 0x5cb5245a902c418820c2),(333,p 0x5cb5245a9024418820c2),(667,p 0x5a94)] [])
theorem t111641_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,10,9,8,0,2] [] [] t111641 = true := by
  decide +kernel
def t111640 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t111640_ok : checkTreeNode 12 85 11 [3,1,10,5,7,6,0,9,8,0,2] [] [] t111640 = true := by
  decide +kernel
def t111639 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t111639_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,0,9,8,0,2] [10] [] t111639 = true := by
  decide +kernel
def t111638 : CertTree := (.conflictDup 3 5 9 11)
theorem t111638_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,9,0,8,10,2] [] [] t111638 = true := by
  decide +kernel
def t111637 : CertTree := (.conflictDup 3 6 7 9)
theorem t111637_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,9,10,8,0,2] [] [] t111637 = true := by
  decide +kernel
def t111636 : CertTree := (.conflictDup 2 4 5 7)
theorem t111636_ok : checkTreeNode 12 85 11 [3,1,10,5,7,6,9,0,8,0,2] [] [] t111636 = true := by
  decide +kernel
def t111635 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111635_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,9,0,8,0,2] [10] [] t111635 = true := by
  decide +kernel
def t111634 : CertTree := (.conflictDup 3 6 7 9)
theorem t111634_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,0,8,10,9,2] [] [] t111634 = true := by
  decide +kernel
def t111633 : CertTree := (.conflictDup 3 6 6 8)
theorem t111633_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,10,8,0,9,2] [] [] t111633 = true := by
  decide +kernel
def t111632 : CertTree := (.conflictDup 1 3 9 11)
theorem t111632_ok : checkTreeNode 12 85 11 [3,1,10,5,7,6,0,8,0,9,2] [] [] t111632 = true := by
  decide +kernel
def t111631 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t111631_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,0,8,0,9,2] [10] [] t111631 = true := by
  decide +kernel
def t111630 : CertTree := (.conflictDup 3 5 9 11)
theorem t111630_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,0,8,9,10,2] [] [] t111630 = true := by
  decide +kernel
def t111629 : CertTree := (.conflictDup 3 6 6 8)
theorem t111629_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,10,8,9,0,2] [] [] t111629 = true := by
  decide +kernel
def t111628 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t111628_ok : checkTreeNode 12 85 11 [3,1,10,5,7,6,0,8,9,0,2] [] [] t111628 = true := by
  decide +kernel
def t111627 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t111627_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,0,8,9,0,2] [10] [] t111627 = true := by
  decide +kernel
def t111626 : CertTree := (.conflictDup 4 7 8 11)
theorem t111626_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,8,0,10,9,2] [] [] t111626 = true := by
  decide +kernel
def t111625 : CertTree := (.conflictDup 3 6 6 8)
theorem t111625_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,8,10,0,9,2] [] [] t111625 = true := by
  decide +kernel
def t111624 : CertTree := (.conflictDup 1 3 9 11)
theorem t111624_ok : checkTreeNode 12 85 11 [3,1,10,5,7,6,8,0,0,9,2] [] [] t111624 = true := by
  decide +kernel
def t111623 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t111623_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,8,0,0,9,2] [10] [] t111623 = true := by
  decide +kernel
def t111622 : CertTree := (.conflictDup 3 5 9 11)
theorem t111622_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,8,0,9,10,2] [] [] t111622 = true := by
  decide +kernel
def t111621 : CertTree := (.conflictDup 3 6 6 8)
theorem t111621_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,8,10,9,0,2] [] [] t111621 = true := by
  decide +kernel
def t111620 : CertTree := (.conflictDup 0 3 5 7)
theorem t111620_ok : checkTreeNode 12 85 11 [3,1,10,5,7,6,8,0,9,0,2] [] [] t111620 = true := by
  decide +kernel
def t111619 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111619_ok : checkTreeNode 12 85 11 [3,1,0,5,7,6,8,0,9,0,2] [10] [] t111619 = true := by
  decide +kernel
def t73294 : CertTree := (.advance 9 11 t111704)
theorem t73294_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,0,9,7,8,2] [] [] t73294 = true := by
  dsimp only [t73294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111704_ok]
  decide +kernel
def t73293 : CertTree := (.conflictDup 5 7 8 10)
theorem t73293_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,9,0,7,8,2] [] [] t73293 = true := by
  decide +kernel
def t73292 : CertTree := (.conflictDup 4 6 8 10)
theorem t73292_ok : checkTreeNode 12 85 10 [3,1,0,5,9,6,0,0,7,8,2] [] [] t73292 = true := by
  decide +kernel
def t73291 : CertTree := (.conflictDup 1 3 9 11)
theorem t73291_ok : checkTreeNode 12 85 10 [3,1,9,5,0,6,0,0,7,8,2] [] [] t73291 = true := by
  decide +kernel
def t73290 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t73290_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,0,0,7,8,2] [9] [] t73290 = true := by
  decide +kernel
def t73289 : CertTree := (.branch false t111700 [(2,t111701),(4,t111702),(6,t111703)])
theorem t73289_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,0,8,7,9,2] [] [] t73289 = true := by
  dsimp only [t73289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111700_ok,t111701_ok,t111702_ok,t111703_ok]
  decide +kernel
def t73288 : CertTree := (.conflictDup 5 7 7 9)
theorem t73288_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,9,8,7,0,2] [] [] t73288 = true := by
  decide +kernel
def t73287 : CertTree := (.conflictDup 4 6 7 9)
theorem t73287_ok : checkTreeNode 12 85 10 [3,1,0,5,9,6,0,8,7,0,2] [] [] t73287 = true := by
  decide +kernel
def t73286 : CertTree := (.conflictDup 1 4 7 9)
theorem t73286_ok : checkTreeNode 12 85 10 [3,1,9,5,0,6,0,8,7,0,2] [] [] t73286 = true := by
  decide +kernel
def t73285 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t73285_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,0,8,7,0,2] [9] [] t73285 = true := by
  decide +kernel
def t73284 : CertTree := (.branch false t111696 [(2,t111697),(4,t111698),(7,t111699)])
theorem t73284_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,8,0,7,9,2] [] [] t73284 = true := by
  dsimp only [t73284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111696_ok,t111697_ok,t111698_ok,t111699_ok]
  decide +kernel
def t73283 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t73283_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,8,9,7,0,2] [] [] t73283 = true := by
  decide +kernel
def t73282 : CertTree := (.conflictDup 3 5 5 7)
theorem t73282_ok : checkTreeNode 12 85 10 [3,1,0,5,9,6,8,0,7,0,2] [] [] t73282 = true := by
  decide +kernel
def t73281 : CertTree := (.conflictDup 2 4 5 7)
theorem t73281_ok : checkTreeNode 12 85 10 [3,1,9,5,0,6,8,0,7,0,2] [] [] t73281 = true := by
  decide +kernel
def t73280 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t73280_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,8,0,7,0,2] [9] [] t73280 = true := by
  decide +kernel
def t73279 : CertTree := (.branch false t111692 [(2,t111693),(6,t111694),(7,t111695)])
theorem t73279_ok : checkTreeNode 12 85 10 [3,1,0,5,8,6,0,0,7,9,2] [] [] t73279 = true := by
  dsimp only [t73279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111692_ok,t111693_ok,t111694_ok,t111695_ok]
  decide +kernel
def t73278 : CertTree := (.branch false t111688 [(2,t111689),(6,t111690),(9,t111691)])
theorem t73278_ok : checkTreeNode 12 85 10 [3,1,0,5,8,6,0,9,7,0,2] [] [] t73278 = true := by
  dsimp only [t73278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111688_ok,t111689_ok,t111690_ok,t111691_ok]
  decide +kernel
def t73277 : CertTree := (.branch false t111684 [(2,t111685),(7,t111686),(9,t111687)])
theorem t73277_ok : checkTreeNode 12 85 10 [3,1,0,5,8,6,9,0,7,0,2] [] [] t73277 = true := by
  dsimp only [t73277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111684_ok,t111685_ok,t111686_ok,t111687_ok]
  decide +kernel
def t73276 : CertTree := (.conflictDup 2 4 4 6)
theorem t73276_ok : checkTreeNode 12 85 10 [3,1,9,5,8,6,0,0,7,0,2] [] [] t73276 = true := by
  decide +kernel
def t73275 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t73275_ok : checkTreeNode 12 85 10 [3,1,0,5,8,6,0,0,7,0,2] [9] [] t73275 = true := by
  decide +kernel
def t73274 : CertTree := (.advance 9 11 t111683)
theorem t73274_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,0,7,9,8,2] [] [] t73274 = true := by
  dsimp only [t73274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111683_ok]
  decide +kernel
def t73273 : CertTree := (.advance 9 11 t111682)
theorem t73273_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,9,7,0,8,2] [] [] t73273 = true := by
  dsimp only [t73273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111682_ok]
  decide +kernel
def t73272 : CertTree := (.advance 9 11 t111681)
theorem t73272_ok : checkTreeNode 12 85 10 [3,1,0,5,9,6,0,7,0,8,2] [] [] t73272 = true := by
  dsimp only [t73272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111681_ok]
  decide +kernel
def t73271 : CertTree := (.conflictDup 1 3 9 11)
theorem t73271_ok : checkTreeNode 12 85 10 [3,1,9,5,0,6,0,7,0,8,2] [] [] t73271 = true := by
  decide +kernel
def t73270 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t73270_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,0,7,0,8,2] [9] [] t73270 = true := by
  decide +kernel
def t73269 : CertTree := (.branch false t111677 [(2,t111678),(4,t111679),(6,t111680)])
theorem t73269_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,0,7,8,9,2] [] [] t73269 = true := by
  dsimp only [t73269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111677_ok,t111678_ok,t111679_ok,t111680_ok]
  decide +kernel
def t73268 : CertTree := (.conflictDup 5 7 7 9)
theorem t73268_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,9,7,8,0,2] [] [] t73268 = true := by
  decide +kernel
def t73267 : CertTree := (.conflictDup 4 6 7 9)
theorem t73267_ok : checkTreeNode 12 85 10 [3,1,0,5,9,6,0,7,8,0,2] [] [] t73267 = true := by
  decide +kernel
def t73266 : CertTree := (.conflictDup 1 4 7 9)
theorem t73266_ok : checkTreeNode 12 85 10 [3,1,9,5,0,6,0,7,8,0,2] [] [] t73266 = true := by
  decide +kernel
def t73265 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t73265_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,0,7,8,0,2] [9] [] t73265 = true := by
  decide +kernel
def t73264 : CertTree := (.branch false t111673 [(2,t111674),(4,t111675),(8,t111676)])
theorem t73264_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,8,7,0,9,2] [] [] t73264 = true := by
  dsimp only [t73264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111673_ok,t111674_ok,t111675_ok,t111676_ok]
  decide +kernel
def t73263 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73263_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,8,7,9,0,2] [] [] t73263 = true := by
  decide +kernel
def t73262 : CertTree := (.conflictDup 4 6 6 8)
theorem t73262_ok : checkTreeNode 12 85 10 [3,1,0,5,9,6,8,7,0,0,2] [] [] t73262 = true := by
  decide +kernel
def t73261 : CertTree := (.conflictDup 1 4 6 8)
theorem t73261_ok : checkTreeNode 12 85 10 [3,1,9,5,0,6,8,7,0,0,2] [] [] t73261 = true := by
  decide +kernel
def t73260 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t73260_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,8,7,0,0,2] [9] [] t73260 = true := by
  decide +kernel
def t73259 : CertTree := (.branch false t111669 [(2,t111670),(6,t111671),(8,t111672)])
theorem t73259_ok : checkTreeNode 12 85 10 [3,1,0,5,8,6,0,7,0,9,2] [] [] t73259 = true := by
  dsimp only [t73259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111669_ok,t111670_ok,t111671_ok,t111672_ok]
  decide +kernel
def t73258 : CertTree := (.branch false t111665 [(2,t111666),(6,t111667),(9,t111668)])
theorem t73258_ok : checkTreeNode 12 85 10 [3,1,0,5,8,6,0,7,9,0,2] [] [] t73258 = true := by
  dsimp only [t73258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111665_ok,t111666_ok,t111667_ok,t111668_ok]
  decide +kernel
def t73257 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t73257_ok : checkTreeNode 12 85 10 [3,1,0,5,8,6,9,7,0,0,2] [] [] t73257 = true := by
  decide +kernel
def t73256 : CertTree := (.conflictDup 2 4 4 6)
theorem t73256_ok : checkTreeNode 12 85 10 [3,1,9,5,8,6,0,7,0,0,2] [] [] t73256 = true := by
  decide +kernel
def t73255 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t73255_ok : checkTreeNode 12 85 10 [3,1,0,5,8,6,0,7,0,0,2] [9] [] t73255 = true := by
  decide +kernel
def t73254 : CertTree := (.advance 9 11 t111664)
theorem t73254_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,7,0,9,8,2] [] [] t73254 = true := by
  dsimp only [t73254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111664_ok]
  decide +kernel
def t73253 : CertTree := (.advance 9 11 t111663)
theorem t73253_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,7,9,0,8,2] [] [] t73253 = true := by
  dsimp only [t73253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111663_ok]
  decide +kernel
def t73252 : CertTree := (.advance 9 11 t111662)
theorem t73252_ok : checkTreeNode 12 85 10 [3,1,0,5,9,6,7,0,0,8,2] [] [] t73252 = true := by
  dsimp only [t73252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111662_ok]
  decide +kernel
def t73251 : CertTree := (.conflictDup 1 3 9 11)
theorem t73251_ok : checkTreeNode 12 85 10 [3,1,9,5,0,6,7,0,0,8,2] [] [] t73251 = true := by
  decide +kernel
def t73250 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t73250_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,7,0,0,8,2] [9] [] t73250 = true := by
  decide +kernel
def t73249 : CertTree := (.branch false t111658 [(2,t111659),(4,t111660),(7,t111661)])
theorem t73249_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,7,0,8,9,2] [] [] t73249 = true := by
  dsimp only [t73249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111658_ok,t111659_ok,t111660_ok,t111661_ok]
  decide +kernel
def t73248 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t73248_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,7,9,8,0,2] [] [] t73248 = true := by
  decide +kernel
def t73247 : CertTree := (.branch false t111654 [(2,t111655),(7,t111656),(9,t111657)])
theorem t73247_ok : checkTreeNode 12 85 10 [3,1,0,5,9,6,7,0,8,0,2] [] [] t73247 = true := by
  dsimp only [t73247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111654_ok,t111655_ok,t111656_ok,t111657_ok]
  decide +kernel
def t73246 : CertTree := (.conflictDup 0 3 5 7)
theorem t73246_ok : checkTreeNode 12 85 10 [3,1,9,5,0,6,7,0,8,0,2] [] [] t73246 = true := by
  decide +kernel
def t73245 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t73245_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,7,0,8,0,2] [9] [] t73245 = true := by
  decide +kernel
def t73244 : CertTree := (.branch false t111650 [(2,t111651),(4,t111652),(8,t111653)])
theorem t73244_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,7,8,0,9,2] [] [] t73244 = true := by
  dsimp only [t73244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111650_ok,t111651_ok,t111652_ok,t111653_ok]
  decide +kernel
def t73243 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73243_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,7,8,9,0,2] [] [] t73243 = true := by
  decide +kernel
def t73242 : CertTree := (.conflictDup 4 6 6 8)
theorem t73242_ok : checkTreeNode 12 85 10 [3,1,0,5,9,6,7,8,0,0,2] [] [] t73242 = true := by
  decide +kernel
def t73241 : CertTree := (.conflictDup 1 4 6 8)
theorem t73241_ok : checkTreeNode 12 85 10 [3,1,9,5,0,6,7,8,0,0,2] [] [] t73241 = true := by
  decide +kernel
def t73240 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t73240_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,7,8,0,0,2] [9] [] t73240 = true := by
  decide +kernel
def t73239 : CertTree := (.advance 9 11 t111649)
theorem t73239_ok : checkTreeNode 12 85 10 [3,1,0,5,7,6,0,0,9,8,2] [] [] t73239 = true := by
  dsimp only [t73239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111649_ok]
  decide +kernel
def t73238 : CertTree := (.advance 9 11 t111648)
theorem t73238_ok : checkTreeNode 12 85 10 [3,1,0,5,7,6,0,9,0,8,2] [] [] t73238 = true := by
  dsimp only [t73238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111648_ok]
  decide +kernel
def t73237 : CertTree := (.advance 9 11 t111647)
theorem t73237_ok : checkTreeNode 12 85 10 [3,1,0,5,7,6,9,0,0,8,2] [] [] t73237 = true := by
  dsimp only [t73237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111647_ok]
  decide +kernel
def t73236 : CertTree := (.conflictDup 1 3 9 11)
theorem t73236_ok : checkTreeNode 12 85 10 [3,1,9,5,7,6,0,0,0,8,2] [] [] t73236 = true := by
  decide +kernel
def t73235 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t73235_ok : checkTreeNode 12 85 10 [3,1,0,5,7,6,0,0,0,8,2] [9] [] t73235 = true := by
  decide +kernel
def t73234 : CertTree := (.branch false t111643 [(2,t111644),(6,t111645),(7,t111646)])
theorem t73234_ok : checkTreeNode 12 85 10 [3,1,0,5,7,6,0,0,8,9,2] [] [] t73234 = true := by
  dsimp only [t73234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111643_ok,t111644_ok,t111645_ok,t111646_ok]
  decide +kernel
def t73233 : CertTree := (.branch false t111639 [(2,t111640),(6,t111641),(9,t111642)])
theorem t73233_ok : checkTreeNode 12 85 10 [3,1,0,5,7,6,0,9,8,0,2] [] [] t73233 = true := by
  dsimp only [t73233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111639_ok,t111640_ok,t111641_ok,t111642_ok]
  decide +kernel
def t73232 : CertTree := (.branch false t111635 [(2,t111636),(7,t111637),(9,t111638)])
theorem t73232_ok : checkTreeNode 12 85 10 [3,1,0,5,7,6,9,0,8,0,2] [] [] t73232 = true := by
  dsimp only [t73232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111635_ok,t111636_ok,t111637_ok,t111638_ok]
  decide +kernel
def t73231 : CertTree := (.conflictDup 0 3 4 6)
theorem t73231_ok : checkTreeNode 12 85 10 [3,1,9,5,7,6,0,0,8,0,2] [] [] t73231 = true := by
  decide +kernel
def t73230 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t73230_ok : checkTreeNode 12 85 10 [3,1,0,5,7,6,0,0,8,0,2] [9] [] t73230 = true := by
  decide +kernel
def t73229 : CertTree := (.branch false t111631 [(2,t111632),(6,t111633),(8,t111634)])
theorem t73229_ok : checkTreeNode 12 85 10 [3,1,0,5,7,6,0,8,0,9,2] [] [] t73229 = true := by
  dsimp only [t73229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111631_ok,t111632_ok,t111633_ok,t111634_ok]
  decide +kernel
def t73228 : CertTree := (.branch false t111627 [(2,t111628),(6,t111629),(9,t111630)])
theorem t73228_ok : checkTreeNode 12 85 10 [3,1,0,5,7,6,0,8,9,0,2] [] [] t73228 = true := by
  dsimp only [t73228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111627_ok,t111628_ok,t111629_ok,t111630_ok]
  decide +kernel
def t73227 : CertTree := (.dual 10000 [(81,p 0x2eb96940b49c4a4c34618830c2),(651,p 0x2eb96940b49c4a4c34518828c2),(81,p 0x175cb4a04a4e34518828c2),(163,p 0x175cb4a04a4e2c418820c2),(81,p 0xbae52502c418820c2),(163,p 0x2e5a52)] [])
theorem t73227_ok : checkTreeNode 12 85 10 [3,1,0,5,7,6,9,8,0,0,2] [] [] t73227 = true := by
  decide +kernel
def t73226 : CertTree := (.conflictDup 0 3 4 6)
theorem t73226_ok : checkTreeNode 12 85 10 [3,1,9,5,7,6,0,8,0,0,2] [] [] t73226 = true := by
  decide +kernel
def t73225 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t73225_ok : checkTreeNode 12 85 10 [3,1,0,5,7,6,0,8,0,0,2] [9] [] t73225 = true := by
  decide +kernel
def t73224 : CertTree := (.branch false t111623 [(2,t111624),(7,t111625),(8,t111626)])
theorem t73224_ok : checkTreeNode 12 85 10 [3,1,0,5,7,6,8,0,0,9,2] [] [] t73224 = true := by
  dsimp only [t73224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111623_ok,t111624_ok,t111625_ok,t111626_ok]
  decide +kernel
def t73223 : CertTree := (.branch false t111619 [(2,t111620),(7,t111621),(9,t111622)])
theorem t73223_ok : checkTreeNode 12 85 10 [3,1,0,5,7,6,8,0,9,0,2] [] [] t73223 = true := by
  dsimp only [t73223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111619_ok,t111620_ok,t111621_ok,t111622_ok]
  decide +kernel
def t73222 : CertTree := (.dual 10000 [(81,p 0x2eb96940b49c4a4c34618830c2),(651,p 0x2eb96940b49c4a4c34518828c2),(81,p 0x175cb4a04a4e34518828c2),(163,p 0x175cb4a04a4e2c418820c2),(81,p 0xbae52502c418820c2),(163,p 0x2e5a52)] [])
theorem t73222_ok : checkTreeNode 12 85 10 [3,1,0,5,7,6,8,9,0,0,2] [] [] t73222 = true := by
  decide +kernel
def t73221 : CertTree := (.conflictDup 2 4 5 7)
theorem t73221_ok : checkTreeNode 12 85 10 [3,1,9,5,7,6,8,0,0,0,2] [] [] t73221 = true := by
  decide +kernel
def t73220 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t73220_ok : checkTreeNode 12 85 10 [3,1,0,5,7,6,8,0,0,0,2] [9] [] t73220 = true := by
  decide +kernel
def t39548 : CertTree := (.branch false t73290 [(2,t73291),(4,t73292),(6,t73293),(7,t73294)])
theorem t39548_ok : checkTreeNode 12 85 9 [3,1,0,5,0,6,0,0,7,8,2] [] [] t39548 = true := by
  dsimp only [t39548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73290_ok,t73291_ok,t73292_ok,t73293_ok,t73294_ok]
  decide +kernel
def t39547 : CertTree := (.branch false t73285 [(2,t73286),(4,t73287),(6,t73288),(9,t73289)])
theorem t39547_ok : checkTreeNode 12 85 9 [3,1,0,5,0,6,0,8,7,0,2] [] [] t39547 = true := by
  dsimp only [t39547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73285_ok,t73286_ok,t73287_ok,t73288_ok,t73289_ok]
  decide +kernel
def t39546 : CertTree := (.branch false t73280 [(2,t73281),(4,t73282),(7,t73283),(9,t73284)])
theorem t39546_ok : checkTreeNode 12 85 9 [3,1,0,5,0,6,8,0,7,0,2] [] [] t39546 = true := by
  dsimp only [t39546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73280_ok,t73281_ok,t73282_ok,t73283_ok,t73284_ok]
  decide +kernel
def t39545 : CertTree := (.branch false t73275 [(2,t73276),(6,t73277),(7,t73278),(9,t73279)])
theorem t39545_ok : checkTreeNode 12 85 9 [3,1,0,5,8,6,0,0,7,0,2] [] [] t39545 = true := by
  dsimp only [t39545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73275_ok,t73276_ok,t73277_ok,t73278_ok,t73279_ok]
  decide +kernel
def t39544 : CertTree := (.dual 10000 [(64,p 0x172d492e990730f18a40c51852882942),(1019,p 0x5cb524ba641cc3c62902946),(63,p 0x5cb5249a641cc3c62902946),(128,p 0x2e5a924d120e61e2948),(382,p 0x2e5a924511ce61a2948),(382,p 0x5a9444739c314a),(64,p 0x529444739c314a),(382,p 0x529444739c294a)] [])
theorem t39544_ok : checkTreeNode 12 85 9 [3,1,8,5,0,6,0,0,7,0,2] [] [] t39544 = true := by
  decide +kernel
def t39543 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t39543_ok : checkTreeNode 12 85 9 [3,1,0,5,0,6,0,0,7,0,2] [8] [] t39543 = true := by
  decide +kernel
def t39542 : CertTree := (.branch false t73270 [(2,t73271),(4,t73272),(6,t73273),(8,t73274)])
theorem t39542_ok : checkTreeNode 12 85 9 [3,1,0,5,0,6,0,7,0,8,2] [] [] t39542 = true := by
  dsimp only [t39542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73270_ok,t73271_ok,t73272_ok,t73273_ok,t73274_ok]
  decide +kernel
def t39541 : CertTree := (.branch false t73265 [(2,t73266),(4,t73267),(6,t73268),(9,t73269)])
theorem t39541_ok : checkTreeNode 12 85 9 [3,1,0,5,0,6,0,7,8,0,2] [] [] t39541 = true := by
  dsimp only [t39541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73265_ok,t73266_ok,t73267_ok,t73268_ok,t73269_ok]
  decide +kernel
def t39540 : CertTree := (.branch false t73260 [(2,t73261),(4,t73262),(8,t73263),(9,t73264)])
theorem t39540_ok : checkTreeNode 12 85 9 [3,1,0,5,0,6,8,7,0,0,2] [] [] t39540 = true := by
  dsimp only [t39540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73260_ok,t73261_ok,t73262_ok,t73263_ok,t73264_ok]
  decide +kernel
def t39539 : CertTree := (.branch false t73255 [(2,t73256),(6,t73257),(8,t73258),(9,t73259)])
theorem t39539_ok : checkTreeNode 12 85 9 [3,1,0,5,8,6,0,7,0,0,2] [] [] t39539 = true := by
  dsimp only [t39539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73255_ok,t73256_ok,t73257_ok,t73258_ok,t73259_ok]
  decide +kernel
def t39538 : CertTree := (.dual 10000 [(64,p 0x175cb4a0990730f18a40c51852882942),(1019,p 0x5d72d282641cc3c62902946),(63,p 0x5d725282641cc3c62902946),(128,p 0x2eb92941120e61e2948),(382,p 0xb9694911ce61a2948),(382,p 0xb92948739c314a),(64,p 0xa92948739c314a),(382,p 0x14a50739c294a)] [])
theorem t39538_ok : checkTreeNode 12 85 9 [3,1,8,5,0,6,0,7,0,0,2] [] [] t39538 = true := by
  decide +kernel
def t39537 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t39537_ok : checkTreeNode 12 85 9 [3,1,0,5,0,6,0,7,0,0,2] [8] [] t39537 = true := by
  decide +kernel
def t39536 : CertTree := (.branch false t73250 [(2,t73251),(4,t73252),(7,t73253),(8,t73254)])
theorem t39536_ok : checkTreeNode 12 85 9 [3,1,0,5,0,6,7,0,0,8,2] [] [] t39536 = true := by
  dsimp only [t39536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73250_ok,t73251_ok,t73252_ok,t73253_ok,t73254_ok]
  decide +kernel
def t39535 : CertTree := (.branch false t73245 [(2,t73246),(4,t73247),(7,t73248),(9,t73249)])
theorem t39535_ok : checkTreeNode 12 85 9 [3,1,0,5,0,6,7,0,8,0,2] [] [] t39535 = true := by
  dsimp only [t39535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73245_ok,t73246_ok,t73247_ok,t73248_ok,t73249_ok]
  decide +kernel
def t39534 : CertTree := (.branch false t73240 [(2,t73241),(4,t73242),(8,t73243),(9,t73244)])
theorem t39534_ok : checkTreeNode 12 85 9 [3,1,0,5,0,6,7,8,0,0,2] [] [] t39534 = true := by
  dsimp only [t39534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73240_ok,t73241_ok,t73242_ok,t73243_ok,t73244_ok]
  decide +kernel
def t39533 : CertTree := (.conflictDup 3 5 5 7)
theorem t39533_ok : checkTreeNode 12 85 9 [3,1,0,5,8,6,7,0,0,0,2] [] [] t39533 = true := by
  decide +kernel
def t39532 : CertTree := (.conflictDup 2 4 5 7)
theorem t39532_ok : checkTreeNode 12 85 9 [3,1,8,5,0,6,7,0,0,0,2] [] [] t39532 = true := by
  decide +kernel
def t39531 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t39531_ok : checkTreeNode 12 85 9 [3,1,0,5,0,6,7,0,0,0,2] [8] [] t39531 = true := by
  decide +kernel
def t39530 : CertTree := (.branch false t73235 [(2,t73236),(6,t73237),(7,t73238),(8,t73239)])
theorem t39530_ok : checkTreeNode 12 85 9 [3,1,0,5,7,6,0,0,0,8,2] [] [] t39530 = true := by
  dsimp only [t39530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73235_ok,t73236_ok,t73237_ok,t73238_ok,t73239_ok]
  decide +kernel
def t39529 : CertTree := (.branch false t73230 [(2,t73231),(6,t73232),(7,t73233),(9,t73234)])
theorem t39529_ok : checkTreeNode 12 85 9 [3,1,0,5,7,6,0,0,8,0,2] [] [] t39529 = true := by
  dsimp only [t39529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73230_ok,t73231_ok,t73232_ok,t73233_ok,t73234_ok]
  decide +kernel
def t39528 : CertTree := (.branch false t73225 [(2,t73226),(6,t73227),(8,t73228),(9,t73229)])
theorem t39528_ok : checkTreeNode 12 85 9 [3,1,0,5,7,6,0,8,0,0,2] [] [] t39528 = true := by
  dsimp only [t39528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73225_ok,t73226_ok,t73227_ok,t73228_ok,t73229_ok]
  decide +kernel
def t39527 : CertTree := (.branch false t73220 [(2,t73221),(7,t73222),(8,t73223),(9,t73224)])
theorem t39527_ok : checkTreeNode 12 85 9 [3,1,0,5,7,6,8,0,0,0,2] [] [] t39527 = true := by
  dsimp only [t39527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73220_ok,t73221_ok,t73222_ok,t73223_ok,t73224_ok]
  decide +kernel
def t39526 : CertTree := (.conflictDup 2 4 4 6)
theorem t39526_ok : checkTreeNode 12 85 9 [3,1,8,5,7,6,0,0,0,0,2] [] [] t39526 = true := by
  decide +kernel
def t39525 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t39525_ok : checkTreeNode 12 85 9 [3,1,0,5,7,6,0,0,0,0,2] [8] [] t39525 = true := by
  decide +kernel
def t19621 : CertTree := (.branch false t39543 [(2,t39544),(4,t39545),(6,t39546),(7,t39547),(9,t39548)])
theorem t19621_ok : checkTreeNode 12 85 8 [3,1,0,5,0,6,0,0,7,0,2] [] [] t19621 = true := by
  dsimp only [t19621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39543_ok,t39544_ok,t39545_ok,t39546_ok,t39547_ok,t39548_ok]
  decide +kernel
def t19620 : CertTree := (.branch false t39537 [(2,t39538),(4,t39539),(6,t39540),(8,t39541),(9,t39542)])
theorem t19620_ok : checkTreeNode 12 85 8 [3,1,0,5,0,6,0,7,0,0,2] [] [] t19620 = true := by
  dsimp only [t19620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39537_ok,t39538_ok,t39539_ok,t39540_ok,t39541_ok,t39542_ok]
  decide +kernel
def t19619 : CertTree := (.branch false t39531 [(2,t39532),(4,t39533),(7,t39534),(8,t39535),(9,t39536)])
theorem t19619_ok : checkTreeNode 12 85 8 [3,1,0,5,0,6,7,0,0,0,2] [] [] t19619 = true := by
  dsimp only [t19619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39531_ok,t39532_ok,t39533_ok,t39534_ok,t39535_ok,t39536_ok]
  decide +kernel
def t19618 : CertTree := (.branch false t39525 [(2,t39526),(6,t39527),(7,t39528),(8,t39529),(9,t39530)])
theorem t19618_ok : checkTreeNode 12 85 8 [3,1,0,5,7,6,0,0,0,0,2] [] [] t19618 = true := by
  dsimp only [t19618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39525_ok,t39526_ok,t39527_ok,t39528_ok,t39529_ok,t39530_ok]
  decide +kernel
end Pure12L85
